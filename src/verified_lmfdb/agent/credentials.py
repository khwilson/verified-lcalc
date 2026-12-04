"""Issue short-lived, repository-scoped GitHub credentials for harness reads."""

import base64
import http.client
import json
import re
import subprocess
import time
from collections.abc import Generator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from verified_lmfdb.agent.harness import Role


class AppTokenError(RuntimeError):
    """The configured GitHub App could not supply the requested read token."""


def permissions(role: Role) -> dict[str, str]:
    """The reads the harness may perform, independently of parent publication."""
    result = {"contents": "read", "pull_requests": "read"}
    if role == "worker":
        result["issues"] = "read"
    return result


@dataclass(frozen=True)
class App:
    """The local configuration for a repository owner's GitHub App installation."""

    client_id: str
    installation_id: int
    private_key: Path

    @classmethod
    def load(cls, path: Path) -> App:
        """Load the caller's app config without making an API request."""
        try:
            source = json.loads(path.read_text())
            client_id = source["client_id"]
            installation = source["installation_id"]
            key = source["private_key"]
            if (
                not isinstance(client_id, str)
                or re.fullmatch(r"[A-Za-z0-9_.-]+", client_id) is None
                or type(installation) is not int
                or installation <= 0
                or not isinstance(key, str)
                or not key
            ):
                raise ValueError
        except OSError, ValueError, KeyError, TypeError:
            raise AppTokenError(
                "Expected GitHub App config with client_id, installation_id and private_key"
            ) from None
        return cls(client_id, installation, (path.parent / key).resolve())

    def jwt(self) -> str:
        """Sign a short-lived RS256 JWT with the configured file and OpenSSL."""
        now = int(time.time())
        header = encode(json.dumps({"alg": "RS256", "typ": "JWT"}).encode())
        claims = encode(
            json.dumps(
                {"iat": now - 60, "exp": now + 540, "iss": self.client_id}
            ).encode()
        )
        unsigned = f"{header}.{claims}"
        try:
            signature = subprocess.run(
                ["openssl", "dgst", "-sha256", "-sign", str(self.private_key)],
                input=unsigned.encode(),
                capture_output=True,
                check=True,
                timeout=20,
            ).stdout
        except OSError, subprocess.CalledProcessError:
            raise AppTokenError("Could not sign the GitHub App token request") from None
        return f"{unsigned}.{encode(signature)}"

    @contextmanager
    def token(self, repo: str, role: Role) -> Generator[str]:
        """Mint one constrained installation token and revoke it after the run."""
        owner, separator, name = repo.partition("/")
        if not separator or not owner or not name or "/" in name:
            raise AppTokenError("Expected a GitHub repository in owner/name form")
        requested = permissions(role)
        issued = api(
            "POST",
            f"/app/installations/{self.installation_id}/access_tokens",
            self.jwt(),
            {"repositories": [name], "permissions": requested},
            201,
        )
        token = issued.get("token")
        if not isinstance(token, str) or not token:
            raise AppTokenError("GitHub returned no installation token")
        try:
            scope = issued.get("permissions") or {}
            selection = api(
                "GET", "/installation/repositories?per_page=2", token, None, 200
            )
            installed_repos = selection.get("repositories") or []
            if (
                not isinstance(scope, dict)
                or set(scope) - (requested.keys() | {"metadata"})
                or any(level != "read" for level in scope.values())
                or any(scope.get(key) != value for key, value in requested.items())
                or selection.get("total_count") != 1
                or [row.get("full_name", "").casefold() for row in installed_repos]
                != [repo.casefold()]
            ):
                raise AppTokenError("GitHub returned a token with an unexpected scope")
            yield token
        finally:
            try:
                api("DELETE", "/installation/token", token, None, 204)
            except AppTokenError:
                # GitHub installation tokens expire after one hour.
                pass


def encode(value: bytes) -> str:
    """Encode a JWT segment without padding."""
    return base64.urlsafe_b64encode(value).rstrip(b"=").decode("ascii")


def api(
    method: str,
    path: str,
    bearer: str,
    body: dict[str, object] | None,
    expected_status: int,
) -> dict[str, Any]:
    """Perform a fixed-host request without logging authentication or following redirects."""
    connection = http.client.HTTPSConnection("api.github.com", timeout=20)
    try:
        connection.request(
            method,
            path,
            body=json.dumps(body) if body is not None else None,
            headers={
                "Accept": "application/vnd.github+json",
                "Authorization": f"Bearer {bearer}",
                "Content-Type": "application/json",
                "User-Agent": "verified-lmfdb agent",
                "X-GitHub-Api-Version": "2022-11-28",
            },
        )
        response = connection.getresponse()
        if response.status != expected_status:
            raise AppTokenError(f"GitHub App request failed (HTTP {response.status})")
        if response.status == 204:
            return {}
        data = json.loads(response.read())
        if not isinstance(data, dict):
            raise AppTokenError("GitHub returned an invalid installation response")
        return data
    except OSError, http.client.HTTPException, ValueError:
        raise AppTokenError("Could not read the GitHub App API response") from None
    finally:
        connection.close()


@contextmanager
def harness_token(
    app: App | None, repo: str, role: Role, supplied: str | None
) -> Generator[str | None]:
    """Yield an App credential when configured, otherwise retain existing behavior."""
    if app is None:
        yield supplied
    else:
        with app.token(repo, role) as token:
            yield token
