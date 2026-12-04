"""Test short-lived GitHub App credentials without contacting GitHub."""

import base64
import json
import shutil
import subprocess
import time
from pathlib import Path

import pytest

from verified_lmfdb.agent import credentials


@pytest.fixture
def app(tmp_path: Path) -> credentials.App:
    config = tmp_path / "app.json"
    config.write_text(
        json.dumps(
            {
                "client_id": "Iv1.example",
                "installation_id": 123,
                "private_key": "key.pem",
            }
        )
    )
    parsed = credentials.App.load(config)
    assert parsed.private_key == tmp_path / "key.pem"
    return parsed


@pytest.mark.parametrize("role", ["worker", "reviewer"])
def test_read_token_is_repository_scoped_and_revoked(
    app: credentials.App, monkeypatch: pytest.MonkeyPatch, role: credentials.Role
) -> None:
    calls = []
    monkeypatch.setattr(credentials.App, "jwt", lambda _: "signed-request")

    def api(
        method: str, path: str, bearer: str, body: dict | None, expected_status: int
    ) -> dict:
        calls.append((method, path, bearer, body, expected_status))
        if method == "POST":
            return {
                "token": "ephemeral",
                "permissions": {"metadata": "read", **credentials.permissions(role)},
            }
        if method == "GET":
            return {"total_count": 1, "repositories": [{"full_name": "owner/repo"}]}
        return {}

    monkeypatch.setattr(credentials, "api", api)
    with pytest.raises(RuntimeError, match="harness failed"):
        with credentials.harness_token(app, "owner/repo", role, None) as token:
            assert token == "ephemeral"
            raise RuntimeError("harness failed")
    assert calls == [
        (
            "POST",
            "/app/installations/123/access_tokens",
            "signed-request",
            {
                "repositories": ["repo"],
                "permissions": {
                    "contents": "read",
                    "pull_requests": "read",
                    **({"issues": "read"} if role == "worker" else {}),
                },
            },
            201,
        ),
        ("GET", "/installation/repositories?per_page=2", "ephemeral", None, 200),
        ("DELETE", "/installation/token", "ephemeral", None, 204),
    ]


@pytest.mark.parametrize("overreach", ["write", "administration", "repositories"])
def test_over_scoped_token_is_revoked_without_being_yielded(
    app: credentials.App, monkeypatch: pytest.MonkeyPatch, overreach: str
) -> None:
    calls = []
    monkeypatch.setattr(credentials.App, "jwt", lambda _: "signed-request")

    def api(method: str, *_args: object) -> dict:
        calls.append(method)
        if method == "POST":
            issued = credentials.permissions("reviewer")
            if overreach == "write":
                issued["contents"] = "write"
            if overreach == "administration":
                issued["administration"] = "read"
            return {"token": "ephemeral", "permissions": issued}
        if method == "GET":
            repositories = [{"full_name": "owner/repo"}]
            if overreach == "repositories":
                repositories.append({"full_name": "owner/another-repo"})
            return {"total_count": len(repositories), "repositories": repositories}
        return {}

    monkeypatch.setattr(credentials, "api", api)
    with pytest.raises(credentials.AppTokenError, match="unexpected scope"):
        with app.token("owner/repo", "reviewer"):
            pytest.fail("An over-scoped token reached the harness")
    assert calls == ["POST", "GET", "DELETE"]


@pytest.mark.skipif(shutil.which("openssl") is None, reason="OpenSSL not installed")
def test_signed_app_jwt_is_short_lived(app: credentials.App, tmp_path: Path) -> None:
    subprocess.run(
        ["openssl", "genpkey", "-algorithm", "RSA", "-out", str(app.private_key)],
        capture_output=True,
        check=True,
    )
    public = tmp_path / "public.pem"
    subprocess.run(
        [
            "openssl",
            "pkey",
            "-in",
            str(app.private_key),
            "-pubout",
            "-out",
            str(public),
        ],
        capture_output=True,
        check=True,
    )
    header, claims, signature = app.jwt().split(".")
    assert json.loads(base64.urlsafe_b64decode(header + "=" * (-len(header) % 4))) == {
        "alg": "RS256",
        "typ": "JWT",
    }
    data = json.loads(base64.urlsafe_b64decode(claims + "=" * (-len(claims) % 4)))
    assert data["iss"] == app.client_id
    assert data["iat"] <= time.time() < data["exp"]
    assert data["exp"] - data["iat"] == 600
    signature_file = tmp_path / "signature"
    signature_file.write_bytes(
        base64.urlsafe_b64decode(signature + "=" * (-len(signature) % 4))
    )
    subprocess.run(
        [
            "openssl",
            "dgst",
            "-sha256",
            "-verify",
            str(public),
            "-signature",
            str(signature_file),
        ],
        input=f"{header}.{claims}".encode(),
        capture_output=True,
        check=True,
    )
