"""Replay ordered work-queue claim and release comments."""

import re
from collections.abc import Sequence
from dataclasses import dataclass

CLAIM = re.compile(r"^Claim:[ \t]+(\S+)[ \t]+(\S+)[ \t]*$")
RELEASE = re.compile(r"^Release:[ \t]+(\d+)[ \t]*$")


@dataclass(frozen=True)
class Comment:
    """An issue comment: GitHub orders comments by `id`."""

    id: int
    body: str


def first_line(body: str) -> str:
    return body.strip().splitlines()[0].strip() if body.strip() else ""


def active_claim(comments: Sequence[Comment]) -> int | None:
    """Replay the comments in ID order and return the active claim's ID, if any.

    The issue starts with no active claim. A comment whose first line is
    `Claim: <branch> <checkout>` becomes the active claim only if there is none; any
    other `Claim:` is ignored. `Release: <ID>` ends the active claim if it names it.
    """
    active: int | None = None
    for comment in sorted(comments, key=lambda c: c.id):
        line = first_line(comment.body)
        if active is None and CLAIM.match(line):
            active = comment.id
        elif (release := RELEASE.match(line)) and active == int(release.group(1)):
            active = None
    return active
