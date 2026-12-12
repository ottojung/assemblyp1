#!/usr/bin/env python3
"""Verify an incoming commit range or a versioned paper tag.

For every commit in ``git rev-list BASE..HEAD`` (exactly the newly introduced
commits, never ancestors of BASE), require a cryptographically valid GPG/PGP
signature produced by a trusted signing key:

* ``N`` (no signature)      -> reject
* ``B`` (bad signature)     -> reject
* ``E`` (unverifiable here) -> reject
* ``R``/``X``/``Y``/``D``   -> reject
* ``G`` / ``U``             -> accept only after ``git verify-commit`` exits 0
  against an isolated trusted keyring.  ``U`` (good signature, unknown local
  trust) is accepted on exactly the same cryptographic evidence as ``G``.

Merge commits are ordinary members of the range: a signed merge commit is
verified like any other commit, so ``git merge --no-ff -S`` results are
enforced too.

The offline trusted keyring is assembled in a throwaway GNUPGHOME from
checked-in, PUBLIC, single-primary GitHub web-flow and maintainer key files.
Only the explicitly pinned primary fingerprints are authorized. No runtime
network requests are required.

For a versioned paper release, verify a signed annotated tag that names
the exact manuscript commit and carries the requested edition name.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

TRUSTED_KEYS = (
    (
        "github-web-flow.asc",
        "968479A1AFF927E37D1A566BB5690EEEBB952194",
        "GitHub web-flow (commits merged through the GitHub web UI)",
    ),
    (
        "maintainer-ottojung.asc",
        "8B9BE8115DCDEEFA3E24D5EDB851B4F4C06C04D6",
        "repository maintainer (signs agent commits via its ed25519 subkey)",
    ),
)

REJECT_STATUSES = {
    "N": "no signature",
    "B": "BAD signature",
    "E": "signature not checkable",
    "R": "revoked signing key",
    "X": "expired signing key",
    "Y": "key with expired validity",
    "D": "signing key expired",
}


class AuditError(Exception):
    pass


def run(cmd: list[str], env: dict | None = None, input_text: str | None = None,
        check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(cmd, env=env, text=True, input=input_text,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if check and proc.returncode != 0:
        raise AuditError(
            f"command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"stdout: {proc.stdout.strip()}\nstderr: {proc.stderr.strip()}")
    return proc


def git(repo: str, *args: str, check: bool = True,
        env: dict | None = None) -> subprocess.CompletedProcess:
    return run(["git", "-C", repo, *args], env=env, check=check)


def import_key(keydir: str, key_path: str, env: dict) -> str:
    """Import a file containing EXACTLY ONE primary public key."""
    listing = run(["gpg", "--batch", "--show-keys", "--with-colons",
                   key_path], env=env).stdout
    primary_fps = []
    primary_count = 0
    need_fingerprint = False
    for line in listing.splitlines():
        if line.startswith("pub:"):
            primary_count += 1
            need_fingerprint = True
        elif line.startswith("fpr:") and need_fingerprint:
            primary_fps.append(line.split(":")[9])
            need_fingerprint = False
    if primary_count != 1 or len(primary_fps) != 1:
        raise AuditError(
            f"expected one primary key in {key_path}; got {primary_fps}")
    run(["gpg", "--batch", "--import", key_path], env=env)
    return primary_fps[0]


def fetch_keyring(keydir: str, extra_keys: list[str] | None = None) -> dict[str, str]:
    """Load pinned single-primary PUBLIC keys into an isolated GNUPGHOME.

    No network is used, including during the selftest. The actual imported
    primary fingerprint must match the authorization list. Other keys fail
    closed, including a bundle containing an additional primary key.
    """
    env = dict(os.environ, GNUPGHOME=keydir)
    fingerprints: dict[str, str] = {}
    trusted_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trusted-keys")
    for filename, expected_fp, label in TRUSTED_KEYS:
        key_path = os.path.join(trusted_dir, filename)
        try:
            with open(key_path, "rb") as f:
                contents = f.read()
        except OSError as exc:
            raise AuditError(f"cannot load pinned PUBLIC key {filename}: {exc}") from exc
        if not contents.startswith(b"-----BEGIN PGP PUBLIC KEY BLOCK-----"):
            raise AuditError(f"unexpected public key material in {filename}")
        actual = import_key(keydir, key_path, env)
        if actual.upper() != expected_fp:
            raise AuditError(
                f"key in {filename} does not match pinned primary fingerprint "
                f"{expected_fp}; got {actual}")
        fingerprints[label] = actual
    for key_path in extra_keys or []:
        fp = import_key(keydir, key_path, env)
        fingerprints[f"extra key {os.path.basename(key_path)}"] = fp
    return fingerprints


def commit_status(repo: str, commit: str,
                  env: dict | None = None) -> tuple[str, str, str, int]:
    """Return (status, author, subject, parent_count) for one commit.

    The status is computed with the caller's keyring, so a signature that is
    only verifiable against the trusted keyring is not misreported as E.
    """
    proc = git(repo, "log", "-1", "--format=%G?%x1f%an%x1f%s%x1f%P", commit,
               check=False, env=env)
    if proc.returncode != 0:
        raise AuditError(f"cannot read commit {commit}: {proc.stderr.strip()}")
    parts = proc.stdout.rstrip("\n").split("\x1f")
    status = parts[0] if parts and parts[0] else "N"
    author = parts[1] if len(parts) > 1 else "?"
    subject = parts[2] if len(parts) > 2 else "?"
    parents = parts[3].split() if len(parts) > 3 and parts[3] else []
    return status, author, subject, len(parents)


def verify_range(repo: str, base: str, head: str, keydir: str) -> int:
    env = dict(os.environ, GNUPGHOME=keydir)
    merge_base = git(repo, "merge-base", base, head).stdout.strip()
    if not merge_base:
        raise AuditError(f"no merge-base between {base} and {head}")

    range_commits = git(repo, "rev-list", f"{merge_base}..{head}").stdout.split()
    if not range_commits:
        print("no new commits in range; nothing to enforce")
        return 0

    merges = git(repo, "rev-list", "--min-parents=2",
                 f"{merge_base}..{head}").stdout.split()

    print(f"signed-commit gate: {len(range_commits)} new commit(s) "
          f"({len(merges)} merge commit(s)) in {merge_base[:12]}..{head[:12]}")

    failures = []
    for commit in range_commits:
        status, author, subject, nparents = commit_status(repo, commit, env=env)
        short = commit[:12]
        tag = "merge" if nparents >= 2 else "commit"
        if status in REJECT_STATUSES:
            reason = REJECT_STATUSES[status]
        elif status not in ("G", "U"):
            reason = f"unexpected status {status}"
        else:
            proc = git(repo, "verify-commit", commit, env=env, check=False)
            if proc.returncode != 0:
                reason = ("git verify-commit failed: " +
                          (proc.stderr.strip() or "unknown error"))
            else:
                print(f"  accept [{tag}] {short} status={status} "
                      f"{subject[:60]}")
                continue
        failures.append((short, tag, status, reason))
        print(f"  REJECT [{tag}] {short} status={status} ({reason}) "
              f"{subject[:60]}")

    if failures:
        print(f"\nsigned-commit gate FAILED: {len(failures)} of "
              f"{len(range_commits)} commit(s) rejected")
        for short, tag, status, reason in failures:
            print(f"  - {short} [{tag}] ({status}) {reason}")
        return 1
    print(f"\nsigned-commit gate PASSED: all {len(range_commits)} commit(s) "
          f"cryptographically verified")
    return 0


def verify_paper_tag(repo: str, tag: str, head: str, keydir: str) -> int:
    if not re.fullmatch(r"paper-v[0-9]+\.[0-9]+\.[0-9]+", tag):
        raise AuditError(f"invalid paper edition tag: {tag}")
    ref = f"refs/tags/{tag}"
    if git(repo, "cat-file", "-t", ref).stdout.strip() != "tag":
        raise AuditError(f"{tag} must be an annotated tag")
    target = git(repo, "rev-parse", "--verify", "--end-of-options", f"{head}^{{commit}}").stdout.strip()
    headers = git(repo, "cat-file", "tag", ref).stdout.splitlines()[:3]
    if headers != [f"object {target}", "type commit", f"tag {tag}"]:
        raise AuditError(f"{tag} must name commit {target} directly and carry its own edition name")
    env = dict(os.environ, GNUPGHOME=keydir)
    git(repo, "verify-tag", ref, env=env)
    print(f"signed paper tag verified: {tag} at {target}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default=".", help="path to the git repository")
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base", help="base ref; only merge-base(base, head)..head is checked")
    mode.add_argument("--paper-tag", help="edition tag to verify instead of a commit range")
    ap.add_argument("--head", required=True, help="head ref to verify")
    ap.add_argument("--extra-key", action="append", default=[], metavar="FILE",
                    help="additional trusted public key file (selftest hook)")
    args = ap.parse_args()

    keydir = tempfile.mkdtemp(prefix="signed-commits-keyring.")
    try:
        fingerprints = fetch_keyring(keydir, extra_keys=args.extra_key)
        for label, fp in fingerprints.items():
            print(f"trusted key: {label} {fp}")
        if args.paper_tag is not None:
            return verify_paper_tag(args.repo, args.paper_tag, args.head, keydir)
        return verify_range(args.repo, args.base, args.head, keydir)
    except AuditError as error:
        print(error, file=sys.stderr)
        return 1
    finally:
        shutil.rmtree(keydir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
