#!/usr/bin/env python3
"""Exercise versioned paper publishing against a simulated GitHub Release."""
import hashlib
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

TAG = "paper-v1.2.3"
RELEASES = "repos/example/assemblyp1/releases"
SCRIPT = Path(__file__).resolve().with_name("publish-versioned-whitepaper.sh")
PDF = "assemblyp1-white-paper.pdf"
SOURCE = "assemblyp1-arxiv-source.zip"
RECORD = "assemblyp1-white-paper.json"


def fake_gh(args):
    state_path = Path(os.environ["TEST_RELEASE_STATE"])
    state = json.loads(state_path.read_text())
    release = state["release"]
    if args == ["api", "--method", "GET", "--paginate", RELEASES, "-f", "per_page=100"]:
        # The target may be on a later page.
        print("[]")
        print(json.dumps([release] if release else []))
        return
    if args == ["api", RELEASES + "/42"]:
        print(json.dumps(release))
        return
    if args[:3] == ["release", "create", TAG]:
        assert release is None and "--draft" in args and "--verify-tag" in args
        state["release"] = {
            "id": 42, "tag_name": TAG, "draft": True, "prerelease": False,
            "name": args[args.index("--title") + 1], "body": args[args.index("--notes") + 1],
            "assets": [],
        }
        state["events"].append("create")
    elif args[:3] == ["release", "upload", TAG]:
        assert release["draft"] and "--clobber" in args
        paths = [Path(arg) for arg in args[3:args.index("--clobber")]]
        for path in paths:
            release["assets"] = [asset for asset in release["assets"] if asset["name"] != path.name]
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            if path.name == state.get("bad_digest"):
                digest = "0" * 64
            release["assets"].append({
                "name": path.name, "state": "uploaded", "digest": f"sha256:{digest}",
            })
            state["events"].append(path.name)
            if state.pop("interrupt", False):
                state_path.write_text(json.dumps(state))
                sys.exit(1)
    elif args == ["api", "--method", "PATCH", RELEASES + "/42", "-F", "draft=false", "--jq", ".html_url"]:
        assert release["draft"]
        release["draft"] = False
        state["events"].append("publish")
    else:
        raise AssertionError(f"Unexpected gh command: {args}")
    state_path.write_text(json.dumps(state))


class PublishTests(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.state = self.root / "state.json"
        self.state.write_text(json.dumps({"release": None, "events": []}))
        fake = self.root / "gh"
        fake.symlink_to(Path(__file__).resolve())
        self.build = self.root / "build"
        self.build.mkdir()
        (self.build / "main.pdf").write_bytes(b"%PDF-fixture\n")
        (self.build / SOURCE).write_bytes(b"source fixture\n")
        self.git("init", "-q")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.git("-c", "commit.gpgsign=false", "commit", "--allow-empty", "-qm", "Build")
        self.git("-c", "tag.gpgSign=false", "tag", "-a", TAG, "-m", "Edition")
        self.git("remote", "add", "origin", str(self.root))
        self.commit = self.git("rev-parse", "HEAD").strip()
        record = {
            "commit": self.commit,
            "edition": TAG,
            "source_date_epoch": int(self.git("show", "-s", "--format=%ct", self.commit)),
            "pdftex_version": "pdfTeX fixture",
            "sha256": hashlib.sha256((self.build / "main.pdf").read_bytes()).hexdigest(),
            "source_zip_sha256": hashlib.sha256((self.build / SOURCE).read_bytes()).hexdigest(),
        }
        (self.build / RECORD).write_text(json.dumps(record))

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True)

    def run_publish(self, code=0):
        result = subprocess.run(
            ["bash", str(SCRIPT), TAG, str(self.build)], cwd=self.root,
            env={**os.environ, "PATH": f"{self.root}:{os.environ['PATH']}",
                 "GH_TOKEN": "fixture", "GITHUB_REPOSITORY": "example/assemblyp1",
                 "GITHUB_SHA": self.commit, "TEST_RELEASE_STATE": str(self.state)},
            capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, code, result.stdout + result.stderr)
        return result

    def read_state(self):
        return json.loads(self.state.read_text())

    def update_state(self, **fields):
        self.state.write_text(json.dumps({**self.read_state(), **fields}))

    def test_rejects_a_corrupt_source_before_creating_a_draft(self):
        (self.build / SOURCE).write_bytes(b"tampered source\n")
        before = self.read_state()
        result = self.run_publish(code=1)
        self.assertIn("source_zip_sha256", result.stderr)
        self.assertEqual(self.read_state(), before)

    def test_retries_partial_upload_without_replacing_matching_asset(self):
        self.update_state(interrupt=True)
        self.run_publish(code=1)
        self.assertTrue(self.read_state()["release"]["draft"])
        self.assertEqual(self.read_state()["events"], ["create", PDF])

        self.run_publish()
        self.assertFalse(self.read_state()["release"]["draft"])
        self.assertEqual(self.read_state()["events"], ["create", PDF, SOURCE, RECORD, "publish"])

        published = self.read_state()
        (self.build / PDF).unlink()
        self.run_publish()
        self.assertEqual(self.read_state(), published)
        self.assertFalse((self.build / PDF).exists())

    def test_wrong_uploaded_digest_blocks_publication_and_is_repaired_on_retry(self):
        self.update_state(bad_digest=SOURCE)
        result = self.run_publish(code=1)
        self.assertIn("missing the verified asset " + SOURCE, result.stderr)
        self.assertTrue(self.read_state()["release"]["draft"])
        self.update_state(bad_digest=None)
        self.run_publish()
        self.assertEqual(self.read_state()["events"], ["create", PDF, SOURCE, RECORD, SOURCE, "publish"])

    def test_rejects_changes_to_an_already_published_edition(self):
        self.run_publish()
        published = self.read_state()
        changes = {
            "missing asset": ({"assets": published["release"]["assets"][:-1]}, "exactly the three manuscript assets"),
            "extra asset": ({
                "assets": published["release"]["assets"] + [{"name": "unexpected.txt"}],
            }, "exactly the three manuscript assets"),
            "changed digest": ({
                "assets": [
                    {**asset, "digest": "sha256:" + "0" * 64} if asset["name"] == PDF else asset
                    for asset in published["release"]["assets"]
                ],
            }, "missing the verified asset " + PDF),
            "prerelease": ({"prerelease": True}, "already published as a prerelease"),
        }
        for reason, (fields, diagnostic) in changes.items():
            with self.subTest(reason=reason):
                before = {**published, "release": {**published["release"], **fields}}
                self.state.write_text(json.dumps(before))
                result = self.run_publish(code=1)
                self.assertIn(diagnostic, result.stderr)
                self.assertEqual(self.read_state(), before)

    def test_unrelated_draft_is_left_alone(self):
        self.update_state(interrupt=True)
        self.run_publish(code=1)
        state = self.read_state()
        state["release"]["body"] = "A manually prepared draft"
        self.state.write_text(json.dumps(state))
        result = self.run_publish(code=1)
        self.assertIn("is not the expected workflow draft", result.stderr)
        self.assertEqual(self.read_state(), state)


if __name__ == "__main__":
    if Path(sys.argv[0]).name == "gh":
        fake_gh(sys.argv[1:])
    else:
        unittest.main()
