#!/usr/bin/env python3
"""Exercise the rolling paper publisher against a simulated GitHub Release."""
import hashlib
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import urlsplit

TAG = "whitepaper-latest"
REPO = "example/assemblyp1"
RELEASE = f"repos/{REPO}/releases/tags/{TAG}"
REF = f"repos/{REPO}/git/refs/tags/{TAG}"
SCRIPT = Path(__file__).resolve().with_name("publish-whitepaper-release.sh")
ASSETS = (
    "assemblyp1-white-paper.pdf",
    "assemblyp1-arxiv-source.zip",
    "assemblyp1-white-paper.json",
)
OLD = "a" * 40
REPOSITORY = SCRIPT.parent.parent
SERVER = "https://github.com"
PDF_URL = f"https://github.com/{REPO}/releases/download/{TAG}/{ASSETS[0]}"


def recorded_asset(name, content):
    return {
        "name": name,
        "state": "uploaded",
        "digest": "sha256:" + hashlib.sha256(content).hexdigest(),
        "browser_download_url": f"https://github.com/{REPO}/releases/download/{TAG}/{name}",
    }


def fake_gh(args):
    path = Path(os.environ["TEST_RELEASE_STATE"])
    state = json.loads(path.read_text())
    commit = os.environ["GITHUB_SHA"]
    if args == ["release", "view", TAG, "--repo", REPO]:
        if state.get("missing_release"):
            sys.exit(1)
        return
    if args == ["api", RELEASE]:
        print(json.dumps({"assets": state["assets"]}))
        return
    if args[:3] in (["release", "upload", TAG], ["release", "create", TAG]):
        create = args[1] == "create"
        if create:
            assert state.pop("missing_release") and "--latest=false" in args
            assert args[args.index("--target") + 1] == commit
            if state["tag_commit"] is None:
                state["tag_commit"] = commit
        paths = args[3:args.index("--target" if create else "--clobber")]
        for arg in paths:
            upload = Path(arg)
            state["events"].append(upload.name)
            data = b"stale content" if upload.name == state.get("stale_asset") else upload.read_bytes()
            state["assets"] = [asset for asset in state["assets"] if asset["name"] != upload.name]
            state["assets"].append(recorded_asset(upload.name, data))
    elif args[:3] == ["release", "edit", TAG]:
        return
    elif args[:4] == ["api", "--method", "PATCH", REF]:
        state["tag_commit"] = next(arg.removeprefix("sha=") for arg in args if arg.startswith("sha="))
        state["events"].append("move tag")
        assert args[-2:] == ["--jq", ".object.sha"]
        print(state["tag_commit"])
    else:
        raise AssertionError(f"Unexpected gh command: {args}")
    path.write_text(json.dumps(state))


def fake_curl(args):
    path = Path(os.environ["TEST_RELEASE_STATE"])
    state = json.loads(path.read_text())
    url = urlsplit(args[-1])
    prefix = f"/{REPO}/releases/download/{TAG}/"
    assert f"{url.scheme}://{url.netloc}" == SERVER and url.path.startswith(prefix)
    assert url.query.startswith(f"verify={os.environ['GITHUB_SHA']}-")
    name = url.path.removeprefix(prefix)
    assert name in ASSETS and any(asset["name"] == name for asset in state["assets"])
    state["events"].append(f"download {name}")
    path.write_text(json.dumps(state))
    local_name = "main.pdf" if name == ASSETS[0] else name
    data = (path.parent / local_name).read_bytes()
    if name == state.get("stale_download"):
        data = b"stale public asset"
    Path(args[args.index("--output") + 1]).write_bytes(data)


class RollingReleaseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.commit, epoch = subprocess.check_output(
            ["git", "show", "-s", "--format=%H %ct", "HEAD"],
            cwd=REPOSITORY, text=True,
        ).split()
        cls.epoch = int(epoch)

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.state = self.root / "state.json"
        self.state.write_text(json.dumps({
            "assets": [recorded_asset(name, b"old content") for name in ASSETS],
            "events": [],
            "tag_commit": OLD,
        }))
        for command in ("gh", "curl", "sleep"):
            (self.root / command).symlink_to(Path(__file__).resolve())
        self.inputs = [self.root / name for name in ("main.pdf", *ASSETS[1:])]
        self.inputs[0].write_bytes(b"%PDF-fixture\n")
        self.inputs[1].write_bytes(b"source fixture\n")
        self.inputs[2].write_text(json.dumps({
            "commit": self.commit,
            "edition": "Development revision",
            "source_date_epoch": self.epoch,
            "pdftex_version": "pdfTeX fixture",
            "sha256": hashlib.sha256(self.inputs[0].read_bytes()).hexdigest(),
            "source_zip_sha256": hashlib.sha256(self.inputs[1].read_bytes()).hexdigest(),
        }))

    def publish(self):
        return subprocess.run(
            ["bash", str(SCRIPT), str(self.root)], cwd=REPOSITORY,
            env={**os.environ, "PATH": f"{self.root}:{os.environ['PATH']}",
                 "GH_TOKEN": "fixture", "GITHUB_REPOSITORY": REPO,
                 "GITHUB_SERVER_URL": SERVER, "GITHUB_SHA": self.commit,
                 "TEST_RELEASE_STATE": str(self.state)},
            capture_output=True, text=True, check=False,
        )

    def test_rejects_build_record_mismatches_before_publishing(self):
        original_record = self.inputs[2].read_text()
        original_state = self.state.read_text()
        mismatches = {
            "commit": OLD,
            "edition": "paper-v1.2.3",
            "source_date_epoch": self.epoch + 1,
            "pdftex_version": None,
            "sha256": "0" * 64,
            "source_zip_sha256": "0" * 64,
        }
        for field, value in mismatches.items():
            with self.subTest(field=field):
                self.inputs[2].write_text(json.dumps({**json.loads(original_record), field: value}))
                result = self.publish()
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(field, result.stderr)
                self.assertEqual(self.state.read_text(), original_state)

    def test_rejects_pdftex_version_with_control_characters(self):
        record = json.loads(self.inputs[2].read_text())
        original_state = self.state.read_text()
        for character in ("\t", "\r", "\n", "\0"):
            with self.subTest(character=character):
                record["pdftex_version"] = f"pdfTeX fixture{character}extra text"
                self.inputs[2].write_text(json.dumps(record))
                result = self.publish()
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("pdftex_version", result.stderr)
                self.assertEqual(self.state.read_text(), original_state)

    def test_rejects_multiple_build_records_before_publishing(self):
        original_state = self.state.read_text()
        record = self.inputs[2].read_text()
        self.inputs[2].write_text(record + "\n" + record)
        result = self.publish()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("expected one white-paper build record", result.stderr)
        self.assertEqual(self.state.read_text(), original_state)

    def test_moves_tag_only_after_github_reports_all_expected_digests(self):
        state = json.loads(self.state.read_text())
        state["stale_asset"] = ASSETS[1]
        self.state.write_text(json.dumps(state))

        first = self.publish()
        state = json.loads(self.state.read_text())
        self.assertEqual(state["tag_commit"], OLD)
        self.assertNotEqual(first.returncode, 0)
        self.assertIn(ASSETS[1], first.stderr)
        self.assertEqual(state["events"], list(ASSETS))

        del state["stale_asset"]
        self.state.write_text(json.dumps(state))
        retry = self.publish()
        self.assertEqual(retry.returncode, 0, retry.stderr)
        self.assertEqual(retry.stdout.splitlines()[-1], PDF_URL)
        state = json.loads(self.state.read_text())
        downloads = [f"download {name}" for name in ASSETS]
        self.assertEqual(state["events"], [*ASSETS, ASSETS[1], *downloads, "move tag"])
        self.assertEqual(state["tag_commit"], self.commit)

    def test_stale_public_download_keeps_tag_and_retry_reuses_uploaded_assets(self):
        state = json.loads(self.state.read_text())
        state["stale_download"] = ASSETS[1]
        self.state.write_text(json.dumps(state))

        result = self.publish()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(f"Public release asset differs from its build artifact: {ASSETS[1]}", result.stderr)
        state = json.loads(self.state.read_text())
        self.assertEqual(state["tag_commit"], OLD)
        downloads = [f"download {name}" for name in ASSETS]
        self.assertEqual(state["events"], [*ASSETS, *(downloads[:2] * 5)])

        del state["stale_download"]
        self.state.write_text(json.dumps(state))
        retry = self.publish()
        self.assertEqual(retry.returncode, 0, retry.stderr)
        state = json.loads(self.state.read_text())
        self.assertEqual(state["events"], [*ASSETS, *(downloads[:2] * 5), *downloads, "move tag"])
        self.assertEqual(state["tag_commit"], self.commit)

    def test_creates_missing_rolling_release(self):
        self.state.write_text(json.dumps({
            "assets": [], "events": [], "missing_release": True, "tag_commit": None,
        }))
        result = self.publish()
        self.assertEqual(result.returncode, 0, result.stderr)
        state = json.loads(self.state.read_text())
        downloads = [f"download {name}" for name in ASSETS]
        self.assertEqual(state["events"], [*ASSETS, *downloads, "move tag"])
        self.assertEqual(state["tag_commit"], self.commit)


if __name__ == "__main__":
    command = Path(sys.argv[0]).name
    if command == "gh":
        fake_gh(sys.argv[1:])
    elif command == "curl":
        fake_curl(sys.argv[1:])
    elif command == "sleep":
        assert sys.argv[1:] == ["10"]
    else:
        unittest.main()
