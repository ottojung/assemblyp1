#!/usr/bin/env python3
"""Regression tests for proof links and source-archive provenance."""
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from zipfile import ZipFile

from tex_source import strip_comments

spec = importlib.util.spec_from_file_location("generator", Path(__file__).with_name("generate-proof-links.py"))
generator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(generator)

verifier_spec = importlib.util.spec_from_file_location(
    "verifier", Path(__file__).with_name("verify-proof-links.py"))
verifier = importlib.util.module_from_spec(verifier_spec)
verifier_spec.loader.exec_module(verifier)


class VisibleRevisionTests(unittest.TestCase):
    date = "11 December 2026"
    lean = "v4.34.0"
    mathlib = "0123456789abcdef" * 2 + "01234567"

    def verify(self, text, edition="Development revision"):
        verifier.verify_visible_revision(text, self.date, edition, self.lean, self.mathlib)

    def test_wrapped_revision_block_identifies_the_toolchain(self):
        self.verify(
            f"Revision date: {self.date}.\nVersion: Development\nrevision. Lean: {self.lean}.\n"
            f"Math-\nlib commit: {self.mathlib[:19]}\n{self.mathlib[19:]}."
        )
        self.verify(
            f"Revision date: {self.date}. Version: paper-v1.2.3. Lean: {self.lean}. "
            f"Mathlib com-\nmit: {self.mathlib}.",
            edition="paper-v1.2.3",
        )

    def test_a_different_or_missing_edition_fails(self):
        for edition in ("paper-v1.2.30", "Development revision", ""):
            with self.subTest(edition=edition), self.assertRaisesRegex(ValueError, "expected edition"):
                self.verify(
                    f"See paper-v1.2.3.\nRevision date: {self.date}. Version: {edition}. "
                    f"Lean: {self.lean}. Mathlib commit: {self.mathlib}.",
                    edition="paper-v1.2.3",
                )

    def test_stale_or_missing_dependencies_fail(self):
        for lean, mathlib, failure in (
            ("v4.33.0", self.mathlib, "Lean toolchain"),
            ("v4.34.0-rc1", self.mathlib, "Lean toolchain"),
            ("", self.mathlib, "Lean toolchain"),
            (self.lean, "a" * 40, "Mathlib commit"),
            (self.lean, self.mathlib + "a", "Mathlib commit"),
            (self.lean, "", "Mathlib commit"),
        ):
            with self.subTest(lean=lean, mathlib=mathlib), self.assertRaisesRegex(ValueError, failure):
                self.verify(
                    f"Tools cited elsewhere: {self.lean}, {self.mathlib}.\n"
                    f"Revision date: {self.date}. Version: Development revision. "
                    f"Lean: {lean}. Mathlib commit: {mathlib}."
                )

    def verify_frozen(self, revision, expected_revision, dependencies):
        with TemporaryDirectory() as directory:
            frozen = Path(directory) / "lean-proof-links.tex"
            frozen.write_text(
                f"\\newcommand{{\\AssemblyCommitURL}}{{{verifier.COMMIT_PREFIX}{revision}}}\n"
                f"\\newcommand{{\\AssemblyRevisionDate}}{{{self.date}}}\n"
                "\\newcommand{\\AssemblyPaperTag}{Development revision}\n"
                f"\\href{{{verifier.PREFIX}{revision}/AssemblyP1/MainResults.lean\\#L1}}{{\\nolinkurl{{proof}}}}\n"
                + dependencies,
                encoding="utf-8",
            )
            return subprocess.run(
                [sys.executable, str(Path(verifier.__file__)), str(frozen),
                 str(Path(directory) / "paper.pdf"), "--expected-revision", expected_revision],
                capture_output=True, text=True,
            )

    def test_consistent_but_stale_proof_links_fail_before_pdf_inspection(self):
        old = "a" * 40
        current = "b" * 40
        result = self.verify_frozen(
            old, current,
            f"\\newcommand{{\\AssemblyLeanToolchain}}{{{self.lean}}}\n"
            f"\\newcommand{{\\AssemblyMathlibRevision}}{{{self.mathlib}}}\n",
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"Frozen revision {old} differs from requested revision {current}", result.stderr)

    def test_invalid_frozen_dependencies_fail_before_pdf_inspection(self):
        revision = "a" * 40
        for lean, mathlib in (("", self.mathlib), (self.lean, self.mathlib[:-1])):
            with self.subTest(lean=lean, mathlib=mathlib):
                result = self.verify_frozen(
                    revision, revision,
                    f"\\newcommand{{\\AssemblyLeanToolchain}}{{{lean}}}\n"
                    f"\\newcommand{{\\AssemblyMathlibRevision}}{{{mathlib}}}\n",
                )
                self.assertEqual(result.returncode, 1)
                self.assertIn("Invalid or absent frozen Lean and Mathlib metadata", result.stderr)


class CommitLocationTests(unittest.TestCase):
    url = verifier.COMMIT_PREFIX + "a" * 40

    def test_wrapped_visible_url_is_on_the_annotated_appendix_page(self):
        text = (
            "Title page\fC Reproducing the results\fBody\nC\n\nReproducing the results\f"
            f"Exact source revision:\n{self.url[:48]}\n{self.url[48:]}\n"
            "D\nThe historical likelihood referent"
        )
        verifier.verify_commit_location(text, {4}, self.url)

    def test_rejects_a_title_page_copy_or_annotation(self):
        appendix = f"\fC\nReproducing the results\nExact source revision:\n{self.url}\n"
        for title, links in (("Title " + self.url, {2}), ("Title", {1, 2})):
            with self.subTest(title=title, links=links), self.assertRaisesRegex(ValueError, "title page"):
                verifier.verify_commit_location(title + appendix, links, self.url)

    def test_rejects_a_url_printed_in_the_following_appendix(self):
        text = (
            "Title page\fC\nReproducing the results\nBuild instructions\f"
            f"D\nThe historical likelihood referent\nExact source revision:\n{self.url}"
        )
        with self.assertRaisesRegex(ValueError, "missing from the reproducibility appendix"):
            verifier.verify_commit_location(text, {3}, self.url)

    def test_rejects_a_visible_url_that_only_starts_with_the_expected_url(self):
        for suffix in ("f", "/files", "?view=full", "#readme"):
            text = f"Title page\fC Reproducing the results\nExact source revision:\n{self.url}{suffix}\n"
            with self.subTest(suffix=suffix), self.assertRaisesRegex(ValueError, "missing from the reproducibility appendix"):
                verifier.verify_commit_location(text, {2}, self.url)

    def test_location_does_not_make_an_unrelated_annotation_sufficient(self):
        xml = (
            f'<pdf2xml><page number="2"><text><a href="https://example.invalid">{self.url}</a></text>'
            f'<text><a href="{self.url}">Source metadata</a></text></page></pdf2xml>'
        )
        with patch.object(verifier.shutil, "which", return_value="pdftohtml"), \
             patch.object(verifier.subprocess, "check_output", return_value=xml):
            with self.assertRaisesRegex(ValueError, "printed source revision URL does not link"):
                fragments = verifier.pdf_link_fragments(Path("paper.pdf"), {self.url: {2}})
                verifier.verify_clickable_commit(fragments[self.url], self.url)

    def test_wrapped_clickable_url_can_use_more_than_one_annotation(self):
        xml = (
            f'<pdf2xml><page number="2"><text><a href="{self.url}">{self.url[:48]}</a></text>'
            f'<text><a href="{self.url}">{self.url[48:]}</a></text></page></pdf2xml>'
        )
        with patch.object(verifier.shutil, "which", return_value="pdftohtml"), \
             patch.object(verifier.subprocess, "check_output", return_value=xml):
            fragments = verifier.pdf_link_fragments(Path("paper.pdf"), {self.url: {2}})
            verifier.verify_clickable_commit(fragments[self.url], self.url)

    def test_visible_url_requires_an_annotation_on_its_page(self):
        text = f"Title page\fC Reproducing the results\nExact source revision:\n{self.url}\fOther"
        for links in (set(), {3}):
            with self.subTest(links=links), self.assertRaisesRegex(ValueError, "annotation does not match"):
                verifier.verify_commit_location(text, links, self.url)


class ClickableDeclarationTests(unittest.TestCase):
    first = verifier.PREFIX + "a" * 40 + "/AssemblyP1/Example.lean#L3"
    second = verifier.PREFIX + "a" * 40 + "/AssemblyP1/Example.lean#L8"
    expected = {first: {"proof_for_first"}, second: {"Module.proof_for_second"}}

    def test_allows_wrapped_names_and_punctuation(self):
        fragments = {
            self.first: ["proof_for_", "first", ", ", "proof_for_first"],
            self.second: ["Module.", "proof_for_second."],
        }
        verifier.verify_declaration_labels(self.expected, fragments)

    def test_allows_distinct_labels_for_one_definition(self):
        expected = {self.first: {"proof", "Module.proof"}}
        verifier.verify_declaration_labels(expected, {self.first: ["proof;", "Module.", "proof"]})
        with self.assertRaisesRegex(ValueError, "Wrong clickable declaration text"):
            verifier.verify_declaration_labels(expected, {self.first: ["proof", "proof"]})

    def test_rejects_swapped_declaration_targets(self):
        fragments = {self.first: ["Module.proof_for_second"], self.second: ["proof_for_first"]}
        with self.assertRaisesRegex(ValueError, "Wrong clickable declaration text.*proof_for_first"):
            verifier.verify_declaration_labels(self.expected, fragments)

    def test_rejects_a_wrong_copy_even_if_the_same_target_has_a_correct_copy(self):
        fragments = {
            self.first: ["proof_for_first", ".", "other_proof"],
            self.second: ["Module.proof_for_second"],
        }
        with self.assertRaisesRegex(ValueError, "Wrong clickable declaration text.*other_proof"):
            verifier.verify_declaration_labels(self.expected, fragments)

    def test_rejects_a_target_without_clickable_declaration_text(self):
        fragments = {self.first: [","], self.second: ["Module.proof_for_second"]}
        with self.assertRaisesRegex(ValueError, "Wrong clickable declaration text.*proof_for_first"):
            verifier.verify_declaration_labels(self.expected, fragments)


class DeclarationTests(unittest.TestCase):
    def test_scopes_and_comments(self):
        source = """namespace AssemblyP1.Example
/- theorem fake : False := by
   /- nested comment -/
-/
section Variables
theorem real : True := by trivial
end Variables
namespace First
theorem witness : True := by trivial
end First
namespace Second
theorem witness : True := by trivial
end Second
-- theorem fake2 : True := by trivial
def quoted := "theorem fake3"
end AssemblyP1.Example
"""
        index = list(generator.declarations(source))
        self.assertEqual(generator.resolve(index, "real"), ("AssemblyP1.Example.real", 6))
        self.assertEqual(generator.resolve(index, "First.witness"), ("AssemblyP1.Example.First.witness", 9))
        self.assertEqual(generator.resolve(index, "Second.witness"), ("AssemblyP1.Example.Second.witness", 12))
        for name in ("witness", "fake", "fake2", "fake3", "missing"):
            with self.assertRaises(ValueError):
                generator.resolve(index, name)

    def test_root_and_dotted_declarations(self):
        source = """namespace AssemblyP1.Example
theorem Object.member : True := by trivial
theorem _root_.Other.name : True := by trivial
private theorem hidden : True := by trivial
end AssemblyP1.Example
"""
        index = list(generator.declarations(source))
        self.assertEqual(generator.resolve(index, "Object.member"), ("AssemblyP1.Example.Object.member", 2))
        self.assertEqual(generator.resolve(index, "Other.name"), ("Other.name", 3))
        with self.assertRaises(ValueError):
            generator.resolve(index, "hidden")


class TexCommentTests(unittest.TestCase):
    def test_percent_escaping_preserves_commands_and_line_numbers(self):
        source = "\n".join((
            r"100\% \ref{keep} % \ref{drop}",
            r"row ended\\% trailing comment",
            r"escaped\\\% still visible",
        ))
        expected = "\n".join((
            r"100\% \ref{keep} ",
            r"row ended\\",
            r"escaped\\\% still visible",
        ))
        self.assertEqual(strip_comments(source), expected)


class StatusTests(unittest.TestCase):
    def row(self, key, kind, links=""):
        return ("\\addlinespace\nA claim.\n& \\LedgerStatus{" + key + "}{" + kind + "}"
                + links + "\\\\\n")

    def test_authoritative_status(self):
        linked = r"\LeanProof{Module}{theorem_name}"
        text = self.row("one", "kernel", linked) + self.row("two", "open")
        self.assertEqual(generator.claim_statuses(text),
                         {"one": "Kernel-checked", "two": "Open question"})
        for invalid in (self.row("one", "kernel"),
                        self.row("one", "paper", linked),
                        self.row("one", "unknown"),
                        text + self.row("one", "open")):
            with self.assertRaises(ValueError):
                generator.claim_statuses(invalid)


    def test_unclassified_rows_cannot_borrow_a_later_status(self):
        valid = self.row("one", "paper")
        for malformed in (
            "\\addlinespace\nUnclassified result. & Paper proof.\\\\\n",
            "\\addlinespace\nUnclassified result.\\\\\n",
            "\\addlinespace\nUnclassified result.\n",
        ):
            for table in (malformed + valid, valid + malformed):
                with self.subTest(table=table):
                    with self.assertRaises(ValueError):
                        generator.claim_statuses(table)


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.repo = Path(temporary.name)
        self.paper = self.repo / "paper"
        self.section = self.paper / "sections" / "b-epistemic-ledger.tex"
        self.archive = self.repo / "result.zip"
        self.section.parent.mkdir(parents=True)
        (self.repo / "AssemblyP1").mkdir()
        for script in ("build.sh", "generate-proof-links.py", "package-arxiv.py", "tex_source.py"):
            shutil.copyfile(Path(__file__).with_name(script), self.paper / script)
        (self.repo / "lean-toolchain").write_text("leanprover/lean4:v4.34.0\n")
        (self.repo / "lake-manifest.json").write_text(
            '{"packages":[{"name":"mathlib","rev":"' + "a" * 40 + '"}]}\n')
        (self.repo / "AssemblyP1/Example.lean").write_text("theorem demo : True := by trivial\n")
        (self.paper / "main.tex").write_text(
            "\\begin{document}\n\\input{sections/b-epistemic-ledger}\n\\end{document}\n")
        (self.paper / "preamble.tex").touch()
        (self.paper / "references.bib").touch()
        self.section.write_text(
            "\\addlinespace\nExample.\n& \\LedgerStatus{example}{kernel} "
            "\\LeanProof{Example}{demo}\\\\\n")
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Archive Test", "-c", "user.email=archive-test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "Fixture source")
        self.revision = self.git("rev-parse", "HEAD").strip()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True)

    def package(self, tag=""):
        return subprocess.run([sys.executable, str(self.paper / "package-arxiv.py"),
                               "--output", str(self.archive)],
                              cwd=self.repo, capture_output=True, text=True,
                              env={**os.environ, "ASSEMBLYP1_PAPER_TAG": tag})

    def test_clean_archive_matches_revision_and_repeats(self):
        result = self.package()
        self.assertEqual(result.returncode, 0, result.stderr)
        old_bytes = self.archive.read_bytes()
        with ZipFile(self.archive) as archive:
            self.assertEqual(archive.read("sections/b-epistemic-ledger.tex"), self.section.read_bytes())
            frozen = archive.read("lean-proof-links.tex")
            self.assertEqual(frozen, (self.paper / "lean-proof-links.tex").read_bytes())
            self.assertIn((self.revision + "/AssemblyP1/Example.lean\\#L1").encode(), frozen)
        result = self.package()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.archive.read_bytes(), old_bytes)

    def test_generated_lean_check_carries_the_exact_module_name_and_line(self):
        source = self.repo / "AssemblyP1/Example.lean"
        source.write_text("namespace Public\n/-- Documentation. -/\n"
                          "theorem demo : True := by trivial\nend Public\n")
        self.git("add", "AssemblyP1/Example.lean")
        self.git("-c", "user.name=Archive Test", "-c", "user.email=archive-test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "Documented fixture theorem")
        checks = self.repo / "proof-links.lean"
        result = subprocess.run([sys.executable, str(self.paper / "generate-proof-links.py"),
                                 "--lean-checks", str(checks)], cwd=self.repo,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("(`AssemblyP1.Example, `Public.demo, 3)", checks.read_text())
        self.assertIn(r"/AssemblyP1/Example.lean\#L3", (self.paper / "lean-proof-links.tex").read_text())

    def test_archive_edition_is_explicit_and_independent_of_local_tags(self):
        result = self.package()
        self.assertEqual(result.returncode, 0, result.stderr)
        rolling_bytes = self.archive.read_bytes()
        self.git("-c", "user.name=Archive Test", "-c", "user.email=archive-test@example.invalid",
                 "-c", "tag.gpgSign=false", "tag", "-a", "paper-v1.0.0", "-m", "Fixture edition")
        self.git("tag", "paper-v1.0.1")
        result = self.package()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.archive.read_bytes(), rolling_bytes)

        result = self.package(tag="paper-v1.0.0")
        self.assertEqual(result.returncode, 0, result.stderr)
        with ZipFile(self.archive) as archive:
            links = archive.read("lean-proof-links.tex")
        self.assertIn(rb"\newcommand{\AssemblyPaperTag}{paper-v1.0.0}", links)
        self.assertNotIn(b"paper-v1.0.1", links)

    def test_requested_edition_must_name_the_built_commit(self):
        self.git("tag", "paper-v1.0.0")
        self.git("-c", "user.name=Archive Test", "-c", "user.email=archive-test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "--allow-empty", "-qm", "Later source")
        result = self.package(tag="paper-v1.0.0")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("must name the manuscript revision", result.stderr)
        self.assertFalse(self.archive.exists())

    def test_publication_pdf_builds_use_committed_inputs_and_timestamp(self):
        self.git("tag", "paper-v1.0.0")
        profile = self.paper / ".guix-profile"
        (profile / "etc").mkdir(parents=True)
        (profile / "bin").mkdir()
        (profile / "etc/profile").write_text('export PATH="$GUIX_PROFILE/bin:$PATH"\n')
        latexmk = profile / "bin/latexmk"
        latexmk.write_text(
            "#!/bin/sh\n"
            'if [ "$1" = -norc ]; then\n'
            '  test ! -e main.aux && test -s lean-proof-links.tex && test -s main.tex || exit 1\n'
            'fi\n'
            'printf "%s: %s\\n" "${SOURCE_DATE_EPOCH-unset}" "$*" >> main.pdf\n'
            'test "${TEST_FAIL_LATEXMK:-0}" = 0\n'
        )
        latexmk.chmod(0o755)
        pdf = self.paper / "main.pdf"
        links = self.paper / "lean-proof-links.tex"
        archive_path = self.paper / "assemblyp1-arxiv-source.zip"

        def build(tag, epoch=None, fail=False, publication=False):
            env = {**os.environ, "ASSEMBLYP1_PAPER_TAG": tag,
                   "TEST_FAIL_LATEXMK": str(int(fail))}
            env.pop("SOURCE_DATE_EPOCH", None)
            if epoch is not None:
                env["SOURCE_DATE_EPOCH"] = epoch
            mode = ["--publication"] if publication else []
            return subprocess.run(["sh", str(self.paper / "build.sh"), *mode, "-silent"],
                                  cwd=self.repo, capture_output=True, text=True, env=env)

        first = build("paper-v1.0.0")
        self.assertEqual(first.returncode, 0, first.stderr)
        epoch = self.git("show", "-s", "--format=%ct", self.revision).strip()
        options = "-pdf -interaction=nonstopmode -halt-on-error main.tex"
        tagged_build = f"{epoch}: -norc {options} -silent\n"
        self.assertEqual(pdf.read_text(), tagged_build)
        frozen = links.read_bytes()
        self.assertIn(rb"\AssemblyPaperTag}{paper-v1.0.0}", frozen)
        tagged_archive = archive_path.read_bytes()
        with ZipFile(archive_path) as archive:
            self.assertEqual(archive.read("lean-proof-links.tex"), frozen)
            self.assertEqual(archive.read("main.tex"), (self.paper / "main.tex").read_bytes())

        aux = self.paper / "main.aux"
        aux.write_text(r"\newlabel{interrupted-build}{{1}{")
        pdf.write_text("Existing preview PDF")
        links.write_text("Existing preview links")
        failed = build("paper-v1.0.0", fail=True)
        self.assertNotEqual(failed.returncode, 0)
        self.assertEqual(pdf.read_text(), "Existing preview PDF")
        self.assertEqual(links.read_text(), "Existing preview links")
        self.assertEqual(archive_path.read_bytes(), tagged_archive)
        self.assertFalse(list(self.paper.glob(".publication-build.*")))

        repeated = build("paper-v1.0.0", epoch="1")
        self.assertEqual(repeated.returncode, 0, repeated.stderr)
        self.assertEqual(pdf.read_text(), tagged_build)
        self.assertEqual(links.read_bytes(), frozen)
        self.assertEqual(archive_path.read_bytes(), tagged_archive)
        self.assertEqual(aux.read_text(), r"\newlabel{interrupted-build}{{1}{")
        self.assertFalse(list(self.paper.glob(".publication-build.*")))

        rolling = build("", epoch="1", publication=True)
        self.assertEqual(rolling.returncode, 0, rolling.stderr)
        rolling_archive = archive_path.read_bytes()
        self.assertNotEqual(rolling_archive, tagged_archive)
        with ZipFile(archive_path) as archive:
            self.assertEqual(archive.read("lean-proof-links.tex"), links.read_bytes())
        self.assertEqual(pdf.read_text(), tagged_build)
        self.assertIn(rb"\AssemblyPaperTag}{Development revision}", links.read_bytes())
        self.assertEqual(aux.read_text(), r"\newlabel{interrupted-build}{{1}{")
        self.assertFalse(list(self.paper.glob(".publication-build.*")))

        with (self.paper / "main.tex").open("a") as draft:
            draft.write("% Local manuscript draft\n")
        for tag, publication in (("paper-v1.0.0", False), ("", True)):
            rejected = build(tag, publication=publication)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("Uncommitted manuscript input: main.tex", rejected.stderr)
        self.assertEqual(pdf.read_text(), tagged_build)
        self.assertIn(rb"\AssemblyPaperTag}{Development revision}", links.read_bytes())

        self.assertEqual(archive_path.read_bytes(), rolling_archive)

        preview = build("", epoch="1")
        self.assertEqual(preview.returncode, 0, preview.stderr)
        self.assertEqual(pdf.read_text(), tagged_build + f"1: {options} -silent\n")
        self.assertIn(rb"\AssemblyPaperTag}{Development revision}", links.read_bytes())
        self.assertEqual(archive_path.read_bytes(), rolling_archive)

        # Move HEAD while the build reads the timestamp. Both commits have the
        # same manuscript files, so matching source bytes cannot detect this.
        self.git("restore", "paper/main.tex")
        successor = subprocess.check_output(
            ["git", "-c", "user.name=Archive Test", "-c", "user.email=archive-test@example.invalid",
             "commit-tree", "HEAD^{tree}", "-p", self.revision, "-m", "New revision"],
            cwd=self.repo, text=True, env={**os.environ, "GIT_AUTHOR_DATE": "2001-01-01T00:00:00Z",
                                          "GIT_COMMITTER_DATE": "2001-01-01T00:00:00Z"},
        ).strip()
        git = shutil.which("git")
        shim = profile / "bin/git"
        shim.write_text(
            "#!/bin/sh\n"
            'if [ "$1" = show ] && [ "$2" = -s ] && [ "$3" = --format=%ct ]; then\n'
            f'  "{git}" update-ref HEAD "{successor}"\n'
            "fi\n"
            f'exec "{git}" "$@"\n'
        )
        shim.chmod(0o755)
        with patch.dict(os.environ, {"PATH": str(shim.parent) + os.pathsep + os.environ["PATH"]}):
            racing = build("", publication=True)
        self.assertEqual(racing.returncode, 0, racing.stderr)
        self.assertEqual(self.git("rev-parse", "HEAD").strip(), successor)
        self.assertEqual(pdf.read_text(), tagged_build)
        self.assertEqual(archive_path.read_bytes(), rolling_archive)

    def test_changed_sources_do_not_replace_existing_outputs(self):
        self.archive.write_bytes(b"existing zip")
        links = self.paper / "lean-proof-links.tex"
        links.write_bytes(b"existing links")
        self.section.write_bytes(self.section.read_bytes() + b"% Draft edit\n")
        for stage in (False, True):
            with self.subTest(staged=stage):
                if stage:
                    self.git("add", "paper/sections")
                result = self.package()
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Uncommitted manuscript input: sections/b-epistemic-ledger.tex", result.stderr)
                self.assertEqual(self.archive.read_bytes(), b"existing zip")
                self.assertEqual(links.read_bytes(), b"existing links")

    def test_section_inventory_matches_revision(self):
        added = self.section.with_name("draft.tex")
        added.touch()
        result = self.package()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Uncommitted manuscript sections: sections/draft.tex", result.stderr)
        added.unlink()
        self.section.unlink()
        result = self.package()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Missing or invalid source: sections/b-epistemic-ledger.tex", result.stderr)
        self.assertFalse(self.archive.exists())

    def test_local_and_pinned_generators_use_their_respective_source(self):
        with self.section.open("a") as ledger:
            ledger.write("\\addlinespace\nDraft.\n& \\LedgerStatus{draft}{open}\\\\\n")
        script = str(self.paper / "generate-proof-links.py")
        for args, expected in (([], True), (["--revision", self.revision], False)):
            with self.subTest(args=args):
                result = subprocess.run([sys.executable, script, *args], cwd=self.repo,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual("claimstatus:draft" in (self.paper / "lean-proof-links.tex").read_text(),
                                 expected)

    def test_archive_checks_proof_links_outside_the_ledger(self):
        body = self.section.with_name("body.tex")
        main = self.paper / "main.tex"
        main.write_text(main.read_text().replace(
            r"\end{document}", "\\input{sections/body}\n\\end{document}",
        ))
        cases = (
            ("\\LeanProof\n  {Example}{demo}\n"
             "% \\LeanProof{Example}{ignored}\n"
             r"\\LeanProof{literal text}" "\n", None),
            (r"\LeanProof{Example}{missing}", "unlisted Lean proof Example.missing"),
            (r"\LeanProof{Example}", "malformed Lean proof reference"),
        )
        for body_text, diagnostic in cases:
            with self.subTest(body=body_text):
                body.write_text("Opening paragraph.\n" + body_text + "\n")
                self.git("add", "paper/main.tex", "paper/sections")
                self.git("-c", "user.name=Archive Test", "-c", "user.email=archive-test@example.invalid",
                         "-c", "commit.gpgsign=false", "commit", "-qm", "Manuscript proof reference")
                existing = self.archive.read_bytes() if self.archive.exists() else None
                result = self.package()
                if diagnostic is None:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertTrue(self.archive.exists())
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(f"paper/sections/body.tex:2: {diagnostic}", result.stderr)
                    self.assertEqual(self.archive.read_bytes(), existing)

    def test_commented_tex_does_not_add_dependencies_or_proof_links(self):
        main = self.paper / "main.tex"
        main.write_text(main.read_text().replace(
            r"\begin{document}",
            "% \\input{removed-section}\n% build-identity.tex\n" + r"\begin{document}",
        ))
        self.section.write_text(self.section.read_text().replace(
            "\\addlinespace\n",
            "\\addlinespace % \\LeanProof{Example}{removed}\n"
            "% \\ClaimStatus{removed}\n",
        ).replace("\\\\\n", "\\\\ % \\LeanProof{Example}{removed}\n"))
        self.git("add", "paper/main.tex", "paper/sections")
        self.git("-c", "user.name=Archive Test", "-c", "user.email=archive-test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "Commented manuscript references")

        local = subprocess.run([sys.executable, str(self.paper / "generate-proof-links.py")],
                               cwd=self.repo, capture_output=True, text=True)
        result = self.package()
        self.assertEqual(local.returncode, 0, local.stderr)
        self.assertEqual(result.returncode, 0, result.stderr)
        with ZipFile(self.archive) as archive:
            self.assertEqual(archive.read("main.tex"), main.read_bytes())
            self.assertEqual(archive.read("sections/b-epistemic-ledger.tex"), self.section.read_bytes())
            self.assertNotIn(b"removed", archive.read("lean-proof-links.tex"))


class PublishedPdfReproductionTests(unittest.TestCase):
    def test_rebuild_checks_the_record_before_and_after_typesetting(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            downloads = root / "downloads with spaces"
            downloads.mkdir()
            commit = "a" * 40
            edition = "paper-v2.0.0"
            archive = downloads / "assemblyp1-arxiv-source.zip"
            with ZipFile(archive, "w") as bundle:
                bundle.writestr("main.tex", "fixture")
                bundle.writestr(
                    "lean-proof-links.tex",
                    f"\\newcommand{{\\AssemblyCommitURL}}{{https://github.com/ottojung/assemblyp1/commit/{commit}}}\n"
                    f"\\newcommand{{\\AssemblyPaperTag}}{{{edition}}}\n",
                )
            pdf = downloads / "assemblyp1-white-paper.pdf"
            pdf.write_bytes(b"%PDF-fixture\n")
            record = downloads / "assemblyp1-white-paper.json"
            expected = {
                "commit": commit,
                "edition": edition,
                "source_date_epoch": 1797130592,
                "pdftex_version": "pdfTeX fixture",
                "source_zip_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
                "sha256": hashlib.sha256(pdf.read_bytes()).hexdigest(),
            }

            for command, code in {
                "pdflatex": "printf '%s\\n' 'pdfTeX fixture'",
                "latexmk": """test "$SOURCE_DATE_EPOCH" = 1797130592
test "$*" = '-norc -pdf -interaction=nonstopmode -halt-on-error main.tex'
test "$(cat main.tex)" = fixture
printf '%s\\n' '%PDF-fixture' > main.pdf
""",
            }.items():
                tool = root / command
                tool.write_text("#!/bin/sh\nset -eu\n" + code + "\n")
                tool.chmod(0o755)

            script = Path(__file__).resolve().with_name("reproduce-published-pdf.sh")
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}", "TMPDIR": str(root),
                   "SOURCE_DATE_EPOCH": "1"}

            def reproduce(**changes):
                record.write_text(json.dumps(expected | changes))
                return subprocess.run(["bash", str(script), str(downloads)], env=env,
                                      capture_output=True, text=True)

            result = reproduce()
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("main.pdf: OK", result.stdout)

            for changes, message in (
                ({"commit": None}, "Expected one complete white-paper build record"),
                ({"edition": None}, "Expected one complete white-paper build record"),
                ({"commit": "b" * 40}, "differs from the frozen manuscript revision"),
                ({"edition": "Development revision"}, "differs from the frozen manuscript edition"),
                ({"source_date_epoch": 0.5}, "Expected one complete white-paper build record"),
                ({"pdftex_version": "pdfTeX fixture\0"}, "Expected one complete white-paper build record"),
                ({"source_zip_sha256": "a" * 64}, archive.name + ": FAILED"),
                ({"sha256": "a" * 64}, pdf.name + ": FAILED"),
            ):
                with self.subTest(changes=changes):
                    result = reproduce(**changes)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(message, result.stdout + result.stderr)
                    self.assertNotIn("main.pdf:", result.stdout)

            pdf.unlink()
            result = reproduce(sha256="a" * 64)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("main.pdf: FAILED", result.stdout)
            self.assertEqual({p.name for p in root.iterdir()}, {"downloads with spaces", "pdflatex", "latexmk"})


class StatementLedgerTests(unittest.TestCase):
    def fixture(self):
        repository = Path(__file__).resolve().parents[1]
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        for filename in ("scripts/check-headlines.py", "AssemblyP1/Headlines.lean",
                         "AssemblyP1/MainResults.lean", "paper/tex_source.py",
                         "paper/sections/b-epistemic-ledger.tex"):
            destination = root / filename
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repository / filename, destination)
        return root

    def check_headlines(self, root):
        return subprocess.run([sys.executable, str(root / "scripts/check-headlines.py")],
                              capture_output=True, text=True)

    def test_unlabelled_numbered_statement_is_rejected(self):
        root = self.fixture()
        (root / "paper/sections/example.tex").write_text(
            "\\begin{theorem}[Regression probe]\nEvery object equals itself.\n\\end{theorem}\n")
        result = self.check_headlines(root)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("example.tex:1: numbered theorem needs a ledger label", result.stderr)

    def test_only_statement_cells_count_toward_coverage(self):
        root = self.fixture()
        (root / "paper/sections/example.tex").write_text(
            "\\begin{theorem}\\label{thm:probe}\nEvery object equals itself.\n\\end{theorem}\n")
        ledger = root / "paper/sections/b-epistemic-ledger.tex"
        reference = r"\ref{thm:probe}"
        source = ledger.read_text()
        introduction = source.replace(r"Table~\ref{tab:ledger}", "See " + reference + r". Table~\ref{tab:ledger}", 1)
        status = source.replace(r"& \LedgerStatus{lem-full-support-bridging-p2}{kernel}",
                                r"& \LedgerStatus{lem-full-support-bridging-p2}{kernel} See " + reference, 1)
        statement = source.replace(r"(Lemma~\ref{lem:full-support-bridging-p2}).",
                                   r"(Lemma~\ref{lem:full-support-bridging-p2}). See " + reference, 1)
        for location, contents in (("introduction", introduction), ("status cell", status)):
            with self.subTest(location=location):
                self.assertIn(reference, contents)
                ledger.write_text(contents)
                result = self.check_headlines(root)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Missing statement ledger entries: ['thm:probe']", result.stderr)
        self.assertIn(reference, statement)
        ledger.write_text(statement)
        result = self.check_headlines(root)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
