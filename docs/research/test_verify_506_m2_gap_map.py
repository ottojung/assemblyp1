"""Regression checks for the milestone 2 evidence ledger."""

import contextlib
import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verify_506_m2_gap_map as gap_map


class GapMapTests(unittest.TestCase):
    def test_numbered_citations_require_a_heading_boundary(self):
        note = "# Note\n## 10. Other section\nWrong evidence"
        self.assertIsNone(gap_map.section_text(note, "1"))
        note += "\n## 1. Intended section\nCorrect evidence"
        self.assertEqual(gap_map.section_text(note, "1"), "Correct evidence")

    def test_duplicate_entries_cannot_overwrite_evidence(self):
        ledger = "ENTRY E01\nLABEL: OPEN\n\nENTRY E01\nLABEL: CONDITIONAL\n"
        with self.assertRaisesRegex(ValueError, "duplicate entry E01"):
            gap_map.entry_blocks(ledger)

    def test_duplicate_fields_cannot_overwrite_evidence(self):
        ledger = "ENTRY E01\nSTATUS: first line\nSTATUS: second line\n"
        with self.assertRaisesRegex(ValueError, "E01 duplicate STATUS field"):
            gap_map.entry_blocks(ledger)

    def test_audit_citation_requires_quoted_evidence(self):
        ledger = """\
- Sample obligation [PROVED-AUDITED] (E01)

ENTRY E01
NODE: sample obligation
LABEL: PROVED-AUDITED
NOTE: [note](note-506.md) §1
STATUS: PROVED at the stated scope
AUDIT: [audit](audit-506.md) §1
"""
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "note-506.md").write_text("# Note\n## 1. Status\nPROVED at the stated scope\n")
            (root / "audit-506.md").write_text("# Audit\n## 1. Results\nPASS\n")
            ledger_path = root / "map.md"
            ledger_path.write_text(ledger)
            with patch.multiple(gap_map, HERE=root, MAP=ledger_path, CHECKS=0):
                output = io.StringIO()
                with contextlib.redirect_stdout(output):
                    self.assertEqual(gap_map.main(), 1)
                self.assertIn("E01 missing AUDIT-STATUS", output.getvalue())


if __name__ == "__main__":
    unittest.main()
