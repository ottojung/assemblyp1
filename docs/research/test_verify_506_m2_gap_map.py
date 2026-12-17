"""Regression checks for the milestone 2 evidence ledger."""

import contextlib
import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import verify_506_m2_gap_map as gap_map


class GapMapTests(unittest.TestCase):
    audited_entry = """\
- Sample obligation [PROVED-AUDITED] (E01)

ENTRY E01
NODE: sample obligation
LABEL: PROVED-AUDITED
NOTE: [note](note-506.md) §1
STATUS: <<PROVED at the stated scope>>
AUDIT: [audit](audit-506.md) §1
AUDIT-STATUS: <<PASS>>
"""

    def run_ledger(self, ledger):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "note-506.md").write_text("# Note\n## 1. Status\nPROVED at the stated scope\n")
            (root / "audit-506.md").write_text("# Audit\n## 1. Results\nPASS\n")
            ledger_path = root / "map.md"
            ledger_path.write_text(ledger)
            with patch.multiple(gap_map, HERE=root, MAP=ledger_path, CHECKS=0):
                output = io.StringIO()
                with contextlib.redirect_stdout(output):
                    result = gap_map.main()
                return result, output.getvalue()

    def test_numbered_citations_require_a_heading_boundary(self):
        note = "# Note\n## 10. Other section\nWrong evidence"
        self.assertIsNone(gap_map.section_text(note, "1"))
        note += "\n## 1. Intended section\nCorrect evidence"
        self.assertEqual(gap_map.section_text(note, "1"), "Correct evidence")

    def test_fenced_examples_cannot_define_cited_sections(self):
        note = "# Note\n```md\n## 1. Illustrative heading\nExample evidence\n```\n"
        note += "## 2. A real section\nReal evidence\n"
        self.assertIsNone(gap_map.section_text(note, "1"))
        self.assertEqual(gap_map.section_text(note, "2"), "Real evidence")

    def test_fenced_heading_does_not_end_a_real_section(self):
        note = "# Note\n## 1. Status\n~~~md\n## 2. Example heading\n~~~\n"
        note += "Audited result\n## 2. Conclusion\nOther text\n"
        self.assertIn("Audited result", gap_map.section_text(note, "1"))
        self.assertEqual(gap_map.section_text(note, "2"), "Other text")

    def test_duplicate_entries_cannot_overwrite_evidence(self):
        ledger = "ENTRY E01\nLABEL: OPEN\n\nENTRY E01\nLABEL: CONDITIONAL\n"
        with self.assertRaisesRegex(ValueError, "duplicate entry E01"):
            gap_map.entry_blocks(ledger)

    def test_duplicate_fields_cannot_overwrite_evidence(self):
        ledger = "ENTRY E01\nSTATUS: first line\nSTATUS: second line\n"
        with self.assertRaisesRegex(ValueError, "E01 duplicate STATUS field"):
            gap_map.entry_blocks(ledger)

    def test_audited_label_requires_a_cited_audit(self):
        ledger = self.audited_entry.split("AUDIT:", 1)[0]
        result, output = self.run_ledger(ledger)
        self.assertEqual(result, 1)
        self.assertIn("E01 PROVED-AUDITED requires an AUDIT citation", output)

    def test_audit_citation_requires_a_section(self):
        ledger = self.audited_entry.replace("AUDIT: [audit](audit-506.md) §1", "AUDIT: [audit](audit-506.md)")
        result, output = self.run_ledger(ledger)
        self.assertEqual(result, 1)
        self.assertIn("E01 AUDIT has no section", output)

    def test_audit_citation_requires_quoted_evidence(self):
        result, output = self.run_ledger(self.audited_entry.replace("AUDIT-STATUS: <<PASS>>\n", ""))
        self.assertEqual(result, 1)
        self.assertIn("E01 missing AUDIT-STATUS", output)

    def test_empty_source_quote_cannot_be_replaced_by_an_audit_quote(self):
        result, output = self.run_ledger(self.audited_entry.replace("<<PROVED at the stated scope>>", "<< >>"))
        self.assertEqual(result, 1)
        self.assertIn("E01 missing STATUS", output)

    def test_tree_requires_at_least_one_node(self):
        result, output = self.run_ledger("# Gap map\n")
        self.assertEqual(result, 1)
        self.assertIn("gap map has no tree entries", output)

    def test_invalid_label_in_duplicate_tree_node_is_reported(self):
        result, output = self.run_ledger("- Another node [proved_audited] (E01)\n" + self.audited_entry)
        self.assertEqual(result, 1)
        self.assertIn("tree label 'proved_audited' not allowed", output)


if __name__ == "__main__":
    unittest.main()
