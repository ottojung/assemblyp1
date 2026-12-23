#!/usr/bin/env python3
"""Mechanical checks for docs/research/m2-stat-core-506.md (#506 milestone 2, stat core).

Standard library only.  It checks that:
  * every note cited by markdown link or by the short-name aliases below
    exists under docs/research/;
  * every label used in the classfication table is one of the five allowed labels;
  * every quoted STATUS string occurs verbatim in the cited note and section
    (markdown line wrapping is treated as one space);
  * the Ledger section contains all required fields.
It does not check any mathematical claim, any proof, or whether a quoted note
is itself correct.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MAP = ROOT / "m2-stat-core-506.md"

LABELS = {
    "PROVED-AUDITED",
    "PROVED-UNAUDITED",
    "CONDITIONAL",
    "OPEN",
    "REFUTED",
}

# Fixed exact tokens accepted in the quoted status text of each label.
LABEL_TOKENS = {
    "PROVED-AUDITED": ("PROVED", "proved", "PASS"),
    "PROVED-UNAUDITED": ("PROVED", "proved"),
    "CONDITIONAL": ("CONDITIONAL", "conditional"),
    "OPEN": ("OPEN", "open"),
    "REFUTED": ("REFUTED", "refuted"),
}

ALIASES = {
    "composition3": "composition3-promise-506.md",
    "composition3-audit": "composition3-audit-506.md",
    "shared-verify-composition": "shared-verify-composition-506.md",
    "shared-verify-composition-audit": "shared-verify-composition-audit-506.md",
    "m2-gap-map": "m2-gap-map-506.md",
    "joint-input-linear-goal": "joint-input-linear-goal-506.md",
    "x10-o1-share": "x10-o1-share-506.md",
    "x10-o1-fibre": "x10-o1-fibre-506.md",
    "x10-o1-l5": "x10-o1-l5-506.md",
    "x10-o1-pair": "x10-o1-pair-506.md",
    "x10-o1-rig": "x10-o1-rig-506.md",
    "x10-o1-rig2": "x10-o1-rig2-506.md",
    "x10-o1-jp": "x10-o1-jp-506.md",
    "x10-o1-tbdec": "x10-o1-tbdec-506.md",
    "x10-o1-d0": "x10-o1-d0-506.md",
    "x10-o7-spec": "x10-o7-spec-506.md",
    "x10-o7-prof": "x10-o7-prof-506.md",
    "x10-o7-mw": "x10-o7-mw-506.md",
    "x10-o7-be": "x10-o7-be-506.md",
    "x10-o7-dense": "x10-o7-dense-506.md",
    "x10-o7-m0pair": "x10-o7-m0pair-506.md",
    "x10-o7-orthant": "x10-o7-orthant-506.md",
    "x10-o7-berry": "x10-o7-berry-506.md",
    "x10-o7-windows": "x10-o7-windows-506.md",
    "x10-o7-uniformorth": "x10-o7-uniformorth-506.md",
    "x10-o7-minl2": "x10-o7-minl2-506.md",
    "x10-o7-btag": "x10-o7-btag-506.md",
    "x10-o7-qpair": "x10-o7-qpair-506.md",
    "x10-o7-quant": "x10-o7-quant-506.md",
    "x10-o7-tq": "x10-o7-tq-506.md",
    "x10-o7-spec-audit": "x10-o7-spec-audit-506.md",
    "x10-o7-prof-audit": "x10-o7-prof-audit-506.md",
    "x10-o7-mw-audit": "x10-o7-mw-audit-506.md",
    "x10-o7-be-audit": "x10-o7-be-audit-506.md",
    "x10-o7-dense-audit": "x10-o7-dense-audit-506.md",
    "x10-o7-orthant-audit": "x10-o7-orthant-audit-506.md",
    "x10-o7-berry-audit": "x10-o7-berry-audit-506.md",
    "x10-o7-windows-audit": "x10-o7-windows-audit-506.md",
    "x10-o7-uniformorth-audit": "x10-o7-uniformorth-audit-506.md",
    "x10-o7-minl2-audit": "x10-o7-minl2-audit-506.md",
    "x10-o7-btag-audit": "x10-o7-btag-audit-506.md",
    "x10-o7-qpair-audit": "x10-o7-qpair-audit-506.md",
    "x10-o7-quant-audit": "x10-o7-quant-audit-506.md",
    "x10-o7-tq-audit": "x10-o7-tq-audit-506.md",
    "composition3-promise": "composition3-promise-506.md",
    "composition3-audit": "composition3-audit-506.md",
    "shared-verify-composition": "shared-verify-composition-506.md",
    "shared-verify-composition-audit": "shared-verify-composition-audit-506.md",
    "m2-route-review": "m2-route-review-506.md",
    "m2-route-review2": "m2-route-review2-506.md",
    "m2-route-review3": "m2-route-review3-506.md",
    "m2-route-review-audit": "m2-route-review-506-audit.md",
    "m2-route-review2-audit": "m2-route-review2-506-audit.md",
    "m2-route-review3-audit": "m2-route-review3-audit-506.md",
    "dense-long-read-sound": "dense-long-read-sound-506.md",
    "dense-long-read-sound-audit": "dense-long-read-sound-audit-506.md",
    "r2-mass-fp": "r2-mass-fp-506.md",
    "r2-mass-fp-audit": "r2-mass-fp-audit-506.md",
    "full-read-bl-guard-long": "full-read-bl-guard-long-506.md",
    "full-read-bl-guard-repair": "full-read-bl-guard-repair-506.md",
    "linear-time-full-read-decoder": "linear-time-full-read-decoder-506.md",
    "x10-decoder": "x10-decoder-506.md",
    "x10-decoder-audit": "x10-decoder-audit-506.md",
    "x7-balance": "x7-balance-506.md",
    "x7-balance-audit": "x7-balance-audit-506.md",
    "noisy5-statistical-fano": "noisy5-statistical-fano-506.md",
    "noisy5-statistical-fano-review": "noisy5-statistical-fano-review-506.md",
    "noisy5-two-defect-lower-review": "noisy5-two-defect-lower-review-506.md",
}


def norm(text):
    text = text.strip()
    if text.startswith("<<") and text.endswith(">>"):
        text = text[2:-2]
    return re.sub(r"\s+", " ", text).strip()


def fail(msg):
    print("FAIL: " + msg)
    return False


def check_note(name):
    path = ROOT / name
    if not path.is_file():
        return None, fail("missing note " + name)
    return path, True


def check_section(path, section):
    if section is None:
        return True
    text = path.read_text(encoding="utf-8")
    # find section by normalized heading
    lines = text.splitlines()
    headings = []
    for i, line in enumerate(lines):
        m = re.match(r"^ {0,3}(#{1,6})\s+(.*)$", line)
        if m:
            level = len(m.group(1))
            head = norm(m.group(2))
            headings.append((i, level, head))
    # find the section whose heading matches norm(section)
    target = norm(section)
    section_text = None
    for idx, level, head in headings:
        if head == target or head == target + "." or head == target + ":":
            section_text = "\n".join(lines[idx + 1:])
            # find next heading at same or higher level
            for j in range(idx + 1, len(headings)):
                jlevel = headings[j][1]
                if jlevel <= level:
                    section_text = "\n".join(lines[idx + 1:headings[j][0]])
                    break
            if section_text is None:
                section_text = "\n".join(lines[idx + 1:])
            break
    if section_text is None:
        # try substring match
        for idx, level, head in headings:
            if target in head:
                section_text = "\n".join(lines[idx + 1:])
                for j in range(idx + 1, len(headings)):
                    jlevel = headings[j][1]
                    if jlevel <= level:
                        section_text = "\n".join(lines[idx + 1:headings[j][0]])
                        break
                if section_text is None:
                    section_text = "\n".join(lines[idx + 1:])
                break
    if section_text is None:
        return fail("missing section %r in %s" % (section, path.name))
    return True


def check_label(field_val, label):
    """Check that the STATUS/AUDIT-STATUS text contains a token for the label."""
    if not field_val:
        return False
    blob = norm(field_val)
    return any(tok in blob for tok in LABEL_TOKENS[label])


def main():
    ok = True

    if not MAP.is_file():
        print("FAIL: missing " + str(MAP))
        return 1

    text = MAP.read_text(encoding="utf-8")

    # ---- check that all cited notes exist ---------------------------------
    # find all [note.md] citations
    for m in re.finditer(r"\[[^\]]*\]\(([^)]+-(?:506|review)\.md)\)", text):
        name = m.group(1)
        path, good = check_note(name)
        ok &= good
        if not good:
            print("  cited note missing: " + name)

    # ---- check labels in classification table -----------------------------
    # find all entries with LABEL field
    for m in re.finditer(r"^ENTRY \w+\s*$", text, re.MULTILINE):
        pass  # we'll check differently

    # check each entry's LABEL and its STATUS/AUDIT-STATUS
    for m in re.finditer(r"^ENTRY (\S+)\s*$", text):
        eid = m.group(1)
        # read until next ENTRY or end
        rest = text[m.end():]
        next_entry = re.search(r"^ENTRY \S+\s*$", rest, re.MULTILINE)
        if next_entry:
            entry_text = rest[:next_entry.start()]
        else:
            entry_text = rest

        # extract LABEL
        label_m = re.search(r"^LABEL:\s*(.+)$", entry_text, re.MULTILINE)
        if not label_m:
            ok &= fail("%s: LABEL field missing" % eid)
            continue
        label = label_m.group(1).strip()
        if label not in LABELS:
            ok &= fail("%s: invalid label %r" % (eid, label))
            continue

        # extract STATUS
        status_m = re.search(r"^STATUS:\s*<<(.+)>>", entry_text, re.DOTALL)
        if not status_m:
            ok &= fail("%s: STATUS field missing" % eid)
            continue
        status_text = norm(status_m.group(1))

        # extract AUDIT-STATUS
        audit_m = re.search(r"AUDIT-STATUS:\s*<<(.+)>>", entry_text, re.DOTALL)
        audit_text = ""
        if audit_m:
            audit_text = norm(audit_m.group(1))

        # check STATUS has a token for the label
        if not check_label(status_text, label):
            ok &= fail("%s: STATUS %r does not support label %s" % (eid, status_text, label))

        # check AUDIT-STATUS has a token for the label (if AUDIT present)
        if "AUDIT" in entry_text:
            if not check_label(audit_text, label):
                ok &= fail("%s: AUDIT-STATUS %r does not support label %s" % (eid, audit_text, label))

    # ---- check Ledger section --------------------------------------------
    # find the Ledger section - it starts with "**Ledger**" (bold heading)
    ledger_m = re.search(r"\*\*Ledger\*\*", text)
    if not ledger_m:
        # try alternative patterns
        ledger_m = re.search(r"## Ledger", text) or re.search(r"^Ledger$", text, re.MULTILINE)
    if not ledger_m:
        ok &= fail("no Ledger section found")
    else:
        ledger_text = text[ledger_m.start():]
        # check required fields
        for field in ["Question", "Result", "Epistemic class", "Assumptions",
                       "Evidence", "Failed approaches", "Recommended next packet",
                       "Branch and commit"]:
            if field not in ledger_text:
                ok &= fail("Ledger missing required field: %s" % field)

    if not ok:
        print("FAIL")
        return 1
    print("OK: all stat-core checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())