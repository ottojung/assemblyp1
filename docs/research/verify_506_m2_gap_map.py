#!/usr/bin/env python3
"""Mechanical checks for docs/research/m2-gap-map-506.md (#506 milestone 2).

Standard library only.  It checks, with exact string matching only:

  * every note cited by markdown link or by the short-name aliases below
    exists under docs/research/;
  * every section cited after a note (``note.md §3.2``) exists as a heading
    of that note (``Status`` means the status block before the first
    section);
  * every ``STATUS``/``AUDIT-STATUS`` quote in the settling entries occurs
    verbatim in the cited note and section (markdown line wrapping is
    treated as one space);
  * every label is one of the five allowed labels, and its quoted status
    contains the fixed token(s) for that label; audited proofs also cite
    a specific audit section and quote its evidence;
  * the tree has at least one node, each tree line names a defined entry
    and agrees with its label, and every entry is used exactly once.

It does not check any mathematical claim, any proof, or whether a quoted
note is itself correct.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAP = HERE / "m2-gap-map-506.md"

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

# Short names used in prose for notes whose filename is longer.
ALIASES = {
    "composition3": "composition3-promise-506.md",
    "composition3-audit": "composition3-audit-506.md",
    "x10-decoder": "x10-decoder-506.md",
    "x10-decoder-audit": "x10-decoder-audit-506.md",
    "long-read-soundness": "long-read-soundness-506.md",
    "shared-verify-composition": "shared-verify-composition-506.md",
    "shared-verify-composition-audit": "shared-verify-composition-audit-506.md",
    "short-read-shared-verify": "short-read-shared-verify-506.md",
    "dense-long-read-sound": "dense-long-read-sound-506.md",
    "dense-long-read-sound-audit": "dense-long-read-sound-audit-506.md",
    "r2-mass-fp": "r2-mass-fp-506.md",
    "r2-mass-fp-audit": "r2-mass-fp-audit-506.md",
    "r2-budget": "r2-budget-506.md",
    "r2-route2": "r2-route2-506.md",
    "r2-residual-band-audit": "r2-residual-band-audit-506.md",
    "x10-euler": "x10-euler-506.md",
    "x10-euler-conn": "x10-euler-conn-506.md",
    "x10-euler-conn-audit": "x10-euler-conn-audit-506.md",
    "x9-certified-length-frontier2": "x9-certified-length-frontier2-506.md",
    "filtered-spectrum": "filtered-spectrum-506.md",
    "middle-band-certified-audit": "middle-band-certified-audit-506.md",
    "full-read-dispatch": "full-read-dispatch-506.md",
    "full-read-dispatch-audit": "full-read-dispatch-audit-506.md",
    "alignment-promise-check": "alignment-promise-check-506.md",
    "middle-band3-audit": "middle-band3-audit-506.md",
    "x10-cand3-r1": "x10-cand3-r1-506.md",
    "x10-cand3-r1-next": "x10-cand3-r1-next-506.md",
    "x10-cand3-remainder": "x10-cand3-remainder-506.md",
    "near-periodic": "near-periodic-final-506.md",
    "regime-r1-cover": "regime-r1-cover-506.md",
    "regime-r1-cover-audit": "regime-r1-cover-audit-506.md",
    "linear-time-full-read-decoder": "linear-time-full-read-decoder-506.md",
    "x10-np1": "x10-np1-506.md",
    "full-read-bl-guard-long": "full-read-bl-guard-long-506.md",
    "full-read-bl-guard-repair": "full-read-bl-guard-repair-506.md",
    "middle-band4-audit": "middle-band4-audit-506.md",
    "middle-band4-c1-length": "middle-band4-c1-length-506.md",
    "middle-band3-clustering-chernoff": "middle-band3-clustering-chernoff-506.md",
    "monotone-lap-certificate": "monotone-lap-certificate-506.md",
}

CHECKS = 0


def norm(text):
    text = text.strip()
    if text.startswith("<<") and text.endswith(">>"):
        text = text[2:-2]
    return re.sub(r"\s+", " ", text).strip()


def count(n=1):
    global CHECKS
    CHECKS += n


def fail(msg):
    print("FAIL: " + msg)
    return False


def markdown_headings(lines):
    """Yield the line, level and text of headings outside fenced examples."""
    fence = None
    for index, line in enumerate(lines):
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", line)
        if marker:
            run, suffix = marker.groups()
            if fence is None:
                if run[0] == "~" or "`" not in suffix:
                    fence = run
            elif run[0] == fence[0] and len(run) >= len(fence) and not suffix.strip():
                fence = None
            continue
        if fence is None:
            heading = re.match(r"^ {0,3}(#{1,6})\s+(.*)$", line)
            if heading:
                yield index, len(heading.group(1)), norm(heading.group(2))


def section_text(text, section):
    """Return the normalized text of a named section, or None."""
    lines = text.splitlines()
    headings = list(markdown_headings(lines))
    if section == "Status" and headings:
        end = headings[1][0] if len(headings) > 1 else len(lines)
        return norm("\n".join(lines[headings[0][0] + 1:end]))

    wanted = norm(section)
    for position, (start, level, head) in enumerate(headings):
        if head in (wanted, wanted + ".", wanted + ":") or head.startswith(
            (wanted + " ", wanted + ". ", wanted + ": ")
        ):
            end = next(
                (index for index, depth, _ in headings[position + 1:] if depth <= level),
                len(lines),
            )
            return norm("\n".join(lines[start + 1:end]))
    return None


def check_note(name):
    path = HERE / name
    if not path.is_file():
        return None, fail("missing note " + name)
    count()
    return path, True


def check_section(path, section):
    if section is None:
        return True
    body = section_text(path.read_text(), section)
    if body is None:
        return fail("missing section %r in %s" % (section, path.name))
    count()
    return True


def entry_blocks(text):
    blocks = {}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        m = re.match(r"^ENTRY (E\d+)\s*$", lines[i])
        if not m:
            i += 1
            continue
        eid = m.group(1)
        if eid in blocks:
            raise ValueError("duplicate entry " + eid)
        fields = {}
        i += 1
        while i < len(lines) and lines[i].strip() and not lines[i].startswith("ENTRY "):
            fm = re.match(r"^(NODE|LABEL|NOTE|STATUS|AUDIT|AUDIT-STATUS):\s*(.*)$", lines[i])
            if fm:
                key = fm.group(1)
                if key in fields:
                    raise ValueError("%s duplicate %s field" % (eid, key))
                fields[key] = fm.group(2).strip()
            i += 1
        blocks[eid] = fields
    return blocks


def parse_citation(value):
    """Return (note, section-or-None) from a NOTE/AUDIT field."""
    m = re.match(r"^\[[^\]]*\]\(([^)]+-(?:506|review)\.md)\)(?:\s*§\s*(.+))?$", value)
    if not m:
        return None, None
    return m.group(1), (m.group(2).strip() if m.group(2) else None)


def main():
    ok = True
    if not MAP.is_file():
        print("FAIL: missing " + str(MAP))
        return 1
    text = MAP.read_text()

    # ---- global note and section citations --------------------------------
    for m in re.finditer(r"\[[^\]]*\]\(([^)]+-(?:506|review)\.md)\)(?:\s*§\s*([^\s,;)\]]+))?", text):
        name, section = m.group(1), m.group(2)
        path, good = check_note(name)
        ok &= good
        if path is not None:
            ok &= check_section(path, section)

    for m in re.finditer(r"(?<![\w/-])([A-Za-z0-9_.\-]+) §([0-9A-Za-z.'′]+)", text):
        name, section = m.group(1), m.group(2)
        if name.endswith(".md"):
            note = name
        elif name in ALIASES:
            note = ALIASES[name]
        else:
            continue
        path, good = check_note(note)
        ok &= good
        if path is not None:
            ok &= check_section(path, section)

    # ---- tree -------------------------------------------------------------
    tree = []
    for line in text.splitlines():
        m = re.match(r"^\s*- .*\[([^\]]*)\] \((E\d+)\)\s*$", line)
        if m:
            tree.append((m.group(1), m.group(2)))
    if not tree:
        ok &= fail("gap map has no tree entries")
    try:
        entries = entry_blocks(text)
    except ValueError as error:
        fail(str(error))
        return 1
    count(len(tree))
    used = {}
    for label, eid in tree:
        if label not in LABELS:
            ok &= fail("tree label %r not allowed" % label)
            continue
        if eid not in entries:
            ok &= fail("tree entry %s not defined" % eid)
            continue
        used[eid] = used.get(eid, 0) + 1
        if entries[eid].get("LABEL") != label:
            ok &= fail("tree label %s != entry label %r for %s"
                       % (label, entries[eid].get("LABEL"), eid))
            continue
        count()
    for eid in entries:
        if used.get(eid) != 1:
            ok &= fail("entry %s used %d times in the tree" % (eid, used.get(eid, 0)))

    # ---- settling entries -------------------------------------------------
    for eid, fields in entries.items():
        for key in ("NODE", "LABEL", "NOTE", "STATUS"):
            if not norm(fields.get(key, "")):
                ok &= fail("%s missing %s" % (eid, key))
        if "LABEL" in fields and fields["LABEL"] not in LABELS:
            ok &= fail("%s has invalid label %r" % (eid, fields["LABEL"]))
        if "NOTE" in fields:
            note, section = parse_citation(fields["NOTE"])
            if note is None:
                ok &= fail("%s NOTE is not a note citation: %r" % (eid, fields["NOTE"]))
            elif section is None:
                ok &= fail("%s NOTE has no section" % eid)
            else:
                path, good = check_note(note)
                ok &= good
                if path is not None:
                    ok &= check_section(path, section)
                    status = norm(fields.get("STATUS", ""))
                    body = section_text(path.read_text(), section) or ""
                    if status and status not in body:
                        ok &= fail("%s STATUS not found verbatim in %s §%s"
                                   % (eid, note, section))
                    elif status:
                        count()
        label = fields.get("LABEL")
        if label == "PROVED-AUDITED" and "AUDIT" not in fields:
            ok &= fail("%s PROVED-AUDITED requires an AUDIT citation" % eid)
        if "AUDIT-STATUS" in fields and "AUDIT" not in fields:
            ok &= fail("%s AUDIT-STATUS has no AUDIT citation" % eid)
        if "AUDIT" in fields:
            audit_status = norm(fields.get("AUDIT-STATUS", ""))
            if not audit_status:
                ok &= fail("%s missing AUDIT-STATUS" % eid)
            note, section = parse_citation(fields["AUDIT"])
            if note is None:
                ok &= fail("%s AUDIT is not a note citation" % eid)
            elif section is None:
                ok &= fail("%s AUDIT has no section" % eid)
            else:
                path, good = check_note(note)
                ok &= good
                if path is not None:
                    ok &= check_section(path, section)
                    body = section_text(path.read_text(), section) or ""
                    if audit_status and audit_status not in body:
                        ok &= fail("%s AUDIT-STATUS not found verbatim in %s §%s"
                                   % (eid, note, section))
                    elif audit_status:
                        count()
        if label in LABEL_TOKENS:
            blob = fields.get("STATUS", "") + " " + fields.get("AUDIT-STATUS", "")
            if not any(tok in blob for tok in LABEL_TOKENS[label]):
                ok &= fail("%s label %s is not supported by its status text"
                           % (eid, label))
            else:
                count()

    if not ok:
        print("FAILED")
        return 1
    print("OK: %d gap-map checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
