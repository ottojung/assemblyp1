#!/usr/bin/env python3
"""Mechanical citation checks for docs/research/b-gt-l-map-506.md (#506).

Standard library only.  It reads every ``CITE`` line of a fenced block in the
note,

    CITE <note>-506.md §<section heading> :: <<<quoted text>>>

and checks, with exact string matching only:

  * the cited note exists under docs/research/;
  * the cited section exists as a heading of that note (``Status`` means the
    status block before the first section; a heading matches when it starts
    with the quoted name);
  * the quoted text occurs verbatim in that section, after collapsing
    markdown line wrapping to a single space.

It checks no mathematical claim and no proof, and it does not check any
statement of the note that is not quoted in a ``CITE`` line.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTES = ["b-gt-l-map-506.md", "b-gt-l-width9-506.md"]

CHECKED = 0


def norm(text):
    text = text.strip()
    if text.startswith("<<") and text.endswith(">>"):
        text = text[2:-2]
    return re.sub(r"\s+", " ", text).strip()


def section_text(text, section):
    """Return the normalized text of a named section, or None."""
    lines = text.splitlines()
    if section == "Status":
        out = []
        started = False
        for line in lines:
            if line.startswith("#"):
                if started:
                    break
                started = True
                continue
            if started:
                out.append(line)
        return norm("\n".join(out))
    wanted = norm(section)
    level = None
    start = None
    for i, line in enumerate(lines):
        m = re.match(r"^(#+)\s+(.*)$", line)
        if not m:
            continue
        if norm(m.group(2)).startswith(wanted):
            start, level = i, len(m.group(1))
            break
    if start is None:
        return None
    out = []
    for line in lines[start + 1:]:
        m = re.match(r"^(#+)\s+", line)
        if m and len(m.group(1)) <= level:
            break
        out.append(line)
    return norm("\n".join(out))


def cite_lines(text):
    for line in text.splitlines():
        m = re.match(r"^CITE (\S+) §(.+?) :: <<(.+)>>\s*$", line)
        if m:
            yield m.group(1), m.group(2), m.group(3)


def check_note(name):
    global CHECKED
    path = HERE / name
    if not path.is_file():
        print("FAIL: missing note " + name)
        return None
    CHECKED += 1
    return path


def main(argv):
    global CHECKED
    targets = argv[1:] or NOTES
    ok = True
    for target in targets:
        note = HERE / target
        if not note.is_file():
            print("FAIL: missing note " + target)
            ok = False
            continue
        count = 0
        for cited, section, quote in cite_lines(note.read_text()):
            count += 1
            path = check_note(cited)
            if path is None:
                ok = False
                continue
            body = section_text(path.read_text(), section)
            if body is None:
                print("FAIL: missing section %r in %s" % (section, cited))
                ok = False
                continue
            CHECKED += 1
            if norm(quote) not in body:
                print("FAIL: quote not found in %s §%s: %s" % (cited, section, quote[:80]))
                ok = False
            else:
                CHECKED += 1
        if count == 0:
            print("FAIL: no CITE lines in " + target)
            ok = False
    if not ok:
        print("FAILED")
        return 1
    print("OK: %d citation checks passed" % CHECKED)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
