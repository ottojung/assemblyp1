#!/usr/bin/env python3
"""Independent audit verifier for the q63 review (#506 milestone 3,
exactly epsilon = 1/20, E43).

Standard library only, no randomness, no code shared with
verify_506_guard_q63.py.  It re-derives the review's key claims from the
sources:

  * the two new modules declare exactly the three `_any` theorems and
    nothing else, import exactly their pinned modules, contain no banned
    token and no `6 <= u` in code, and use `3 <= u`;
  * each new statement is the original statement with only the stated
    `6 <= u` binder substitution (computed from the original module, not
    from a copied string);
  * each new proof calls the claimed `_any` link, and the `_any` links
    themselves take `3 <= u`; the originals still take `6 <= u`;
  * AssemblyP1.lean imports each new module once and registers exactly one
    `#print axioms` line per theorem;
  * the E43 gap-map entry is still OPEN, cites this review and the q63
    note, and its STATUS is the note's STATUS verbatim;
  * the note's 56-site / 17-module count is recomputed from the modules,
    and RAM23 has exactly two sites;
  * a mutation suite is rejected.

It checks no proof term; those are checked by the build.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

P25 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain25.lean"
P26 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain26.lean"
ORIG25 = ROOT / "AssemblyP1/Noisy5BLGuardRAM25.lean"
ORIG26 = ROOT / "AssemblyP1/Noisy5BLGuardRAM26.lean"
CH21 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain21.lean"
CH24 = ROOT / "AssemblyP1/Noisy5BLGuardVUMChain24.lean"
ASM = ROOT / "AssemblyP1.lean"
MAP = HERE / "m2-gap-map-506.md"
NOTE = HERE / "lean-506-guard-q63-506.md"
REVIEW = HERE / "lean-506-guard-q63-review-506.md"

CHECK_COUNT = 0
MUTATION_COUNT = 0


class Fail(Exception):
    pass


def check(cond, message):
    global CHECK_COUNT
    CHECK_COUNT += 1
    if not cond:
        raise Fail(message)


def norm(text):
    return " ".join(text.split())


def strip_comments(source):
    out = []
    i = 0
    size = len(source)
    while i < size:
        if source.startswith("/-", i):
            depth = 1
            i += 2
            while i < size and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(" ")
        elif source.startswith("--", i):
            newline = source.find("\n", i)
            i = size if newline < 0 else newline
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def read(path):
    check(path.is_file(), "missing file %s" % path)
    return path.read_text()


def source(texts, path):
    return texts[path] if path in texts else read(path)


def code_of(texts, path):
    return strip_comments(source(texts, path))


def theorem_blocks(code):
    """Return [(name, block)] in source order, block ending at the next
    top-level theorem or `end`."""
    starts = list(re.finditer(r"(?m)^theorem\s+([A-Za-z0-9_']+)", code))
    blocks = []
    for index, match in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(code)
        stop = re.search(r"(?m)^end\b", code[match.start():end])
        if stop:
            end = match.start() + stop.start()
        blocks.append((match.group(1), code[match.start():end]))
    return blocks


def signature(block):
    """The declaration up to the first top-level `:=`."""
    depth = 0
    i = 0
    while i < len(block):
        char = block[i]
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif depth == 0 and block.startswith(":=", i):
            return block[:i]
        i += 1
    raise Fail("no top-level := in declaration")


def sig_of(texts, path, name):
    for theorem_name, block in theorem_blocks(code_of(texts, path)):
        if theorem_name == name:
            return norm(signature(block))
    raise Fail("theorem %s not found in %s" % (name, path))


def body_of(texts, path, name):
    for theorem_name, block in theorem_blocks(code_of(texts, path)):
        if theorem_name == name:
            return block.split(":=", 1)[1]
    raise Fail("theorem %s not found in %s" % (name, path))


def imports_of(code):
    return re.findall(r"(?m)^import\s+(\S+)\s*$", code)


def asm_lines():
    return code_of({}, ASM).splitlines()


# ---------------------------------------------------------------- modules

EXPECTED_MODULES = [
    (P25, ["AssemblyP1.Noisy5BLGuardRAM25",
           "AssemblyP1.Noisy5BLGuardVUMChain21",
           "AssemblyP1.Noisy5BLGuardVUMChain24"],
     ["bndGuard_runsHigh_any", "lGuard_runsWHigh_any"]),
    (P26, ["AssemblyP1.Noisy5BLGuardRAM26",
           "AssemblyP1.Noisy5BLGuardVUMChain24"],
     ["bigCode_runs_any"]),
]

BANNED = ["sorry", "admit", "axiom", "constant", "native_decide",
          "implemented_by", "unsafe", "partial", "opaque", "extern"]

DECL = re.compile(
    r"(?m)^\s*(?:@\[[^\n]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
    r"(theorem|lemma|def|instance|structure|class|inductive|abbrev|example|"
    r"axiom|constant|opaque)\b")


def module_checks(texts):
    for path, imports, names in EXPECTED_MODULES:
        code = strip_comments(texts[path])
        check(imports_of(code) == imports,
              "%s imports %r != %r" % (path.name, imports_of(code), imports))
        blocks = theorem_blocks(code)
        check([n for n, _ in blocks] == names,
              "%s declares %r != %r" % (path.name, [n for n, _ in blocks], names))
        kinds = DECL.findall(code)
        check(kinds == ["theorem"] * len(names),
              "%s has non-theorem declarations: %r" % (path.name, kinds))
        for token in BANNED:
            check(re.search(r"\b%s\b" % re.escape(token), code) is None,
                  "banned token %r in %s" % (token, path.name))
        check("6 ≤ u" not in code and "6 <= u" not in code,
              "%s still mentions 6 <= u in code" % path.name)
        check("3 ≤ u" in code, "%s does not use 3 <= u" % path.name)


def statement_checks(texts):
    # (original module, original name, new module, new name, exact substitution)
    pairs = [
        (ORIG25, "bndGuard_runsHigh", P25, "bndGuard_runsHigh_any",
         [("bndGuard_runsHigh", "bndGuard_runsHigh_any"),
          ("(hu : 6 ≤ u)", "(hu : 3 ≤ u)")]),
        (ORIG25, "lGuard_runsWHigh", P25, "lGuard_runsWHigh_any",
         [("lGuard_runsWHigh", "lGuard_runsWHigh_any"),
          ("(hu6 : 6 ≤ u)", "(hu : 3 ≤ u)")]),
        (ORIG26, "bigCode_runs", P26, "bigCode_runs_any",
         [("bigCode_runs", "bigCode_runs_any"),
          ("(hu3 : 3 ≤ u) (hu6 : 6 ≤ u)", "(hu3 : 3 ≤ u)")]),
    ]
    for original_path, original_name, new_path, new_name, substitutions in pairs:
        expected = sig_of(texts, original_path, original_name)
        for old, new in substitutions:
            check(old in expected,
                  "substitution %r not in %s" % (old, original_name))
            expected = expected.replace(old, new)
        got = sig_of(texts, new_path, new_name)
        check(got == expected,
              "%s is not %s with the stated substitution:\nGOT %s\nEXP %s"
              % (new_name, original_name, got, expected))


def link_checks(texts):
    cases = [
        (P25, "bndGuard_runsHigh_any", ["tail_runs_any"]),
        (P25, "lGuard_runsWHigh_any",
         ["sBranch_runsW_any", "bndGuard_runsHigh_any"]),
        (P26, "bigCode_runs_any",
         ["lGuard_runsW_any", "uWordFits_of_gate", "uStatFits_of_gate"]),
    ]
    for path, name, links in cases:
        body = body_of(texts, path, name)
        for link in links:
            check(link in body, "%s does not call %s" % (name, link))
    for path, name in [(CH21, "tail_runs_any"),
                       (CH24, "sBranch_runsW_any"),
                       (CH24, "lGuard_runsW_any")]:
        check("3 ≤ u" in sig_of(texts, path, name),
              "%s does not take 3 <= u" % name)
    for path, name in [(ORIG25, "bndGuard_runsHigh"),
                       (ORIG25, "lGuard_runsWHigh"),
                       (ORIG26, "bigCode_runs")]:
        check("6 ≤ u" in sig_of(texts, path, name),
              "original %s no longer takes 6 <= u" % name)


def assembly_checks(lines):
    for module in ["AssemblyP1.Noisy5BLGuardVUMChain25",
                   "AssemblyP1.Noisy5BLGuardVUMChain26"]:
        check(lines.count("import " + module) == 1,
              "AssemblyP1.lean imports %s %d times"
              % (module, lines.count("import " + module)))
    for name in ["AssemblyP1.Noisy5BLGuardVUMChain25.bndGuard_runsHigh_any",
                 "AssemblyP1.Noisy5BLGuardVUMChain25.lGuard_runsWHigh_any",
                 "AssemblyP1.Noisy5BLGuardVUMChain26.bigCode_runs_any"]:
        check(lines.count("#print axioms " + name) == 1,
              "AssemblyP1.lean registers %s %d times"
              % (name, lines.count("#print axioms " + name)))


# ---------------------------------------------------------------- documents

def entry_fields(map_text, entry):
    match = re.search(r"(?m)^ENTRY %s\s*$" % re.escape(entry), map_text)
    check(match is not None, "entry %s missing" % entry)
    rest = map_text[match.end():]
    stop = re.search(r"(?m)^ENTRY ", rest)
    block = rest[:stop.start()] if stop else rest
    fields = {}
    for line in block.splitlines():
        if not line.strip():
            continue
        key, sep, value = line.partition(":")
        check(sep == ":", "malformed line in %s: %r" % (entry, line))
        fields.setdefault(key, []).append(value.strip())
    return fields


def one(fields, key, entry):
    check(key in fields and len(fields[key]) == 1,
          "%s has %d %s lines" % (entry, len(fields.get(key, [])), key))
    value = fields[key][0]
    if value.startswith("<<") and value.endswith(">>"):
        value = value[2:-2]
    return value


def note_status(note_text):
    match = re.search(r"(?m)^STATUS:\s*(<<.*?>>)\s*$", note_text)
    check(match is not None, "note has no STATUS line")
    return match.group(1)[2:-2]


def overall_line(review_text):
    matches = re.findall(
        r"Overall for merge into `optimal-noisy`: \*\*.+?\*\*", review_text)
    check(bool(matches), "review has no overall line")
    return matches[-1]


def map_checks(map_text, note_text, review_text):
    fields = entry_fields(map_text, "E43")
    check(one(fields, "LABEL", "E43") == "OPEN", "E43 label is not OPEN")
    check(one(fields, "AUDIT", "E43") ==
          "[lean-506-guard-q63-review-506.md]"
          "(lean-506-guard-q63-review-506.md) §Overall",
          "E43 AUDIT does not cite the q63 review")
    check(norm(one(fields, "AUDIT-STATUS", "E43")) ==
          norm(overall_line(review_text)),
          "E43 AUDIT-STATUS is not the review's overall line")
    check(one(fields, "NOTE", "E43") ==
          "[lean-506-guard-q63-506.md](lean-506-guard-q63-506.md) §3. E43",
          "E43 NOTE does not cite the q63 note Section 3")
    status = one(fields, "STATUS", "E43")
    check(norm(status) == norm(note_status(note_text)),
          "E43 STATUS differs from the note STATUS")
    check("E43 stays OPEN" in status, "E43 STATUS does not say stays OPEN")


SEVENTEEN = ["RAM18", "RAM22", "RAM24", "RAM29", "RAM31", "RAM33", "RAM34",
             "RAM35", "RAM37", "RAM40", "RAM45", "RAM49", "RAM50", "RAM51",
             "RAM52", "Layout", "SampleSize"]


def census():
    total = 0
    for short in SEVENTEEN:
        path = ROOT / ("AssemblyP1/Noisy5BLGuard%s.lean" % short)
        count = len(re.findall(r"6\s*≤\s*u", code_of({}, path)))
        check(count > 0, "%s has no 6 <= u site" % short)
        total += count
    check(total == 56, "the 17-module 6 <= u census is %d, not 56" % total)
    ram23 = len(re.findall(r"6\s*≤\s*u",
                           code_of({}, ROOT / "AssemblyP1/Noisy5BLGuardRAM23.lean")))
    check(ram23 == 2, "RAM23 has %d 6 <= u sites, not 2" % ram23)


NOTE_STRINGS = [
    "E43 stays OPEN",
    "bndGuard_runsHigh_any", "lGuard_runsWHigh_any", "bigCode_runs_any",
    "7000 * (n * L + 1)", "400000 * (n * L + 1)", "800000 * (n * L + 1)",
    "56 binder sites in 17 modules",
    "RAM18, RAM22, RAM24, RAM29, RAM31, RAM33, RAM34, RAM35, RAM37, RAM40, "
    "RAM45, RAM49, RAM50, RAM51, RAM52, Layout, SampleSize",
    "RAM23's two are width diagnostics at u + 34",
    "Build completed successfully (10115 jobs)",
    "(9446 jobs)",
    "verify_506_guard_q63.py",
]

LEDGER = ["- **Question.**", "- **Result.**", "- **Epistemic class.**",
          "- **Assumptions.**", "- **Evidence.**", "- **Failed approaches.**",
          "- **Recommended next packet.**", "- **Branch and commit.**"]


def note_checks(note_text):
    for required in NOTE_STRINGS:
        check(required in note_text, "note misses %r" % required)
    for field in LEDGER:
        check(field in note_text, "note misses ledger field %r" % field)


def documents_checks(texts):
    map_checks(texts[MAP], texts[NOTE], texts[REVIEW])
    note_checks(texts[NOTE])


# ------------------------------------------------------------------- suite

def run_checks(texts):
    module_checks(texts)
    statement_checks(texts)
    link_checks(texts)
    assembly_checks(texts[ASM].splitlines())
    documents_checks(texts)
    census()


def mutation(name, changes, base):
    global MUTATION_COUNT
    MUTATION_COUNT += 1
    texts = dict(base)
    texts.update(changes)
    try:
        run_checks(texts)
    except Fail:
        return
    raise Fail("mutation survived: " + name)


def main():
    base = {
        P25: read(P25), P26: read(P26),
        ASM: read(ASM), MAP: read(MAP), NOTE: read(NOTE), REVIEW: read(REVIEW),
    }
    run_checks(base)
    accepted = CHECK_COUNT

    def mut(field, old, new, count=1):
        text = base[field]
        check(old in text, "mutation source %r missing" % old)
        return {field: text.replace(old, new, count)}

    mutation("25 cost 7000 -> 6999",
             mut(P25, "K ≤ 7000 * (n * L + 1)", "K ≤ 6999 * (n * L + 1)"), base)
    mutation("25 weaken 3 <= u to 2 <= u",
             mut(P25, "(hu : 3 ≤ u)", "(hu : 2 ≤ u)"), base)
    mutation("25 reintroduce 6 <= u binder",
             mut(P25, "(hu : 3 ≤ u)", "(hu : 6 ≤ u)"), base)
    mutation("26 drop lGuard_runsW_any call",
             {P26: base[P26].replace("lGuard_runsW_any", "lGuard_runsW")}, base)
    mutation("25 extra import",
             {P25: base[P25] + "\nimport AssemblyP1.Noisy5BLGuardPsi\n"}, base)
    mutation("26 extra theorem",
             {P26: base[P26].replace(
                 "end AssemblyP1.Noisy5BLGuardVUMChain26",
                 "theorem sneaky : True := trivial\n\n"
                 "end AssemblyP1.Noisy5BLGuardVUMChain26")}, base)
    mutation("25 add axiom",
             {P25: base[P25].replace(
                 "end AssemblyP1.Noisy5BLGuardVUMChain25",
                 "axiom sneaky : False\n\nend AssemblyP1.Noisy5BLGuardVUMChain25")},
             base)
    mutation("drop registration",
             {ASM: base[ASM].replace(
                 "#print axioms AssemblyP1.Noisy5BLGuardVUMChain26.bigCode_runs_any\n",
                 "", 1)}, base)
    mutation("E43 label upgraded",
             {MAP: re.sub(r"(?m)^(ENTRY E43\n(?:.*\n)*?)LABEL: OPEN$",
                          r"\1LABEL: PROVED-AUDITED", base[MAP], count=1)}, base)
    mutation("E43 audit back to q62",
             mut(MAP, "[lean-506-guard-q63-review-506.md]"
                      "(lean-506-guard-q63-review-506.md) §Overall",
                 "[lean-506-guard-q62-review-506.md]"
                 "(lean-506-guard-q62-review-506.md) §Overall"), base)
    mutation("note STATUS closed",
             {NOTE: re.sub(r"(?m)^(STATUS: <<.*?)E43 stays OPEN\.",
                           r"\1E43 is closed.", base[NOTE], count=1)}, base)
    mutation("note 56 -> 55",
             mut(NOTE, "56 binder sites in 17 modules",
                 "55 binder sites in 17 modules"), base)
    mutation("review overall weakened",
             mut(REVIEW, "**PASS with repairs R-Q63-1..3, E43 stays OPEN**",
                 "**PASS, E43 stays OPEN**"), base)

    print("OK: %d checks, %d mutations rejected" % (accepted, MUTATION_COUNT))


if __name__ == "__main__":
    try:
        main()
    except Fail as error:
        print("FAIL: %s" % error)
        sys.exit(1)
