#!/usr/bin/env python3
"""Independent audit verifier for m2-route-review2-506.md (#506, milestone 2).

Written from the definitions for the audit m2-route-review2-506-audit.md; it
shares no code with verify_506_m2_route2.py. Standard library only, exact
integers and Fraction arithmetic, no floating point in any decision, no
randomness. It checks the audited review against the scope lock, the merged
record and the gap map, and it tests the target verifier as a black box on
mutated copies (the mutation harness is not part of the target verifier).

Blocks:
  [A] scope lock: the four model clauses, and no noise rate other than 1/20.
  [B] the O5 covering arithmetic, parsed from the review, with an independent
      all-positive series for ln 2 = sum_k 1/(k 2^k).
  [C] the two-run positive range, parsed from every occurrence in the review.
  [D] the ranked list: ten ranks 1..10, ranks 1-4 exactly O7, O3, O1, O4.
  [E] no closure claim about a leaf or a milestone.
  [F] every local citation resolves.
  [G] record pins as exact quotes of the cited notes, and the gap-map NOTE.
  [H] scope: the diff against origin/optimal-noisy touches only the audited
      review, its verifier, the gap-map NOTE and this audit's two files.
  [I] non-vacuity of the target verifier: on a copy it passes unmutated and
      rejects four statement-level mutations.
  [J] the audit's own findings are pinned: the stale first-review constant is
      absent from the audited review, and the repaired statements are present.
"""

from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "m2-route-review2-506.md"
GAP = HERE / "m2-gap-map-506.md"
BTAG = HERE / "x10-o7-btag-506-review.md"
Q41 = HERE / "lean-506-guard-q41-506.md"
Q42 = HERE / "lean-506-guard-q42-506.md"
FIRST = HERE / "m2-route-review-506.md"
PAIR = HERE / "x10-o7-qpair-506.md"
QUANT = HERE / "x10-o7-quant-506.md"
RES12 = HERE / "x10-o5-res12-506.md"
ANCHOROFF = HERE / "x10-anchor-off-506.md"
COMPOSITION3 = HERE / "composition3-promise-506.md"
SHARED = HERE / "shared-verify-composition-506.md"
TARGET_VERIFIER = HERE / "verify_506_m2_route2.py"

CHECKS = 0


class Failed(Exception):
    pass


def check(condition: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise Failed(label)


def flat(text: str) -> str:
    return " ".join(text.split())


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


# ---------------------------------------------------------------------------
# Independent ln 2 bracket: ln 2 = sum_{k>=1} 1/(k 2^k) > 0, with
# sum_{k>K} 1/(k 2^k) <= (1/(K+1)) sum_{k>K} 2^-k = 2^-K/(K+1).
# ---------------------------------------------------------------------------
def ln2_bracket(terms: int = 90) -> tuple[Fraction, Fraction]:
    part = sum(Fraction(1, k * 2**k) for k in range(1, terms + 1))
    tail = Fraction(1, (terms + 1) * 2**terms)
    return part, part + tail


LN2_LO, LN2_HI = ln2_bracket()


# ---------------------------------------------------------------------------
# [A] scope lock
# ---------------------------------------------------------------------------
SCOPE_CLAUSES = (
    "exactly `epsilon = 1/20` symmetric substitution",
    "the estimator gets neither `h` nor `B`",
    "`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`",
    "worst-case word-RAM `O(nL)` for `n >= 1`",
)


def scope_block(note: str) -> None:
    text = flat(note)
    for clause in SCOPE_CLAUSES:
        check(clause in text, f"scope-lock clause: {clause}")
    rates = re.findall(r"epsilon\s*=\s*([0-9]+/[0-9]+|[0-9.]+)", text)
    check(len(rates) >= 1, "the review states a noise rate")
    for rate in rates:
        check(rate == "1/20", f"only epsilon = 1/20 (found {rate})")
    check(not re.search(r"\b(?:1|2|5|10|20|25|50)\s*%\s*(?:noise|substitution)", text),
          "no other noise rate is named in percent")
    check("No other noise rate is considered anywhere below." in text,
          "the review says no other noise rate is considered")


# ---------------------------------------------------------------------------
# [B] the O5 covering arithmetic, parsed from the review
# ---------------------------------------------------------------------------
def o5_block(note: str) -> None:
    L = 400
    p_loc = Fraction(2019089894973348173767, 2621440000000000000000)

    match = re.search(r"`p_loc = (0\.\d+)\.\.\.`", note)
    check(match is not None, "the review displays p_loc")
    p_dec = Fraction(match.group(1))
    check(p_dec <= p_loc < p_dec + Fraction(1, 10**12),
          "p_loc = 0.770221670140...")

    c = 2 - 2 * p_loc + Fraction(1, 10)
    match = re.search(r"`c = 2 - 2 p_loc \+ 1/10 = (0\.\d+)\.\.\.`", note)
    check(match is not None, "the review displays c")
    c_dec = Fraction(match.group(1))
    check(c_dec <= c < c_dec + Fraction(1, 10**15),
          "c = 0.559556659718820...")

    match = re.search(r"`s = sqrt\(ln 2/\(2L\)\) <= (0\.\d+)\.\.\.`", note)
    check(match is not None, "the review displays s")
    s_dec = Fraction(match.group(1))
    check(s_dec**2 <= LN2_LO / (2 * L),
          "the displayed s is at most the true s")
    check(LN2_HI / (2 * L) < (s_dec + Fraction(1, 10**9)) ** 2,
          "the displayed s is sharp to its last displayed digit")

    z0 = Fraction(1, 20) * Fraction(59, 60) ** (L - 1)
    match = re.search(r"\{P <= (0\.\d+)\.\.\.\}", note)
    check(match is not None, "the review displays the O5 covering end")
    cover = Fraction(match.group(1))
    room = cover - c + 2 * z0
    check(room >= 0 and room**2 >= LN2_HI / (2 * L),
          "c - 2 z_0 + s <= 0.588869560347 at L = 400")
    check((cover - Fraction(1, 10**12) - c + 2 * z0) ** 2 <= LN2_LO / (2 * L),
          "the covering end is sharp at 12 digits")

    match = re.search(r"z_need = (0\.\d+)\.\.\.", note)
    check(match is not None, "the review displays z_need")
    z_dec = Fraction(match.group(1))
    low = 2 * z_dec + Fraction(1, 3) - c
    check(low >= 0 and low**2 <= LN2_LO / (2 * L),
          "z_need = (c+s-1/3)/2 is at least the displayed 0.127829288...")
    high = 2 * (z_dec + Fraction(1, 10**9)) + Fraction(1, 3) - c
    check(high >= 0 and high**2 >= LN2_HI / (2 * L),
          "z_need is below the next displayed digit")


# ---------------------------------------------------------------------------
# [C] the two-run range
# ---------------------------------------------------------------------------
def range_block(note: str) -> None:
    ranges = re.findall(r"\[(\d+),(\d+)\] u \[(\d+),(\d+)\]", note)
    check(len(ranges) >= 2, "the review states the two-run range at least twice")
    for a, b, c, d in ranges:
        check((int(a), int(b), int(c), int(d)) == (4, 464, 466, 600),
              "the two-run positive range is [4,464] u [466,600]")
    positive = set(range(4, 465)) | set(range(466, 601))
    check(len(positive) == 596, "[4,464] u [466,600] has 596 values")
    check(465 not in positive, "465 is the single gap")


# ---------------------------------------------------------------------------
# [D] the ranked list
# ---------------------------------------------------------------------------
def rank_block(note: str) -> None:
    ranks = re.findall(r"^\*\*(\d+)\. `(O\d|E43)`", note, flags=re.MULTILINE)
    check(len(ranks) == 10, "ten ranked packets")
    check([int(r) for r, _ in ranks] == list(range(1, 11)),
          "the ranks are 1..10 in order")
    leaves = [leaf for _, leaf in ranks]
    check(leaves[:4] == ["O7", "O3", "O1", "O4"],
          "ranks 1-4 serve exactly O7, O3, O1, O4 in this order")
    check(set(leaves) <= {"O1", "O2", "O3", "O4", "O5", "O7", "E43"},
          "every served leaf is an open leaf or E43")
    lines = [line for line in note.splitlines() if re.match(r"^\*\*\d+\. `", line)]
    check("fixed-order blindness" in lines[0],
          "rank 1 is the general fixed-order blindness packet")
    check("E-FORCE" in lines[1], "rank 2 is the E-FORCE short-end packet")
    check("`TB`" in lines[2], "rank 3 is the TB packet")


# ---------------------------------------------------------------------------
# [E] no closure claim
# ---------------------------------------------------------------------------
CLOSURE_WORDS = ("is closed", "is complete", "is proved complete",
                 "closes m2", "close m2", "completes m2", "proves m2")
CLOSURE_MARKERS = ("not", "no ", "none", "nothing", "if ", "would", "?",
                   "o6", "only", "conditional", "unless", "never", "stays",
                   "alone", "neither", "either")


def closure_block(note: str) -> None:
    sentences = re.split(r"(?<=[.!?])\s+", flat(note))
    for sentence in sentences:
        low = sentence.lower()
        if not re.search(r"\b(o[1-8]|m[234]|milestone [234])\b", low):
            continue
        if any(word in low for word in CLOSURE_WORDS):
            check(any(marker in low for marker in CLOSURE_MARKERS),
                  f"no closure claim: {sentence[:120]}")


# ---------------------------------------------------------------------------
# [F] citations
# ---------------------------------------------------------------------------
def citation_block(note: str) -> None:
    targets = re.findall(r"\]\(([^)#]+)\)", note)
    check(len(targets) >= 10, "the review carries its key citations")
    for target in targets:
        check(not target.startswith(("http://", "https://")),
              f"local citation: {target}")
        check((HERE / target).exists(), f"citation exists: {target}")


# ---------------------------------------------------------------------------
# [G] record pins
# ---------------------------------------------------------------------------
def pin_block() -> None:
    pins = [
        (GAP, "NOTE (2026-12-20): the second route review "
              "[m2-route-review2-506.md](m2-route-review2-506.md) updates the "
              "ranking after the first review's ranks 1-8 were served; it "
              "changes no label."),
        (BTAG, "is confirmed only as `L != 465`"),
        (BTAG, 'Any wording saying "(465 included)" is **narrowed to '
               '"(465 excluded)"**'),
        (Q41, "`K <= 800008 (nL + 1)`"),
        (Q42, "`preCodeW_runs` composes them: `30 L + 43` steps in total"),
        (Q42, "E43 stays OPEN"),
        (COMPOSITION3, "**Theorem 3.1'' (promise composition, repaired).**"),
        (COMPOSITION3, "promise-soundness is only a conditional guarantee"),
        (COMPOSITION3, "**Proposition 5.1''.**"),
        (SHARED, "**Theorem 4.6 (conditional completion).**"),
        (SHARED, "`C = 2 x 10^15`"),
        (PAIR, "gives `(6.1)` iff `u_g(7/8) >= v_S(1/8)` at a pair with "
               "inert upper box side"),
        (QUANT, "`(M0)` is necessary and sufficient"),
        (RES12, "`c - 2 z_0(400) + s <= 0.588869560347...`"),
        (ANCHOROFF, "2019089894973348173767/2621440000000000000000"),
    ]
    for path, quote in pins:
        check(flat(quote) in flat(read(path)), f"record pin in {path.name}: {quote[:60]}")
    check(flat(read(GAP)).count(
              "NOTE (2026-12-20): the second route review") == 1,
          "the gap map has exactly one NOTE for this review")
    check("800045" not in flat(read(Q41)) and "800045" not in flat(read(Q42)),
          "no merged q41/q42 total constant 800045")


# ---------------------------------------------------------------------------
# [H] scope: git diff against origin/optimal-noisy
# ---------------------------------------------------------------------------
ALLOWED_PATHS = {
    "docs/research/m2-gap-map-506.md",
    "docs/research/m2-route-review2-506.md",
    "docs/research/verify_506_m2_route2.py",
    "docs/research/m2-route-review2-506-audit.md",
    "docs/research/verify_506_m2_route2_audit.py",
}


def git(*args: str, cwd: Path | None = None) -> str:
    result = subprocess.run(["git", *args], cwd=cwd or HERE, capture_output=True,
                            text=True)
    if result.returncode != 0:
        raise Failed(result.stderr.strip() or f"git {' '.join(args)} failed")
    return result.stdout


def git_scope_block() -> None:
    try:
        root = Path(git("rev-parse", "--show-toplevel").strip())
        refs = git("for-each-ref", "--format=%(refname)",
                   "refs/remotes/origin/optimal-noisy", cwd=root)
    except Failed:
        refs = ""
    if not refs.strip():
        print("note: origin/optimal-noisy is not available; [H] diff check skipped")
        return
    base = git("merge-base", "HEAD", "origin/optimal-noisy", cwd=root).strip()
    changed = set(git("diff", "--name-only", base, cwd=root).split())
    changed |= set(git("ls-files", "--others", "--exclude-standard",
                       cwd=root).split())
    check(changed <= ALLOWED_PATHS,
          f"only the review, its verifier, the gap-map NOTE and the audit files change: {sorted(changed - ALLOWED_PATHS)}")
    diff = git("diff", "-U0", base, "--", "docs/research/m2-gap-map-506.md",
               cwd=root)
    added = [line for line in diff.splitlines()
             if line.startswith("+") and not line.startswith("+++")]
    removed = [line for line in diff.splitlines()
               if line.startswith("-") and not line.startswith("---")]
    check(not removed, "no gap-map line is removed")
    check(len(added) == 1 and added[0].startswith("+NOTE (2026-12-20):"),
          "the gap map changes by exactly the one NOTE line")


# ---------------------------------------------------------------------------
# [I] the target verifier as a black box on mutated copies
# ---------------------------------------------------------------------------
MUTATIONS = (
    ("m2-route-review2-506.md", "[466,600]", "[465,600]", "two-run range"),
    ("m2-route-review2-506.md", "0.588869560347", "0.588869560348",
     "O5 covering end"),
    ("m2-route-review2-506.md", "**1. `O7`:", "**1. `O1`:", "rank-1 leaf"),
    ("m2-route-review2-506.md", "](joint-input-linear-goal-506.md)",
     "](joint-input-linear-goal-507.md)", "citation"),
    ("x10-o7-btag-506-review.md", "`L != 465`", "`L != 466`", "btag record pin"),
)


def target_verifier_block() -> None:
    root = Path("/tmp/opencode") if Path("/tmp/opencode").is_dir() else None
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        copy = Path(tmp) / "research"
        shutil.copytree(HERE, copy)
        pristine = {}
        for name, _, _, _ in MUTATIONS:
            path = copy / name
            if name not in pristine:
                pristine[name] = path.read_text(encoding="utf-8")

        def run() -> int:
            result = subprocess.run([sys.executable, str(copy / TARGET_VERIFIER.name)],
                                    cwd=copy, capture_output=True, text=True)
            return result.returncode

        check(run() == 0, "the target verifier passes on the unmutated copy")
        for name, old, new, label in MUTATIONS:
            path = copy / name
            text = pristine[name]
            check(old in text, f"mutation target present: {label}")
            path.write_text(text.replace(old, new), encoding="utf-8")
            check(run() != 0, f"the target verifier rejects the mutation: {label}")
            path.write_text(text, encoding="utf-8")
        check(run() == 0, "the target verifier passes again after restoring")


# ---------------------------------------------------------------------------
# [J] the audit's own findings
# ---------------------------------------------------------------------------
def findings_block() -> None:
    note = flat(read(NOTE))
    first = flat(read(FIRST))
    check("0.588991910282" not in note,
          "the audited review does not state the first review's 0.588991910282")
    check("0.588991910282" in first,
          "0.588991910282 is the first review's covering constant")
    check("0.588869560347" in note,
          "the audited review states its own covering end 0.588869560347")
    check("at the pair's inert upper side `(M0)` is equivalent to `(6.1)` "
          "being false" in note,
          "R-M2R2-1 states the direction of (M0) against (6.1)")
    check("certifying it with a multi-coordinate orthant lower bound" in note,
          "R-M2R2-1 attaches the (6.1)-false conclusion to certifying (M0)")
    check("2026-12-19/20, decoder-remainder and slice packets" in note,
          "R-M2R2-2 dates the decoder-remainder packet 2026-12-19")
    check("Since the first review, the shared-check piece has lost ground" not in note,
          "R-M2R2-3 no longer attributes the old losses to the period after the first review")
    check("some were already read by the first review" in note,
          "R-M2R2-4 marks the same-day packets in the service table")


# ---------------------------------------------------------------------------
# mutation self-tests of the blocks above
# ---------------------------------------------------------------------------
def expect_failure(callable_, label: str) -> None:
    global CHECKS
    CHECKS += 1
    try:
        callable_()
    except Failed:
        return
    raise Failed(f"mutation survived: {label}")


def mutation_block() -> None:
    note = read(NOTE)
    expect_failure(lambda: scope_block(note.replace("epsilon = 1/20", "epsilon = 1/10", 1)),
                   "another noise rate")
    expect_failure(lambda: o5_block(note.replace("0.588869560347", "0.588869560348", 1)),
                   "O5 covering end +1")
    expect_failure(lambda: o5_block(note.replace("0.770221670140", "0.770221670141", 1)),
                   "p_loc prefix +1")
    expect_failure(lambda: range_block(note.replace("[466,600]", "[465,600]", 1)),
                   "two-run range")
    expect_failure(lambda: rank_block(note.replace("**1. `O7`:", "**1. `O1`:", 1)),
                   "rank-1 leaf")
    expect_failure(lambda: closure_block(note + "\nO7 is closed.\n"),
                   "appended closure claim")
    expect_failure(lambda: citation_block(note.replace(
        "](joint-input-linear-goal-506.md)", "](joint-input-linear-goal-507.md)", 1)),
        "broken citation")
    btag = read(BTAG)
    expect_failure(lambda: check(flat("is confirmed only as `L != 465`") in flat(btag.replace("`L != 465`", "`L != 466`")),
                                 "btag pin"),
                   "btag record pin")


def main() -> int:
    try:
        note = read(NOTE)
        scope_block(note)
        o5_block(note)
        range_block(note)
        rank_block(note)
        closure_block(note)
        citation_block(note)
        pin_block()
        if (HERE.parent.parent / ".git").exists():
            git_scope_block()
        target_verifier_block()
        findings_block()
        mutation_block()
    except Failed as exc:
        print(f"FAILED: {exc}")
        return 1
    print(f"OK: {CHECKS} independent route-review2 audit checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
