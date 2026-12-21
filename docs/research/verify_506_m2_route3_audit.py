#!/usr/bin/env python3
"""Independent audit verifier for the third M2 route review (#506, milestone 2).

Written for m2-route-review3-506-audit.md.  Standard library only; exact
integers and Fractions; no floating point in any decision; it reads files and
writes none.  It shares no code with verify_506_m2_route3.py (or any other 506
verifier): the checks below are re-derived from the definitions, with a
different structure (a declarative citation map, token-bounded verbatim
matching, a cycle-aware slot-plan parser, and a mutation suite that re-runs the
whole pipeline on each mutant).

Blocks:
  [A] the scope-lock clauses in the controlling plan, and exactly
      epsilon = 1/20 in the review;
  [B] every local citation of the review resolves;
  [C] the citation map: each pinned fact occurs in the review and verbatim
      (whitespace-normalised, token-bounded) in the note or review it names;
  [D] negative pins: superseded or unrepaired forms do not occur;
  [E] exact arithmetic: the two-run ranges and their 596 count, the O5
      covering/ceiling constants from an independent all-positive ln 2
      bracket, the balance constant V < alpha^2;
  [F] structure: ten ranks in order, seven dependency rows with the repaired
      independence marks, two rotation cycles with no repeated leaf, Lean
      cycle caps with the running leanq48 counted, every leaf OPEN and M2 NOT
      CLAIMED;
  [G] no closure claim (sentence scan);
  [H] label vocabulary and the single closed node;
  [I] the mutation suite: every listed mutation, applied to the review text,
      makes the whole pipeline fail, while the unmutated review passes.
"""

from __future__ import annotations

import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE_NAME = "m2-route-review3-506.md"
SCOPE_NAME = "joint-input-linear-goal-506.md"
GAP_NAME = "m2-gap-map-506.md"

CHECKS = 0


class Reject(Exception):
    pass


def require(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise Reject(message)


def squash(text: str) -> str:
    return " ".join(text.split())


def load(name: str) -> str:
    path = HERE / name
    require(path.exists(), f"missing file: {name}")
    return path.read_text(encoding="utf-8")


def bounded_at(needle: str, hay: str) -> bool:
    """True iff `needle` occurs in `hay` not embedded in a longer word."""
    n, h = squash(needle), squash(hay)
    if not n:
        return False
    start = 0
    while True:
        i = h.find(n, start)
        if i < 0:
            return False
        before = h[i - 1] if i > 0 else " "
        after = h[i + len(n)] if i + len(n) < len(h) else " "
        if not (before.isalnum() or before == "_") and not (after.isalnum() or after == "_"):
            return True
        start = i + 1


def require_bounded(needle: str, hay: str, where: str) -> None:
    require(bounded_at(needle, hay),
            f"{where}: not found verbatim (token-bounded): {squash(needle)[:100]!r}")


# ---------------------------------------------------------------------------
# [A] scope-lock clauses (checked in the controlling plan, not paraphrased).
# ---------------------------------------------------------------------------
SCOPE_CLAUSES = [
    "The two channels are epsilon=0 and epsilon=1/20 only.",
    "Primitive circular DNA genomes of unknown length G>=L>=2, singleton",
    "The estimator receives neither G nor B.",
    "For each B>=L and 0<delta<=1/8",
    "Worst-case word-RAM time O(nL) for n>=1",
    "including preprocessing, bounded-word arithmetic and explicit output",
]
NOTE_SCOPE_TOKENS = [
    "epsilon = 1/20", "B >= L", "0 < delta <= 1/8", "O(nL)",
    "neither `h` nor `B`", "including preprocessing and output",
]


NEGATIONS = re.compile(r"\b(not|no|none|never|if|would|conditional|neither|unless)\b",
                       flags=re.IGNORECASE)


def scan_no_closure(note: str) -> None:
    """A sentence about M2 that says proved/closed/complete must be negated,
    conditional or interrogative."""
    for sentence in re.split(r"(?<=[.!?])\s+", squash(note)):
        if not re.search(r"\b(M2|milestone 2)\b", sentence, flags=re.IGNORECASE):
            continue
        if re.search(
            r"\b(is|are|now|closes)\b[^.]{0,40}\b(proved|closed|complete|closes)\b",
            sentence, flags=re.IGNORECASE,
        ):
            require(NEGATIONS.search(sentence) is not None or "?" in sentence,
                    f"no closure claim: {sentence[:120]}")


# ---------------------------------------------------------------------------
# [C] citation map: (source file, source fragment, review fragment or None).
# Every entry was checked by hand against the source; the machine check below
# enforces both sides verbatim with token boundaries.
# ---------------------------------------------------------------------------
PINS = [
    # --- composition and target -------------------------------------------
    ("shared-verify-composition-506.md", "C = 2 x 10^15", None),
    ("shared-verify-composition-506.md", "C_BL = 3 x 10^14", None),
    ("shared-verify-composition-506.md", "Theorem 4.4", None),
    ("shared-verify-composition-506.md", "Corollary 4.5", None),
    ("shared-verify-composition-506.md", "the `R2` concentration/bias control",
     "`R2` concentration/bias control"),
    ("composition3-promise-506.md", "### 1.3 The target `T`", "composition3 §1.3"),
    ("composition3-promise-506.md", "Proposition 5.1''", None),
    ("m2-gap-map-506.md", "`X6'` is now proved on its full home class",
     "proved on its full home class (E09)"),
    # --- O1 ---------------------------------------------------------------
    ("x7-residual-506.md", "52500 C_eff", None),
    ("x7-residual-506.md", "C' = 1252698796", None),
    ("x7-residual-506.md", "C_eff = max(C_Q(Q), C')", None),
    ("x7-tail-506.md", "lcm(varying) > 127L/128", None),
    ("x10-o1-pair-506-review.md", "`S_401 in A3_ann`", None),
    ("x10-o1-pair-506-review.md",
     "`r0 in [3,L]` (and `[4,L]` for triple-balanced truths)",
     "`r0 in [3,L]` stands in general and `[4,L]` for triple-balanced truths"),
    ("x7-o1-tb-review-506.md", "`TB = PB1 \\ A3*`", "`TB = PB1 \\ A3*`"),
    ("x10-o1-jp-506.md", "Exact joint-pattern covariances at high degree",
     "joint-pattern arm (x10-o1-jp)"),
    # --- O2 ---------------------------------------------------------------
    ("r2-full-506.md", "agree on exactly `1197` of them",
     "agree on `1197` of `1200` windows"),
    ("r2-full-506.md", "`rank R = 2`, `max |R| = 196/225`",
     "`rank R = 2`, `max |R| = 196/225`"),
    ("r2-full-506.md", "n >= 190 (u = 3), n >= 333 (u = 4), n >= 485 (u = 5)",
     "`190`, `333`, `485` total reads at `u = 3, 4, 5`"),
    ("r2-open-506.md", "A^{h-1}C", "A^{h-1}C"),
    # --- O3 ---------------------------------------------------------------
    ("x10-o3-reg-review-506.md", "5.25 * 10^14", "5.25 x 10^14"),
    ("x10-o3-sym-506.md", "REFUTED exactly at `q = 6`", "refuted at `q = 6`"),
    ("x10-o3-sym-506.md", "1080/1080", "1080/1080"),
    ("x10-o3-sym-506.md", "1780/1780", "1780/1780"),
    ("x10-o3-sym-506.md", "2699/2699", "2699/2699"),
    ("x10-o3-sym-506.md", "4941/4941", "4941/4941"),
    ("x10-o3-revz-506-review.md", "is now proved for every `q >= 2`",
     "is proved for every `q, rho, k`"),
    ("x10-o3-revz-506-review.md", "stands only in the `S0`-conditioned form",
     "`S0`-conditioned form"),
    ("x10-o3-sym-506-review.md", "zero set `= locus(g12)` independent of `L`",
     "`= locus(g12)`"),
    # --- O4 ---------------------------------------------------------------
    ("x10-decoder-audit-506.md", "c_R1 = 3x10^12", "c_R1 = 3 x 10^12"),
    ("x10-decoder-506.md", "C0 = 3x10^12", "C_0 = 3 x 10^12"),
    ("full-read-bl-guard-long-506.md",
     "Corollary SG-ALL (proved here from SG-LONG + imported SG-2L)", "Theorem SG-2L"),
    ("x10-o4-wide-review-506.md", "<= 10^18 N*", "10^18 N*"),
    ("x10-o4-wide-review-506.md", "at `2^205`/`2^210`", "`2^205`/`2^210`"),
    ("x10-o4-dec-506.md", "N_q = 10^5 L (u+5) <= 10^13 N*", "10^13 N*"),
    ("x10-o4-dec-506.md", "registration at the free tag `21`", "tag 21"),
    ("x10-o4-dec-506.md", "slice `(P-sound)` for **every** length-`L` truth",
     "slice `(P-sound)` for every length-`L` truth"),
    ("x10-o4-slice-506.md",
     "identical labelled pair counts `N_d(a,c)` for **every** ordered pair and **every** lag",
     "all labelled pair counts at every lag"),
    ("x10-o4-slice-506-review.md",
     "`check_22` is fixed, deterministic, length-blind and `O(nL)`",
     "Tag 22 interface fixed and `O(nL)`"),
    ("x10-o4-np1-506.md", "C_0 = 1.575 x 10^12 = 5 x 3.15 x 10^11",
     "`C_0 = 1.575 x 10^12`"),
    ("x10-o4-np1-506.md", "Neither (ALIGN) nor (NOBIAS) is used.",
     "uses neither `(ALIGN)` nor `(NOBIAS)`"),
    ("x10-o4-np1-506.md",
     "the **tag-level** soundness of the selector interface is exactly a new statement, profile rigidity `RIG`",
     "tag-level certificate is exactly `RIG`"),
    # --- O5 ---------------------------------------------------------------
    ("x10-o5-res12-506.md", "z_need := (c + s - 1/3)/2 = 0.127829288",
     "z_need = 0.127829288"),
    ("x10-o5-res14-506.md", "c - 2 z_0(400) + s <= 0.588869560347",
     "0.588869560347"),
    ("x10-o5-res8-506.md", "P > 1/3 and Psi_0 <= sqrt(ln 2/(2L))",
     "RES''' = {P > 1/3, Psi_0 <= s}"),
    ("x10-o5-res14-506.md", "the box is satisfiable; computed exact",
     "the exact constraint box (res14) is satisfiable"),
    ("x10-shiftmass-506.md", "(P-sound)` for every truth is not proved",
     "not a slice `(P-sound)`"),
    ("x10-shiftmass-506.md", "a located `ANCHOR` that is `(P-complete)` on `H_SM`",
     "`(P-complete)` on `H_SM`"),
    # --- O7 ---------------------------------------------------------------
    ("psound-selfcheck-506.md", "V_{u+2}  AND  Psi_long_{u+2}",
     "`V_{u+2}` and `Psi_long_{u+2}`"),
    ("psound-selfcheck-506.md", "is `(P-sound)` at `C_0 = 2^203`",
     "`(P-sound)` at `C_0 = 2^203`"),
    ("psound-wide-506.md", "The noisy support-restricted variant `Psi_N`",
     "noisy support-restricted checks"),
    ("lemmaw-select-506.md", "### Theorem Blind", "Theorem Blind"),
    ("b-gt-l-lemmaw2-506.md", "Theorem R (reflection identity; proved here)",
     "Theorem R"),
    ("b-gt-l-lemmaw2-506.md", "Corollary R1", "Corollary R1"),
    ("lemmaw4-506.md", "`h <= 20`", "h <= 20"),
    ("lemmaw4-506.md", "`L = 5..12`", "L = 5..12"),
    ("x10-o7-be-506.md", "it is verified at `[601,640]` and `5000`",
     "`[601,640]`, `L = 5000`"),
    ("x10-o7-be-506.md", "for every L in [4,600], L != 465",
     "[4,600] \\ {465}"),
    ("x10-o7-be-506.md", "`[4,464] u [466,600]` and is refuted at `465`",
     "`[4,464] u [466,600]`"),
    ("x10-o7-quant-506-review.md", "Theorem HC", "Theorem HC"),
    ("x10-o7-btag-506-review.md", "is confirmed only as `L != 465`", None),
    ("x10-o7-tq-506.md", "Theorem Q", "Theorem Q"),
    ("x10-o7-tq-506.md", "stays open", "open at the pair"),
    ("x10-o7-blind-506.md", "**Theorem FO-R (order-`R` profile collisions; proved here).**",
     "Theorem FO-R"),
    ("x10-o7-spec-506-review.md", "R-O7SA-2 withdraws the `r = 1` claim at the FO-R pair",
     "at the FO-R pair even `r = 1` is open (R-O7SA-2)"),
    ("m2-gap-map-506.md", "from `R = 4` to every `R`",
     "generalised to every fixed order by Theorem FO-R"),
    # --- E43 --------------------------------------------------------------
    ("lean-506-guard-q41-506.md", "K <= 800008 (nL + 1)", None),
    ("lean-506-guard-q42-506.md", "30 L + 43", None),
    ("lean-506-guard-q47-review-506.md", "`6 k + 1` steps", "6 k + 1"),
    ("lean-506-guard-q47-review-506.md", "`6 L + 11` steps", "6 L + 11"),
    ("lean-506-guard-q47-review-506.md", "(16 L + 136) * full.length + 1", None),
    ("lean-506-guard-q47-review-506.md", "qCardBlock_runs", None),
    ("lean-506-guard-q47-review-506.md",
     "[propext, Classical.choice, Quot.sound]", None),
    ("m2-gap-map-506.md", "hAcc and hQTab are still fields of the input bundle",
     "`hAcc`/`hQTab` dropped"),
    ("lean-506-guard-q47-review-506.md",
     "`B2` is not yet fed from the `56^(L-1)` loop", "`B2` fed into the bundle"),
    ("m2-gap-map-506.md", "the (Q) group loop and the QTabMem assembly are not done",
     "The `(Q)` group loop"),
    ("lean-506-guard-q47-506.md", "stops at `AssemblyP1.Noisy5BLGuardRAM38`",
     "stops at `Noisy5BLGuardRAM38`"),
    # --- Section 5 / at-risk claims ---------------------------------------
    ("r2-mass-fp-audit-506.md", "The `N*` comparison fails", "`N*` comparison FAIL"),
    ("filtered-spectrum-506.md", "unreviewed analytical proof candidate",
     "Unreviewed analytical proof candidate"),
    ("alignment-promise-check-506.md", "research note, unaudited",
     "alignment-promise-check-506.md status line"),
    ("shared-verify-composition-506.md", "have not been independently audited",
     "shared-verify-composition §5 audit bullet"),
    ("dense-long-read-sound-506.md", "All six repairs are applied in this revision",
     "dense-long-read-sound-506.md §Status says six repairs"),
    ("full-read-dispatch-506.md", "Branch E is promise-certified",
     "full-read-dispatch Branch E"),
    ("x10-decoder-506.md", "conditionally on (I-SG) passing audit",
     "x10-decoder §7 item 4"),
    ("short-read-shared-verify-506.md", "`O(nL)` with an absolute constant on every input",
     "`SHORT` tag 10 is `O(nL)` with an absolute constant"),
]


# ---------------------------------------------------------------------------
# [D] negative pins: superseded/unrepaired forms that must not reappear.
# ---------------------------------------------------------------------------
NEGATIVE = [
    "every tag-0 guard fails",
    "0.588991910282",
    "800045",
    "`TB` (triple-balanced truths)",
    "r0 in [4,L]` stands",
    "(E31/E32, audited)",
    "slice `(P-sound)` open (ALIGN/NOBIAS)",
    "on `H_SM` by Theorem S",
    "noiseless checks",
    "Every leaf stays OPEN",
    "unaudited x10-o5-front",
    "research/506-s50-o1rig2audit-20261220",
    "**No** (needs O7's shared check",
]


# ---------------------------------------------------------------------------
# [E] exact arithmetic helpers.
# ---------------------------------------------------------------------------
def ln2_bracket(terms: int = 60) -> tuple[Fraction, Fraction]:
    """Rigorous [lo, hi] for ln 2 = sum_{k>=1} 1/(k 2^k) (all terms positive).

    The tail after N terms is at most (1/(N+1)) sum_{k>N} 2^-k = 2^-N/(N+1).
    """
    part = sum((Fraction(1, k) * Fraction(1, 2) ** k for k in range(1, terms + 1)),
               Fraction(0))
    tail = Fraction(1, 2) ** terms / (terms + 1)
    return part, part + tail


def floor_sqrt_le(value: Fraction, target: Fraction) -> bool:
    """Exact check of value^2 <= target for non-negative Fractions."""
    return value >= 0 and value * value <= target

def check_review(note: str, sources: dict[str, str], scope: str) -> None:
    """The whole pipeline that depends on the review text.

    `sources` holds the cited notes and the gap map; the mutation suite re-runs
    exactly this function on each mutant, so no check can be bypassed there.
    """
    note_flat = squash(note)

    # [A] scope lock and the single noise rate.
    for clause in SCOPE_CLAUSES:
        require_bounded(clause, scope, f"scope-lock clause {clause[:30]}")
    for token in NOTE_SCOPE_TOKENS:
        require_bounded(token, note, f"review states the scope token {token}")
    require("epsilon = 1/10" not in note_flat and "epsilon = 1/50" not in note_flat,
            "no other noise rate is named")

    # [B] every local citation resolves.
    targets = re.findall(r"\]\(([^)#]+)\)", note)
    require(len(targets) >= 10, "the review carries its key citations")
    for target in targets:
        require((HERE / target).exists(), f"citation exists: {target}")

    # [C] the citation map, both sides verbatim and token-bounded.
    for source_name, source_fragment, note_fragment in PINS:
        require_bounded(source_fragment, sources[source_name],
                        f"source {source_name}")
        require_bounded(note_fragment or source_fragment, note,
                        f"review carries the pin from {source_name}")

    # [D] negative pins: superseded or unrepaired forms.
    for fragment in NEGATIVE:
        require(not bounded_at(fragment, note),
                f"superseded form must not occur: {fragment!r}")

    # [E] exact arithmetic.
    ranges = re.findall(r"\[(\d+),(\d+)\] u \[(\d+),(\d+)\]", note)
    require(len(ranges) >= 1, "the review states the two-run range")
    for a, b, c, d in ranges:
        require((int(a), int(b), int(c), int(d)) == (4, 464, 466, 600),
                "every two-run range is [4,464] u [466,600]")
    positive = set(range(4, 465)) | set(range(466, 601))
    require(len(positive) == 596, "[4,464] u [466,600] has 596 values")
    require(465 not in positive, "465 is the single gap")
    require(len(set(range(4, 601)) - {465}) == 596, "[4,600] minus {465} has 596 values")
    count_match = re.search(r"\[4,464\] u \[466,600\]`.{0,20}\((\d+) values\)", note)
    require(count_match is not None, "the review states the 596 count next to the range")
    require(int(count_match.group(1)) == 596, "the stated count is exactly 596")

    ln2_lo, ln2_hi = ln2_bracket()
    require(Fraction(693147, 10**6) < ln2_lo < ln2_hi < Fraction(693148, 10**6),
            "ln 2 bracket lies inside (0.693147, 0.693148)")
    L = 400
    p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
    require(p_loc == Fraction(19, 20) ** 16 * Fraction(7, 4),
            "p_loc = (19/20)^16 * 7/4 exactly")
    c = 2 - 2 * p_loc + Fraction(1, 10)
    s_lo_sq = ln2_lo / (2 * L)
    s_hi_sq = ln2_hi / (2 * L)
    z0 = Fraction(1, 20) * Fraction(59, 60) ** (L - 1)
    cover_match = re.search(r"c - 2 z_0 \+ s <= (0\.\d+)", note)
    require(cover_match is not None, "the review displays the O5 covering end")
    cover = Fraction(cover_match.group(1))
    room_hi = cover - c + 2 * z0
    require(room_hi >= 0 and room_hi ** 2 >= s_hi_sq,
            "c - 2 z_0 + s <= 0.588869560347 at L = 400")
    require((cover - Fraction(1, 10**12) - c + 2 * z0) ** 2 <= s_lo_sq,
            "the covering end is sharp at 12 digits")
    z_need_match = re.search(r"z_need = (0\.\d+)\.\.\.", note)
    require(z_need_match is not None, "the review displays z_need")
    z_need = Fraction(z_need_match.group(1))
    require((2 * z_need + Fraction(1, 3) - c) ** 2 <= s_lo_sq,
            "z_need is not above (c+s-1/3)/2")
    require((2 * (z_need + Fraction(1, 10**9)) + Fraction(1, 3) - c) ** 2 >= s_hi_sq,
            "z_need is below the next displayed digit")
    require(Fraction(3307, 3136) < Fraction(3481, 3136),
            "V = 3307/3136 < alpha^2 = 3481/3136")

    # [F] structure.
    ranks = re.findall(r"^### Rank (\d+)\. `(O\d|E43)`", note, flags=re.MULTILINE)
    require(len(ranks) == 10, "ten ranked packets")
    require([int(n) for n, _ in ranks] == list(range(1, 11)), "ranks are 1..10 in order")
    require([leaf for _, leaf in ranks] ==
            ["O7", "O3", "O1", "O4", "O7", "O5", "O3", "O4", "O2", "E43"],
            "rank order is the recorded O7, O3, O1, O4, O7, O5, O3, O4, O2, E43")
    rank_lines = [line for line in note.splitlines()
                  if re.match(r"^### Rank \d+\. `", line)]
    require("fixed-order blindness" in rank_lines[0],
            "rank 1 still names the fixed-order blindness line")
    require(note.count("refutation-leaning") >= 2,
            "at least one packet is refutation-leaning")

    dep_start = note.find("## 2. Dependency table")
    dep_end = note.find("## 3.", dep_start)
    require(dep_start >= 0 and dep_end > dep_start,
            "Section 2 dependency table exists")
    dep = note[dep_start:dep_end]
    require(re.findall(r"^\| (O[1-7]|E43) ", dep, flags=re.MULTILINE) ==
            ["O1", "O2", "O3", "O4", "O5", "O7", "E43"],
            "dependency table has the seven leaf rows in order")

    def dep_row(leaf: str) -> str:
        i = dep.find(f"| {leaf} ")
        j = dep.find("\n", i)
        return dep[i:j]

    for leaf in ("O1", "O7", "E43"):
        require("**Yes**" in dep_row(leaf), f"{leaf} is marked independent")
    for leaf in ("O2", "O3", "O4", "O5"):
        require("**Yes**" not in dep_row(leaf), f"{leaf} is not marked independent")

    research_rows = re.findall(r"^\| (\d) \| (\d) \| (O\d|E43) \|", note,
                               flags=re.MULTILINE)
    require(len(research_rows) == 8, "eight research slots")
    require([int(r[0]) for r in research_rows] == list(range(1, 9)),
            "research slots are numbered 1..8")
    cycle_leaves: dict[str, list[str]] = {"1": [], "2": []}
    for _, cycle, leaf in research_rows:
        require(cycle in cycle_leaves, "research cycle is 1 or 2")
        cycle_leaves[cycle].append(leaf)
    require(len(cycle_leaves["1"]) == 5 and len(cycle_leaves["2"]) == 3,
            "cycle 1 has five research helpers and cycle 2 has three")
    for cycle, leaves in cycle_leaves.items():
        require(len(set(leaves)) == len(leaves),
                f"no leaf repeats inside research cycle {cycle}")
    require("O2" not in cycle_leaves["1"] + cycle_leaves["2"],
            "O2 is not scheduled")
    require("leanq48" in note, "the running leanq48 packet is counted")
    require("5 research helpers = cap 5" in note_flat,
            "the cap check counts cycle 1 exactly")

    lean_rows = re.findall(r"^\| (\d) \| (\d) \| (?:Finish|Assemble|Feed|Drop)",
                           note, flags=re.MULTILINE)
    require(len(lean_rows) == 4, "four Lean slots")
    lean_cycles = [cycle for _, cycle in lean_rows]
    require(lean_cycles.count("1") == 2 and lean_cycles.count("2") == 2,
            "two Lean slots per cycle")

    for leaf in ("O1", "O2", "O3", "O4", "O5", "O7", "E43"):
        header = next((line for line in note.splitlines()
                       if line.startswith(f"### {leaf}.")), None)
        require(header is not None and header.rstrip().endswith("OPEN"),
                f"{leaf} status is OPEN")
    require("O8" in note and "OUT OF SCOPE" in note, "O8 is out of scope")
    require("milestone 2 is **NOT CLAIMED**" in note, "milestone 2 is NOT CLAIMED")
    require("No leaf is closed and M2 is not complete." in note,
            "the no-closure sentence is present")

    # [G] no closure claim.
    scan_no_closure(note)

    # [H] label vocabulary.
    require(len(re.findall(r"\bCLOSED\b", note)) == 1,
            "exactly one CLOSED label (O6)")
    require(re.search(r"O6[^.]{0,80}CLOSED", note_flat) is not None,
            "the CLOSED label belongs to O6")
    require_bounded(
        "x10-o1-rig2-506.md on `research/506-s50-o1rig2-20261220` (PROVED-UNAUDITED)",
        note, "the unmerged rig2 note is labelled PROVED-UNAUDITED")
    require_bounded(
        "x10-o5-front-506.md on `research/506-s50-o5front-20261220`, "
        "PROVED-AUDITED with repairs R-O5FR-1--R-O5FR-5",
        note, "the unmerged front note is labelled PROVED-AUDITED")


def mutation_suite(note: str, sources: dict[str, str], scope: str) -> int:
    """Apply every mutation to the review and require the pipeline to reject it."""
    killed = 0
    for label, old, new in MUTATIONS:
        mutant = note.replace(old, new)
        require(mutant != note, f"mutation applies (not vacuous): {label}")
        try:
            check_review(mutant, sources, scope)
        except Reject:
            killed += 1
        else:
            raise Reject(f"mutation survived: {label}")
    require(killed == len(MUTATIONS), f"all {len(MUTATIONS)} mutations are killed")
    require(killed >= 14, "at least 14 mutations are run")
    return killed


def main() -> int:
    note = load(NOTE_NAME)
    scope = load(SCOPE_NAME)
    gap = load(GAP_NAME)
    require("m2-route-review3-506.md" not in gap,
            "the gap map carries no route-review3 NOTE (no label changed)")
    sources: dict[str, str] = {GAP_NAME: gap}
    for source_name, _, _ in PINS:
        if source_name not in sources:
            sources[source_name] = load(source_name)
    check_review(note, sources, scope)
    killed = mutation_suite(note, sources, scope)
    print(f"OK: {CHECKS} route-review3 audit checks passed "
          f"({killed} mutations killed, 0 survived)")
    return 0


# ---------------------------------------------------------------------------
# [I] mutations of the review, each re-run through the whole pipeline.
# ---------------------------------------------------------------------------
MUTATIONS = [
    ("596 count", "(596 values)", "(597 values)"),
    ("covering end", "0.588869560347", "0.588869560348"),
    ("z_need", "0.127829288", "0.127829289"),
    ("O1 header proved", "### O1. `X7'` on `R3` = `{K <= h < K4}` (E10) — OPEN",
     "### O1. `X7'` on `R3` = `{K <= h < K4}` (E10) — PROVED-AUDITED"),
    ("E43 header closed",
     "### E43. `Psi_U` worst-case `O(nL)` runtime in a cost model (M3) — OPEN",
     "### E43. `Psi_U` worst-case `O(nL)` runtime in a cost model (M3) — CLOSED"),
    ("delete no-closure", "No leaf is closed and M2 is not complete.", ""),
    ("rank 1 serves O1", "### Rank 1. `O7`", "### Rank 1. `O1`"),
    ("rank 2 renumbered", "### Rank 2. `O3`", "### Rank 3. `O3`"),
    ("two-run range includes 465", "[4,464] u [466,600]", "[4,465] u [466,600]"),
    ("MW long range", "`[601,640]`", "`[601,641]`"),
    ("O1 scale", "52500 C_eff", "52501 C_eff"),
    ("O2 frontier", "`485`", "`486`"),
    ("O3 count", "1080/1080", "1080/1081"),
    ("shared C", "C = 2 x 10^15", "C = 2 x 10^16"),
    ("2^203", "2^203", "2^204"),
    ("epsilon", "exactly `epsilon = 1/20`", "exactly `epsilon = 1/10`"),
    ("TB gloss", "`TB = PB1 \\ A3*`", "`TB = triple-balanced`"),
    ("Psi_long dropped", "`V_{u+2}` and `Psi_long_{u+2}`", "`V_{u+2}`"),
    ("FO-R corrupted", "Theorem FO-R", "Theorem F0-R"),
    ("O1 independence",
     "| **Yes** for closure (no other leaf needed; its own `(P-complete)` and part (iv) remain) |",
     "| **No** (needs O7) |"),
    ("cycle duplicate", "| 5 | 1 | O5 |", "| 5 | 2 | O5 |"),
    ("leanq48 removed", "`leanq48` is already running one of these four steps",
     "a Lean packet is already running"),
    ("H_SM as P-sound", "`(P-complete)` on `H_SM` at",
     "slice `(P-sound)` on `H_SM` at"),
    ("btag pin", "is confirmed only as `L != 465`", "is confirmed only as `L == 465`"),
    ("X6 inline label", "proved on its full home class (E09)",
     "open on its full home class (E09)"),
]


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Reject as error:
        raise SystemExit(f"FAILED: {error}")
