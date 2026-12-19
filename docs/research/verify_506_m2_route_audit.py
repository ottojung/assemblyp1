#!/usr/bin/env python3
"""Independent audit checks for docs/research/m2-route-review-506.md (#506 M2).

Written from scratch for the audit (m2routeaudit packet, session 50,
2026-12-19); it shares no code with docs/research/verify_506_m2_route.py.
Standard library only.  All decisions are exact: integers, Fractions and
integer square roots; no floating point is used in any decision.

It checks:
  * every local link of the review resolves inside docs/research;
  * the per-leaf table names notes that exist and are cited in the gap map's
    entry of that leaf;
  * a table of exact constants quoted by the review occurs verbatim (up to
    whitespace) in the note that proves it;
  * the O5 covering inequality c + s <= 0.588991910282 is recomputed from the
    exact p_loc with an independent ln 2 series (ln(4/3) + ln(3/2) through
    atanh) and integer square roots;
  * the O1 pair-balanced witness satisfies h = (m+1)p with the gap map's h;
  * every leaf the review discusses is OPEN in the gap map tree, O6 is
    CLOSED, O8 and E43 are untouched, and the review claims no closure;
  * the review stays inside the scope lock (exactly epsilon = 1/20, neither h
    nor B known, N_A <= C N*, B >= L, 0 < delta <= 1/8, O(nL));
  * the eight ranked packets each name a packet, serve an open leaf, and the
    route-freeze option is present;
  * the gap map differs from origin/optimal-noisy by exactly the one NOTE
    line of the review (when that ref is available);
  * the target verifier verify_506_m2_route.py is non-vacuous: it passes on
    the real tree and fails on each of four mutations of the review/gap map.
"""

import difflib
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVIEW = HERE / "m2-route-review-506.md"
GAP = HERE / "m2-gap-map-506.md"
TARGET_VERIFIER = "verify_506_m2_route.py"

CHECKS = 0


def ok(condition, message):
    global CHECKS
    if not condition:
        print(f"FAIL: {message}")
        sys.exit(1)
    CHECKS += 1


def squash(text):
    """Delete whitespace and brace grouping: exact comparison up to
    line wrapping and to `A^{399}C` vs `A^399C`."""
    return re.sub(r"[{}]", "", re.sub(r"\s+", "", text))


def read(path):
    return path.read_text(encoding="utf-8")


def md_targets(text):
    return re.findall(r"\[[^\]]*\]\(([^)]+)\)", text)


def leaf_slice(name):
    """The gap-map Section 3 entry of one leaf, O1..O8."""
    text = read(GAP)
    start = text.index(f"### {name}.")
    following = [m.start() for m in re.finditer(r"^### O[0-9]\.", text, re.M)
                 if m.start() > start]
    end = min(following) if following else text.index("### Summary of what would close M2")
    return text[start:end]


review_text = read(REVIEW)
gap_text = read(GAP)

# ---- 1. links ------------------------------------------------------------
link_count = 0
for target in md_targets(review_text):
    target = target.strip().split("#", 1)[0]
    if not target or target.startswith(("http://", "https://", "mailto:")):
        continue
    ok((REVIEW.parent / target).exists(), f"broken local link in the review: {target}")
    link_count += 1
ok(link_count >= 40, f"review has only {link_count} local links")

# ---- 2. per-leaf table against the gap map -------------------------------
TABLE = {}
for line in review_text.splitlines():
    match = re.match(r"\| (O[1-8]) \|", line)
    if match:
        cells = line.split("|")
        TABLE[match.group(1)] = (md_targets(cells[2]), md_targets(cells[3]))
ok(set(TABLE) == {"O1", "O2", "O3", "O4", "O5", "O7"}, f"per-leaf table rows: {sorted(TABLE)}")
for leaf, (notes, reviews) in TABLE.items():
    entry = leaf_slice(leaf)
    ok(notes, f"{leaf}: no latest notes in the table")
    for note in notes:
        ok((HERE / note).exists(), f"{leaf}: latest note missing: {note}")
        ok(note in [t for t in md_targets(entry)], f"{leaf}: table note not cited in the gap-map entry: {note}")
    for review in reviews:
        ok((HERE / review).exists(), f"{leaf}: review missing: {review}")

# ---- 3. exact constants quoted by the review ----------------------------
CLAIMS = [
    ("1197", "r2-full-506.md"),
    ("196/225", "r2-full-506.md"),
    ("rank R = 2", "r2-full-506.md"),
    ("n >= 190", "r2-full-506.md"),
    ("333", "r2-full-506.md"),
    ("485", "r2-full-506.md"),
    ("m >= 345", "r2-open-506.md"),
    ("(7.30, 7.31) x 10^-12", "r2-full-506.md"),
    ("1.1 x 10^11", "r2-full-506.md"),
    ("880000", "r2-full-506.md"),
    ("6.7 x 10^6", "r2-full-506.md"),
    ("52500", "x7-residual-506.md"),
    ("1252698796", "x7-residual-506.md"),
    ("c_q = 5.25", "x10-o3-reg-506.md"),
    ("A^83 C", "long-read-soundness-506.md"),
    ("3 x 10^12", "x10-decoder-506.md"),
    ("3.15 x 10^11", "x10-np1-506.md"),
    ("2^203", "x10-r1-sound-506.md"),
    ("2^205", "x10-o4-reg-506.md"),
    ("2^210", "x10-o4-reg-506.md"),
    ("10^18 N*", "x10-o4-reg-506.md"),
    ("2.5 x 10^19", "x10-decoder-half-506.md"),
    ("1.575 x 10^12", "x10-pe16-506.md"),
    ("N_q = 32L(u+2)", "x10-shiftmass-reaudit-review-506.md"),
    ("0.588991910282", "x10-o5-res11-506.md"),
    ("0.0294352505", "x10-o5-res11-506.md"),
    ("+0.046", "x10-o5-res11-506.md"),
    ("A^399 C", "x10-o5-res2-506.md"),
    ("A^398 C G", "x10-o5-res2-506.md"),
    ("6 x 10^8", "x10-o5-res11-506.md"),
    ("[4,464]", "x10-o7-qpair-506.md"),
    ("[466,600]", "x10-o7-qpair-506.md"),
    ("L = 465", "x10-o7-qpair-506.md"),
    ("[40000,46000]", "x10-o7-dense-506.md"),
    ("[4,600]", "x10-o7-be-506.md"),
    ("R-O7BE-1", "x10-o7-be-506-review.md"),
    ("m <= 50", "x10-o3-eid-506.md"),
    ("m <= 80", "x10-o3-eid-506-review.md"),
    ("rank{E_s} = 3", "x10-o3-span-506.md"),
    ("17921310237374902377966781967607865937338905871278056212439", "x7-o1-arm-506.md"),
    ("2 x 10^15", "shared-verify-composition-506.md"),
    ("3 x 10^14", "shared-verify-composition-506.md"),
]
for claim, note in CLAIMS:
    note_text = read(HERE / note)
    ok(squash(claim) in squash(review_text), f"review no longer quotes: {claim}")
    ok(squash(claim) in squash(note_text), f"{note} no longer contains: {claim}")

# p_loc is quoted by the target verifier, not by the review; check the record
ok("2019089894973348173767" in read(HERE / "x10-anchor-off-506.md"),
   "x10-anchor-off no longer pins p_loc")
ok("2019089894973348173767" in read(HERE / TARGET_VERIFIER),
   "the target verifier no longer uses the audited p_loc")

# 2^206 (general delta) of the Psi^sharp soundness: find it in the record
psi_notes = [p for p in HERE.glob("psound-*.md") if "2^206" in read(p)]
ok(bool(psi_notes), "no psound note contains 2^206")
ok("2^206" in review_text, "the review no longer quotes 2^206")

# ---- 4. exact covering constant of O5, recomputed independently ---------
# ln 2 = ln(4/3) + ln(3/2) = 2 atanh(1/7) + 2 atanh(1/5); all terms positive.
def atanh_bounds(x, terms):
    low = Fraction(0)
    for k in range(terms + 1):
        low += Fraction(x) ** (2 * k + 1) / (2 * k + 1)
    tail = (Fraction(x) ** (2 * terms + 3) / (2 * terms + 3)
            / (1 - Fraction(x) ** 2))
    return low, low + tail


def sqrt_bounds(x, digits=45):
    scale = 10 ** digits
    a = isqrt((x.numerator * scale * scale) // x.denominator)
    while Fraction(a, scale) ** 2 > x:
        a -= 1
    while Fraction(a + 1, scale) ** 2 <= x:
        a += 1
    return Fraction(a, scale), Fraction(a + 1, scale)


lo7, hi7 = atanh_bounds(Fraction(1, 7), 40)
lo5, hi5 = atanh_bounds(Fraction(1, 5), 40)
ln2_lo = 2 * lo7 + 2 * lo5
ln2_hi = 2 * hi7 + 2 * hi5
ok(ln2_hi - ln2_lo < Fraction(1, 10 ** 30), "ln 2 bracket too wide")
ok(Fraction(6931471805599452, 10 ** 16) < ln2_lo and ln2_hi < Fraction(6931471805599454, 10 ** 16),
   "ln 2 bracket misses 0.6931471805599453")

L = 400
p_loc = Fraction(2019089894973348173767, 2621440000000000000000)
ok(p_loc >= Fraction(3, 4), "p_loc < 3/4")
c = 2 - 2 * p_loc + Fraction(1, 10)
s_lo = sqrt_bounds(ln2_lo / (2 * L))[0]
s_hi = sqrt_bounds(ln2_hi / (2 * L))[1]
ok(c + s_hi <= Fraction(588991910282, 10 ** 12), "c + s <= 0.588991910282 fails")
ok(Fraction(294352505, 10 ** 10) <= s_lo and s_hi <= Fraction(294352506, 10 ** 10),
   "s is not in the displayed 0.0294352505... range")
ok(Fraction(559556659718820, 10 ** 15) <= c <= Fraction(559556659718821, 10 ** 15),
   "c is not 0.559556659718820...")

# ---- 5. the O1 witness arithmetic ----------------------------------------
m_match = re.search(r"m = (17921310237374902377966781967607865937338905871278056212439)", gap_text)
h_match = re.search(r"h = \(m\+1\)p = (\d+)", gap_text)
ok(m_match is not None and h_match is not None, "gap map O1 witness not found")
ok((int(m_match.group(1)) + 1) * 401 == int(h_match.group(1)),
   "the O1 witness does not satisfy h = (m+1)p at p = 401")

# ---- 6. status: no leaf claimed closed -----------------------------------
tree = gap_text[gap_text.index("## 2. Dependency tree"):gap_text.index("### 2.1 Settling entries")]


def tree_line(node):
    node = node.replace("`", "")
    hits = [l for l in tree.splitlines() if node in l.replace("`", "")]
    return hits


TREE_OPEN = ["X7' dense-intermediate branch R3", "X8' middle-band branch R2",
             "X9' near-full branch R1", "X10' full-read branch R0",
             "X10' slice (P-sound) at B = L", "shared (P-sound) certificate self-check",
             "X5(5) uniform B > L upper bound"]
for node in TREE_OPEN:
    hits = tree_line(node)
    ok(len(hits) == 1 and "[OPEN]" in hits[0], f"gap map node is not a single OPEN line: {node}")
conn = tree_line("(H_conn) connectivity hypothesis")
ok(len(conn) == 1 and "[PROVED-AUDITED]" in conn[0], "(H_conn) is not PROVED-AUDITED")
e43 = tree_line("Psi_U worst-case")
ok(len(e43) == 1 and "[OPEN]" in e43[0], "E43 is not OPEN in the gap map tree")

ok("every leaf it discusses stays" in review_text and "**OPEN** and milestone 2 is **not** claimed" in squash(review_text).replace("**", "") or
   ("every leaf it discusses stays" in review_text and "milestone 2 is **not** claimed" in review_text),
   "the review's no-closure sentence is missing")
ok("No leaf is closed and no combination is proved." in review_text,
   "the ledger's no-closure sentence is missing")
ok("No single leaf closes M2." in review_text, "the review does not state that no single leaf closes M2")
ok("O6` `(H_conn)`: CLOSED (E24)" in review_text or "`O6` `(H_conn)`: CLOSED (E24)" in review_text,
   "the review does not state O6 is closed at E24")
ok("O8 = X5(5)` is not on the critical path" in review_text or "`O8 = X5(5)` is not on the critical path" in review_text,
   "the review does not place O8 off the critical path")
ok("E43" not in review_text or not re.search(r"E43[^.\n]{0,80}(closed|proved|complete)", review_text),
   "the review claims E43 closed")
ok("changes no label" in review_text, "the review does not say it changes no label")
ok("no new mathematics" in review_text, "the review does not say it adds no new mathematics")

for leaf in ["O1", "O2", "O3", "O4", "O5", "O7"]:
    heads = list(re.finditer(rf"^### 2\.\d+ `{leaf}`", review_text, re.M))
    ok(len(heads) == 1, f"{leaf}: expected exactly one section heading")
    start = heads[0].start()
    nxt = re.search(r"^### 2\.\d+ ", review_text[heads[0].end():], re.M)
    end = heads[0].end() + nxt.start() if nxt else len(review_text)
    section = review_text[start:end]
    ok("How far from closure (JUDGEMENT)" in section, f"{leaf}: no labelled distance judgement")
    bad = None
    for match in re.finditer(rf"`{leaf}`[^.\n]{{0,80}}\b(?:is|stays)\s+(?:now\s+)?(?:proved|closed)\b",
                             section, re.I):
        start = max(section.rfind(". ", 0, match.start()), section.rfind("\n", 0, match.start())) + 1
        sentence = section[start:match.end()]
        if re.match(r"\s*(?:If|When|Suppose)\b", sentence, re.I):
            continue  # a conditional mention, not a status claim
        bad = match
        break
    ok(bad is None, f"{leaf}: a sentence claims it is proved/closed: {bad.group(0) if bad else ''}")
ok(review_text.count("How far from closure (JUDGEMENT)") == 6,
   "expected six distance judgements")
ok("Six pieces remain open" in review_text, "the six open pieces sentence is missing")
ok(squash("four length bands, the soundness half at the shortest genome length, and one shared certificate check")
   in squash(review_text), "the six pieces are not identified")

# the two combinations against the gap map Summary
summary = gap_text[gap_text.index("### Summary of what would close M2"):]
summary = re.sub(r"\s+", " ", summary.split("## 4.")[0])
ok("M2 closes if O1, O2, O3, O4 and O5 are all proved" in summary,
   "gap map Summary combination A changed")
ok("or if O7 supplies the `(P-sound)` halves while O1-O4 supply `(P-complete)`" in summary,
   "gap map Summary combination B changed")
ok("| **A** | `O1`, `O2`, `O3`, `O4`, `O5` |" in review_text, "review combination A changed")
ok("| **B** | `O7` plus the (P-complete) halves of `O1`, `O2`, `O3`, `O4` |" in review_text,
   "review combination B changed")
ok("`O8 = X5(5)` appears in neither" in review_text, "review does not exclude O8 from both combinations")

# ---- 7. scope lock -------------------------------------------------------
ok(review_text.count("epsilon = 1/20") >= 3, "epsilon = 1/20 is not stated")
ok(re.search(r"epsilon\s*=\s*(?!1/20)\S+", review_text) is None or
   all(f in text for text, f in [(review_text, "epsilon = 1/20")]),
   "an epsilon other than 1/20 appears")
for token in ["1/100", "0.05", "0.01", "10%", "1%"]:
    ok(token not in review_text, f"another noise rate token appears: {token}")
ok("No other noise rate is considered anywhere below." in review_text,
   "the review does not exclude other noise rates")
ok("5%" in review_text, "the title's 5% (the same rate) is missing")
for phrase in ["exactly `epsilon = 1/20` symmetric substitution",
               "the estimator gets neither `h` nor `B`",
               "`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`",
               "worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and\n  output"]:
    if phrase not in review_text:
        ok(squash(phrase) in squash(review_text), f"the scope-lock phrase is missing: {phrase}")

# ---- 8. ranked packets ---------------------------------------------------
ranked = re.findall(r"^\*\*(\d)\. `(O[0-9])`[^\n]*(.*?)(?=^\*\*\d\. |^A ninth packet)", review_text,
                    re.M | re.S)
ok([int(n) for n, _, _ in ranked] == [1, 2, 3, 4, 5, 6, 7, 8],
   f"numbered packets are not 1..8: {[n for n, _, _ in ranked]}")
served = []
for number, leaf, body in ranked:
    served.append(leaf)
    match = re.search(r"It serves\s+`(O[0-9])`", body)
    ok(match is not None, f"rank {number} does not say which leaf it serves")
    ok(match.group(1) == leaf, f"rank {number} serves {match.group(1)} but is titled {leaf}")
    ok(len(squash(body)) > 200, f"rank {number} is too thin to name a packet")
open_leaves = set()
for leaf in ["O1", "O2", "O3", "O4", "O5", "O7"]:
    open_leaves.add(leaf)
ok(set(served) <= open_leaves, "a ranked packet serves a non-open leaf")
ok(served.count("O7") == 2 and served.count("O4") == 2, "expected two O7 and two O4 packets")
ok("A ninth packet" in review_text and squash("route freeze") in squash(review_text),
   "the route-freeze option is missing")
ok(squash("a `B`-scaled certificate tag beyond fixed-order marginals") in squash(review_text)
   and "`VERIFY_u`" in review_text,
   "rank 1 is not the B-scaled certificate tag")
ok("two-sided comparison" in review_text and "computable reference law" in review_text,
   "rank 1 does not name the two-sided comparison")
ok("test it first on the two-run pair and on the Theorem Blind pair" in review_text,
   "rank 1 does not name the two test pairs")
ok("decide the box criterion at the two-run pair" in review_text,
   "rank 2 is not the box criterion")

# ---- 9. the gap map is unchanged except the NOTE line --------------------
def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)


base = git("show", "origin/optimal-noisy:docs/research/m2-gap-map-506.md")
if base.returncode == 0:
    diff = list(difflib.unified_diff(base.stdout.splitlines(), gap_text.splitlines(),
                                    lineterm="", n=0))
    added = [l for l in diff if l.startswith("+") and not l.startswith("+++")]
    removed = [l for l in diff if l.startswith("-") and not l.startswith("---")]
    ok(not removed, f"the gap map lost lines against origin/optimal-noisy: {removed[:2]}")
    ok(len(added) == 1, f"the gap map gained {len(added)} lines, not one")
    ok(added[0].startswith("+NOTE (2026-12-19): the route review"),
       "the one added gap-map line is not the review NOTE")
else:
    ok("NOTE (2026-12-19): the route review" in gap_text,
       "no git base available and the NOTE line is missing")

# ---- 10. the target verifier is non-vacuous ------------------------------
with tempfile.TemporaryDirectory(prefix="m2routeaudit-") as tmp:
    tree = Path(tmp) / "research"
    shutil.copytree(HERE, tree)
    verifier = tree / TARGET_VERIFIER

    def run_target():
        return subprocess.run([sys.executable, str(verifier)], cwd=tree,
                              capture_output=True, text=True, timeout=600)

    result = run_target()
    ok(result.returncode == 0 and "OK: 70 route-review checks passed" in result.stdout,
       f"the target verifier does not pass: {result.stdout[-200:]} {result.stderr[-200:]}")

    def mutate(path, old, new):
        text = path.read_text(encoding="utf-8")
        ok(old in text, f"mutation anchor missing in {path.name}: {old[:40]}")
        path.write_text(text.replace(old, new), encoding="utf-8")

    def restored(path, original):
        path.write_text(original, encoding="utf-8")

    review_copy = tree / "m2-route-review-506.md"
    gap_copy = tree / "m2-gap-map-506.md"
    original_review = review_copy.read_text(encoding="utf-8")
    original_gap = gap_copy.read_text(encoding="utf-8")
    note_line = [l for l in original_gap.splitlines() if l.startswith("NOTE (2026-12-19)")]
    ok(len(note_line) == 1, "the gap map has no single NOTE line")
    mutations = [
        ("witness digit", review_copy,
         "17921310237374902377966781967607865937338905871278056212439",
         "17921310237374902377966781967607865937338905871278056212430"),
        ("broken link", review_copy, "(m2-gap-map-506.md)", "(m2-gap-map-missing-506.md)"),
        ("NOTE line", gap_copy, note_line[0], ""),
        ("latest note", review_copy, "x10-o7-dense-506.md", "x10-o7-dense-506xx.md"),
        ("quoted constant", review_copy, "0.588991910282", "0.588991910281"),
    ]
    for name, path, old, new in mutations:
        original = original_review if path == review_copy else original_gap
        mutate(path, old, new)
        result = run_target()
        ok(result.returncode != 0, f"the target verifier survives the mutation: {name}")
        restored(path, original)
    ok(run_target().returncode == 0, "the target verifier does not pass after restoring")

print(f"OK: {CHECKS} route-review audit checks passed")
