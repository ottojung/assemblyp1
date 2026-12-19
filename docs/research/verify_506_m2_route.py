#!/usr/bin/env python3
"""Mechanical and exact checks for docs/research/m2-route-review-506.md (#506 M2).

Standard library only.  It checks, with exact string matching and exact
rational arithmetic (no floating point in any decision):

  * every local markdown link in the review resolves to an existing file;
  * the three latest notes cited for each open leaf exist;
  * the exact covering constant quoted from the O5 chain:
    with p_loc = 2019089894973348173767/2621440000000000000000,
    c = 2 - 2 p_loc + 1/10 and s = sqrt(ln 2/(2L)) at L = 400, the
    inequality c + s <= 0.588991910282 holds, where ln 2 is bracketed by
    the atanh(1/3) series and sqrt by integer square roots of scaled
    rationals;
  * the count 596 = (464-4+1) + (600-466+1) of the exact (6.1)-positive
    range [4,464] u [466,600] quoted in the review;
  * the gap map Summary still states the two closure combinations the
    review analyses, and points at the review with one NOTE line.

It checks no analytical claim and no proof; the judgements and rankings of
the review are not checkable finitely.
"""

import math
import re
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVIEW = HERE / "m2-route-review-506.md"
GAP_MAP = HERE / "m2-gap-map-506.md"

CHECKS = 0


def count(n=1):
    global CHECKS
    CHECKS += n


def fail(message):
    print(f"FAIL: {message}")
    sys.exit(1)


def norm(text):
    return re.sub(r"\s+", " ", text)


# ---- 1. every local markdown link in the review resolves -----------------
LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
text = REVIEW.read_text(encoding="utf-8")
for target in LINK.findall(text):
    target = target.strip().split("#", 1)[0]
    if not target or target.startswith(("http://", "https://", "mailto:")):
        continue
    if not (REVIEW.parent / target).exists():
        fail(f"broken local link in the review: {target}")
    count()

# ---- 2. the latest notes cited for each open leaf exist ------------------
LATEST = {
    "O1": ["x10-o1-share-506.md", "x10-o1-fibre-506.md", "x10-o1-l5-506.md"],
    "O2": ["r2-open-506.md", "r2-full-506.md"],
    "O3": ["x10-o3-limitz-506.md", "x10-o3-revz-506.md", "x10-o3-s0-506.md"],
    "O4": ["x10-o4-law11-506.md", "x10-o4-law12-506.md", "x10-o4-law13-506.md"],
    "O5": ["x10-o5-res11-506.md", "x10-o5-res12-506.md", "x10-o5-res13-506.md"],
    "O7": ["x10-o7-mw-506.md", "x10-o7-be-506.md", "x10-o7-dense-506.md"],
}
for leaf, notes in LATEST.items():
    for note in notes:
        if not (HERE / note).exists():
            fail(f"{leaf}: cited latest note missing: {note}")
        if note not in text:
            fail(f"{leaf}: latest note not cited in the review: {note}")
        count()

# ---- 3. exact covering constant of the O5 chain --------------------------
# ln 2 = 2 atanh(1/3), all terms positive, tail bounded geometrically.
def ln2_bounds(terms=60):
    low = Fraction(0)
    for k in range(terms + 1):
        low += 2 * Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1)
    tail = 2 * Fraction(1, 3) ** (2 * terms + 3) / (2 * terms + 3) * Fraction(9, 8)
    return low, low + tail


def sqrt_bounds(x, digits=40):
    """Rational a/10^digits <= sqrt(x) <= (a+1)/10^digits, exactly."""
    if x < 0:
        fail("sqrt of a negative rational")
    scale = 10 ** digits
    a = math.isqrt((x.numerator * scale * scale) // x.denominator)
    while Fraction(a, scale) ** 2 > x:
        a -= 1
    while Fraction(a + 1, scale) ** 2 <= x:
        a += 1
    return Fraction(a, scale), Fraction(a + 1, scale)


ln2_lo, ln2_hi = ln2_bounds()
count()
if not ln2_hi - ln2_lo < Fraction(1, 10 ** 40):
    fail("ln 2 bracket too wide")
count()
L = 400
p_loc = Fraction(2019089894973348173767, 2621440000000000000000)  # audited O5 value
c = 2 - 2 * p_loc + Fraction(1, 10)
s_lo = sqrt_bounds(ln2_lo / (2 * L))[0]
s_hi = sqrt_bounds(ln2_hi / (2 * L))[1]
count()
if not (c + s_hi <= Fraction(588991910282, 10 ** 12)):
    fail("c + s <= 0.588991910282 not verified")
# R-M2R-4: the review's quoted decimal must be the verified one.
if "0.588991910282" not in text:
    fail("the review does not quote c + s <= 0.588991910282")
count()
if not (c + s_lo >= Fraction(5889919102, 10 ** 10)):
    fail("c + s lower sanity bound failed")
count()
# The displayed s = sqrt(ln 2/(2L)) = 0.0294352505... in the review.
if not (Fraction(294352505, 10 ** 10) <= s_lo and s_hi <= Fraction(294352506, 10 ** 10)):
    fail("s not in the displayed range 0.0294352505...")
count()

# ---- 4. the (6.1)-positive range count -----------------------------------
# R-M2R-4: parse the review's range instead of recomputing arithmetic alone.
found = [(int(a), int(b)) for a, b in re.findall(r"\[(\d+),(\d+)\]", text)]
if (4, 464) not in found or (466, 600) not in found:
    fail("the review's (6.1)-positive range [4,464] u [466,600] is not quoted")
if (464 - 4 + 1) + (600 - 466 + 1) != 596:
    fail("596 count")
count()

# ---- 5. the gap map Summary still states both combinations --------------
gap_text = GAP_MAP.read_text(encoding="utf-8")
summary = norm(gap_text[gap_text.index("### Summary of what would close M2"):])
for sentence in (
    "M2 closes if O1, O2, O3, O4 and O5 are all proved",
    "or if O7 supplies the `(P-sound)` halves while O1-O4 supply `(P-complete)`",
    "m2-route-review-506.md",
):
    if sentence not in summary:
        fail(f"gap-map Summary lost: {sentence}")
    count()

# ---- 6. the O1 pair-balanced witness number is verbatim from the gap map -
M_WITNESS = "17921310237374902377966781967607865937338905871278056212439"
if M_WITNESS not in text or M_WITNESS not in gap_text:
    fail("O1 pair-balanced witness multiplicity not verbatim in review and gap map")
count()

print(f"OK: {CHECKS} route-review checks passed")
