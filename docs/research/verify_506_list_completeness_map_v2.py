#!/usr/bin/env python3
"""Verifier for list-completeness-map-v2-506.md (#506, exactly epsilon = 1/20).

Standard library only; run with `python3 -I`.  It looks for docs/research/
next to itself (once merged) or in repo/docs/research/ beside it.

Blocks:
  [F] family table: 46 rows (46 merged), the reduced family 39 (not minimal),
      optional 34, count history, retirement table.
  [K] family-size arithmetic (R(k), a_c(k), budget, C_LO(k), LO-CP ranges,
      one-marginal range, menu thresholds) in exact rationals with ln
      brackets, plus the R-V2-3/R-V2-5 note wording checks.
  [W] Proposition RET-A: tau_W exact for 400 <= L <= 2e5, 5a >= tau_W,
      tau_W <= 2L/5 - 1, grid tail to 1e60, 5a >= tau_0, BALC_1 inside (A),
      and the repaired RET-A(ii) constant bound.
  [D] Proposition RET-D: the XREP-RMm clauses for a^{h-1}c from their
      definitions (small analogues and L = 400), with a shadow analogue
      that fails (R3M).
  [C] Lemma KR1 and the certificate core of Lemma XR2 (binary h <= 10);
      Proposition GP-LM ((KR) for A^{L-2}CA^{L-2}G).
  [H] Propositions TR and SPREAD (Euler circuits of G_9, 16-spectra,
      no once-occurring 55-window, BEST Phi_16 checks at L = 400 and
      262147, SPREAD's a^k count and H_ACAG^bal wording); D(S,2) = 4 for
      the FMARK Proposition NE members.
  [L] every relative link of the note resolves (FMARK files are linked).
  [T] every cited theorem name occurs in its source note, plus content
      checks (106 name/source pairs, plus 34 content checks).
  [G] the gap-map replacements (G1, G2, G5..G14) apply exactly once each,
      the merged gap-map verifier passes on a patched copy, and the
      merged map audit checker passes on the same copy.

Prints "OK: ..." and exits 0 on success; prints FAIL lines and exits 1 on
failure.  --mutate injects one false claim per block; every block must fail;
it prints "MUTATION: n/9 blocks caught" and exits 1 (2 if a block missed).
"""

import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE_NAME = "list-completeness-map-v2-506.md"
SELF_NAME = "verify_506_list_completeness_map_v2.py"
FMARK_NAME = "full-length-marker-proposer-506.md"
FMARK_REVIEW = "full-length-marker-proposer-506-review.md"


def find_research():
    for cand in (HERE, HERE / "repo" / "docs" / "research", HERE.parent / "repo" / "docs" / "research"):
        if (cand / "m2-gap-map-506.md").is_file():
            return cand
    raise SystemExit("FAIL: cannot find docs/research (m2-gap-map-506.md)")


RES = find_research()
NOTE = HERE / NOTE_NAME if (HERE / NOTE_NAME).is_file() else RES / NOTE_NAME
TEXT = NOTE.read_text()


CHECKS = [0]


def ok(cond, msg):
    CHECKS[0] += 1
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------- ln brackets
def ln_bracket(y, terms=70):
    """Rational interval [lo, hi] containing ln(y), y a positive Fraction."""
    y = Fr(y)
    if y < 1:
        lo, hi = ln_bracket(1 / y, terms)
        return -hi, -lo
    m = 0
    while y >= 2:
        y /= 2
        m += 1
    t = (y - 1) / (y + 1)
    s = Fr(0)
    p = t
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= t * t
    err = p / (2 * terms + 1) / (1 - t * t)
    l2lo, l2hi = LN2
    return 2 * s + m * l2lo, 2 * (s + err) + m * l2hi


def _ln2():
    t = Fr(1, 3)  # ln 2 = 2 atanh(1/3)
    s = Fr(0)
    p = t
    for j in range(80):
        s += p / (2 * j + 1)
        p *= t * t
    err = p / (161) / (1 - t * t)
    return 2 * s, 2 * (s + err)


LN2 = _ln2()


def iv_add(a, b):
    return a[0] + b[0], a[1] + b[1]


def iv_scale(c, a):
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_div_pos(a, b):  # a, b positive intervals
    return a[0] / b[1], a[1] / b[0]


def iv(x):
    return (Fr(x), Fr(x))


def fmt_close(interval, value, tol):
    v = Fr(value)
    return interval[0] >= v - Fr(tol) and interval[1] <= v + Fr(tol)


def R_iv(k):
    lnk = ln_bracket(k)
    log2k = iv_div_pos(lnk, LN2) if k > 1 else iv(0)
    first = iv_div_pos(iv(Fr(402, 100)), LN2)
    return iv_add(iv_add(first, iv(42)), iv_scale(6, log2k))


def ac_iv(k):
    a = iv_add(iv(Fr(1005, 1000)), iv_scale(Fr(1, 2), ln_bracket(64 * k)))
    a = iv_add(a, ln_bracket(8 * k))
    a = iv_scale(Fr(1, 3), a)
    return iv_add(a, iv_scale(Fr(3, 2), LN2))


def budget(k):
    k = Fr(k)
    return Fr(1, 2) + (k - 1) * (Fr(3) / (64 * k) + Fr(1, 1024) + 1 / (8 * k)) + (k - 1) / (8 * k) + (k - 1) / (16 * k * k)


V5 = Fr(45472, 855)
CB = iv_scale(1 / (684 * V5), LN2)  # c_B = ln 2/(684 v5)
CA = Fr(154, 10000)
KM = 10 ** 9


def CLO(k):
    """Return C_LO(k) at K_M = 1e9 and check that the guard term is the max."""
    ac = ac_iv(k)
    astar_hi = max(Fr(452, 100), ac[1])
    t1 = Fr(3 * 10 ** 14) * astar_hi / Fr(452, 100)
    t2 = Fr(17500 * k * KM)
    csep = 2 * (math.log(8 * k) + 3 * math.log(2)) / 0.0162 + 2
    t3 = Fr(csep) / Fr(3, 10 ** 8)
    t4 = R_iv(k)[1]
    t5 = 52 + 4 * Fr(math.log2(k)) + 1
    r3b = 4 * (math.log(64 * k) + 1 + 2 * math.log(8 * k)) / math.log(2) + 36
    t6 = Fr(r3b) + 1
    ok(t2 > max(t1, t3, t4, t5, t6), "C_LO(%d): guard term not maximal" % k)
    return t2


def log2_iv_of_positive_iv(a):
    lo = ln_bracket(a[0])
    hi = ln_bracket(a[1])
    return iv_div_pos((lo[0], hi[1]), LN2)


# ---------------------------------------------------------------- [F]
def parse_family():
    sec = TEXT.split("### 1.1 Table", 1)[1].split("### 1.2", 1)[0]
    rows = {}
    for line in sec.splitlines():
        if not line.startswith("| ") or line.startswith("| #") or line.startswith("| ---"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 9:
            continue
        num, state = cells[0], cells[-1]
        if "–" in num:
            a, b = num.split("–")
            nums = range(int(a), int(b) + 1)
        else:
            nums = [int(num)]
        for n in nums:
            ok(n not in rows, "duplicate row %d" % n)
            rows[n] = (state, cells)
    return rows


def expand(spec):
    out = []
    for part in spec.split(","):
        part = part.strip()
        if "–" in part:
            a, b = part.split("–")
            out.extend(range(int(a), int(b) + 1))
        else:
            out.append(int(part))
    return out


def block_F(mut):
    rows = parse_family()
    ok(sorted(rows) == list(range(1, 47)), "rows are not exactly 1..46")
    if mut:
        rows[46] = ("P", rows[46][1])
    states = Counter(s for s, _ in rows.values())
    ok(states == Counter({"M": 34, "R": 7, "opt": 5}), "state counts %s" % states)
    merged = [n for n, (s, _) in rows.items() if s in ("M", "R", "opt")]
    pending = [n for n, (s, _) in rows.items() if s == "P"]
    ok(len(rows) == 46, "family is not 46")
    ok(len(merged) == 46, "merged family is not 46")
    ok(pending == [], "pending rows %s" % pending)
    retired = sorted(n for n, (s, _) in rows.items() if s == "R")
    ok(retired == [16, 17, 18, 26, 28, 41, 43], "retired rows %s" % retired)
    optional = sorted(n for n, (s, _) in rows.items() if s == "opt")
    ok(optional == [11, 12, 13, 14, 15], "optional rows")
    reduced = sorted(n for n in rows if n not in retired)
    ok(len(reduced) == 39, "reduced family is not 39")
    ok(len(reduced) - len(optional) == 34, "optional family is not 34")
    m = re.search(r"The \*\*reduced family\*\* `F_min` is rows ([0-9–, ]+): \*\*`k = 39`\*\*", TEXT)
    ok(m is not None, "reduced-family sentence missing")
    ok(expand(m.group(1)) == reduced, "reduced-family rows sentence disagrees with the table")
    ok(len(reduced) - 4 == 35, "distinct-algorithm count")
    ok("minimal family" not in TEXT, "stale 'minimal family' wording")
    ok("### 2.3 The reduced family" in TEXT, "reduced-family heading missing")
    ok("It is not minimal: `BRA_Q ∩ P_L ⊆ H_NP0` is also a proved containment, and the five `BRA` rows are kept only because `NPOW0` is numerical beyond `L = 2000`." in TEXT,
       "reduced-family non-minimality caveat missing")
    # FMARK is merged at 9b85b6e, counted as row 46 M
    ok(rows[46][0] == "M", "row 46 state is %s" % rows[46][0])
    ok("[full-length-marker-proposer-506.md](full-length-marker-proposer-506.md)" in rows[46][1][7],
       "row 46 FMARK link missing")
    ok("[review](full-length-marker-proposer-506-review.md)" in rows[46][1][7],
       "row 46 FMARK review link missing")
    ok("**M** merged and counted at `9b85b6e`" in TEXT, "merged legend stale")
    ok("The `FMARK` note, merged at `9b85b6e`, also counts 46 [proved]." in TEXT,
       "merged FMARK count sentence missing")
    ok("The `FMARK` note's own count (`44 + 1 = 45`" not in TEXT, "stale FMARK count sentence")
    # retirement table of §2.3 names exactly the retired rows, and each retired
    # row's named containments target kept rows at compatible (h, L) ranges (R-V2-10)
    sec = TEXT.split("### 2.3 The reduced family", 1)[1].split("## 3.", 1)[0]
    retire_cells = {}
    for line in sec.splitlines():
        mm = re.match(r"^\| [^|]*\((\d+)\) \|([^|]*)\|", line)
        if mm:
            retire_cells[int(mm.group(1))] = mm.group(2)
    named = sorted(retire_cells)
    ok(named == retired, "retirement table rows %s" % named)
    expected_targets = {
        16: [25],
        17: [25, 40, 1, 46, 11, 12, 13, 14, 15],
        18: [25, 40, 1, 46, 11, 12, 13, 14, 15],
        26: [27],
        28: [45, 1, 2],
        41: [44, 1],
        43: [44],
    }
    required_tokens = {
        16: ["H_WS"],
        17: ["H_WS", "H_NP0", "SHORT", "FMARK", "BRA"],
        18: ["class (A)"],
        26: ["H_gamma3"],
        28: ["H_RMm", "SHORT", "G*"],
        41: ["H_RMs", "SHORT"],
        43: ["H_RMs"],
    }
    def lmin(cell):
        if cell == "all" or cell.startswith("L <"):
            return 2
        mm = re.search(r"L >= ([0-9]+)", cell)
        return int(mm.group(1)) if mm else 10 ** 99
    for r in retired:
        cell = retire_cells[r]
        for tok in required_tokens[r]:
            ok(tok in cell, "retired row %d does not name %s" % (r, tok))
        for t in expected_targets[r]:
            ok(t in rows and t not in retired, "retired row %d target row %d is not kept" % (r, t))
            if r in (26, 43):
                ok(rows[t][1][3] == rows[r][1][3] and rows[t][1][4] == rows[r][1][4],
                   "retired row %d target row %d differs in h/L range" % (r, t))
            else:
                tl = rows[t][1][4].strip("`")
                rl = rows[r][1][4].strip("`")
                if tl.startswith("L <"):
                    ok(rl == "all", "retired row %d target row %d only covers low L" % (r, t))
                else:
                    ok(rl == "all" or lmin(tl) <= lmin(rl),
                       "retired row %d target row %d starts later in L" % (r, t))
        if rows[r][1][4].strip("`") == "all":
            ok(any(rows[t][1][4].strip("`").startswith("L <") or rows[t][1][4].strip("`") == "all" for t in expected_targets[r]),
               "retired row %d has no small-L target" % r)
    # count history
    hist = [35, 37, 41, 40, 41, 42, 43, 44, 44, 45, 46]
    deltas = [(+2, 0), (+4, 0), (+2, -3), (+1, 0), (+1, 0), (+1, 0), (+1, 0), (+1, -1), (+2, -1), (+1, 0)]
    for (a, b), (p, q) in zip(zip(hist, hist[1:]), deltas):
        ok(a + p + q == b, "history step %d -> %d" % (a, b))
    chain = "`35` (map, after R-LK-1) `-> 37` (`TWIN`, `TWIN0`) `-> 41` (`MR_0..2`, `ONEDEF0`) `-> 40`"
    ok(chain in TEXT, "history text missing")
    ok("**`k = 46`** (rows 1–46; it was **`k = 45`** at `0ca670fe`, rows 1–45)" in TEXT,
       "count statements missing")
    return "k = 46 (46 merged), reduced 39, optional 34; FMARK merged; retired targets kept"


# ---------------------------------------------------------------- [K]
K_TABLE = {
    34: ("78.3244", "4.5242", "18.097", "0.8222", "`5.950 x 10^14`"),
    39: ("79.5120", "4.5928", "18.371", "0.8279", "`6.825 x 10^14`"),
    45: ("80.7508", "4.6643", "18.657", "0.8346", "`7.875 x 10^14`"),
    46: ("80.9410", "4.6753", "18.701", "0.8357", "`8.050 x 10^14`"),
}


def block_K(mut):
    out = []
    for k, (r, a, fa, bud, clo) in K_TABLE.items():
        Rk = R_iv(k)
        ok(fmt_close(Rk, Fr(r), Fr(5, 10 ** 5)), "R(%d)" % k)
        ac = ac_iv(k)
        ok(fmt_close(ac, Fr(a), Fr(5, 10 ** 5)), "a_c(%d)" % k)
        ok(ac[0] > Fr(452, 100), "a_c(%d) > 4.52" % k)
        ok(fmt_close(iv_scale(4, ac), Fr(fa), Fr(5, 10 ** 4)), "4a*(%d)" % k)
        b = budget(k)
        if mut and k == 46:
            b = budget(39)
        ok(abs(b - Fr(bud)) <= Fr(5, 10 ** 5), "budget(%d)" % k)
        ok(b < 1, "budget(%d) < 1" % k)
        C = CLO(k)
        ok(C == Fr(175, 10) * 10 ** 12 * k, "C_LO(%d) = 1.75e13 k" % k)
        ok(abs(C - Fr(clo.strip("`").replace(" x 10^14", "")) * 10 ** 14) == 0, "C_LO(%d) value" % k)
        row = "| %d " % k
        ok(any(line.startswith(row) and r in line and bud in line and clo in line
               for line in TEXT.splitlines()), "§1.3 table row for k = %d" % k)
    # LO-CP ranges at C_LO(k) and at the family constant
    for k, val, l2 in ((39, "8.58e12", "4137.857"), (46, "9.95e12", "4137.831")):
        C = CLO(k)
        Rk = R_iv(k)
        rng = (Fr(1) - Fr(1, 10 ** 6)) * (1 - 1 / C) * C
        lo, hi = rng / Rk[1], rng / Rk[0]
        ok(abs(float(lo) / float(Fr(val)) - 1) < 6e-4 and abs(float(hi) / float(Fr(val)) - 1) < 6e-4, "LO-CP(C_LO(%d))" % k)
        # log2 range at C = 18 x 2^4140 + 1: log2 18 + 4140 - log2 R(k) (+ negligible)
        l18 = iv_div_pos(ln_bracket(18), LN2)
        lR = log2_iv_of_positive_iv(Rk)
        low = l18[0] + 4140 - lR[1] + Fr(-3, 10 ** 6)
        high = l18[1] + 4140 - lR[0] + Fr(1, 10 ** 6)
        ok(Fr(l2) - Fr(5, 10 ** 4) <= low and high <= Fr(l2) + Fr(5, 10 ** 4), "log2 LO-CP family (%d)" % k)
    # one-marginal range, menu thresholds (k = 39, 46)
    menu = {39: ("1.02e9", "4124.82", "0.00901", "3.41e-4", "5.63e-8", "45.15"),
            46: ("1.18e9", "4124.79", "0.00884", "3.34e-4", "5.51e-8", "46.10")}
    for k, (om, oml2, g0, qlc, qb, rho) in menu.items():
        ln8k = ln_bracket(8 * k)
        a8 = iv_add(iv_scale(Fr(1, 3), iv_add(ln8k, iv(Fr(1, 2)))), LN2)
        a8p = iv_add(a8, iv(Fr(4, 1000)))
        fac = iv_div_pos(iv_scale(Fr(49, 225), CB), a8p)
        C = CLO(k)
        lam = (fac[0] * C, fac[1] * C)
        ok(abs(float(lam[0]) / float(Fr(om)) - 1) < 6e-3 and abs(float(lam[1]) / float(Fr(om)) - 1) < 6e-3, "Lambda(C_LO(%d))" % k)
        l2fac = log2_iv_of_positive_iv(fac)
        l18 = iv_div_pos(ln_bracket(18), LN2)
        lo = l18[0] + 4140 + l2fac[0]
        hi = l18[1] + 4140 + l2fac[1] + Fr(1, 10 ** 6)
        ok(Fr(oml2) - Fr(5, 10 ** 3) <= lo and hi <= Fr(oml2) + Fr(5, 10 ** 3), "log2 Lambda family (%d)" % k)
        inner = iv_add(iv_add(iv_scale(3, LN2), ln8k), iv(Fr(1, 2)))
        den = iv_add(iv_scale(Fr(225, 98), inner), iv(Fr(1, 8)))
        G0 = iv_div_pos(LN2, iv_scale(4, den))
        ok(fmt_close(G0, Fr(g0), Fr(5, 10 ** 6)), "G0'(%d)" % k)
        QLC = iv_div_pos(iv_scale(CA, LN2), iv_scale(4, iv_add(iv_scale(3, LN2), ln8k)))
        ok(fmt_close(QLC, Fr(qlc), Fr(5, 10 ** 7)), "Q_LC'(%d)" % k)
        QB = iv_div_pos(iv_scale(CA, CB), iv_scale(2, iv_add(LN2, iv_scale(Fr(1, 3), ln8k))))
        ok(fmt_close(QB, Fr(qb), Fr(5, 10 ** 11)), "Q_B'(%d)" % k)
        RHO = iv_div_pos(iv_scale(4, iv_add(iv_add(iv_scale(3, LN2), ln8k), iv(Fr(1, 1000)))), LN2)
        ok(fmt_close(RHO, Fr(rho), Fr(5, 10 ** 3)), "rho_LC'(%d)" % k)
        for s in (om.replace("e9", " x 10^9"), oml2, g0, rho):
            ok(s in TEXT, "value %s for k = %d missing from §4" % (s, k))
    # SEP guard bound C_SEP(128) <= 3.72e10 (decreasing in t, max at t = 3)
    csep = 2 * ((math.log(1024) + 3 * math.log(2)) / 0.0162 + 1) / 3e-8
    ok(csep <= 3.72e10, "C_SEP(128)")
    ok(budget(128) <= Fr(9191, 10000) + Fr(1, 10000) and budget(211) > 1 >= budget(210), "LC-K budget limits")
    # R-V2-3, R-V2-5 note wording
    ok("`U(b) = U(b)(n, delta)` is the set of listed truths" in TEXT, "U(b)(n, delta) definition missing")
    ok(TEXT.count("`4^L (|S| + 1) > n`") >= 2, "both residual bullets must state LO-F(3)(a)")
    ok("L > (1 - 10^-6)(1 - 1/C) C/R(k)" in TEXT, "B = L residual threshold missing")
    ok("with `S notin U(a) ∪ U(b)(n, delta)`" in TEXT, "Theorem M2-C quantifier missing")
    ok("An `n`-free superset is obtained by dropping the conditions on `n`." in TEXT, "n-free superset sentence missing")
    ok("the read constants of rows 17–24 and 29 are [judgement]" in TEXT, "row 29 judgement caveat missing")
    ok("judgement-level constants of rows 17–24 and 29 exceeds `2^4140`, or `K_M > 2^4123`" in TEXT, "equality caveat missing")
    ok("equality unless a judgement-level constant of rows 19–24 and 29 is larger, or `K_M > 2^4123`" in TEXT,
       "Theorem M2-C equality caveat missing")
    out.append("R(39) = 79.5120, R(46) = 80.9410, C_LO(39) = 6.825e14, budget(39) = 0.8279")
    return "; ".join(out)


# ---------------------------------------------------------------- [W]
def bitlen(x):
    return int(x).bit_length()


def ceil_sqrt(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def tau_W(L):
    m1 = 7 * bitlen(384 * L * L)
    M = 2 * L * m1
    ell = -((-7 * bitlen(192 * M * M)) // 10)
    # least D >= 1 with D^2 >= 2 ell (sigma2 L + D/3), sigma2 = 7859/90000
    # <=> 270000 D^2 - 180000 ell D - 2*3*7859*ell*L*... scaled exactly:
    # D^2 >= 2 ell (7859 L/90000 + D/3)  <=>  90000*3 D^2 >= 2 ell (3*7859 L + 90000 D)
    def good(D):
        return 270000 * D * D >= 2 * ell * (3 * 7859 * L + 90000 * D)
    a2, b1, c0 = 270000, 180000 * ell, 2 * 3 * 7859 * ell * L
    D = max(1, (b1 + math.isqrt(b1 * b1 + 4 * a2 * c0)) // (2 * a2) - 2)
    while D > 1 and good(D - 1):
        D -= 1
    while not good(D):
        D += 1
    return -((-450 * D) // 196)


def tau0_float(L):
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)


def a_sep(L):
    b = (L - 1).bit_length()  # ceil(log2 L) for L >= 2
    return ceil_sqrt(16 * L * b)


def block_W(mut):
    for L, v in ((400, 131), (1000, 200), (4000, 389), (10 ** 4, 623), (10 ** 6, 6615)):
        ok(tau_W(L) == v, "tau_W(%d) = %d" % (L, v))
    worst = 0
    for L in range(400, 200001):
        t = tau_W(L)
        a = a_sep(L)
        ok(5 * a >= t, "5a >= tau_W at L = %d" % L)
        if mut:
            ok(5 * t <= L - 5, "mutated: tau_W <= L/5 - 1")
        ok(5 * t <= 2 * L - 5, "tau_W <= 2L/5 - 1 at L = %d" % L)
        worst = max(worst, t / (5 * a))
    # tail on a grid, exact, to 1e60
    L = 200001
    while L < 10 ** 60:
        t = tau_W(L)
        ok(5 * a_sep(L) >= t, "grid 5a >= tau_W at %d" % L)
        lg = math.log2(L)
        ok(bitlen(384 * L * L) <= 3 * lg, "bitlen bound")
        m1 = 7 * bitlen(384 * L * L)
        ok(2 * L * m1 <= L * L, "M <= L^2")
        bound = (225 / 98) * ((8 / 3) * lg + 0.8359 * math.sqrt(L * lg) + 1) + 1
        ok(t <= bound + 1e-9 * bound and bound < 2 * math.sqrt(L * lg), "tail bound at %d" % L)
        L = L * 3 + 7
    ok(math.sqrt(8 * 7859 / 90000) <= 0.8359 and 8 * 7859 / 90000 <= 0.69858, "8 sigma2")
    ok((225 / 98) * 0.8359 <= 1.920, "constant 1.920")
    ok((225 / 98) * 8 / 3 <= 6.123 and (225 / 98) + 1 <= 3.296, "tail constants")
    v = 1.920 + (6.123 * math.log2(2e5) + 3.296) / math.sqrt(2e5 * math.log2(2e5))
    ok(v < 2 and abs(v - 1.920 - 0.059) < 0.01, "tail value at 2e5")
    # (ii) 5a >= tau_0, with margin
    for L in range(2, 200001):
        ok(5 * a_sep(L) >= 2 * tau0_float(L), "5a >= 2 tau_0 at %d" % L)
    ok(math.sqrt(4 / 0.4355) <= 3.031 and 4 / 1.255 <= 3.188 and 20 / math.sqrt(math.log(2)) >= 24.02, "RET-A(ii) constants")
    ok("(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)" in TEXT, "RET-A(ii) repaired bound missing")
    ok("5.6 sqrt(L ln L)" not in TEXT, "false 5.6 sqrt bound present")
    # (iii) A_1 = 47 >= 16 gives 24 a_h' >= 5 a_h
    for h in range(2, 5000):
        b = (h - 1).bit_length()
        ok(24 * ceil_sqrt(47 * h * b) >= 5 * ceil_sqrt(16 * h * b), "BALC_1 in (A)")
    return "5a >= tau_W on [400, 2e5] (max tau_W/5a = %.4f) and on a grid to 1e60" % worst


# ---------------------------------------------------------------- [D]
def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def smallest_period(w):
    """Smallest p >= 1 with w[i] = w[i + p] for all i (n minus the longest border)."""
    n = len(w)
    pi = [0] * n
    for i in range(1, n):
        j = pi[i - 1]
        while j and w[i] != w[j]:
            j = pi[j - 1]
        if w[i] == w[j]:
            j += 1
        pi[i] = j
    return n - pi[-1] if n else 0


def least_rotation(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def cyc(S, x, n):
    h = len(S)
    x %= h
    if x + n <= h:
        return S[x:x + n]
    return (S + S * (n // h + 1))[x:x + n]


def rm_clauses(S, L, disable_r3m=False):
    """Return dict of the XREP-RM clauses for S (h > L) at read length L."""
    h = len(S)
    lam = L - 1
    tau = (L - 1 - L // 2) // 2
    kS = min(klog(h), L // 2)
    SS = S * (L // h + 3)
    Fw = [SS[x:x + lam] for x in range(h)]
    Wc = Counter(SS[x:x + L] for x in range(h))
    Fc = Counter(Fw)
    sub = Counter()
    for j in range(1, kS + 1):
        for x in range(h):
            sub[SS[x:x + j]] += 1
    run = {}
    classes = set()
    for w in set(Fw):
        p = smallest_period(w)
        if p <= tau:
            P = least_rotation(w[:p])
            run[w] = P
            classes.add(P)
    J = len(classes)
    R1 = all(any(sub[w[i:i + j]] == Fc[w] for j in range(1, kS + 1) for i in range(0, lam - j + 1))
             for w in Fc if w not in run)
    R2 = all(Fc[w] <= 4 for w in Fc if w not in run)
    # maximal matches of each class, medium and shadowed
    R3M = True
    for P in (() if disable_r3m else classes):
        p = len(P)
        for phi in range(p):
            for s in range(h):
                if S[s] != P[phi] or S[(s - 1) % h] == P[(phi - 1) % p]:
                    continue
                r = 0
                while r < h and S[(s + r) % h] == P[(phi + r) % p]:
                    r += 1
                if kS <= r <= lam - 1:
                    e = s + r
                    psi = (phi + r) % p
                    if all(S[(e - lam + i) % h] == P[(psi - lam + i) % p] for i in range(kS)):
                        R3M = False
    def periodic(w, P):
        return any(all(w[i] == P[(ph + i) % len(P)] for i in range(len(w))) for ph in range(len(P)))
    noncycle = [c for w, c in Wc.items() if not any(periodic(w, P) for P in classes)]
    g = 0
    for c in noncycle:
        g = math.gcd(g, c)
    R5 = (J == 0) or g == 1
    letters_in_runs = set("".join(classes))
    Lstar = any(a in S and a not in letters_in_runs for a in "ACGT")
    return dict(J=J, R1=R1, R2=R2, R3M=R3M, R5=R5, Lstar=Lstar, kS=kS)


def block_D(mut):
    n = 0
    cases = [(L, h) for L in range(12, 41) for h in range(L + 1, 3 * L + 1, 3)]
    cases += [(400, 401), (400, 799), (400, 1600)]
    for L, h in cases:
        S = "A" * (h - 1) + "C"
        c = rm_clauses(S, L)
        ok(c["J"] == 1, "J for a^(h-1)c, L=%d h=%d" % (L, h))
        ok(c["R1"] and c["R2"] and c["R3M"] and c["R5"] and c["Lstar"], "clauses fail at L=%d h=%d: %s" % (L, h, c))
        n += 1
    # the (R3M) check has teeth: a small SHADOW analogue (long run, C, medium
    # run whose end lies one read after a stretch of the long run) fails it
    import random
    rng = random.Random(50654)
    tail = "".join(rng.choice("CGT") if i % 3 else rng.choice("ACGT") for i in range(150))
    L = 100
    S = "A" * 101 + "C" + "A" * 50 + "G" + tail
    c = rm_clauses(S, L, disable_r3m=mut)
    ok(c["J"] >= 1 and c["R3M"] is False, "shadow analogue does not fail (R3M): %s" % c)
    return "%d one-defect words satisfy (R1),(R2),(R3M),(R5),(L*) with J = 1; the shadow analogue fails (R3M)" % n


# ---------------------------------------------------------------- [C]
def kr_holds(S, L, k):
    h = len(S)
    SS = S * 3
    cnt = Counter()
    for j in range(1, k + 1):
        for x in range(h):
            cnt[SS[x:x + j]] += 1
    jmin = []
    for y in range(h):
        jj = None
        for j in range(1, k + 1):
            if cnt[SS[y:y + j]] == 1:
                jj = j
                break
        jmin.append(jj)
    for x in range(h):
        good = False
        for t in range(1, L):
            jj = jmin[(x + t) % h]
            if jj is not None and t + jj <= L:
                good = True
                break
        if not good:
            return False
    return True


def block_C(mut):
    triples = 0
    kr_true = 0
    for h in range(3, 11):
        for v in range(2 ** h):
            S = format(v, "0%db" % h).replace("0", "A").replace("1", "C")
            SS = S * 3
            for L in range(2, h):
                lam = L - 1
                F = [SS[x:x + lam] for x in range(h)]
                w1 = len(set(F)) == h
                for k in range(1, L):
                    triples += 1
                    if kr_holds(S, L, k):
                        kr_true += 1
                        ok(w1, "KR1 fails: %s L=%d k=%d" % (S, L, k))
                        cnt = Counter(SS[x:x + j] for j in range(1, k + 1) for x in range(h))
                        ok(all(any(cnt[f[i:i + j]] == 1 for j in range(1, k + 1) for i in range(lam - j + 1)) for f in F),
                           "XR2 core fails: %s" % S)
    # Proposition GP-LM
    for L in list(range(5, 41)) + [400]:
        S = "A" * (L - 2) + ("C" if not mut else "C") + "A" * (L - 2) + ("G" if not mut else "C")
        h = len(S)
        k = max(1, min(klog(h), L // 2))
        ok(kr_holds(S, L, k), "GP-LM (KR) at L = %d" % L)
    return "%d (word, L, cap) triples, %d with (KR); S_GP has (KR) at L = 5..40, 400" % (triples, kr_true)


# ---------------------------------------------------------------- [H]
def euler_words(S, k=9):
    h = len(S)
    SS = S * 3
    edges = Counter(SS[x:x + k] for x in range(h))
    out = {}
    for e, c in edges.items():
        out.setdefault(e[:-1], []).append(e)
    start = SS[0:k - 1]
    words = set()
    rem = dict(edges)
    total = h
    path = []

    def dfs(v, used):
        if len(words) > 50:
            return
        if used == total:
            if v == start:
                w = "".join(e[0] for e in path)
                words.add(least_rotation(w))
            return
        for e in out.get(v, []):
            if rem[e] > 0:
                rem[e] -= 1
                path.append(e)
                dfs(e[1:], used + 1)
                path.pop()
                rem[e] += 1

    sys.setrecursionlimit(10000)
    dfs(start, 0)
    return words


def det_frac(M):
    M = [[Fr(x) for x in row] for row in M]
    n = len(M)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c]:
                f = M[r][c] / M[c][c]
                for j in range(c, n):
                    M[r][j] -= f * M[c][j]
    return d


def best_phi_k(S, k):
    """Exact BEST count T_w prod(outdeg-1)! / prod mult! of G_k(S)."""
    h = len(S)
    T = S + S[:k]
    edges = Counter(T[x:x + k] for x in range(h))
    verts = sorted({e[:-1] for e in edges} | {e[1:] for e in edges})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    outdeg = [0] * n
    Lap = [[0] * n for _ in range(n)]
    for e, m in edges.items():
        u, v = idx[e[:-1]], idx[e[1:]]
        outdeg[u] += m
        if u != v:
            Lap[u][u] += m
            Lap[u][v] -= m
    root = idx[T[:k - 1]]
    minor = [[Lap[i][j] for j in range(n) if j != root] for i in range(n) if i != root]
    Tw = det_frac(minor) if minor else Fr(1)
    nums = sorted((d - 1 for d in outdeg), reverse=True)
    dens = sorted(edges.values(), reverse=True)
    while len(nums) < len(dens):
        nums.append(0)
    while len(dens) < len(nums):
        dens.append(0)
    ratio = Fr(1)
    for a, b in zip(nums, dens):
        if a >= b:
            p = 1
            for j in range(b + 1, a + 1):
                p *= j
            ratio *= p
        else:
            p = 1
            for j in range(a + 1, b + 1):
                p *= j
            ratio /= p
    return Tw * ratio


def block_H(mut):
    n = 0
    for L in range(18, 31):
        for x in range(9, L - 8):
            S = "A" * x + "C" * (L - x)
            ws = euler_words(S)
            ok(ws == {least_rotation(S)}, "two-run word not 9-mer rigid: L=%d x=%d" % (L, x))
            n += 1
    if mut:
        ok(len(euler_words("A" * 10 + "C" * 10)) >= 2, "mutated: two-run non-rigid")
    # spread two-defect analogue: not 9-mer rigid
    S = "C" + "A" * 11 + "C" + "A" * 17
    ok(len(euler_words(S)) >= 2, "spread analogue is rigid")
    # 16-spectrum identity by enumeration at small L
    def spec(S, k):
        SS = S * 3
        return Counter(SS[x:x + k] for x in range(len(S)))
    def gaps_word(gs):
        return "".join("C" + "A" * (g - 1) for g in gs)
    for gs1, gs2 in (([60, 140], [61, 139]), ([40, 70, 90], [41, 69, 90]), ([30, 30, 50], [31, 29, 50])):
        A1, A2 = gaps_word(gs1), gaps_word(gs2)
        ok(len(A1) == len(A2) and spec(A1, 16) == spec(A2, 16), "16-spectra differ")
        ok(sorted(gs1) != sorted(gs2), "gap multisets equal")
    # SPREAD2 at L = 262147
    L = 262147
    ok(all(L % p for p in range(2, math.isqrt(L) + 1)), "262147 prime")
    ok(L > 4 ** 9, "L > 4^9")
    ok(klog(L) == 55 and klog(400) == 26, "klog values")
    ok(tau0_float(L) == 2901, "tau_0(262147)")
    taus = math.ceil((math.log(2.5 * L) + math.log(8.7 * L)) / 1.255)
    ok(taus == 23, "tau_*(262147)")
    dfm = lambda X: next(d for d in range(1, 100) if 16 * X * d <= 57 ** d)
    ok([dfm(400), dfm(262147), dfm(10 ** 6), dfm(10 ** 12)] == [3, 5, 5, 9], "d_FM values")
    fmax = max(f for f in range(2, L) if 2 * f < 2901 and f * (math.ceil(math.log(L)) + 2) * 10 < 9 * L and 55 * f <= L)
    ok(fmax == 1450, "f bound 1450 (got %d)" % fmax)
    # BEST count of G_16 for every spread word: Phi_16 = prod_{j=1}^{f-1}(L - 16f + j)/f!
    def spread_formula(f, Lx):
        M = Lx - 16 * f
        num = 1
        for j in range(1, f):
            num *= M + j
        return Fr(num, math.factorial(f))
    for f, Lx in ((2, 400), (3, 400), (5, 400), (17, 400)):
        gaps = [16] * (f - 1) + [Lx - 16 * (f - 1)]
        Sx = "".join("C" + "A" * (g - 1) for g in gaps)
        ok(best_phi_k(Sx, 16) == spread_formula(f, Lx), "BEST Phi_16 formula at f = %d" % f)
    fact = 1
    for f in range(2, 1451):
        fact *= f
        M = L - 16 * f
        num = 1
        for j in range(1, f):
            num *= M + j
        ok(num >= 2 * fact, "Phi_16 >= 2 at L = 262147, f = %d" % f)
    ok("and `a^k` occurs `L - fk >= 2` times" in TEXT, "SPREAD a^k count sentence missing")
    ok("its members use three letters" in TEXT, "SPREAD H_ACAG^bal proof sentence missing")
    x1 = 131000
    S1 = "C" + "A" * (x1 - 1) + "C" + "A" * (L - x1 - 1)
    S2 = "C" + "A" * x1 + "C" + "A" * (L - x1 - 2)
    ok(len(S1) == L == len(S2), "SPREAD2 length")
    ok(spec(S1, 16) == spec(S2, 16), "SPREAD2 16-spectrum")
    ok(sorted([x1, L - x1]) != sorted([x1 + 1, L - x1 - 1]), "SPREAD2 gap multisets")
    c55 = spec(S1, 55)
    once = [w for w, c in c55.items() if c == 1]
    if mut:
        once = once + ["X"]
    ok(not once, "SPREAD2 has a once-occurring 55-window")
    ok(sum(1 for i in range(L) if S1[i] != S1[(i + 1) % L]) == 4, "D(S,1) = 4")
    # H_V count: positions starting ceil(ln L)+1 letters A
    m = math.ceil(math.log(L)) + 1
    SS = S1 + S1[:m]
    cntA = sum(1 for x in range(L) if "C" not in SS[x:x + m])
    ok(cntA > L / 10, "H_V (H) fails")
    # FMARK Proposition NE members: D(S, 2) = 4 < tau_*(L)
    for Lx in (400, 1000, 10 ** 4):
        k = klog(Lx)
        U = ("CG" * k)[:k]
        S = "A" * (Lx - k) + U
        d2 = sum(1 for i in range(Lx) if S[i] != S[(i + 2) % Lx])
        ts = math.ceil((math.log(2.5 * Lx) + math.log(8.7 * Lx)) / 1.255)
        ok(d2 == 4 and d2 < ts, "NE member D(S,2) at L = %d" % Lx)
    return "%d two-run words rigid; SPREAD2 at L = 262147: no once-occurring 55-window, equal 16-spectra" % n


# ---------------------------------------------------------------- [L]
def block_L(mut):
    links = re.findall(r"\]\(([^)\s]+)\)", TEXT)
    if mut:
        links.append("no-such-note-506.md")
    n = 0
    for target in links:
        if target.startswith(("http://", "https://", "#")):
            continue
        name = target.split("#")[0]
        if name in (NOTE_NAME, SELF_NAME):
            ok((RES / name).is_file() or (HERE / name).is_file(), "self link %s" % name)
        else:
            ok((RES / name).is_file(), "broken link %s" % name)
        n += 1
    # section citations "note.md) §N" / "note.md, §N" / "note.md §N" name existing headings
    secs = set(re.findall(r"([A-Za-z0-9.\-]+-506(?:-review)?\.md)\)?,? §([0-9A-Za-z.]+)", TEXT))
    if mut:
        secs.add(("sepgen-506.md", "99"))
    for name, tok in sorted(secs):
        tok = tok.rstrip(".")
        path = NOTE if name == NOTE_NAME else RES / name
        heads = [ln for ln in path.read_text().splitlines() if ln.startswith("#")]
        pat = re.compile(r"^#+\s+" + re.escape(tok) + r"(?:[.\s:]|$)")
        ok(any(pat.match(h) for h in heads), "section %s §%s not found" % (name, tok))
        n += 1
    for name in (FMARK_NAME, FMARK_REVIEW):
        ok("](%s)" % name in TEXT, "merged FMARK link %s missing" % name)
        ok((RES / name).is_file(), "merged FMARK file %s missing" % name)
    ok("](lean-506-lr-markov-506.md)" not in TEXT, "pending lean-markov note is linked")
    return "%d links and section citations resolve" % n


# ---------------------------------------------------------------- [T]
NAMES = [
    ("short-read-shared-verify-506.md", ["Theorem 2.5", "Theorem 2.6"]),
    ("dense-long-read-sound-506.md", ["Theorem 6.1"]),
    ("x10-decoder-506.md", ["6.1", "R1mult", "SUPERLIN"]),
    ("x10-decoder-half-506.md", ["Theorem I16"]),
    ("x10-t16-506.md", ["Theorem E16", "Proposition 2.1"]),
    ("linear-time-full-read-decoder-506.md", ["Theorem A2", "Definition 1.1"]),
    ("near-periodic-literal-506.md", ["Theorem F", "Theorems F/B"]),
    ("middle-band3-clustering-chernoff-506.md", ["Theorem 2.1", "Definition 1.2"]),
    ("long-read-branches-shared-verify-506.md", ["Theorem 2.1", "Remark", "dmin >= 2L/5 - 1` implies every tier threshold"]),
    ("r2-low-distance-next-506.md", ["Theorem 3.3"]),
    ("x7-q3-506.md", ["Theorem 4.1", "6.1 The union over all finite", "7.6 A residual truth"]),
    ("x7-residual-506.md", ["Theorem 2.4"]),
    ("x7-tail-506.md", ["Theorem 2.4", "Theorem 3.4"]),
    ("x7-multi-506.md", ["Theorem 3.2", "Definition 3.1"]),
    ("bounded-ambiguity-length-certificate-506.md", ["12(Q+1) a_h >= 24 sqrt(32 L b) > 5(sqrt(103 L b)+1)", "A_Q(near-full) = 47"]),
    ("separated-length-certificate-506.md", ["D(S) = min_{1<=s<h} Hamming(S, rot_s S) >= 2k + 5 a_h"]),
    ("almost-constant-proposer-506.md", ["Theorem MR", "Proposition D1-0", "Proposition C1", "{0, d, 2d, 4d}"]),
    ("near-power-proposer-506.md", ["Theorem NP.", "Theorem NP0", "Proposition COP", "Proposition CAP", "L_d"]),
    ("gradual-near-repeat-506.md", ["Theorem SR", "Proposition GP"]),
    ("long-genome-separated-proposer-506.md", ["Theorem LW", "Corollary LW-1", "H_LW(L) ∩ {L < h < 2L} ⊆ H_WS(L)"]),
    ("long-genome-marker-proposer-506.md", ["Theorem LM", "Proposition CT", "Proposition OB", "Proposition R3M", "Witness `O2`"]),
    ("long-exact-repeat-proposer-506.md", ["Lemma XR2", "Theorem XR′", "Theorem XR.", "Theorem CH", "Corollary NR", "Proposition R3X"]),
    ("periodic-run-counts-506.md", ["Proposition CONT", "Theorem RR", "Proposition HI", "HIGH-P"]),
    ("medium-and-dominant-runs-506.md", ["Theorem RM", "Proposition CONT′", "Proposition HI′", "Proposition DOM-COV", "Lemma TB", "Lemma LM", "SHADOW", "SAMECTX", "`BAL`", "`TWO`"]),
    ("near-repeat-bootstrap-506.md", ["Theorem NS.", "Theorem NS0"]),
    ("sepgen-506.md", ["4.1 Theorem"]),
    ("list-completeness-map-506.md", ["Theorem WS", "Proposition D1", "Proposition LO-CP", "Proposition LC-K", "Corollary WS-1"]),
    ("length-ordered-tournament-506.md", ["Theorem LO-P", "Theorem LO-F", "Lemma 1", "Lemma 2", "Proposition 5"]),
    ("uniform-near-twin-contest-506.md", ["Theorem 5", "Theorem G", "Corollary A"]),
    ("near-twin-residual-506.md", ["Theorem R"]),
    ("tournament-bl-logsep-506.md", ["Lemma S", "SEP\\*"]),
    ("subsampled-exact-contest-506.md", ["Corollary CP", "TOUR6_B", "Psi_4"]),
    ("defect-pattern-contest-506.md", ["Corollary CF1"]),
    ("tournament-bgl-506.md", ["Lemma M"]),
    ("m2-plugin-506.md", ["Lemma 1"]),
    ("composition3-promise-506.md", ["X4"]),
    ("lean-506-length-ordered-rule-506.md", ["shortest_unbeaten_eq_truth"]),
    ("sepgen-506-review.md", ["R-SEPG-4"]),
    (FMARK_NAME, ["Theorem FM", "Lemma 1.2", "Proposition OUT", "Proposition OB", "Proposition NE", "Lemma W", "7.6 Odd-length near squares"]),
    (FMARK_REVIEW, ["PASS with repairs R-FM-1..R-FM-7", "R-FM-5"]),
]
CONTENT = [
    ("short-read-shared-verify-506.md", "2^4140", "2^4140"),
    ("dense-long-read-sound-506.md", "2^42", "2^42"),
    ("x10-decoder-506.md", "3x10^12", "3 x 10^12"),
    ("x10-decoder-half-506.md", "10^18", "10^18"),
    ("x10-t16-506.md", "5 x 10^18", "5 x 10^18"),
    ("list-completeness-map-506.md", "1.4 x 10^12", "1.4 x 10^12"),
    ("near-periodic-literal-506.md", r"2.448\times10^{11}", "2.448 x 10^11"),
    ("list-completeness-map-506.md", "3 x 10^8 (C_Q + 1)", "3 x 10^8 (C_Q + 1)"),
    ("long-read-branches-shared-verify-506.md", "215040000", "215040000"),
    ("separated-length-certificate-506.md", "2k + 5 a_h", "2(h - L) + 5 a_h"),
    ("bounded-ambiguity-length-certificate-506.md", "A_Q(near-full) = 47", "A_1 = 47"),
    ("bounded-ambiguity-length-certificate-506.md", "12(Q+1)", "12(Q+1) a_h"),
    ("gap-elimination-markers-506.md", "at most three indexed symbols", "at most 3 points"),
    ("list-completeness-map-506.md", "6 x 10^6", "6 x 10^6"),
    ("r2-low-distance-next-506.md", "c_q = 1.4·10^13", "1.4 x 10^13"),
    ("list-completeness-map-506.md", "c_D1 = 10^6", "10^6"),
    ("monotone-lap-certificate-506.md", "For a sufficiently large fixed integer C=C_Q", "a sufficiently large fixed integer `C = C_Q`"),
    ("x7-q3-506.md", "105000", "105000 C_Q(19)"),
    ("almost-constant-proposer-506.md", "5 x 10^10", "5 x 10^10"),
    ("almost-constant-proposer-506.md", "10^9", "10^9"),
    ("near-power-proposer-506.md", "2.3 x 10^8", "2.3 x 10^8"),
    ("near-power-proposer-506.md", "2.05 x 10^11", "2.05 x 10^11"),
    ("gradual-near-repeat-506.md", "1.6 x 10^9", "1.6 x 10^9"),
    ("long-genome-separated-proposer-506.md", "1.6 x 10^6", "1.6 x 10^6"),
    ("long-genome-separated-proposer-506.md", "6.5 x 10^4", "6.5 x 10^4"),
    ("long-genome-marker-proposer-506.md", "10^10", "10^10"),
    ("medium-and-dominant-runs-506.md", "6 x 10^10", "6 x 10^10"),
    (FMARK_NAME, "1.25 x 10^12", "1.25 x 10^12"),
    (FMARK_REVIEW, "PASS with repairs R-FM-1..R-FM-7", "PASS with repairs R-FM-1..R-FM-7"),
    (FMARK_REVIEW, "R-FM-5", "R-FM-5"),
    ("list-completeness-map-506.md", "R-TC-8", "R-TC-8"),
    ("list-completeness-map-506.md", "X5(2)", "X5(2)"),
    ("list-completeness-map-506.md", "TC §1", "TC §1"),
    ("x10-decoder-506.md", "R1mult", "R1mult"),
]


def block_T(mut):
    n = 0
    names = list(NAMES)
    if mut:
        names.append(("sepgen-506.md", ["Theorem ZZ9"]))
    for f, ns in names:
        text = (RES / f).read_text()
        for nm in ns:
            ok(nm in text, "%s not in %s" % (nm, f))
            n += 1
    for f, src, note in CONTENT:
        ok(src in (RES / f).read_text(), "%r not in %s" % (src, f))
        ok(note in TEXT, "%r not in note (from %s: %r)" % (note, f, src))
    count_ok = (("%d pairs" % n in TEXT)
                 or ("(%d pairs)" % n in TEXT)
                 or ("(%d name/source pairs" % n in TEXT))
    ok(count_ok or mut, "the note's pair count is not %d" % n)
    return "%d name/source pairs (plus %d content checks)" % (n, len(CONTENT))


# ---------------------------------------------------------------- [G]
def gap_blocks():
    blocks = {}
    for kind, gid, body in re.findall(r"^~~~gapmap-(old|new) (G\d+)\n(.*?)\n~~~$", TEXT, re.S | re.M):
        blocks.setdefault(gid, {})[kind] = body
    return blocks


def block_G(mut):
    gm_path = RES / "m2-gap-map-506.md"
    orig = gm_path.read_text()
    blocks = gap_blocks()
    expected_ids = ["G1", "G2"] + ["G%d" % i for i in range(5, 15)]
    ok(sorted(blocks, key=lambda g: int(g[1:])) == expected_ids,
       "gap blocks G1, G2, G5..G14 (got %s)" % sorted(blocks, key=lambda g: int(g[1:])))
    new = orig
    for gid in sorted(blocks, key=lambda g: int(g[1:])):
        b = blocks[gid]
        ok("old" in b and "new" in b, "%s incomplete" % gid)
        ok(orig.count(b["old"]) == 1, "%s old text occurs %d times" % (gid, orig.count(b["old"])))
        ok(new.count(b["old"]) == 1, "%s old text not unique after earlier edits" % gid)
        repl = b["new"]
        if mut and gid == "G5":
            repl = repl.replace("<<**Theorem LO-P.** [proved]>>", "<<**Theorem LO-P.** [proved for every k]>>")
        new = new.replace(b["old"], repl)
    tree = re.findall(r"^\s*- .*\[([^\]]*)\] \((E\d+)\)\s*$", new, re.M)
    ok(len(tree) == 48, "patched tree has %d entries" % len(tree))
    ok(("CONDITIONAL", "E44") in tree and ("PROVED-UNAUDITED", "E30") in tree, "patched tree labels")
    tmp = Path(tempfile.mkdtemp(prefix="gapmap506_"))
    try:
        skip = ("m2-gap-map-506.md", "verify_506_m2_gap_map.py",
                "verify_506_list_completeness_map_audit.py", NOTE_NAME)
        for entry in os.listdir(RES):
            if entry in skip:
                continue
            os.symlink(RES / entry, tmp / entry)
        shutil.copy(RES / "verify_506_m2_gap_map.py", tmp / "verify_506_m2_gap_map.py")
        shutil.copy(RES / "verify_506_list_completeness_map_audit.py",
                    tmp / "verify_506_list_completeness_map_audit.py")
        shutil.copy(NOTE, tmp / NOTE_NAME)
        (tmp / "m2-gap-map-506.md").write_text(new)
        r = subprocess.run([sys.executable, "-I", str(tmp / "verify_506_m2_gap_map.py")],
                           capture_output=True, text=True, timeout=900)
        lines = r.stdout.strip().splitlines()
        ok(r.returncode == 0 and lines[-1] == "OK: 1909 gap-map checks passed",
           "gap-map verifier on the patched copy: %s" % lines[-3:])
        last = lines[-1]
        r2 = subprocess.run([sys.executable, "-I", str(tmp / "verify_506_list_completeness_map_audit.py"),
                             "--repo", str(tmp)], capture_output=True, text=True, timeout=900)
        lines2 = r2.stdout.strip().splitlines()
        ok(r2.returncode == 0 and lines2[-1].startswith("OK:"),
           "merged map audit checker on the patched copy: %s" % lines2[-3:])
        last2 = lines2[-1]
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    return ("%d replacements apply once each; patched gap map: %s; map audit: %s"
            % (len(blocks), last, last2))


BLOCKS = [("F", block_F), ("K", block_K), ("W", block_W), ("D", block_D), ("C", block_C),
          ("H", block_H), ("L", block_L), ("T", block_T), ("G", block_G)]


def main():
    mutate = "--mutate" in sys.argv
    if mutate:
        caught = []
        for name, fn in BLOCKS:
            try:
                fn(True)
                print("MISSED: block [%s] passed under mutation" % name)
            except AssertionError as e:
                caught.append(name)
                print("caught [%s]: %s" % (name, str(e)[:120]))
        print("MUTATION: %d/%d blocks caught" % (len(caught), len(BLOCKS)))
        return 1 if len(caught) == len(BLOCKS) else 2
    summaries = []
    failed = False
    for name, fn in BLOCKS:
        try:
            summaries.append("[%s] %s" % (name, fn(False)))
        except AssertionError as e:
            print("FAIL [%s]: %s" % (name, e))
            failed = True
    if failed:
        return 1
    for s in summaries:
        print(s)
    print("OK: %d checks passed (9 blocks: F K W D C H L T G)" % CHECKS[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
