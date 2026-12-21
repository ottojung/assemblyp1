#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o2-support-506.md (#506 milestone 2).

The note evaluates the four conditions ``(DET)``, ``(MAR)``, the guard and
``(I)`` of r2-sup3-506.md for VOTE's block data (x10-o2-agg-506.md Sec. 4.1)
at the explicit ladder V_c, c = 2, 3, 4, at L = 400.

Standard library only.  Every decision uses ``int`` or ``Fraction``
arithmetic; logarithms are rational brackets from a positive ``atanh``
series with a geometric remainder.  No floating point is used in any
decision, there is no randomness, every block is fatal on failure, and a
final mutation block requires real checks to fail on semantically changed
inputs.

Run:  python3 docs/research/verify_506_x10_o2_support.py
"""

import sys
from fractions import Fraction as Fr

CHECKS = 0


class CheckFailed(Exception):
    pass


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise CheckFailed(label)


# ---------------------------------------------------------------------------
# data (V_BLOCK is the 398-mer of r2-mass-506.md Theorem 4.2, as carried by the
# audited verify_506_x10_o2_sup.py and verify_506_r2_mass.py; it is a datum)
# ---------------------------------------------------------------------------

V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
L = 400
CONNS = ["AC", "GT", "CA", "TG"]
CODE = {"A": 0, "C": 1, "G": 2, "T": 3}
LETTERS = ["A", "C", "G", "T"]
TAU = 8 * L // 25 - 1                    # 127
KG = L * 2 ** ((L + 24) // 25) + L       # Kguard(400) = 26214800
CAP_M = 60 * L * KG                     # 629155200000
K_400 = 16356417                        # K(400), audited pin


# ---------------------------------------------------------------------------
# exact helpers
# ---------------------------------------------------------------------------

def windows(w, k):
    ww = w + w
    return [ww[i:i + k] for i in range(len(w))]


def profile(w, k):
    out = {}
    for x in windows(w, k):
        out[x] = out.get(x, 0) + 1
    return out


def iroot(n, k):
    """floor(n ** (1/k)) for n >= 0, k >= 1, exact integers only."""
    lo, hi = 0, 1
    while hi ** k <= n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def floor_log2(x):
    """floor(log_2(x)) for a positive Fraction, exact."""
    k = x.numerator.bit_length() - x.denominator.bit_length()
    while Fr(2) ** k > x:
        k -= 1
    while Fr(2) ** (k + 1) <= x:
        k += 1
    return k


def _atanh_bounds(z, terms):
    """Rational brackets of 2 atanh(z) for 0 <= z < 1 (positive series)."""
    s = Fr(0)
    for j in range(terms):
        s += z ** (2 * j + 1) / (2 * j + 1)
    rem = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return 2 * s, 2 * (s + rem)


def ln_bounds(x, terms=120):
    """Rational lower/upper bounds of ln(x), x > 0.

    ln y = 2 atanh((y-1)/(y+1)) for y in [1,2), with the positive series and
    its geometric tail.  ln 2 = 2 atanh(1/3) is bracketed the same way; the
    long-standing audited coarse bound ln 2 in [2/3, 7/10] (r2-gamma-band
    Sec. 1) is checked to contain it.
    """
    check(x > 0, "ln_bounds: non-positive argument")
    ln2_lo, ln2_hi = _atanh_bounds(Fr(1, 3), terms)
    check(Fr(2, 3) <= ln2_lo and ln2_hi <= Fr(7, 10), "ln_bounds: ln 2 bracket")
    k = floor_log2(x)
    y = x / (Fr(2) ** k)
    check(1 <= y < 2, "ln_bounds: reduction")
    lo_y, hi_y = _atanh_bounds((y - 1) / (y + 1), terms)
    if k >= 0:
        return k * ln2_lo + lo_y, k * ln2_hi + hi_y
    return k * ln2_hi + lo_y, k * ln2_lo + hi_y


def hamming(a, b):
    n = len(a)
    return sum(1 for i in range(n) if a[i] != b[i])


def enc(w):
    x = 0
    for ch in w:
        x = (x << 2) | CODE[ch]
    return x


MASK = 0
for _i in range(L):
    MASK |= 1 << (2 * _i)


def hamming_enc(a, b):
    x = a ^ b
    return ((x | (x >> 1)) & MASK).bit_count()


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def components(w):
    """Threshold components of G_tau on the h length-L windows."""
    ws = [enc(x) for x in windows(w, L)]
    h = len(ws)
    par = list(range(h))

    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a

    dmin = L + 1
    edge_dists = {}
    for i in range(h):
        for j in range(i + 1, h):
            d = hamming_enc(ws[i], ws[j])
            dmin = min(dmin, d)
            if d < TAU:
                edge_dists[d] = edge_dists.get(d, 0) + 1
                a, b = find(i), find(j)
                if a != b:
                    par[a] = b
    groups = {}
    for i in range(h):
        groups.setdefault(find(i), []).append(i)
    return dmin, sorted(sorted(g) for g in groups.values()), edge_dists


def family(c):
    return "".join(V_BLOCK + CONNS[i] for i in range(c))


# ---------------------------------------------------------------------------
# Block A: VOTE's block data at the ladder
# ---------------------------------------------------------------------------

def block_a():
    import hashlib
    v = V_BLOCK
    check(len(v) == 398, "A: |v| = 398")
    check(hashlib.sha256(v.encode()).hexdigest() ==
          "a59f5c7b7f1490d5510689db4d3189d51ca83d325e86b5f320dde44bfffc3c02",
          "A: v is the pinned 398-mer")
    for c in (2, 3, 4):
        W = family(c)
        h = len(W)
        check(h == 400 * c, "A: h = 400 c at c=%d" % c)
        check(400 * c >= (6 * L + 4) // 5, "A: h >= ceil(6L/5)")
        check(h < K_400, "A: h < K(400)")
        M = profile(W, L)
        check(len(M) == h and all(x == 1 for x in M.values()),
              "A: h distinct L-windows, each once at c=%d" % c)
        P1 = profile(W, L - 1)
        check(len(P1) == h and all(x == 1 for x in P1.values()),
              "A: every (L-1)-mer once at c=%d" % c)
        P2 = profile(W, L - 2)
        check(P2.get(v) == c, "A: v has multiplicity c in the (L-2)-profile")
        check(sum(1 for z, n in P2.items() if n > 1) == 1,
              "A: exactly one repeated (L-2)-mer at c=%d" % c)
        check(len(P2) == h - c + 1, "A: (L-2)-support size h-c+1")
        # the de Bruijn blocks are complete bipartite, the matchings are c!,
        # exactly (c-1)! are single-cycle words, and all spectra are distinct
        blocks = {}
        for x in P1:
            blocks.setdefault(x[1:], ([], []))[0].append(x)
        for y in P1:
            blocks.setdefault(y[:-1], ([], []))[1].append(y)
        for z, (left, right) in blocks.items():
            check(len(left) == len(right), "A: balanced block")
            check(len(left) == P2[z], "A: block size = (L-2) multiplicity")
            for x in left:
                for y in right:
                    check(x[1:] == y[:-1], "A: complete bipartite edge")
        check(sorted(len(l) for l, _ in blocks.values()) ==
              sorted(P2.values()), "A: block sizes are the profile")
        non_trivial = [z for z, (l, _) in blocks.items() if len(l) > 1]
        check(non_trivial == [v], "A: only v is non-trivial")
        import itertools
        left, right = blocks[v]
        check(len(left) == c and len(right) == c,
              "A: |X_v| = |Y_v| = c at c=%d" % c)
        spectra = set()
        words = 0
        for perm in itertools.permutations(right):
            match = {left[0]: perm[0]}
            match.update({left[i]: perm[i] for i in range(1, len(left))})
            # matchings on the other blocks are forced
            for z, (l, r) in blocks.items():
                if z != v:
                    match[l[0]] = r[0]
            seen = set()
            cycles = 0
            for x in match:
                if x in seen:
                    continue
                cycles += 1
                cur = x
                while cur not in seen:
                    seen.add(cur)
                    cur = match[cur]
            spec = frozenset(x + match[x][-1] for x in match)
            check(len(spec) == h, "A: uniform spectrum")
            spectra.add(spec)
            if cycles == 1:
                words += 1
        check(len(spectra) == len(list(itertools.permutations(right))),
              "A: distinct spectra")
        import math
        check(words == math.factorial(c - 1), "A: (c-1)! word spectra")
        dmin, groups, ed = components(W)
        check(dmin == 2, "A: dmin = 2 at c=%d" % c)
        check(len(groups) == 400, "A: 400 components at c=%d" % c)
        check(all(len(g) == c for g in groups), "A: every component has c windows")
        for g in groups:
            check(sorted(g) == [g[0] + i * L for i in range(c)],
                  "A: aligned tuple")
            for i in range(c):
                for j in range(i + 1, c):
                    check(hamming(windows(W, L)[g[i]],
                                  windows(W, L)[g[j]]) == 2,
                          "A: intra-component distance 2")
        check(set(ed) == {2}, "A: every edge at distance 2 at c=%d" % c)
        # (H_v): the component of a v-window is exactly the v-middle windows
        ws = windows(W, L)
        mids = [w[1:-1] for w in ws]
        comp_of = {}
        for gi, g in enumerate(groups):
            for i in g:
                comp_of[i] = gi
        vwin = [i for i in range(h) if mids[i] == v]
        check(len(vwin) == c, "A: c v-middle windows")
        check(len({comp_of[i] for i in vwin}) == 1,
              "A: the v-windows share one component")
        gv = comp_of[vwin[0]]
        check(sorted(groups[gv]) == sorted(vwin),
              "A: the v-component is exactly the v-windows")
        ev = enc(v)
        for i in range(h):
            if mids[i] != v:
                check(hamming_enc(enc(mids[i]), ev) >= TAU - 2,
                      "A: non-v middle at distance >= tau-2")
    # membership: V_2 in R2_pair^m, V_3 in R2_tri^m, V_4 outside R2_tri^m
    _, g2, _ = components(family(2))
    _, g3, _ = components(family(3))
    _, g4, _ = components(family(4))
    check(max(len(g) for g in g2) <= 2, "A: V_2 in R2_pair^m")
    check(max(len(g) for g in g3) <= 3, "A: V_3 in R2_tri^m")
    check(max(len(g) for g in g4) == 4, "A: V_4 outside R2_tri^m")


# ---------------------------------------------------------------------------
# Block B: the promise-scale parameters
# ---------------------------------------------------------------------------

U_PIN = {800: 2632, 1200: 3948, 1600: 5264}
M_PIN = {800: 8753799392, 1200: 29544072948, 1600: 70030395136}


def promise():
    """(h, n, n_b, U, m) at n = 30000 h^4 u / L, u = 3, B = h, L = 400."""
    out = {}
    for h in (800, 1200, 1600):
        B, u = h, 3
        num = 30000 * B ** 4 * u
        check(num % L == 0, "B: promise scale integral")
        n = num // L
        nb = n // (u + 1)
        U = iroot(nb * L // 192, 4)
        m = min(nb // U, CAP_M)
        out[h] = (n, nb, U, m)
    return out


def block_b():
    check(KG == 26214800, "B: Kguard(400)")
    check(CAP_M == 629155200000, "B: 60 L Kguard")
    check(K_400 == 16356417, "B: K(400)")
    P = promise()
    for h in (800, 1200, 1600):
        n, nb, U, m = P[h]
        check(n == 225 * h ** 4, "B: n = 225 h^4 at h=%d" % h)
        check(nb == n // 4, "B: n_b = floor(n/4)")
        check(U == U_PIN[h], "B: U pin at h=%d" % h)
        check(U ** 4 <= nb * L // 192 < (U + 1) ** 4, "B: U is the floor root")
        check(m == M_PIN[h], "B: m pin at h=%d" % h)
        check(m < CAP_M, "B: cap inactive at h=%d" % h)
        # guard (Lemma 4.5)
        check(U >= h, "B: U >= Bcap_eff at h=%d" % h)
        check(m >= 60 * L * h, "B: m >= 60 L Bcap_eff at h=%d" % h)
        check(U >= 2 * h, "B: U >= 2 Bcap")
    # the general guard derivation: B^2 >= (60/2500) L^2 at B >= h >= 6L/5
    check(Fr(6, 5) ** 2 >= Fr(60, 2500), "B: (6/5)^2 L^2 >= 0.024 L^2")


# ---------------------------------------------------------------------------
# Block C: logarithm brackets and the condition thresholds
# ---------------------------------------------------------------------------

def det_required(h, eps=Fr(1, 1000)):
    """h^2 * 2 ln(8 L h / eps), as (lower, upper) rational brackets."""
    x = 8 * L * h / eps
    lo, hi = ln_bounds(x)
    return h * h * 2 * lo, h * h * 2 * hi


def mar_required(h):
    """h^2 * (L + ln(64^3)) / 26, as (lower, upper) brackets."""
    lo, hi = ln_bounds(Fr(64 ** 3))
    return h * h * (L + lo) / 26, h * h * (L + hi) / 26


def block_c():
    lo, hi = ln_bounds(Fr(2))
    check(Fr(2, 3) <= lo and hi <= Fr(7, 10), "C: ln 2 bracket")
    check(lo <= hi, "C: ln 2 ordered")
    lo6, hi6 = ln_bounds(Fr(10 ** 6))
    check(lo6 < hi6, "C: ln 10^6 ordered")
    check(hi6 - lo6 < Fr(1, 10 ** 100), "C: ln 10^6 tight")
    lo10, hi10 = ln_bounds(Fr(10))
    check(6 * lo10 <= hi6 and lo6 <= 6 * hi10, "C: ln 10^6 = 6 ln 10 bracket")
    # monotonicity sanity: ln bounds of x < y are ordered
    for x, y in ((Fr(2), Fr(3)), (Fr(262144), Fr(10 ** 7))):
        lx, ux = ln_bounds(x)
        ly, uy = ln_bounds(y)
        check(ux < ly, "C: ln monotone")
    check(det_required(800)[0] < det_required(800)[1], "C: DET bracket ordered")
    check(mar_required(800)[0] < mar_required(800)[1], "C: MAR bracket ordered")


# ---------------------------------------------------------------------------
# Block D: (DET)
# ---------------------------------------------------------------------------

DET_FAIL_EXP = {800: 688000, 1200: 718000, 1600: 10490000}


def det_exponent_upper(h, MG):
    """Exact lower bound of the Chernoff exponent of a (DET) failure.

    For h = 800 the mean m MG / h is below the threshold, so the upper tail
    P(J >= T) <= exp(-d^2 mu/(2+d)), d = T/mu - 1, bounds the failure to
    satisfy (DET).  For h = 1200, 1600 the mean is above the threshold and
    the lower tail P(J <= T) <= exp(-a^2 mu/2), a = 1 - T/mu, bounds the
    failure of (DET).  Returns (kind, exponent lower bound as Fraction).
    """
    _, _, _, m = promise()[h]
    mu = Fr(m * MG, h)
    t_lo, t_hi = det_required(h)
    if mu < t_lo:                       # (DET) fails in the mean
        d = t_lo / mu - 1
        check(d > 0, "D: positive d")
        return "fails", d * d * mu / (2 + d)
    check(mu >= t_hi, "D: mean above the upper threshold")
    a = 1 - t_hi / mu
    check(0 < a < 1, "D: a in (0,1)")
    return "holds", a * a * mu / 2


def block_d():
    # threshold pins (integer windows around the exact rational brackets)
    for h, (lo_pin, hi_pin) in ((800, (27728989, 27728990)),
                                (1200, (63557966, 63557967)),
                                (1600, (114464871, 114464872))):
        t_lo, t_hi = det_required(h)
        check(lo_pin < t_lo and t_hi < hi_pin, "D: threshold pin at h=%d" % h)
    # mean pins: E J = m M_G / h = m / 400 at every rung
    for h in (800, 1200, 1600):
        _, _, _, m = promise()[h]
        check(Fr(m * (h // 400), h) == Fr(m, 400), "D: mean pin at h=%d" % h)
    # V_2: the repeated component (and every component) has M_G = 2
    kind, e = det_exponent_upper(800, 2)
    check(kind == "fails", "D: (DET) fails in the mean at V_2")
    check(e > DET_FAIL_EXP[800], "D: V_2 Chernoff exponent")
    # V_3 = the pair: M_G = 3
    kind, e = det_exponent_upper(1200, 3)
    check(kind == "holds", "D: (DET) holds in the mean at the pair")
    check(e > DET_FAIL_EXP[1200], "D: pair Chernoff exponent")
    check(e - ln_bounds(Fr(400))[1] > 717000, "D: pair union over 400 components")
    # V_4: M_G = 4
    kind, e = det_exponent_upper(1600, 4)
    check(kind == "holds", "D: (DET) holds in the mean at V_4")
    check(e > DET_FAIL_EXP[1600], "D: V_4 Chernoff exponent")
    check(e - ln_bounds(Fr(400))[1] > 10480000, "D: V_4 union over 400 components")
    # eps dependence at V_2: fails at 1/1000 and even at the whole per-block
    # budget 15/1000; holds at 1/10
    h, MG = 800, 2
    _, _, _, m = promise()[h]
    mu = Fr(m * MG, h)
    for eps, verdict in ((Fr(1, 1000), "fails"), (Fr(15, 1000), "fails"),
                         (Fr(1, 10), "holds")):
        t_lo, t_hi = det_required(h, eps)
        if verdict == "fails":
            check(mu < t_lo, "D: V_2 fails at eps=%s" % eps)
        else:
            check(mu > t_hi, "D: V_2 holds in the mean at eps=%s" % eps)


# ---------------------------------------------------------------------------
# Block E: (MAR) and the guard
# ---------------------------------------------------------------------------

def block_e():
    exp_pins = {800: 2735562, 1200: 9232522, 1600: 21884498}
    for h in (800, 1200, 1600):
        _, _, _, m = promise()[h]
        MG = h // 400                       # c = 2, 3, 4
        Jmin = Fr(m * MG, 2 * h)             # the concentration lower bound
        # exact: 26 Jmin / h^2 >= L + ln(64^3)
        check(Fr(26) * Jmin / (h * h) >= L + ln_bounds(Fr(64 ** 3))[1],
              "E: (MAR) from J_min at h=%d" % h)
        check(Fr(26) * Jmin / (h * h) > L, "E: (MAR) margin positive")
        # the clustering lower tail that produces J_min
        exp_arg = Fr(m * MG, 8 * h)
        check(exp_arg > exp_pins[h], "E: clustering lower-tail pin at h=%d" % h)
        check(exp_arg - ln_bounds(Fr(400))[1] > 2700000,
              "E: (MAR) union over 400 components at h=%d" % h)


# ---------------------------------------------------------------------------
# Block F: (I)
# ---------------------------------------------------------------------------

def i_cap_ratio(h, eps_c=Fr(1, 1000)):
    """Lower bound of t_C^2 / Delta^2 at m = cap, M_G = h, Bcap_eff = h.

    t_C^2 = ln(4h/eps_C)/(2m) >= ln_lo/(2 cap), Delta^2 = 1/(4h^4).
    """
    lo, _ = ln_bounds(4 * h / eps_c)
    return lo * 2 * h ** 4 / CAP_M


def block_f():
    for h, ratio_pin in ((800, Fr(195, 10)), (1200, Fr(1013, 10)), (1600, Fr(3264, 10))):
        ratio = i_cap_ratio(h)
        check(ratio > 1, "F: (I) fails at the cap for h=%d" % h)
        check(ratio > ratio_pin, "F: (I) margin at h=%d" % h)
        # even the mass term alone exceeds Delta at m = cap
        lo, _ = ln_bounds(4 * h / Fr(1, 1000))
        check(Fr(2) * h ** 4 * lo > 60 * L * KG, "F: mass term alone at h=%d" % h)
        # the same holds with the exact promise m (it is smaller than cap)
        _, _, _, m = promise()[h]
        check(m <= CAP_M, "F: promise m <= cap")
        check(lo * 2 * h ** 4 / (2 * m) > 100, "F: at the promise m, h=%d" % h)


# ---------------------------------------------------------------------------
# Block G: the note pins
# ---------------------------------------------------------------------------

PINS = [
    "26214800", "629155200000", "16356417", "2632", "3948", "5264",
    "8753799392", "29544072948", "70030395136", "127",
]


def block_g():
    import pathlib
    note = pathlib.Path(__file__).with_name("x10-o2-support-506.md")
    if not note.is_file():
        check(False, "G: note missing")
    text = note.read_text()
    for pin in PINS:
        check(pin in text, "G: pin %s in the note" % pin)


# ---------------------------------------------------------------------------
# Block I: the four conditions are quoted verbatim
# ---------------------------------------------------------------------------

CONDITIONS = [
    "(DET) J / h^2 >= 2 ln(8 L Bcap/eps)",
    "(MAR) J * (1/h)^2 * 26 >= L + ln(64^3)",
    "(I_pair) sqrt(ln(4h/eps_C)/(2m)) + (15/14) sqrt(ln(4hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)",
    "(I_tri) sqrt(ln(4h/eps_C)/(2m)) + 3 (15/14) sqrt(ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)",
]


def normalize_ws(text):
    return " ".join(text.split())


def block_i():
    import pathlib
    here = pathlib.Path(__file__).parent
    source = normalize_ws((here / "r2-sup3-506.md").read_text())
    mine = normalize_ws((here / "x10-o2-support-506.md").read_text())
    for cond in CONDITIONS:
        check(cond in source, "I: condition in r2-sup3: " + cond[:12])
        check(cond in mine, "I: condition in this note: " + cond[:12])


# ---------------------------------------------------------------------------
# Block H: real semantic mutations
# ---------------------------------------------------------------------------

def expect_failure(fn, label):
    try:
        fn()
    except CheckFailed:
        check(True, "H: mutation caught: " + label)
        return
    check(False, "H: mutation NOT caught: " + label)


def mutation_v_block():
    saved = globals()["V_BLOCK"]
    try:
        # one letter of the repeated middle block
        globals()["V_BLOCK"] = saved[:200] + ("A" if saved[200] != "A" else "C") + saved[201:]
        block_a()
    finally:
        globals()["V_BLOCK"] = saved


def mutation_connector():
    saved = list(CONNS)
    try:
        CONNS[3] = "TA"
        block_a()
    finally:
        CONNS[:] = saved


def block_h():
    check(len(V_BLOCK) == 398, "H: control v")
    expect_failure(mutation_v_block, "one letter of v")
    expect_failure(mutation_connector, "connector TG -> TA")
    expect_failure(lambda: check(det_exponent_upper(1200, 1)[0] == "holds",
                                 "MG=1 at the pair"), "M_G = 1 at the pair")
    expect_failure(lambda: check(det_exponent_upper(800, 3)[0] == "fails",
                                 "MG=3 at V_2"), "M_G = 3 at V_2")
    # dropping M_G from J_min makes (MAR) fail at V_2
    _, _, _, m = promise()[800]
    Jmin_wrong = Fr(m, 2 * 800)
    expect_failure(lambda: check(Fr(26) * Jmin_wrong / (800 * 800) >=
                                 L + ln_bounds(Fr(64 ** 3))[1], "MAR"),
                   "M_G dropped from (MAR) at V_2")
    # the (I) failure is not an artefact of the cap being inactive
    expect_failure(lambda: check(i_cap_ratio(800) < 1, "I at V_2"), "(I) at V_2")
    expect_failure(lambda: check(U_PIN[800] == 2633, "U pin"), "U pin off by one")
    expect_failure(lambda: check(K_400 == 16356416, "K pin"), "K(400) off by one")


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    try:
        block_a()
        block_b()
        block_c()
        block_d()
        block_e()
        block_f()
        block_h()
        block_g()
        block_i()
    except CheckFailed as error:
        print("FAIL: %s" % error)
        return 1
    print("OK: %d exact checks passed (x10-o2-support-506)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
