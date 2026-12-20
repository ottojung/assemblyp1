#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o1-jp-506.md (#506, O1).

Written from the definitions for the audit; no code is shared with the packet
verifier verify_506_x10_o1_jp.py.  Standard library only: exact integers and
``fractions.Fraction``, no floating point in any decision.

What it checks (all independently re-derived):
  [A] the inverse-channel kernels from the substitution matrix, the base
      ``V = 3307/3136`` at a matched position, ``V < alpha^2`` and the
      pointwise bound ``|G_2| <= V``;
  [B] the support-sum mean/covariance formula against a direct read-law
      enumeration, the base bound ``Var <= V^{span+1}``, and the
      shared-position count ``<= r`` (the repaired Corollary 2.3 argument;
      the union-of-intervals count is exhibited false);
  [C] the product-weight kernels (closed form against the double sum), the
      product-weight moments against enumeration, and the chain affinity;
  [D] the chain rational form on the *actual* word chain ``C^{m0+k} W``,
      the linear derivative numerator, the exact maximum, the pinned value,
      the triangle comparison, and Theorem 4.2 on random exact instances
      (``--wide`` enlarges the sample);
  [E] the ``L = 400`` constants: the three threshold radii, the vertex
      numerator ``533``, ``Var_{L-1} > 10^11 V^{L-1}`` and ``alpha^2/V``;
  [F] the cost inequalities, the false "``O(r)`` bits is ``O(1)`` words"
      step at ``n = L^3``, and the ``R3`` bound ``L <= 7 log_2 n``;
  [G] semantic mutations of the packet verifier (including statement-level
      ones), run on copies; the unmutated copy must print the pinned totals.

It checks no analytical proof and no document text; the finite statements are
complete only for the scanned bounds.
"""

from fractions import Fraction
from itertools import product
import os
import random
import subprocess
import sys
import tempfile

LETTERS = "ACGT"
ALPHA = Fraction(59, 56)
GAMMA = Fraction(-1, 56)
BASE = Fraction(3307, 3136)
C_PRIME = 1252698796
HOME_L = 400

CHECKS = 0
PINS = 0


def ok(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + name)


def pin(got, want, name):
    global PINS
    PINS += 1
    ok(got == want, "%s: %r != pinned %r" % (name, got, want))


# --------------------------------------------------------------- kernels
def subst(x, y):
    return Fraction(19, 20) if x == y else Fraction(1, 60)


def inv(a, y):
    return ALPHA if a == y else GAMMA


def k1(x, a):
    return Fraction(1) if x == a else Fraction(0)


def k2(x, a, b):
    return sum(subst(x, y) * inv(a, y) * inv(b, y) for y in LETTERS)


def k2_closed(x, a, b):
    """The displayed case formula, written independently of k2."""
    if a == b:
        return BASE if x == a else Fraction(59, 3136)
    return Fraction(-57, 3136) if x in (a, b) else Fraction(-1, 3136)


def block_kernels():
    pin(BASE, Fraction(19, 20) * ALPHA ** 2 + Fraction(1, 20) * GAMMA ** 2,
        "[A] V = E[M^2 | match]")
    pin(ALPHA ** 2, Fraction(3481, 3136), "[A] alpha^2")
    pin(ALPHA ** 2 - BASE, Fraction(174, 3136), "[A] alpha^2 - V")
    pin(ALPHA ** 2 / BASE, Fraction(3481, 3307), "[A] alpha^2/V")
    ok(BASE < ALPHA ** 2, "[A] V < alpha^2")
    for x in LETTERS:
        for a in LETTERS:
            pin(k1(x, a), Fraction(1) if x == a else Fraction(0),
                "[A] G1(%s;%s)" % (x, a))
            for b in LETTERS:
                pin(k2(x, a, b), k2_closed(x, a, b),
                    "[A] G2(%s;%s,%s)" % (x, a, b))
                ok(abs(k2(x, a, b)) <= BASE, "[A] |G2| <= V")


# ------------------------------------------------------- window machinery
def windows(word, length):
    h = len(word)
    return ["".join(word[(s + t) % h] for t in range(length)) for s in range(h)]


def window_multiset(word, length):
    out = {}
    for w in windows(word, length):
        out[w] = out.get(w, 0) + 1
    return out


def read_law(word, length):
    """(probability, read) over the uniform-start noisy read law."""
    h = len(word)
    for start in range(h):
        for letters in product(LETTERS, repeat=length):
            pr = Fraction(1, h)
            for t, y in enumerate(letters):
                pr *= subst(word[(start + t) % h], y)
            yield pr, "".join(letters)


def merge_requirements(offsets, j, jp):
    req = {}
    for i, o in enumerate(offsets):
        req.setdefault(j + o, []).append(i)
    for i, o in enumerate(offsets):
        req.setdefault(jp + o, []).append(i)
    return {t: tuple(v) for t, v in req.items()}


def support_term(counts, req, vecs):
    total = Fraction(0)
    for w, mult in counts.items():
        term = Fraction(1)
        for t, items in req.items():
            if len(items) == 1:
                term *= vecs[items[0]][w[t]]
            else:
                i, i2 = items
                term *= sum(vecs[i][a] * vecs[i2][b] * k2(w[t], a, b)
                            for a in LETTERS for b in LETTERS)
        total += mult * term
    return total


def wstat(read, offsets, vecs):
    span = offsets[-1]
    q = len(read) - span
    acc = Fraction(0)
    for j in range(q):
        term = Fraction(1)
        for i, o in enumerate(offsets):
            term *= sum(vecs[i][a] * inv(a, read[j + o]) for a in LETTERS)
        acc += term
    return acc / q


def brute_moments(word, length, offsets, vecs):
    mean = Fraction(0)
    second = Fraction(0)
    for pr, read in read_law(word, length):
        z = wstat(read, offsets, vecs)
        mean += pr * z
        second += pr * z * z
    return mean, second - mean * mean


def formula_moments(word, length, offsets, vecs):
    h = len(word)
    counts = window_multiset(word, length)
    q = length - offsets[-1]
    fmean = sum(mult * _prod([vecs[i][w[o]] for i, o in enumerate(offsets)])
                for w, mult in counts.items())
    mean = fmean / h
    acc = Fraction(0)
    for j in range(q):
        for jp in range(q):
            acc += support_term(counts, merge_requirements(offsets, j, jp), vecs)
    return mean, acc / (h * q * q) - mean * mean


def _prod(items):
    out = Fraction(1)
    for item in items:
        out *= item
    return out


def delta(letter):
    return {a: Fraction(1) if a == letter else Fraction(0) for a in LETTERS}


# --------------------------------------------------------------- block B
SMALL_CASES = [
    ("CAG", 3, (0, 1), "AC"),
    ("CAG", 3, (0, 2), "CG"),
    ("ATTT", 3, (0, 2), "AT"),
    ("TCATA", 3, (0, 2), "TA"),
    ("AGAA", 4, (0, 2), "AA"),
    ("AGAA", 4, (0, 1, 3), "AGA"),
    ("AATCT", 4, (0, 1, 3), "AAC"),
    ("CCTGATA", 4, (0, 1, 3), "CGG"),
]


def block_pattern_moments():
    for word, length, offsets, letters in SMALL_CASES:
        vecs = [delta(a) for a in letters]
        pin(brute_moments(word, length, offsets, vecs),
            formula_moments(word, length, offsets, vecs),
            "[B] moments %s %s %s" % (word, offsets, letters))
    # pinned exact variance, first instance
    pin(formula_moments("CAG", 3, (0, 1), [delta("A"), delta("C")])[1],
        Fraction(390571, 59006976), "[B] Var CAG (0,1) AC")
    # the support sum really is the x-sum at a pinned instance
    counts = window_multiset("CAG", 3)
    direct = sum(k1("CAG"[(x + 0) % 3], "C") * k1("CAG"[(x + 2) % 3], "G")
                 for x in range(3))
    pin(support_term(counts, {0: (0,), 2: (1,)}, [delta("C"), delta("G")]),
        direct, "[B] support sum = direct sum")
    # the base bound on random small instances (statement of Corollary 2.3)
    rng = random.Random(20261220)
    for _ in range(30):
        length = rng.randint(2, 4)
        h = rng.randint(length, 6)
        word = "".join(rng.choice(LETTERS) for _ in range(h))
        r = rng.randint(1, min(3, length))
        offsets = tuple(sorted(rng.sample(range(length), r)))
        letters = "".join(rng.choice(LETTERS) for _ in range(r))
        vecs = [delta(a) for a in letters]
        _, var = brute_moments(word, length, offsets, vecs)
        span = offsets[-1]
        ok(var <= BASE ** (span + 1), "[B] Var <= V^{span+1}")
        # and the tighter repaired count: V^r
        ok(var <= BASE ** r, "[B] Var <= V^r")
        # shared-position count <= r for every placement pair
        for j in range(length - span):
            for jp in range(length - span):
                shared = len({j + o for o in offsets} & {jp + o for o in offsets})
                ok(shared <= r, "[B] shared <= r")
    # the union-of-intervals sentence is false
    union = set(range(0, 3)) | set(range(5, 8))
    ok(len(union) == 6 and 6 > 3, "[B] union counterexample (span+1 = 3)")


# --------------------------------------------------------------- block C
def block_product_weights():
    offsets = (0, 1, 3)
    length = 4
    vecs = [
        {"A": Fraction(1, 2), "C": Fraction(1, 4), "G": Fraction(1, 8), "T": Fraction(1, 8)},
        {"A": Fraction(1, 3), "C": Fraction(1, 3), "G": Fraction(1, 6), "T": Fraction(1, 6)},
        {"A": Fraction(1, 5), "C": Fraction(2, 5), "G": Fraction(1, 5), "T": Fraction(1, 5)},
    ]
    for x in LETTERS:
        for i in range(3):
            for i2 in range(3):
                vi, vj = vecs[i], vecs[i2]
                ai = sum(vi.values())
                aj = sum(vj.values())
                qij = sum(vi[a] * vj[a] for a in LETTERS)
                direct = sum(vi[a] * vj[b] * k2(x, a, b)
                             for a in LETTERS for b in LETTERS)
                pin(g2v_closed(x, vi, vj, ai, aj, qij), direct,
                    "[C] G2v closed %s %d %d" % (x, i, i2))
    for word in ("AGAA", "CCTGATA"):
        pin(brute_moments(word, length, offsets, vecs),
            formula_moments(word, length, offsets, vecs),
            "[C] v-moments %s" % word)
    # affinity on actual words C^{m0+k} W
    cyc, tail = "AAC", "AG"
    p = len(cyc)
    h0 = 8
    m0 = (h0 - len(tail)) // p
    pin(len(cyc * m0 + tail), h0, "[C] Hm realisation")
    fc = fvec(cyc, offsets, vecs)
    base_val = fvec(cyc * m0 + tail, offsets, vecs)
    for k in range(4):
        word = cyc * (m0 + k) + tail
        pin(fvec(word, offsets, vecs) - base_val, k * fc,
            "[C] affinity k=%d" % k)


def fvec(word, offsets, vecs):
    h = len(word)
    return sum(_prod([vecs[i][word[(s + o) % h]] for i, o in enumerate(offsets)])
               for s in range(h))


def g2v_closed(x, vi, vj, ai, aj, qij):
    """sum_{a,b} vi(a) vj(b) G2(x;a,b), grouped by the four kernel values."""
    vx, wx = vi[x], vj[x]
    return (BASE * vx * wx
            + Fraction(59, 3136) * (qij - vx * wx)
            - Fraction(57, 3136) * (vx * (aj - wx) + wx * (ai - vx))
            - Fraction(1, 3136) * ((ai - vx) * (aj - wx) - (qij - vx * wx)))


# --------------------------------------------------------------- block D
def chain_form(k, hm, lap, aa, bb, a0, b0):
    return ((aa + k * bb) / (hm + k * lap)
            - (a0 + k * b0) ** 2 / (hm + k * lap) ** 2)


def candidate_max(hm, lap, kmax, aa, bb, a0, b0):
    n2 = bb * lap - b0 * b0
    n1 = aa * lap + bb * hm - 2 * a0 * b0
    n0 = aa * hm - a0 * a0
    cands = {0, kmax}
    q2 = 2 * n2 * hm - lap * n1
    q1 = n1 * hm - 2 * lap * n0
    if q2 != 0:
        root = Fraction(-q1, q2)
        for kk in (root.numerator // root.denominator,
                   -((-root.numerator) // root.denominator)):
            if 0 <= kk <= kmax:
                cands.add(kk)
    return max(chain_form(k, hm, lap, aa, bb, a0, b0) for k in cands)


def block_chain():
    cyc, tail = "AAC", "A"
    p = len(cyc)
    m0 = 2
    hm = m0 * p + len(tail)
    length = 5
    offsets = (0, 1, 3)
    vecs = [delta("A"), delta("C"), delta("A")]
    kmax = 8
    a0 = fvec(cyc * m0 + tail, offsets, vecs)
    b0 = fvec(cyc, offsets, vecs)
    ok(b0 > 0, "[D] varying cycle contributes")
    variances = []
    for k in range(kmax + 1):
        word = cyc * (m0 + k) + tail
        _, var = formula_moments(word, length, offsets, vecs)
        variances.append(var)
        ok(var > 0, "[D] variance positive at k=%d" % k)
    # solve A, B from k = 0, 1 (independent of the packet's solve)
    aa = (variances[0] + a0 * a0 / Fraction(hm * hm)) * hm
    bb = (variances[1] + (a0 + b0) ** 2 / Fraction((hm + p) ** 2)) * (hm + p) - aa
    for k in range(kmax + 1):
        pin(variances[k], chain_form(k, hm, p, aa, bb, a0, b0),
            "[D] rational form k=%d" % k)
    best = max(variances)
    pin(best, Fraction(133155536643, 1542048972800), "[D] chain maximum")
    pin(variances.index(best), 1, "[D] interior maximizer")
    pin(candidate_max(hm, p, kmax, aa, bb, a0, b0), best,
        "[D] candidate set attains the maximum")
    triangle = Fraction(9, 2) * ALPHA ** 6 + Fraction(1, 4)
    pin(triangle, Fraction(395045292497, 61681958912), "[D] triangle r=3 q=2")
    ok(best < triangle, "[D] chain maximum < triangle")
    ratio = triangle / best
    ok(74 < ratio < 75, "[D] ratio about 74")
    # the derivative numerator is linear
    n2 = bb * p - b0 * b0
    n1 = aa * p + bb * hm - 2 * a0 * b0
    n0 = aa * hm - a0 * a0
    for k in range(kmax + 1):
        lhs = (2 * n2 * k + n1) * (hm + k * p) - 2 * p * (n2 * k * k + n1 * k + n0)
        rhs = (2 * n2 * hm - p * n1) * k + (n1 * hm - 2 * p * n0)
        pin(lhs, rhs, "[D] linear derivative k=%d" % k)


def block_chain_random(wide):
    rng = random.Random(506)
    trials = 20000 if wide else 2000
    for _ in range(trials):
        hm = rng.randint(2, 40)
        lap = rng.randint(1, 10)
        kmax = rng.randint(1, 30)
        aa = Fraction(rng.randint(-20, 20), rng.randint(1, 8))
        bb = Fraction(rng.randint(-20, 20), rng.randint(1, 8))
        a0 = Fraction(rng.randint(-20, 20), rng.randint(1, 8))
        b0 = Fraction(rng.randint(-20, 20), rng.randint(1, 8))
        grid = max(chain_form(k, hm, lap, aa, bb, a0, b0) for k in range(kmax + 1))
        ok(candidate_max(hm, lap, kmax, aa, bb, a0, b0) == grid,
           "[D] random candidate maximum")
    # degenerate numerator coefficients
    for hm, lap, kmax, aa, bb, a0, b0 in [
            (5, 2, 10, Fraction(3), Fraction(4), Fraction(1), Fraction(2)),
            (5, 2, 10, Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
            (3, 1, 5, Fraction(1), Fraction(2), Fraction(1), Fraction(3))]:
        grid = max(chain_form(k, hm, lap, aa, bb, a0, b0) for k in range(kmax + 1))
        ok(candidate_max(hm, lap, kmax, aa, bb, a0, b0) == grid,
           "[D] degenerate candidate maximum")


# --------------------------------------------------------------- block E
def radius(var):
    r = 1
    while Fraction(560) * var(r) * HOME_L / C_PRIME < 1:
        r += 1
    return r


def block_home_constants():
    alpha2 = ALPHA ** 2
    r_vmax = radius(lambda r: Fraction(r * r) * alpha2 ** r + Fraction(1, 4))
    r_tri = radius(lambda r: Fraction(r * r, 2) * alpha2 ** r + Fraction(1, 4))
    r_base = radius(lambda r: Fraction(r * r, 2) * BASE ** r + Fraction(1, 4))
    pin(r_vmax, 23, "[E] V_rmax radius")
    pin(r_tri, 27, "[E] triangle radius q=2")
    pin(r_base, 39, "[E] base radius q=2")
    for r, fn in ((r_vmax, lambda r: Fraction(r * r) * alpha2 ** r + Fraction(1, 4)),
                  (r_tri, lambda r: Fraction(r * r, 2) * alpha2 ** r + Fraction(1, 4)),
                  (r_base, lambda r: Fraction(r * r, 2) * BASE ** r + Fraction(1, 4))):
        ok(Fraction(560) * fn(r) * HOME_L / C_PRIME >= 1, "[E] radius passes")
        ok(Fraction(560) * fn(r - 1) * HOME_L / C_PRIME < 1, "[E] radius minimal")
    thresh = Fraction(560) * BASE ** (HOME_L - 1) * HOME_L / C_PRIME
    ok(Fraction(532) ** 2 < thresh, "[E] 532 below vertex threshold")
    ok(thresh <= Fraction(533) ** 2, "[E] 533 at vertex threshold")
    ok(Fraction((HOME_L - 1) ** 2, 2) * alpha2 ** (HOME_L - 1) + Fraction(1, 4)
       > 10 ** 11 * BASE ** (HOME_L - 1),
       "[E] vertex triangle variance > 10^11 base")
    ok(BASE ** 2 > alpha2, "[E] the bases cross at degree 2")


# --------------------------------------------------------------- block F
def block_cost():
    length = HOME_L
    u = length
    pats = length
    q = 2
    r = length
    ok(pats * pats * q * q * u * r <= 2 ** 28 * u ** 4, "[F] training budget")
    ok(2 * r * q <= 4 * length, "[F] read budget P=2")
    ok(1 * r * q <= 2 * length, "[F] read budget P=1")
    ok(pats * r * q > 4 * length, "[F] read budget fails P=L")
    # the note's original justification of "O(1) words" fails at n = L^3
    n = length ** 3
    width = (n * length).bit_length()
    pin(width, 35, "[F] word width at L=400, n=L^3")
    pin((length + width - 1) // width, 12, "[F] 400-bit values are 12 words")
    ok((length + width - 1) // width > 1, "[F] L bits is not O(1) words at n=L^3")
    # but on R3 the guard forces L = O(log n): n >= 2^28 L^3 V^{2L}
    for length in list(range(2, 401)) + [1000, 4000]:
        lower = Fraction(2 ** 28 * length ** 3) * BASE ** (2 * length)
        w = 0
        while Fraction(2 ** w) < lower:
            w += 1
        ok(length <= 7 * w, "[F] L <= 7 log2 n at L=%d" % length)


# --------------------------------------------------------------- block G
MUTATIONS = [
    ("V pin 3307->3306", "V = F(3307, 3136)", "V = F(3306, 3136)"),
    ("cross kernel -57->-56", "F(-57, 3136)", "F(-56, 3136)"),
    ("Kmax 8->7", "Kmax = 8", "Kmax = 7"),
    ("A solve Hm->Hm+1", "A = (f0 + a * a / F(Hm * Hm)) * Hm",
     "A = (f0 + a * a / F(Hm * Hm)) * (Hm + 1)"),
    ("endpoints only", "    if q2 != 0:", "    if False:"),
    ("G2v rest sign", "    rest = F(-1, 3136) *", "    rest = F(1, 3136) *"),
    ("Rvmax pin 23->22", "pinned(R_vmax, 23,", "pinned(R_vmax, 22,"),
    ("V^2 > a2 flip", "check(V ** 2 > a2,", "check(V ** 2 < a2,"),
    ("drop block_F", "    block_F()\n", ""),
    ("drop a rejected call",
     '    rejected(lambda: pinned(G2("A", "A", "A"), F(59, 3136), "mutated base"),\n'
     '             "[G] base identity")\n', ""),
    ("root shifted by 3", "        ks = -q1 / q2", "        ks = -q1 / q2 + 3"),
    ("chain maximum one digit",
     "pinned(best, F(133155536643, 1542048972800),",
     "pinned(best, F(133155536644, 1542048972800),"),
    ("mutated-base self-test made true",
     'pinned(G2("A", "A", "A"), F(59, 3136), "mutated base")',
     'pinned(G2("A", "A", "A"), F(3307, 3136), "mutated base")'),
    ("second placement dropped",
     "            for o, a in zip(offsets, letters):\n"
     "                req.setdefault(jp + o, []).append(a)",
     "            for o, a in zip(offsets, letters):\n"
     "                if jp == j:\n"
     "                    req.setdefault(jp + o, []).append(a)"),
]


def block_mutations():
    here = os.path.dirname(os.path.abspath(__file__))
    target = os.path.join(here, "verify_506_x10_o1_jp.py")
    source = open(target, encoding="utf-8").read()
    with tempfile.TemporaryDirectory() as tmp:
        clean = os.path.join(tmp, "clean.py")
        open(clean, "w", encoding="utf-8").write(source)
        run = subprocess.run([sys.executable, clean], capture_output=True,
                             text=True, timeout=300)
        ok(run.returncode == 0 and run.stdout.startswith("OK 281 checks passed"),
           "[G] unmutated packet verifier runs green")
        for name, old, new in MUTATIONS:
            if old not in source:
                ok(False, "[G] mutation anchor missing: " + name)
                continue
            path = os.path.join(tmp, "mut.py")
            open(path, "w", encoding="utf-8").write(source.replace(old, new, 1))
            run = subprocess.run([sys.executable, path], capture_output=True,
                                 text=True, timeout=300)
            ok(run.returncode != 0, "[G] mutation caught: " + name)


# ---------------------------------------------------------------- driver
def main(argv):
    wide = "--wide" in argv
    block_kernels()
    block_pattern_moments()
    block_product_weights()
    block_chain()
    block_chain_random(wide)
    block_home_constants()
    block_cost()
    block_mutations()
    print("OK %d checks passed (%d exact pins)%s"
          % (CHECKS, PINS, " [--wide]" if wide else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
