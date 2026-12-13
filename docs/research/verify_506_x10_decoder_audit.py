#!/usr/bin/env python3
"""Independent exact checks for the audit of docs/research/x10-decoder-506.md.

Written from scratch for this audit; it shares no code with the shipped
verify_506_x10_decoder.py.  Standard library and fractions.Fraction only.
Every decision uses exact integers or Fractions: no randomness, no floating
point.  The all-parameter statements are the proofs in the audit note; the
computations here are finite evidence or exact finite identities as labelled.
"""

from fractions import Fraction
from itertools import product
from math import factorial

CHECKS = 0


def ok(msg):
    global CHECKS
    CHECKS += 1
    print(f"[ok] {msg}")


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)
    ok(msg)


# ---------------------------------------------------------------- [A] ln 2, e
def ln2_bounds(n_terms=2000):
    """ln 2 = 1 - 1/2 + 1/3 - ... ; consecutive partial sums bracket it."""
    s = sum(Fraction((-1) ** (i + 1), i) for i in range(1, n_terms + 1))
    if n_terms % 2 == 0:
        return s, s + Fraction(1, n_terms + 1)
    return s - Fraction(1, n_terms + 1), s


def e_bounds():
    lo = sum(Fraction(1, factorial(k)) for k in range(9))
    tail = Fraction(1, factorial(8)) * Fraction(1, 8) * Fraction(9, 8)
    return lo, lo + tail


# --------------------------------------------------------- [B] linear algebra
def linear_le(a1, b1, c1, a2, b2, c2, umin=3, lnmin=2):
    """Rigorous check of a1*u+b1*x+c1 <= a2*u+b2*x+c2 on u>=umin, x>=lnmin:
    the coefficient differences must be >= 0, then test the corner."""
    if a2 - a1 < 0 or b2 - b1 < 0:
        return False
    return (a2 - a1) * umin + (b2 - b1) * lnmin + (c2 - c1) >= 0


# ---------------------------------------------------- [D] two-run window types
def brute_windows(word, k):
    L = len(word)
    d = {}
    for i in range(L):
        w = "".join(word[(i + j) % L] for j in range(k))
        d[w] = d.get(w, 0) + 1
    return d


def two_run_formula(x, m, k):
    """Cyclic A^x C^m with x,m >= k: exact k-mer type counts."""
    d = {"A" * k: x - k + 1, "C" * k: m - k + 1}
    for j in range(1, k):
        d["A" * j + "C" * (k - j)] = d.get("A" * j + "C" * (k - j), 0) + 1
        d["C" * j + "A" * (k - j)] = d.get("C" * j + "A" * (k - j), 0) + 1
    return d


# ------------------------------------------------------------ [F] Euler census
def canonical(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def is_primitive(word):
    L = len(word)
    for d in range(1, L):
        if L % d == 0 and word == word[:d] * (L // d):
            return False
    return True


def nonloop_out_mult(spec):
    out = {}
    for w, c in spec.items():
        if w != w[0] * len(w):
            out[w[:-1]] = out.get(w[:-1], 0) + c
    return out


def r1mult(spec):
    return all(v <= 1 for v in nonloop_out_mult(spec).values())


def forced_reconstruct(spec):
    """Independent greedy forced-Euler reconstruction; None on any failure."""
    k = len(next(iter(spec)))
    total = sum(spec.values())
    verts = set(w[:-1] for w in spec) | set(w[1:] for w in spec)
    indeg, outdeg = {}, {}
    for w, c in spec.items():
        outdeg[w[:-1]] = outdeg.get(w[:-1], 0) + c
        indeg[w[1:]] = indeg.get(w[1:], 0) + c
    if any(indeg.get(v, 0) != outdeg.get(v, 0) for v in verts):
        return None
    if any(v > 1 for v in nonloop_out_mult(spec).values()):
        return None
    loops, nonloop = {}, {}
    for w, c in spec.items():
        if w == w[0] * k:
            loops[w[:-1]] = loops.get(w[:-1], 0) + c
        else:
            if w[:-1] in nonloop:
                return None
            nonloop[w[:-1]] = w
    if not verts:
        return None
    start = min(verts)
    v = start
    left = dict(loops)
    seq = []
    for _ in range(total):
        if left.get(v, 0) > 0:
            left[v] -= 1
            seq.append(v[0] * k)
        elif v in nonloop:
            seq.append(nonloop[v])
            v = nonloop[v][1:]
        else:
            return None
    if v != start or any(c > 0 for c in left.values()):
        return None
    word = "".join(e[0] for e in seq)
    if brute_windows(word, k) != spec:
        return None
    return word


def euler_census(alphabet, L):
    """Every word of length L over alphabet, grouped by cyclic 9-mer spectrum.
    For a group containing a primitive word whose spectrum is R1mult, assert
    one rotation class, and the greedy reconstruction of every member."""
    groups = {}
    for tup in product(alphabet, repeat=L):
        word = "".join(tup)
        spec = tuple(sorted(brute_windows(word, 9).items()))
        groups.setdefault(spec, set()).add(canonical(word))
    bad_multi = bad_greedy = n_r1 = 0
    for spec, classes in groups.items():
        d = dict(spec)
        if not r1mult(d) or not any(is_primitive(c) for c in classes):
            continue
        n_r1 += 1
        if len(classes) != 1:
            bad_multi += 1
        for c in classes:
            rec = forced_reconstruct(d)
            if rec is None or canonical(rec) != c:
                bad_greedy += 1
    return n_r1, bad_multi, bad_greedy


# ---------------------------------------------------------------- [G] set algebra
def set_identity():
    """All 32 membership patterns of the five sets: a complete Boolean test
    (a set identity holds iff it holds for every membership pattern)."""
    for pat in range(32):
        hvha = (pat >> 0) & 1
        np1 = (pat >> 1) & 1
        ad = (pat >> 2) & 1
        r1 = (pat >> 3) & 1
        sup = (pat >> 4) & 1
        cover = hvha | np1
        vc = hvha | ad | r1
        res = 1 - (cover | sup | ad)
        if (1 - cover) != (res | (ad & (1 - cover)) | (sup & (1 - cover))):
            return False
        if (1 - vc) != ((res & (1 - r1))
                        | ((sup & (1 - cover)) & (1 - (ad | r1)))
                        | (np1 & (1 - vc))):
            return False
    return True


# ------------------------------------------------------- [E] the RES n H_R1 word
def transitions(word):
    return sum(1 for i in range(len(word)) if word[i] != word[(i + 1) % len(word)])


def majority_fold_defect(x, m, q, L):
    """Minimal disagreements of A^x C^m with a q-periodic word, q | L."""
    per = L // q
    total = 0
    for r in range(q):
        ca = (x - 1 - r) // q + 1 if r < x else 0
        total += min(ca, per - ca)
    return total


def two_run_instance():
    x, m = 700000, 800000
    L = x + m
    spec9 = two_run_formula(x, m, 9)
    require(r1mult(spec9), "[E] A^700000 C^800000 satisfies R1mult")
    # primitive: exactly two cyclic transitions; a d-periodic word with
    # d < L has 0 or >= 2L/d > 2 cyclic transitions.
    require(transitions("A" * x + "C" * m) == 2,
            "[E] instance has exactly two cyclic transitions, hence is primitive")
    counts = (x, m, 0, 0)
    require(all(c not in (1, 2, 3) for c in counts),
            "[E] letter counts (700000,800000,0,0): none in {1,2,3}")
    # not (H): exact W_1 with beta=29/813 and k_a=15=ceil(ln L) (e^15>1500000).
    beta = Fraction(29, 813)
    k = 15
    hist = {}
    for s in range(L):
        h = sum(1 for b in (x - 1, L - 1) if (s - b) % L < k)
        hist[h] = hist.get(h, 0) + 1
    W1 = sum(cnt * beta ** h for h, cnt in hist.items())
    require(W1 > Fraction(L, 10),
            "[E] exact W_1 > L/10 with beta=29/813, k_a=15, so not (H)")
    require(0 < (L + 7) // 8, "[E] G-count 0 < ceil(L/8), so not H_ACAG^bal")
    divs = [q for q in range(1, 1001) if L % q == 0]
    for q in divs:
        if majority_fold_defect(x, m, q, L) <= 1:
            raise AssertionError(f"fold q={q} defect <= 1")
    ok(f"[E] majority-fold defect > 1 for all {len(divs)} divisors q<=1000 of L")
    require(L > 4 ** 9, "[E] L=1500000 > 4^9, so A_dag(L) is empty by definition")
    uniq = [w for w, c in spec9.items() if c == 1]

    def hamming(a, b):
        return sum(1 for p, q2 in zip(a, b) if p != q2)

    require(len(uniq) == 16, "[E] exactly 16 unique junction 9-mers")
    for a in uniq:
        W = sum(Fraction(c, 60 ** hamming(w, a)) for w, c in spec9.items() if w != a)
        if not W > Fraction(1, 20):
            raise AssertionError(f"W({a}) <= 1/20")
    ok("[E] every unique 9-mer anchor has W > 1/20 (exact)")
    rec = forced_reconstruct(spec9)
    S = "A" * x + "C" * m
    require(rec is not None and rec in (S + S),
            "[E] forced Euler traversal on D(S) returns a rotation of S")


# --------------------------------------------------- [H] the h=L+1 witness facts
def witness():
    L = 400
    Sp = "A" * 9 + "C" * 391
    DSp = brute_windows(Sp, 9)
    Ddel = brute_windows("A" * 8 + "C" * 392, 9)
    require(DSp.get("A" * 9) == 1, "[H] witness S': A^9 occurs exactly once")
    require(r1mult(DSp), "[H] witness S': R1mult holds")
    W = sum(Fraction(c, 60 ** sum(1 for p, q in zip(w, "A" * 9) if p != q))
            for w, c in DSp.items() if w != "A" * 9)
    require(W <= Fraction(1, 20), "[H] witness S': W(A^9) <= 1/20")
    minmargin = None
    for c in set(DSp) | set(Ddel):
        E = Fraction((L - 8) * DSp.get(c, 0) + 9 * Ddel.get(c, 0), L + 1)
        nearest = round(E)
        if nearest != DSp.get(c, 0):
            raise AssertionError(f"rounding fails at {c}: {E}")
        frac = E - int(E)
        dist = min(abs(frac - Fraction(1, 2)), abs(frac + Fraction(1, 2)))
        if minmargin is None or dist < minmargin:
            minmargin = dist
    require(minmargin >= Fraction(383, 802),
            "[H] every coordinate of E[Dhat] is >= 383/802 from a half-integer")


# --------------------------------------------------- [J] h=L fibre and R1 basics
def length_slice_fibre():
    """At h=L the own-length L-spectrum fibre of a primitive word is a
    singleton (finite instance, binary L=2..8)."""
    for L in range(2, 9):
        groups = {}
        for tup in product("AC", repeat=L):
            w = "".join(tup)
            if not is_primitive(w):
                continue
            groups.setdefault(tuple(sorted(brute_windows(w, L).items())), set()).add(canonical(w))
        if any(len(s) != 1 for s in groups.values()):
            raise AssertionError(f"L={L}")
    ok("[J] binary L=2..8: primitive words have a singleton own-length fibre")


def r1_basics():
    """A^{L-1}C is R1mult (hence R1) for L=10..30."""
    for L in range(10, 31):
        if not r1mult(brute_windows("A" * (L - 1) + "C", 9)):
            raise AssertionError(f"L={L}")
    ok("[J] A^{L-1}C satisfies R1mult for L=10..30")


# --------------------------------------------------------------- [I] constants
def constants():
    require(28000 * 10 ** 8 <= 3 * 10 ** 12, "[B] 28000*10^8 <= 3e12 (c_R1)")
    require(3 * 10 ** 12 >= 28000 * 10 ** 8, "[B] 3e12*10^-8 >= 28000 (slice)")
    require(2 ** 208 >= 37334 * 10 ** 8,
            "[B] 2^208*10^-8 >= 37334 >= (4/3)*28000 (F12 slice threshold)")
    require(28000 * Fraction(4, 3) <= 37334, "[B] (4/3)*28000 <= 37334")
    require(2 ** 208 >= 5 * 2 ** 200, "[B] 2^208 >= 5*2^200 (guard exponent shift)")
    require(Fraction(4, 3) * 2 ** 29 * 10 ** 8 <= 2 ** 56,
            "[B] (4/3)*2^29*10^8 <= 2^56 (guard completeness)")
    require(28000 * Fraction(4, 3) * 10 ** 8 <= 2 ** 56,
            "[B] 28000*(4/3)*10^8 <= 2^56 (branch completeness)")
    require(125 * 3 * 10 ** 13 <= 4 * 10 ** 15,
            "[B] 125*3e13 <= 4e15 (slice selector soundness)")
    require(4 * 10 ** 5 * 10 ** 8 <= 4 * 10 ** 15,
            "[B] 4*10^5*10^8 <= 4e15 (slice selector gate)")
    require(5 <= 8, "[B] 5 <= 2^3 so 5*2^{-(ti+3)} <= 2^-ti")
    require(linear_le(3, 3, 3, 4, 4, 0),
            "[C] 3(u+1+lnL) <= 4(u+lnL) for u>=3, lnL>=0")
    require(linear_le(1, Fraction(7, 5), 2, 2, 2, 0),
            "[C] u+2+(7/10)b <= 2(u+lnL) given b<=2lnL, u>=3, lnL>=2")
    for L in range(2, 20000):
        b = (L - 1).bit_length()
        if not (2 ** (b - 1) < L <= 2 ** b):
            raise AssertionError("b grid")
    ok("[C] b=ceil(log2 L) grid sanity L=2..19999")


def main():
    lo, hi = ln2_bounds()
    require(Fraction(69, 100) < lo, "[A] ln2 > 69/100 (alternating harmonic)")
    require(hi < Fraction(7, 10), "[A] ln2 < 7/10 (alternating harmonic)")
    elo, ehi = e_bounds()
    require(elo > Fraction(27, 10), "[A] e > 27/10 (factorial sum)")
    require(ehi < Fraction(68, 25), "[A] e < 68/25 (factorial sum + tail)")
    require(Fraction(68, 25) ** 2 < 10, "[A] e^2 < 10 hence ln 10 > 2")
    require(Fraction(27, 10) ** 15 > 1500000, "[A] e^15 > 1500000 hence ln L < 15")
    constants()
    for x in range(9, 18):
        for m in range(9, 18):
            word = "A" * x + "C" * m
            if brute_windows(word, 9) != two_run_formula(x, m, 9):
                raise AssertionError("9-mer formula")
            if brute_windows(word, 8) != two_run_formula(x, m, 8):
                raise AssertionError("8-mer formula")
    ok("[D] two-run 9-mer and 8-mer formulas match brute force on 9<=x,m<=17")
    two_run_instance()
    for L in range(10, 17):
        n_r1, multi, greedy = euler_census("AC", L)
        require(multi == 0 and greedy == 0,
                f"[F] binary L={L}: {n_r1} R1mult spectra, single class, greedy ok")
    for L in (10, 11):
        n_r1, multi, greedy = euler_census("ACG", L)
        require(multi == 0 and greedy == 0,
                f"[F] ternary L={L}: {n_r1} R1mult spectra, single class, greedy ok")
    require(set_identity(),
            "[G] both set identities hold on all 32 membership patterns (complete Boolean test)")
    witness()
    length_slice_fibre()
    r1_basics()
    print(f"OK: all x10-decoder audit checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
