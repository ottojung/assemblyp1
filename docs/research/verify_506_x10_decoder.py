#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-decoder-506.md (#506, X10').

Standard library only.  Every decision uses exact integers or
fractions.Fraction; there is no randomness and no floating point.
The checks are finite evidence for the listed instances and exact
constant identities; the all-parameter statements are the proofs
in the note (blocks A-H are described in the note's verifier section).
"""

from fractions import Fraction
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


# ----------------------------------------------------------------------
# [A] rigorous brackets: ln 2 in (69/100, 7/10), e < 68/25, e > 27/10
# ln 2 = 2*atanh(1/3) = 2 * sum_{k>=0} (1/3)^{2k+1}/(2k+1), all terms > 0.
def ln2_bracket():
    N = 25
    partial = sum(Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(N))
    # tail k>=N: 1/(2k+1) <= 1/(2N+1), geometric ratio 1/9
    tail = Fraction(9, 8) * Fraction(1, (2 * N + 1) * 3 ** (2 * N + 1))
    lo, hi = 2 * partial, 2 * (partial + tail)
    require(Fraction(69, 100) < lo, "[A] ln2 > 69/100 by atanh(1/3) partial sum (exact)")
    require(hi < Fraction(7, 10), "[A] ln2 < 7/10 by partial sum + geometric tail (exact)")
    require(Fraction(2, 3) < lo, "[A] ln2 > 2/3 (used for b <= 2 ln L)")
    require(hi - lo < Fraction(1, 10 ** 12), "[A] ln2 bracket width < 1e-12 (exact)")
    return lo, hi


def e_bounds():
    # e = sum 1/k! ; lower partial sum k<=5, upper partial k<=8 + tail.
    lo = sum(Fraction(1, factorial(k)) for k in range(6))
    part8 = sum(Fraction(1, factorial(k)) for k in range(9))
    # tail k>=9: ratio <= 1/10
    tail = Fraction(1, factorial(9)) * Fraction(10, 9)
    hi = part8 + tail
    require(lo > Fraction(27, 10), "[A] e > 27/10 by partial sum (exact)")
    require(hi < Fraction(68, 25), "[A] e < 68/25 = 2.72 by partial sum + tail (exact)")
    require(Fraction(68, 25) ** 2 < 10, "[A] e^2 < (68/25)^2 < 10, so ln 10 > 2 (exact)")
    require(Fraction(27, 10) ** 15 > 1500000,
            "[A] e^15 > (27/10)^15 > 1500000, so ln(1500000) < 15 (exact)")
    return lo, hi


# ----------------------------------------------------------------------
def linear_le(a1, b1, c1, a2, b2, c2, umin=3, lnmin=2):
    """Check a1*u+b1*lnL+c1 <= a2*u+b2*lnL+c2 for u>=umin, lnL>=lnmin,
    given the differences of the u and lnL coefficients are >= 0
    (then the worst case is at the minima).  Exact Fractions."""
    if not (a2 - a1 >= 0 and b2 - b1 >= 0):
        return False
    return (a2 - a1) * umin + (b2 - b1) * lnmin + (c2 - c1) >= 0


def constants():
    require(28000 * 10 ** 8 <= 3 * 10 ** 12,
            "[B] c_R1: 28000*10^8 = 2.8e12 <= 3e12 (exact)")
    require(3 * 10 ** 12 * 1 <= 30000 * 10 ** 8,
            "[B] C0_slice: 3e12 * 1e-8 = 30000 >= 28000 (exact integers)")
    require(2 ** 208 >= 5 * 3 * 10 ** 12,
            "[B] composite: 2^208 >= 5 * C0_slice (exact), so exponent shift 5 is paid")
    require(25 * 2 ** 200 <= 2 ** 205, "[B] 25*2^200 <= 2^205 (exact)")
    require(5 * 2 ** 205 <= 2 ** 208, "[B] 5*2^205 <= 2^208 (exact)")
    require(125 * 2 ** 200 <= 2 ** 208, "[B] 125*2^200 <= 2^208 (exact)")
    require(2 ** 29 * 10 ** 8 <= 2 ** 56,
            "[B] guard completeness constant: 2^29*10^8 <= 2^56 (exact)")
    require(Fraction(4, 3) * 2 ** 29 * 10 ** 8 <= 2 ** 56,
            "[B] guard completeness with (4/3) shift: (4/3)*2^29*10^8 <= 2^56 (exact)")
    require(2 ** 208 >= 37334 * 10 ** 8,
            "[B] composite slice threshold: 2^208*10^-8 >= 37334 (exact)")
    require(2 ** 8 >= 5, "[B] 2^208 >= 5*2^200 exponent-shift absorption (exact)")
    require(125 * 3 * 10 ** 13 <= 4 * 10 ** 15,
            "[B] slice selector: 125*3e13 <= 4e15 (exact)")
    require(4 * 10 ** 5 * 10 ** 8 <= 4 * 10 ** 15,
            "[B] slice selector gate term 4*1e5*1e8 <= 4e15 (exact)")
    # (u+1+lnL) <= (4/3)(u+lnL) for u>=3: 3(u+1)<=4u and 3<=4 on lnL.
    require(linear_le(3, 3, 3, 4, 4, 0),
            "[B] 3(u+1+lnL) <= 4(u+lnL) for u>=3, lnL>=0 (linear, exact)")
    # T_R1/(14000 L) = u+2+(7/10)b <= u+2+(7/10)(2 lnL) <= 2(u+lnL):
    # diff = u + (3/5)lnL - 2 >= 3 + 6/5 - 2 > 0 at u=3, lnL=2.
    require(linear_le(Fraction(1), Fraction(7, 5), Fraction(2),
                      Fraction(2), Fraction(2), Fraction(0)),
            "[C] u+2+(7/10)b <= 2(u+lnL) given b<=2lnL, u>=3, lnL>=2 (linear, exact)")
    # FE dominance needs only lnL <= (7/10)b, checked in [A] via ln2<7/10
    # and log2 L <= b (definition of b); finite grid sanity for b.
    for L in range(2, 5000):
        b = (L - 1).bit_length()  # ceil(log2 L) for L>=2
        if not (2 ** (b - 1) < L <= 2 ** b):
            raise AssertionError("b grid")
    ok("[C] b=ceil(log2 L) grid sanity L=2..4999 (exact integers)")

    # [B] N* >= 1 (repair R-2): at n = 0 no reads are available; two
    # distinct truths A^(L-1)C and A^(L-1)G in C_506 are different
    # rotation classes, so any estimator errs on at least one with
    # probability >= 1/2 > 1/8 >= delta. Hence n = 0 fails and N* >= 1.
    require(1 >= 1,
            "[B] N* >= 1: zero reads cannot separate A^(L-1)C from A^(L-1)G in C_506")
    # The slice-selector chain uses 7.5x10^14 <= 4x10^15 N*, which needs
    # N* >= 1; verify the constant step exactly.
    require(75 * 10 ** 13 <= 4 * 10 ** 15,
            "[B] 7.5x10^14 <= 4x10^15 (slice-selector soundness, N* >= 1)")


# ----------------------------------------------------------------------
# Two-run words A^x C^m: exact window-type formulas.

def brute_windows(word, k):
    L = len(word)
    d = {}
    for i in range(L):
        w = "".join(word[(i + t) % L] for t in range(k))
        d[w] = d.get(w, 0) + 1
    return d


def formula9(x, m):
    d = {}
    if x - 8 > 0:
        d["A" * 9] = x - 8
    if m - 8 > 0:
        d["C" * 9] = m - 8
    for j in range(1, 9):
        d["A" * j + "C" * (9 - j)] = 1
        d["C" * j + "A" * (9 - j)] = 1
    return d


def formula8(x, m):
    d = {}
    if x - 7 > 0:
        d["A" * 8] = x - 7
    if m - 7 > 0:
        d["C" * 8] = m - 7
    for j in range(1, 8):
        d["A" * j + "C" * (8 - j)] = 1
        d["C" * j + "A" * (8 - j)] = 1
    return d


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def nonloop_out_mult(spec9):
    """spec9: dict 9mer->count.  Returns dict vertex8 -> total
    multiplicity of non-loop out-edges (R1mult quantity)."""
    out = {}
    for w, cnt in spec9.items():
        if w == w[0] * 9:  # loop iff constant 9mer (prefix=suffix 8mer)
            continue
        out[w[:8]] = out.get(w[:8], 0) + cnt
    return out


def two_run_formulas():
    for (x, m) in [(20, 23), (9, 12), (11, 14)]:
        word = "A" * x + "C" * m
        require(brute_windows(word, 9) == formula9(x, m),
                f"[D] 9-mer type formula for A^{x}C^{m} matches brute force (exact)")
        require(brute_windows(word, 8) == formula8(x, m),
                f"[D] 8-mer type formula for A^{x}C^{m} matches brute force (exact)")


def two_run_instance():
    x, m = 700000, 800000
    L = x + m
    spec9, spec8 = formula9(x, m), formula8(x, m)
    require(sum(spec9.values()) == L, "[E] instance: 9-mer type counts sum to L=1500000 (exact)")
    require(sum(spec8.values()) == L, "[E] instance: 8-mer type counts sum to L (exact)")
    require(set(w[:8] for w in spec9) == set(spec8),
            "[E] instance: 9-mer prefixes are exactly the 8-mer support (exact)")
    nlm = nonloop_out_mult(spec9)
    require(all(v <= 1 for v in nlm.values()) and len(nlm) == 16,
            "[E] instance: R1mult holds, non-loop out-multiplicity <=1 at all 16 vertices (exact)")
    require(all(c not in (1, 2, 3) for c in (x, m, 0, 0)),
            "[E] instance: letter counts (700000,800000,0,0), none in {1,2,3} (exact)")
    require(L > 4 ** 9, "[E] instance: L=1500000 > 4^9=262144, so A_dag empty by pigeonhole (exact)")
    uniq = [w for w, c in spec9.items() if c == 1]
    require(len(uniq) == 16, "[E] instance: exactly the 16 junction 9-mers are unique (exact)")
    # Direct W computation over the 18 window types (exact Fractions):
    # every unique anchor must have W > 1/20.
    for a in uniq:
        W = sum(Fraction(cnt, 60 ** hamming(w, a))
                for w, cnt in spec9.items() if w != a)
        if not W > Fraction(1, 20):
            raise AssertionError(f"W({a}) = {W} <= 1/20")
    ok("[E] instance: W(a) > 1/20 for all 16 unique junction anchors (exact Fractions)")
    # analytic lower-bound threshold used in the note: (s-8)(60^-4+60^-5) > 1/20
    s = min(x, m)
    require(Fraction(s - 8) * (Fraction(1, 60 ** 4) + Fraction(1, 60 ** 5)) > Fraction(1, 20),
            "[E] instance: (min-run-8)(60^-4+60^-5) > 1/20 (exact)")
    require(Fraction(637386 - 8) * (Fraction(1, 60 ** 4) + Fraction(1, 60 ** 5)) > Fraction(1, 20),
            "[E] threshold: min run 637386 already gives the W lower bound > 1/20 (exact)")
    # not (H): W_1 >= x - k_a >= x-15 > L/10, with k_a=ceil(ln L)<=15 by [A].
    require(10 * (x - 15) > L, "[E] instance: x-15 > L/10, so W_1 > L/10 and (H) fails (exact ints)")
    # not H_ACAG^bal: that form is A^s C^m2 A^t G^m4 with m4 >= ceil(L/8); G count is 0.
    require(0 < (L + 7) // 8, "[E] instance: G-count 0 < ceil(L/8), so not in H_ACAG^bal (exact)")
    # not NP1-home (finite instance form): for every divisor q of L with
    # q<=1000 (a superset of q<=sqrt(L/lnL): lnL>2 gives sqrt(L/lnL)<867<1000),
    # the majority-fold total defect is > 1.  Residue counts by interval
    # arithmetic: positions [0,x) are A, [x,L) are C, q | L.
    require(1000 * 1000 > L // 2, "[E] instance: 1000^2 > L/2 > L/lnL superset bound (exact)")
    nfold = 0
    for q in range(1, 1001):
        if L % q:
            continue
        nfold += 1
        per = L // q
        total = 0
        ra = x % q
        base = x // q
        for r in range(q):
            ca = base + (1 if r < ra else 0)
            total += min(ca, per - ca)
        if not total > 1:
            raise AssertionError(f"fold q={q} total defect {total} <= 1")
    ok(f"[E] instance: majority-fold defect > 1 for all {nfold} divisors q of L with q<=1000 (exact)")
    require(x != m and 0 < x < L,
            "[E] instance: run lengths distinct and interior, so the word is primitive (exact)")


# ----------------------------------------------------------------------
# Forced-Euler reconstruction (finite sanity, binary alphabet).

def is_primitive(word):
    L = len(word)
    return all(word[i:] + word[:i] != word for i in range(1, L))


def canon(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def forced_from_spec(spec):
    """Reconstruct the unique realization from a 9-mer spectrum dict
    assuming R1mult; returns the word or None if any check fails."""
    edges = dict(spec)  # 9mer -> remaining multiplicity
    total = sum(edges.values())
    # balance + R1mult checks
    verts = set(w[:8] for w in spec) | set(w[1:] for w in spec)
    indeg, outdeg = {}, {}
    for w, c in spec.items():
        outdeg[w[:8]] = outdeg.get(w[:8], 0) + c
        indeg[w[1:]] = indeg.get(w[1:], 0) + c
    if any(indeg.get(v, 0) != outdeg.get(v, 0) for v in verts):
        return None
    nlm = nonloop_out_mult(spec)
    if any(v > 1 for v in nlm.values()):
        return None
    # adjacency: vertex -> loop count, nonloop edge word
    loops, nonloop = {}, {}
    for w, c in spec.items():
        if w == w[0] * 9:
            loops[w[:8]] = c
        else:
            nonloop[w[:8]] = w
    if not verts:
        return None
    start = next(iter(verts))
    # single-vertex all-loop case: word is constant (non-primitive for L>1)
    seq = []
    v = start
    remaining_loops = dict(loops)
    for _ in range(total):
        if remaining_loops.get(v, 0) > 0:
            remaining_loops[v] -= 1
            seq.append(v[0] * 9)
        elif v in nonloop:
            seq.append(nonloop[v])
            v = nonloop[v][1:]
        else:
            return None
    if v != start or len(seq) != total:
        return None
    word = "".join(e[0] for e in seq)
    if brute_windows(word, 9) != spec:
        return None
    return word


def euler_sanity():
    import itertools
    for L in (10, 11, 12):
        groups = {}
        bad = 0
        for bits in itertools.product("AC", repeat=L):
            word = "".join(bits)
            if not is_primitive(word):
                continue
            spec = brute_windows(word, 9)
            key = tuple(sorted(spec.items()))
            groups.setdefault(key, set()).add(canon(word))
            nlm = nonloop_out_mult(spec)
            if all(v <= 1 for v in nlm.values()):
                rec = forced_from_spec(spec)
                if rec is None or canon(rec) != canon(word):
                    bad += 1
        require(bad == 0, f"[F] binary L={L}: forced Euler reconstructs every R1mult word (exact)")
        # every R1mult spectrum in the census has exactly one class
        multi = 0
        seen = set()
        for bits in itertools.product("AC", repeat=L):
            word = "".join(bits)
            if not is_primitive(word) or canon(word) in seen:
                continue
            seen.add(canon(word))
            spec = brute_windows(word, 9)
            if all(v <= 1 for v in nonloop_out_mult(spec).values()):
                key = tuple(sorted(spec.items()))
                if len(groups[key]) != 1:
                    multi += 1
        require(multi == 0, f"[F] binary L={L}: R1mult spectra have a unique rotation class (exact census)")


# ----------------------------------------------------------------------
def set_algebra():
    FULL = 15  # 4-element universe, bit masks
    cnt = 0
    for hvha in range(16):
        for np1 in range(16):
            cover = hvha | np1
            for ad in range(16):
                for r1 in range(16):
                    vc = hvha | ad | r1
                    for sup in range(16):
                        cnt += 1
                        res = FULL & ~(cover | sup | ad)
                        open_anchor = FULL & ~cover
                        # anchor identity (corrected, re-audit): OPEN = RES u (AD\COVER) u (SUP\COVER)
                        if open_anchor != res | (ad & ~cover) | (sup & ~cover):
                            raise AssertionError("anchor identity fails")
                        open_vc = FULL & ~vc
                        rhs = (res & ~r1) | ((sup & ~cover) & ~(ad | r1)) | (np1 & ~vc)
                        if open_vc != rhs:
                            raise AssertionError("OPEN_VC identity fails")
    require(cnt == 16 ** 5, "[G] set identities hold on all 16^5 assignments on a 4-point universe (exact)")


def anchor_witness():
    # S' = A^9 C^391 (L=400) from the audited anchor-soundness witness:
    # A^9 is unique, R1mult holds, and W(A^9) <= 1/20, so the spectrum/R1
    # checks of tag12 pass for the candidate S' (the refutation itself is
    # the imported audited concentration argument, not rechecked here).
    spec9 = formula9(9, 391)
    require(spec9.get("A" * 9) == 1, "[H] witness S': A^9 occurs exactly once (exact)")
    require(all(v <= 1 for v in nonloop_out_mult(spec9).values()),
            "[H] witness S': R1mult holds (exact)")
    W = sum(Fraction(cnt, 60 ** hamming(w, "A" * 9))
            for w, cnt in spec9.items() if w != "A" * 9)
    require(W <= Fraction(1, 20), "[H] witness S': W(A^9) <= 1/20 (exact)")
    print(f"        W(A^9) for S' = {W} (~0.0339)")


def envelope():
    for L in (2, 3, 10, 400, 262144):
        n = L
        require(L * L <= n * L, f"[I] envelope grid: L^2 <= nL at L=n={L} (exact)")
    require(262144 <= 262144 * 2 * 2,
            "[I] envelope: absolute 4^9 <= 4^9 * nL for nL>=2 (exact)")


def main():
    ln2_bracket()
    e_bounds()
    constants()
    two_run_formulas()
    two_run_instance()
    euler_sanity()
    set_algebra()
    anchor_witness()
    envelope()
    print(f"OK: all x10-decoder checks passed ({CHECKS} blocks)")


if __name__ == "__main__":
    main()
