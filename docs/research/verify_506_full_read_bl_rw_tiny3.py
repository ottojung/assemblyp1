#!/usr/bin/env python3
"""Exact finite verifier for full-read-bl-rw-tiny3-506.md.

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.
Checks are finite instances/identities only; the all-parameter
statements are the proofs in the note.
"""
from collections import Counter
from fractions import Fraction
from math import gcd


def ceil_log2_int(n):
    """ceil(log2(n)) for integer n>=1."""
    assert n >= 1
    return (n - 1).bit_length()


def ceil_log2_ratio(p, q):
    """ceil(log2(p/q)) for positive integers p,q: least k>=0 with q*2^k>=p."""
    assert p >= 1 and q >= 1
    k = 0
    while q * (1 << k) < p:
        k += 1
    return k


def t_b_max(L):
    """T_B^{max}(L) = (7+ceil(log2(16L)))/3."""
    return Fraction(7 + ceil_log2_int(16 * L), 3)


def check_A():
    # Letter bypass constants.  Phi_untr >= (98/225)^2 * (250/253) / L^4
    # (gamma>=98/(225L), 1+3gamma<=253/250 in R_W).  kappa*cap<=6125L/(1e9 h^4).
    coeff = Fraction(98, 225) ** 2 * Fraction(250, 253)
    # Worst case h=L: condition coeff/L^4 >= 6125/(1e9 L^3)  <=>  L <= coeff*1e9/6125.
    thresh = coeff * Fraction(10 ** 9, 6125)
    L0 = thresh.numerator // thresh.denominator
    print(f"    NUMERIC-INT letter coeff={coeff} thresh(h=L)={thresh} floor={L0} (exact)")
    assert L0 == 30605, L0

    def letter_ok(L, h):
        # exact integer form: (98/225)^2*250*1e9*h^4 >= 253*6125*L^5
        return Fraction(98, 225) ** 2 * 250 * (10 ** 9) * h ** 4 >= 253 * 6125 * L ** 5

    assert letter_ok(11857, 11858)
    assert letter_ok(30605, 30605)
    assert not letter_ok(30606, 30606)
    print(f"    NUMERIC-INT letter_ok(30605,30605)={letter_ok(30605,30605)} "
          f"letter_ok(30606,30606)={letter_ok(30606,30606)} (exact)")
    print("[ok] [A] letter-bypass constants: coeff, exact threshold floor 30605 at h=L (exact Fraction)")


def check_B():
    # Boundary denominator bound: gamma<=1/(50h), h>=2 =>
    # 32+(8/3)gamma <= 32+4/(75h) <= 32+2/75 = 2402/75.
    dden = Fraction(2402, 75)
    assert Fraction(32) + Fraction(4, 75 * 2) == dden
    const_new = dden * 6125
    print(f"    NUMERIC-INT Dden_max={dden} const_new=Dden*6125={const_new} old=214375 (exact)")
    assert const_new < 214375

    def boundary_ratio_lb(d, L1, h1, m, L):
        # (Phi_BND/T_B)/(kappa*cap) >= m^2*d*h1^2 / (Dden*6125*kappa*T_Bmax*L1^3), kappa=1e-9
        return Fraction(m * m * d * h1 * h1 * (10 ** 9), 1) / (dden * 6125 * t_b_max(L) * L1 ** 3)

    # sample equivalence: ratio>=1 iff m^2*d*h1^2*1e9 >= Dden*6125*T_Bmax*L1^3
    for (d, L1, e) in [(10, 5000, 1), (490, 500000, 1), (4, 100, 2), (10, 10 ** 6, 1)]:
        h1 = L1 + e
        L = d * L1
        for m in [1, 2, 5, 50]:
            lhs = m * m * d * h1 * h1 * (10 ** 9)
            rhs = dden * 6125 * t_b_max(L) * L1 ** 3
            assert (boundary_ratio_lb(d, L1, h1, m, L) >= 1) == (lhs >= rhs)
    # m_need (minimal m>=1 satisfying the sufficient condition) on samples
    def m_need(d, L1, e):
        h1 = L1 + e
        L = d * L1
        m = 1
        while boundary_ratio_lb(d, L1, h1, m, L) < 1:
            m += 1
        return m

    for (d, L1, e) in [(10, 100000, 1), (490, 100000, 1)]:
        mn = m_need(d, L1, e)
        print(f"    NUMERIC-INT m_need d={d} L1={L1} e={e}: {mn} (exact; T_Bmax={t_b_max(d*L1)})")
    print("[ok] [B] boundary constants: Dden<=2402/75, const_new<214375, ratio algebra on samples (exact)")


def check_C():
    # Fine-Wilf closure on indices {0..7} for gcd-1 period pairs (p,q), p<q, p+q<=9, p>=2.
    pairs = [(2, 3), (2, 5), (2, 7), (3, 4), (3, 5), (4, 5)]

    def closure_classes(p, q):
        parent = list(range(8))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def union(a, b):
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb

        for i in range(8):
            if i + p < 8:
                union(i, i + p)
            if i + q < 8:
                union(i, i + q)
        classes = {}
        for i in range(8):
            classes.setdefault(find(i), []).append(i)
        return classes

    for (p, q) in pairs:
        cls = closure_classes(p, q)
        assert len(cls) == 1, (p, q, cls)
    # enumeration of all period pairs p<q<=8, p+q<=9, p>=2: gcd1 (above) or multiples
    allpairs = [(p, q) for p in range(2, 9) for q in range(p + 1, 9) if p + q <= 9]
    assert allpairs == [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (4, 5)], allpairs
    mult = [(p, q) for (p, q) in allpairs if q % p == 0]
    assert mult == [(2, 4), (2, 6), (3, 6)], mult
    print("[ok] [C] FW closure: gcd-1 pairs (2,3),(2,5),(2,7),(3,4),(3,5),(4,5) close to one class on {0..7}; "
          "period-pair enumeration p<q<=8,p+q<=9,p>=2 is the 9 listed pairs, multiples exactly (2,4),(2,6),(3,6) (exact)")


def check_D():
    # Block-template bound arithmetic.
    # |Sp_g0|<=4t, tiny |K|<a/50, D!=0 somewhere => a*49/50 < 4t <= 4d => a/d < 200/49.
    assert Fraction(200, 49) == Fraction(4 * 50, 49)
    dden = Fraction(2402, 75)
    # BND-open (m_max>=1) gives a/d > (h1/a)^2 * 1e9/(Dden*6125*T_Bmax) > 1e9/(Dden*6125*T_Bmax).
    # Overlap with a/d<200/49 needs 1e9/(Dden*6125*T_Bmax) < 200/49, i.e.
    # T_Bmax > T* := 49*1e9/(200*Dden*6125).
    tstar = Fraction(49 * (10 ** 9), 200) / (dden * 6125)
    print(f"    NUMERIC-INT block threshold T_Bmax > {tstar} (exact Fraction; floor={tstar.numerator//tstar.denominator})")
    # T_Bmax=(7+C)/3 > T*  <=>  C > 3*T*-7 ; minimal integer C:
    cmin = (3 * tstar - 7).numerator // (3 * tstar - 7).denominator + 1
    print(f"    NUMERIC-INT minimal C=ceil(log2(16L)) with T_Bmax>T*: Cmin={cmin} (so L>2^(Cmin-5)=2^{cmin-5})")
    print("[ok] [D] block-template arithmetic: a/d<200/49; BND-open overlap needs T_Bmax above exact threshold (exact)")


def check_E():
    # LIN9 sufficient condition (Phi lower bound vs kappa*cap), exact Fractions.
    # Phi(gamma)=gamma^2/(A0+B0*gamma) increasing: identity
    # g1^2(A+B g2)-g2^2(A+B g1) = (g1-g2)(A(g1+g2)+B g1 g2) checked on samples.
    for (g1, g2, A, B) in [(Fraction(1, 100), Fraction(3, 100), Fraction(1600, 7), Fraction(1600) + Fraction(34, 15)),
                            (Fraction(1, 10 ** 6), Fraction(2, 10 ** 6), Fraction(5), Fraction(1601))]:
        lhs = g1 * g1 * (A + B * g2) - g2 * g2 * (A + B * g1)
        rhs = (g1 - g2) * (A * (g1 + g2) + B * g1 * g2)
        assert lhs == rhs
        assert (g1 * g1 / (A + B * g1)) < (g2 * g2 / (A + B * g2))

    def lin9_ratio_lb(c, d, L1, h1):
        """(Phi_LIN9/T_w)/(kappa*cap_upper) lower bound at gamma0=1/(L1*h), u=3 worst T_w."""
        L = d * L1
        h = d * h1
        gamma0 = Fraction(1, L1 * h)
        Bw = ceil_log2_ratio(2 * L, c)  # ceil(log2(2/F_w)), F_w=c/L
        Twmax = Fraction(6 + Bw, 3)
        A0 = Fraction(1600 * (c + 1), L)
        B0 = Fraction(1600) + Fraction(34, 15)
        phi_lb = gamma0 * gamma0 / (A0 + B0 * gamma0)
        kappa_cap = Fraction(6125 * L, (10 ** 9) * h ** 4)
        return (phi_lb / Twmax) / kappa_cap, Bw

    samples = [(1, 4, 3000, 3001), (1, 1, 3000, 3001), (2, 4, 3000, 3001),
               (1000, 4, 3000, 3001), (10, 490, 100000, 100001)]
    for (c, d, L1, h1) in samples:
        r, Bw = lin9_ratio_lb(c, d, L1, h1)
        print(f"    NUMERIC-INT LIN9 ratio_lb c={c} d={d} L1={L1} B_w={Bw}: {r} >=1:{r>=1} (exact)")
    # c=1,d=4 sample must satisfy; c=1000,d=4 sample must fail (illustrates exact condition)
    assert lin9_ratio_lb(1, 4, 3000, 3001)[0] >= 1
    assert lin9_ratio_lb(1000, 4, 3000, 3001)[0] < 1
    print("[ok] [E] LIN9: monotonicity identity on samples; exact ratio_lb evaluations (c=1 passes, c=1000 fails at sample) (exact)")


def check_F():
    # Sharpness example for ell(z)+ell(z')>=10: v=00100100 (letters 0,0,1,...)
    v = (0, 0, 1, 0, 0, 1, 0, 0)
    borders = [b for b in range(8) if v[:b] == v[8 - b:] if b > 0] + [0]
    # periods p=8-b for borders b (including b=0 -> p=8)
    periods = sorted(set(8 - b for b in borders))
    # ell(z) for z in {0,1}: min p with border b=8-p and v[b]==z, else 9 (b=7 would mean constant; absent here)
    def ell(z):
        cand = []
        for b in range(8):
            if v[:b] == v[8 - b:] and v[b] == z:
                cand.append(8 - b)
        return min(cand) if cand else 9

    assert periods == [3, 6, 7, 8], periods
    assert ell(1) == 3 and ell(0) == 7, (ell(0), ell(1))
    print(f"    NUMERIC-INT v=00100100 borders={sorted(borders)} periods={periods} ell(1)=3 ell(0)=7 sum=10 (exact)")
    print("[ok] [F] sharpness: v=00100100 has ell(1)+ell(0)=3+7=10 (exact finite instance)")


def word_from_seq(seq):
    bits = []
    for x in seq:
        bits += [0] if x == 1 else [1] + [0] * 8
    return bits


def is_primitive(X):
    n = len(X)
    return all(not (n % p == 0 and all(X[i] == X[i % p] for i in range(n))) for p in range(1, n))


def analyse_fig8(seq_g, seq_S):
    g = word_from_seq(seq_g)
    S = word_from_seq(seq_S)
    L = len(g)
    h = len(S)
    g0 = h - L
    d = gcd(L, h)
    L1 = L // d
    h1 = h // d

    def c9(X):
        n = len(X)
        return Counter(tuple(X[(i + j) % n] for j in range(9)) for i in range(n))

    cg = c9(g)
    cS = c9(S)
    e9 = all(Fraction(cS.get(w, 0), h) == Fraction(cg.get(w, 0), L) for w in set(cg) | set(cS))
    assert e9

    def lagmat(X, t):
        n = len(X)
        M = [[0, 0], [0, 0]]
        for i in range(n):
            M[X[i]][X[(i + t) % n]] += 1
        return M

    Lg = [lagmat(g, t) for t in range(L)]
    Ls = [lagmat(S, t) for t in range(h)]
    maxm = 0
    for s in range(1, L):
        for a in (0, 1):
            for b in (0, 1):
                m = L1 * Ls[g0 + s][b][a] - h1 * Lg[s][b][a]
                if abs(m) > maxm:
                    maxm = abs(m)
    return L, h, d, L1, h1, maxm, is_primitive(g), is_primitive(S)


def make_seq(n):
    seq = []
    remaining = {1: n, 2: n}
    turn = 1
    pattern = [2, 3, 1, 2, 2, 3, 2, 1]
    idx = 0
    while sum(remaining.values()) > 0:
        r = pattern[idx % len(pattern)]
        idx += 1
        r = min(r, remaining[turn])
        seq += [turn] * r
        remaining[turn] -= r
        turn = 3 - turn
        if sum(remaining.values()) == 0:
            break
        if remaining[turn] == 0:
            seq += [3 - turn] * remaining[3 - turn]
            remaining[3 - turn] = 0
            break
    assert Counter(seq) == {1: n, 2: n}
    return seq


def check_G():
    # Finite evidence only: figure-eight E9 family (d=10) at listed patterns.
    for L1 in [20, 40]:
        h1 = L1 + 1
        for label, sg, sS in [
            ("blocked", [1] * L1 + [2] * L1, [1] * h1 + [2] * h1),
            ("runs", make_seq(L1), make_seq(h1)),
        ]:
            L, h, d, L1v, h1v, maxm, pg, pS = analyse_fig8(sg, sS)
            assert pg and pS
            # m_need for boundary+cap sufficient condition at these parameters
            dden = Fraction(2402, 75)
            m = 1
            while Fraction(m * m * d * h1v * h1v * (10 ** 9), 1) < dden * 6125 * t_b_max(L) * L1v ** 3:
                m += 1
            print(f"    NUMERIC-INT fig8 {label} L1={L1}: L={L} h={h} max|m|={maxm} m_need={m} "
                  f"tiny_bound={Fraction(L1v,50)} prim=({pg},{pS}) (exact; finite evidence only)")
            assert maxm > m
    print("[ok] [G] fig8 finite instances: E9, primitive, max|m|>m_need at listed (L1,pattern) (finite evidence only)")


def check_H():
    # Audit repairs R1-R3 finite parts (exact; text imports are not checked here).
    # R1 parameter witness to the BT2 m_max=0 proof gap: a=4, block length d=1000,
    # L=a*d=4000 gives a/d=1/250<=4 and T_Bmax=23/3<=1500000/1201, while m=0 is
    # BND-open trivially; so the old premises alone do not force T_Bmax>tstar.
    a, d_block = 4, 1000
    L = a * d_block
    t_b = t_b_max(L)
    tstar = Fraction(1500000, 1201)
    assert t_b == Fraction(23, 3), t_b
    assert Fraction(a, d_block) == Fraction(1, 250)
    assert Fraction(a, d_block) <= 4 and Fraction(a, d_block) < Fraction(200, 49)
    assert t_b <= tstar
    assert 0 < Fraction(588490, 3) * t_b * a ** 3
    print(f"    NUMERIC-INT R1 witness (parameters only, not a pair): a={a} d={d_block} L={L} "
          f"a/d={Fraction(a, d_block)} T_Bmax={t_b}<={tstar}, m=0 BND-open (exact)")
    # R3 witness: (d,L1,h1,m)=(1,1000,1001,2) satisfies (BND) at m=2 (not m=1) but
    # fails the tiny-note condition; the implication factor is >1 for m>=1, h1>L1.
    d, L1, h1, m = 1, 1000, 1001, 2
    L = d * L1
    tiny_rhs = 214375 * t_b_max(L) * L1
    assert tiny_rhs == 1500625000, tiny_rhs
    assert d * 10 ** 9 < tiny_rhs
    for mm, expect in [(1, False), (2, True)]:
        lhs = mm * mm * d * h1 * h1 * (10 ** 9)
        rhs = Fraction(588490, 3) * t_b_max(L) * L1 ** 3
        assert (lhs >= rhs) == expect, (mm, lhs, rhs)
    factor = Fraction(m * m) * Fraction(h1, L1) ** 2 * Fraction(214375, 1) / Fraction(588490, 3)
    assert factor > 1, factor
    print(f"    NUMERIC-INT R3 witness (d,L1,h1,m)=({d},{L1},{h1},{m}): BND true at m=2, false at m=1; "
          f"tiny-note {d * 10 ** 9} < {tiny_rhs} (exact)")
    # R2 gate arithmetic used in Theorem R(i): G=6u+19<=37u/3 for u>=3,
    # (6u+19)/8>=(7/10)(u+1), and 1568<2^60*kappa*(69/100) with kappa=10^-9.
    for u in range(3, 1000):
        assert 6 * u + 19 <= Fraction(37 * u, 3)
        assert Fraction(6 * u + 19, 8) >= Fraction(7, 10) * (u + 1)
    assert Fraction(1568, 1) < Fraction(2 ** 60) * Fraction(1, 10 ** 9) * Fraction(69, 100)
    print("    NUMERIC-INT R2 gate arithmetic: G=6u+19<=37u/3 (u>=3), (6u+19)/8>=(7/10)(u+1) "
          "checked u<1000, 1568<2^60*kappa*69/100 (exact)")
    print("[ok] [H] audit repairs: R1 m_max=0 parameter witness (old premises insufficient; "
          "tiny Thm E1 block corollary excludes case in text), R3 BND implication strictness witness, "
          "R2 (I4) gate arithmetic (exact)")


def main():
    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    check_F()
    check_G()
    check_H()
    print("OK: all tiny3 checks passed")


if __name__ == "__main__":
    raise SystemExit(main())
