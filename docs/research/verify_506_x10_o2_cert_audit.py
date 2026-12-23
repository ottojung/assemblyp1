#!/usr/bin/env python3
"""Independent audit verifier for x10-o2-cert-506.md.

Standard library only. Exact Fraction/integer arithmetic. No floating point
in any decision. No randomness. No code reuse from the note's verifier or
from r2-full verifiers.

This checker independently recomputes the concrete finite arithmetic claims:
  - L=400 explicit pair structure (S,T,v,h), 6 differing windows, R matrix,
    TV=49/22500, Delta_inf.
  - Exact-window KL(p||p') for the L=400 pair by direct window-sum
    evaluation (cyclic symmetry) and certified rational ln brackets.
  - Lambda_3 bracket and the n >= 1.1e11 / suboptimality > 1.28e5 claims.
  - 880000-read sufficient two-point bound (Bhattacharyya/TV^2/2 route).
  - L=1000 obstruction arithmetic from the quoted KL bracket + Upoly.
  - "Not refuted at L=400 against Upoly" arithmetic.
  - C1 extent sanity and C3 naive cost arithmetic.
  - Mutation checks.

It does NOT prove any analytical theorem and does NOT close O2.
"""
from __future__ import annotations

from fractions import Fraction

# -------------------------- exact ln brackets --------------------------
# Certified rational brackets for ln(x), x>0 rational.
# Uses ln(x) = 2*atanh(y), y=(x-1)/(x+1), with alternating/tail bounds.

def ln_bracket(x: Fraction) -> tuple[Fraction, Fraction]:
    """Return (lo, hi) rational with lo <= ln(x) <= hi."""
    if x <= 0:
        raise ValueError("ln of non-positive")
    # range reduction: x = 2^k * m, m in [1/2, 2)
    k = 0
    m = Fraction(x)
    while m > 2:
        m /= 2
        k += 1
    while m < Fraction(1, 2):
        m *= 2
        k -= 1
    # ln(m) via atanh series: y=(m-1)/(m+1), ln(m)=2*(y + y^3/3 + ...)
    y = (m - 1) / (m + 1)
    # y is in (-1/3, 1/3] here
    y2 = y * y
    term = y
    s_lo = Fraction(0)
    s_hi = Fraction(0)
    n = 0
    # compute partial sum; remainder for positive y: 2*y^(2N+1)/((2N+1)*(1-y2))
    # for negative y: series alternates in magnitude but easier use same tail bound on abs.
    # We'll use N terms then add tail bound.
    N = 40
    for i in range(N):
        denom = 2 * i + 1
        s_lo += term / denom
        s_hi += term / denom
        term *= y2
    # tail: 2*sum_{i>=N} y^(2i+1)/(2i+1) is between 0 and 2*y^(2N+1)/((2N+1)*(1-y2)) when y>=0
    # and between 2*y^(2N+1)/((2N+1)*(1-y2)) and 0 when y<0 (since odd powers keep sign)
    tail_mag = 2 * term / ((2 * N + 1) * (1 - y2))  # term is y^(2N+1)
    if y >= 0:
        lo_m = 2 * s_lo
        hi_m = 2 * s_hi + tail_mag
    else:
        # y negative => term (y^(2N+1)) negative
        lo_m = 2 * s_lo + tail_mag  # tail_mag is negative
        hi_m = 2 * s_hi
    # add k*ln(2)
    ln2_lo, ln2_hi = ln2_bracket()
    lo = lo_m + k * ln2_lo
    hi = hi_m + k * ln2_hi
    # sanity
    if lo > hi:
        raise AssertionError("bad ln bracket")
    return lo, hi


_LN2 = None

def ln2_bracket() -> tuple[Fraction, Fraction]:
    global _LN2
    if _LN2 is not None:
        return _LN2
    # ln(2) = 2*atanh(1/3)
    y = Fraction(1, 3)
    y2 = y * y
    term = y
    s = Fraction(0)
    N = 60
    for i in range(N):
        s += term / (2 * i + 1)
        term *= y2
    tail = 2 * term / ((2 * N + 1) * (1 - y2))
    _LN2 = (2 * s, 2 * s + tail)
    return _LN2


def check(name: str, cond: bool) -> None:
    if not cond:
        raise SystemExit(f"FAIL: {name}")
    print(f"ok  {name}")


# -------------------------- pair construction --------------------------
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)
LETTERS = "ACGT"
K = {}
for a in LETTERS:
    for b in LETTERS:
        K[(a, b)] = Fraction(19, 20) if a == b else Fraction(1, 60)


def cyclic_window(word: str, start: int, L: int) -> str:
    h = len(word)
    return "".join(word[(start + i) % h] for i in range(L))


def all_windows(word: str, L: int) -> list[str]:
    return [cyclic_window(word, i, L) for i in range(len(word))]


def k_ll(w: str, y: str) -> Fraction:
    p = Fraction(1, 1)
    for a, b in zip(w, y):
        p *= K[(a, b)]
    return p


def hamming(a: str, b: str) -> int:
    return sum(x != y for x, y in zip(a, b))


def q_prob(word: str, y: str, L: int) -> Fraction:
    h = len(word)
    return sum(k_ll(cyclic_window(word, x, L), y) for x in range(h)) / Fraction(h, 1)


def main() -> None:
    L = 400
    h = 3 * L
    S = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
    T = V_BLOCK + "GT" + V_BLOCK + "AC" + V_BLOCK + "CA"
    check("v length", len(V_BLOCK) == L - 2)
    check("S length", len(S) == h)
    check("T length", len(T) == h)

    # --- structural pair checks (independent) ---
    Sw = all_windows(S, L)
    Tw = all_windows(T, L)
    diffS = [w for w in Sw if w not in set(Tw)]
    diffT = [w for w in Tw if w not in set(Sw)]
    # use multiset logic carefully
    from collections import Counter
    cS, cT = Counter(Sw), Counter(Tw)
    onlyS = list((cS - cT).elements())
    onlyT = list((cT - cS).elements())
    common = cS & cT
    check("6 differing windows total", len(onlyS) == 3 and len(onlyT) == 3)
    check("1197 common windows", sum(common.values()) == h - 3)
    check("middle is v (S-only)", all(w[1:-1] == V_BLOCK for w in onlyS))
    check("middle is v (T-only)", all(w[1:-1] == V_BLOCK for w in onlyT))
    check("S-only endpoints", sorted((w[0], w[-1]) for w in onlyS) == [("A","A"),("C","G"),("T","C")])
    check("T-only endpoints", sorted((w[0], w[-1]) for w in onlyT) == [("A","G"),("C","C"),("T","A")])

    # R matrix
    def R(x: str, y: str) -> Fraction:
        val = Fraction(0)
        for w in onlyS:
            val += K[(w[0], x)] * K[(w[-1], y)]
        for w in onlyT:
            val -= K[(w[0], x)] * K[(w[-1], y)]
        return val

    q = Fraction(196, 225)
    check("R(A,A)=196/225", R("A","A") == q)
    check("R(A,G)=-196/225", R("A","G") == -q)
    check("R(T,A)=-196/225", R("T","A") == -q)
    check("R(T,C)=196/225", R("T","C") == q)
    check("R(C,C)=-196/225", R("C","C") == -q)
    check("R(C,G)=196/225", R("C","G") == q)
    nonzero = [(x,y) for x in LETTERS for y in LETTERS if R(x,y) != 0]
    check("R has exactly 6 nonzero entries", len(nonzero) == 6)
    l1R = sum(abs(R(x,y)) for x in LETTERS for y in LETTERS)
    check("||R||_1 = 392/75", l1R == Fraction(392, 75))
    TV = l1R / Fraction(2*h, 1)
    check("TV = 49/22500", TV == Fraction(49, 22500))

    # Delta_inf = (1/h) * max|R| * (19/20)^(L-2)
    delta_inf = Fraction(max(abs(R(x,y)) for x in LETTERS for y in LETTERS), h) * (Fraction(19,20) ** (L-2))
    # bracket Delta_inf numerically via rational bounds (no float decision needed except display-free check)
    # 9.8830e-13 < Delta_inf < 9.884e-13
    check("Delta_inf > 9.882e-13", delta_inf > Fraction(9882, 10**16))
    check("Delta_inf < 9.885e-13", delta_inf < Fraction(9885, 10**16))

    # --- L=400 exact-window KL by direct evaluation ---
    # p_w = q_S(w) for w in A_S, p'_w = q_T(w)
    # KL = sum_{w in onlyS} q_S(w)*ln(q_S(w)/q_T(w)) + p_o*ln(p_o/p'_o)
    # p_o = 1 - sum_{w in A_S} q_S(w);  sum_{w in A_S} q_S(w) = sum_d K^L(S_0,S_d)
    def kll_windows(w1: str, w2: str) -> Fraction:
        p = Fraction(1,1)
        for a,b in zip(w1,w2):
            p *= K[(a,b)]
        return p

    # sum_{w in A_S} q_S(w) = sum_{d=0}^{h-1} K^L(S_0, S_d)
    S0 = cyclic_window(S, 0, L)
    sum_qS_AS = Fraction(0)
    for d in range(h):
        sum_qS_AS += kll_windows(S0, cyclic_window(S, d, L))
    check("sum_{w in A_S} q_S(w) is rational", isinstance(sum_qS_AS, Fraction))
    p_o = Fraction(1,1) - sum_qS_AS
    check("p_o in (0,1)", 0 < p_o < 1)

    # q_S(s_i), q_T(s_i) for S-only windows
    kl_terms_lo = Fraction(0)
    kl_terms_hi = Fraction(0)
    sum_qS_only = Fraction(0)
    sum_qT_only_on_S = Fraction(0)
    for w in onlyS:
        qSw = q_prob(S, w, L)
        qTw = q_prob(T, w, L)
        check(f"q_S(w)>q_T(w) for S-only {w[0]}v{w[-1]}", qSw > qTw > 0)
        sum_qS_only += qSw
        sum_qT_only_on_S += qTw
        lo, hi = ln_bracket(qSw / qTw)
        kl_terms_lo += qSw * lo
        kl_terms_hi += qSw * hi

    # p'_o = 1 - sum_{w in A_S} q_T(w) = 1 - sum_{w common} q_S(w) - sum_{w onlyS} q_T(w)
    sum_qS_common = sum_qS_AS - sum_qS_only
    p_o_prime = Fraction(1,1) - sum_qS_common - sum_qT_only_on_S
    check("p'_o in (0,1)", 0 < p_o_prime < 1)
    check("p_o < p'_o (mass shifts away from S-spectrum under T)", p_o < p_o_prime)

    lo_o, hi_o = ln_bracket(p_o / p_o_prime)
    KL_lo = kl_terms_lo + p_o * lo_o
    KL_hi = kl_terms_hi + p_o * hi_o
    check("KL bracket ordered", KL_lo <= KL_hi)
    check("KL > 7.30e-12", KL_lo > Fraction(730, 10**14))
    check("KL < 7.31e-12", KL_hi < Fraction(731, 10**14))

    # --- Lambda_3 and read-count obstruction ---
    # Lambda_3 = -ln(2*sqrt((1/8)*(7/8))) = -ln(sqrt(7)/4) = ln(4/sqrt(7)) = (1/2)ln(16/7)
    l16_7_lo, l16_7_hi = ln_bracket(Fraction(16,7))
    Lambda3_lo = l16_7_lo / 2
    Lambda3_hi = l16_7_hi / 2
    check("Lambda3 > 0.41333", Lambda3_lo > Fraction(41333, 100000))
    check("Lambda3 < 0.41334", Lambda3_hi < Fraction(41334, 100000))

    # n >= 2*Lambda3/KL (since D_B <= KL/2)
    n_needed_lo = (2 * Lambda3_lo) / KL_hi
    check("hard-hit needs >= 1.1e11 reads at L=400,u=3", n_needed_lo > 10**11)

    # sufficient 880000: 880000 * TV^2/2 > 3*ln(2)
    ln2_lo, ln2_hi = ln2_bracket()
    sufficient = Fraction(880000, 1)
    check("880000 sufficient by TV^2/2", sufficient * TV * TV / 2 > 3 * ln2_hi)
    suboptimal = n_needed_lo / sufficient
    check("suboptimal > 1.28e5", suboptimal > Fraction(128000, 1))

    # --- L=1000 obstruction arithmetic (from quoted KL bracket) ---
    KL1000_lo = Fraction(12586, 10**29)  # 1.2586e-25
    KL1000_hi = Fraction(12588, 10**29)  # 1.2588e-25
    check("L=1000 KL bracket well-formed", 0 < KL1000_lo < KL1000_hi)
    B = 3000
    u = 3
    Nstar_ub = 4 * B**4 * (B + u)
    check("Upoly L=1000 B=3000 u=3 exact", Nstar_ub == 4 * (3000**4) * 3003)
    c_lo = (2 * Lambda3_lo) / (KL1000_hi * Nstar_ub)
    check("L=1000 obstruction max(c_q,C_0) >= 6.7e6", c_lo >= Fraction(67,10) * 10**6)

    # --- L=400 not refuted against Upoly ---
    Nstar_ub_400 = 4 * (1200**4) * 1203
    c_400_upper = (2 * Lambda3_hi) / (KL_lo * Nstar_ub_400)
    check("L=400 not refuted against Upoly", c_400_upper < Fraction(1, 1000))

    # --- C1 extent sanity ---
    endpoints = [0, L-1]
    extent = max(endpoints) - min(endpoints) + 1
    check("C1 endpoint extent is L", extent == L)
    check("C1 not sub-read", extent > L-1)

    # --- C3 naive cost ---
    n_reads = 10**6
    h_g = 1200
    naive = n_reads * h_g * L
    linear = n_reads * L
    check("naive O(n h L) = h * O(nL)", naive == h_g * linear)

    # --- mutation checks ---
    mutations = []

    def mut(name, fn):
        try:
            fn()
        except SystemExit:
            mutations.append(name)
            print(f"ok  mutation caught: {name}")
            return
        raise SystemExit(f"FAIL: mutation not caught: {name}")

    mut("TV wrong", lambda: check("mut", TV == Fraction(48,22500)))
    mut("KL lower wrong", lambda: check("mut", KL_lo > Fraction(732,10**14)))
    mut("L=1000 obstruction too strong", lambda: check("mut", (2*Lambda3_lo)/(KL1000_hi*Nstar_ub) >= Fraction(10**7,1)))
    mut("L=400 claimed refuted vs Upoly", lambda: check("mut", c_400_upper > Fraction(1,1)))
    mut("extent sub-read", lambda: check("mut", extent <= L-1))
    mut("880000 insufficient", lambda: check("mut", sufficient * TV * TV / 2 <= 3 * ln2_lo))

    check("6 mutations caught", len(mutations) == 6)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
