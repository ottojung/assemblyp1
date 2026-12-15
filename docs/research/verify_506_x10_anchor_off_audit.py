#!/usr/bin/env python3
"""Independent exact checker for the audit
docs/research/x10-anchor-off-audit-506.md of
docs/research/x10-anchor-off-506.md (#506 milestone 2, exactly eps = 1/20,
slice B = L).

Written from scratch for the audit; it does not import or copy the branch's
verify_506_x10_anchor_off.py.  Standard library and fractions.Fraction only.
Every decision is exact integer/Fraction arithmetic; logarithms are bounded
by explicit rational atanh series (no floating point decides anything).
Block [G] is seeded Monte Carlo and is labelled evidence only.

Blocks:
[A] channel constants, rational log bounds, p_loc (sentinel sum,
    inclusion-exclusion for 17<=L<=30, a transfer DP for L>=31), C_0.
[B] the literal read law for k < L: exhaustive over all reads at small L.
[C] the 16 windows around a singleton are distinct.
[D] a finite analogue of chain rigidity.
[E] exact window means and spurious-hit masses R on the named words, the
    chain clashes, the unboundedness family A^{L-1}C.
[F] the error budget, the majority margin, the Hoeffding union and the
    FKG-free margin.
[G] seeded Monte Carlo of the located gate on A^399 C (evidence only).
"""

import itertools
import random
from collections import Counter, defaultdict
from fractions import Fraction

SIGMA = "ACGT"
CHECKS = 0
Q16 = Fraction(19, 20) ** 16


def check(cond, msg):
    global CHECKS
    if not cond:
        raise SystemExit("FAILED: " + msg)
    CHECKS += 1
    print("[ok]", msg)


def kfac(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


# ------------------------------------------------------- rational log bounds
def _atanh_partial(t, terms):
    return sum(Fraction(t) ** (2 * i + 1) / (2 * i + 1) for i in range(terms))


def _atanh_tail(t, terms):
    t = abs(Fraction(t))
    return t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))


def ln_bounds(z, terms=80):
    """Rigorous rational (lower, upper) bounds for ln z, z > 0."""
    z = Fraction(z)
    t = (z - 1) / (z + 1)
    if t >= 0:
        p = _atanh_partial(t, terms)
        return 2 * p, 2 * (p + _atanh_tail(t, terms))
    p = _atanh_partial(-t, terms)
    return -2 * (p + _atanh_tail(-t, terms)), -2 * p


def ln_lo(z, terms=80):
    return ln_bounds(z, terms)[0]


def ln_hi(z, terms=80):
    return ln_bounds(z, terms)[1]


def kl_lo(p, q, terms=80):
    """Rigorous rational lower bound for D(p||q)."""
    p, q = Fraction(p), Fraction(q)
    return p * ln_lo(p / q, terms) + (1 - p) * ln_lo((1 - p) / (1 - q), terms)


# --------------------------------------------------------------- the model
def windows(S, k):
    L = len(S)
    S2 = S + S
    return [S2[t:t + k] for t in range(L)]


def window_mean(S, w):
    """sum over the cyclic windows e of S of K(e,w) (each occurrence)."""
    k = len(w)
    groups = Counter(windows(S, k))
    tot = Fraction(0)
    for e, mult in groups.items():
        d = sum(1 for x, y in zip(e, w) if x != y)
        tot += mult * Fraction(19, 20) ** (k - d) * Fraction(1, 60) ** d
    return tot


def q_read(S, y):
    """Literal read law at h = L = |y|: uniform start, then K per position."""
    L = len(S)
    tot = Fraction(0)
    for r in range(L):
        pr = Fraction(1)
        for i in range(L):
            pr *= kfac(S[(i + r) % L], y[i])
        tot += pr
    return tot / L


def primitive(S):
    L = len(S)
    return all(S != (S[:d] * (L // d + 1))[:L] for d in range(1, L) if L % d == 0)


def anchor_data(S):
    cnt = Counter(S)
    cands = [a for a in SIGMA if cnt[a] == 1]
    if not cands:
        return None, None, None
    c = min(cands)
    p = S.index(c)
    L = len(S)
    W = [(S + S)[(p - j) % L:(p - j) % L + 16] for j in range(16)]
    return W, c, p


def R_mass(S):
    W, c, p = anchor_data(S)
    if W is None:
        return None
    return sum(window_mean(S, w) - Q16 for w in W)


# ===================================================================== [A]
print("=== [A] channel, p_loc, C_0 ===")
check(kfac("A", "A") + 3 * kfac("A", "C") == 1, "[A] channel row sums to 1")
check(Q16 == Fraction(288441413567621167681, 655360000000000000000),
      "[A] (19/20)^16 = 288441413567621167681/655360000000000000000")
check(Q16 > Fraction(43, 100), "[A] (19/20)^16 > 43/100")
check(kl_lo(Fraction(1, 4), Fraction(43, 100)) >= Fraction(7, 100),
      "[A] D(1/4||43/100) >= 7/100 (rational log bounds)")
check(kl_lo(Fraction(1, 2), Fraction(3, 4)) >= Fraction(1, 7),
      "[A] D(1/2||3/4) >= 1/7")
check(kl_lo(Fraction(1, 4), Fraction(1, 2)) >= Fraction(1, 10),
      "[A] D(1/4||1/2) >= 1/10")
check(ln_lo(2) > Fraction(1, 3) and ln_hi(2) < Fraction(7, 10),
      "[A] 1/3 < ln 2 < 7/10")
check(ln_lo(400) > 2, "[A] ln 400 > 2")

# nearest-corruption law on one side, sentinel 16
pge = {d: Fraction(19, 20) ** (d - 1) / 20 for d in range(1, 16)}
pge[16] = Fraction(19, 20) ** 15
check(sum(pge.values()) == 1, "[A] nearest-corruption law normalises")
p_loc = Fraction(19, 20) * sum(pge[a] * pge[b] for a in pge for b in pge if a + b >= 17)
check(p_loc == Fraction(2019089894973348173767, 2621440000000000000000),
      "[A] p_loc = 2019089894973348173767/2621440000000000000000")
check(p_loc >= Fraction(3, 4), "[A] p_loc >= 3/4")


def p_loc_ie(L):
    tot = Fraction(0)
    for size in range(1, 17):
        for J in itertools.combinations(range(16), size):
            span = J[-1] - J[0]
            tot += (-1) ** (size + 1) * Fraction(19, 20) ** min(L, 16 + span)
    return tot


for L in range(17, 31):
    check(p_loc_ie(L) == p_loc,
          "[A] L = %d: inclusion-exclusion located probability equals p_loc" % L)


def p_loc_dp(L):
    """Transfer DP over the 31 consecutive positions p-15..p+15 (L >= 31)."""
    st = {0: Fraction(1)}
    for _ in range(31):
        ns = defaultdict(Fraction)
        for run, pr in st.items():
            if run >= 16:
                ns[16] += pr
            else:
                ns[min(16, run + 1)] += pr * Fraction(19, 20)
                ns[0] += pr * Fraction(1, 20)
        st = ns
    return sum(pr for run, pr in st.items() if run >= 16)


for L in (31, 32, 50, 400):
    check(p_loc_dp(L) == p_loc,
          "[A] L = %d: transfer-DP located probability equals p_loc" % L)

check(4 * (3 + 2) <= 6 * 3 + 6 * Fraction(1, 3),
      "[A] 4(u+2) <= 6(u+ln L) at u = 3, using ln L >= ln 2 > 1/3")
check(4 * (3 + 2) <= 6 * (3 + ln_lo(2)),
      "[A] 4(u+2) <= 6(u+ln L) at u = 3, L = 2 with a rational ln 2")
for u in (3, 4, 5, 10, 100):
    for L in (2, 17, 400, 10 ** 6):
        check(4 * (u + 2) <= 6 * (u + ln_lo(L)),
              "[A] u = %d, L = %d: 4(u+2) <= 6(u+ln L)" % (u, L))

# ===================================================================== [B]
print("=== [B] literal read law for k < L (exhaustive at small L) ===")
for L, S in ((3, "AAC"), (4, "AACA")):
    ys = ["".join(t) for t in itertools.product(SIGMA, repeat=L)]
    qs = {y: q_read(S, y) for y in ys}
    check(sum(qs.values()) == 1, "[B] q_S normalises, L = %d" % L)
    for k in (2, 3):
        if k > L:
            continue
        for w in {"".join(t) for t in itertools.product(SIGMA, repeat=k)}:
            emp = sum(qs[y] * len([t for t in range(L) if windows(y, k)[t] == w])
                      for y in ys)
            check(emp == window_mean(S, w),
                  "[B] L = %d, k = %d, w = %s: E[count_k(w)]/n = sum_e K(e,w)"
                  % (L, k, w))

# ===================================================================== [C]
print("=== [C] 16 windows around a singleton are distinct ===")


def distinct_windows_ok(S):
    L = len(S)
    cnt = Counter(S)
    for p in range(L):
        if cnt[S[p]] == 1:
            W = [(S + S)[(p - j) % L:(p - j) % L + 16] for j in range(16)]
            if len(set(W)) != 16:
                return False
    return True


for L in (16, 17):
    words = ["".join(t) for t in itertools.product("AC", repeat=L)]
    check(all(distinct_windows_ok(S) for S in words),
          "[C] exhaustive binary L = %d: the 16 windows around a singleton are distinct" % L)
for S in ("GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA",
          "C" + "A" * 15 + "G" + "A" * 16,
          "A" * 300 + "C" + "G" + "A" * 298,
          "A" * 399 + "C",
          "AAAAAATGAAAAAAAAAAAAAAAAAAAAATATACAAAAAA"):
    check(distinct_windows_ok(S), "[C] named word L = %d: distinct" % len(S))

# ===================================================================== [D]
print("=== [D] finite analogue of chain rigidity ===")
for k in (2, 3):
    tested = bad = 0
    for L in range(k, 2 * k + 1):
        for S in ("".join(t) for t in itertools.product("AC", repeat=L)):
            cnt = Counter(S)
            for p in range(L):
                if cnt[S[p]] != 1:
                    continue
                W = {(S + S)[(p - j) % L:(p - j) % L + k] for j in range(k)}
                for Vt in itertools.product("AC", repeat=2 * k - 1):
                    V = "".join(Vt)
                    if V[k - 1] != S[p]:
                        continue
                    Ahat = {V[k - 1 - j:2 * k - 1 - j] for j in range(k)}
                    if not W <= Ahat:
                        continue
                    offs = [[q for q in range(k) if w[q] == S[p]] for w in Ahat]
                    bij = all(len(o) == 1 for o in offs) and len({o[0] for o in offs}) == len(Ahat)
                    if bij:
                        tested += 1
                        if Ahat != W:
                            bad += 1
    check(bad == 0,
          "[D] k = %d: %d bijective chains containing all true windows equal them" % (k, tested))

# ===================================================================== [E]
print("=== [E] exact means, spurious-hit mass, clashes ===")
Sstar = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
W33 = "C" + "A" * 15 + "G" + "A" * 16
L600 = "A" * 300 + "C" + "G" + "A" * 298
S40 = "AAAAAATGAAAAAAAAAAAAAAAAAAAAATATACAAAAAA"
S400T = ("GATGGAAAGAGAAATTATGGAAAGTTATGATAAAAGATTTATAAGGAGATGTATAATGGCTGGAGATAGATTGAATATAAAATATGTAATAGAGGATTTGAGTAAAAAAGTTATATGTAGAGAAAGAGAGGTGGTATAAAGAAAAAAAAGAAAAAAAAAAAAAAAAAAAATAAATAAGGTAAATTGTAAGATAAGAATAAAAATTAAGAAATAAGAAAAATAGTAAGAAGTGGGAGGAAAGAGAAATGAAAATATTAGAGTGATGGAATTAAAGATAGTATTGAAAGTAAATGGAATTAAATGTTAAATTTAAAGAAGATATTAAGGATATAGGAATGTAGGAATTGTTGGAAAAGGTAATATTAAAAATTAAAAAAGAAGGAGGGGTAAAATGTAAGGT")
tmp = ["A"] * 2000
tmp[0], tmp[100], tmp[300] = "T", "C", "G"
S_U = "".join(tmp)
S400 = "A" * 399 + "C"

# A^16 C
R = R_mass("A" * 16 + "C")
check(R == Fraction(799006685782884121, 5120000000000000000),
      "[E] A^16 C (L=17): R = 799006685782884121/5120000000000000000 <= 1/4")
check(R <= Fraction(1, 4), "[E] A^16 C: R <= 1/4")

# class members S*, S40, S400T
for name, S, Rexact in (
        ("S*", Sstar, Fraction(69423884163759289897, 1244160000000000000000)),
        ("S40", S40, Fraction(63506497827175170349, 29859840000000000000000)),
        ("S400T", S400T, Fraction(882273293768861099, 220399211520000000000000000))):
    W, c, p = anchor_data(S)
    check(W is not None and len(set(W)) == 16, "[E] %s: c = %s is a singleton, 16 anchor windows" % (name, c))
    check(primitive(S), "[E] %s: primitive" % name)
    check(len(set(windows(S, 16))) < len(S), "[E] %s: not in H^(16)" % name)
    R = R_mass(S)
    check(R == Rexact, "[E] %s: exact R = %s" % (name, Rexact))
    check(R <= Fraction(1, 4), "[E] %s: R <= 1/4" % name)
check(len(S400T) == 400 and Counter(S400T)["C"] == 1, "[E] S400T has length 400 and one C")

# W33 in H^(16), R > 1/4
check(len(set(windows(W33, 16))) == 33, "[E] W33 is in H^(16)")
R33 = R_mass(W33)
check(R33 == Fraction(799006685782884121, 2560000000000000000),
      "[E] W33: exact R = 799006685782884121/2560000000000000000")
check(R33 > Fraction(1, 4), "[E] W33: R > 1/4 (the condition is sufficient, not necessary)")

# S_U
W, c, p = anchor_data(S_U)
check(c == "C" and p == 100, "[E] S_U: c = C at p = 100")
check(Counter(windows(S_U, 16))["A" * 16] == 1952, "[E] S_U: A^16 occurs 1952 times")
check(len(set(windows(S_U, 16))) < len(S_U), "[E] S_U not in H^(16)")
mC = window_mean(S_U, "C" + "A" * 15)
mCG = window_mean(S_U, "CG" + "A" * 14)
check(mC == Fraction(1908826972335310165069, 122880000000000000000),
      "[E] S_U: mean(C A^15) = 1908826972335310165069/122880000000000000000")
check(mCG == Fraction(103408286333690108081, 368640000000000000000),
      "[E] S_U: mean(C G A^14) = 103408286333690108081/368640000000000000000")
check(mCG > Fraction(1, 4) and mCG < mC and "C" + "A" * 15 != "CG" + "A" * 14,
      "[E] S_U: two distinct offset-0 words above n/4")
RS_U = R_mass(S_U)
check(RS_U == Fraction(29675907316662099138061, 122880000000000000000),
      "[E] S_U: exact R = 29675907316662099138061/122880000000000000000 = 241.503...")
# the rigorous [0,L] Chernoff exponent for count(C G A^14) < n/4 is too small
DcgL = kl_lo(Fraction(1, 4 * 2000), mCG / 2000)
check(DcgL * 4 * 2000 * 5 < Fraction(7, 10) * 5,
      "[E] S_U: the rigorous [0,L] exponent is below 0.7(u+2) at u=3, so the second-word threshold step is not proved")

# L = 600 witness
W, c, p = anchor_data(L600)
check(c == "C" and p == 300, "[E] L=600: c = C at p = 300")
check(Counter(windows(L600, 16))["A" * 16] == 583, "[E] L=600: A^16 occurs 583 times")
check(len(set(windows(L600, 16))) < 600, "[E] L=600: not in H^(16)")
mF0 = window_mean(L600, "C" + "A" * 15)
mW0 = window_mean(L600, "CG" + "A" * 14)
check(mF0 == Fraction(1248931555845572395241, 276480000000000000000),
      "[E] L=600: mean(C A^15) = 1248931555845572395241/276480000000000000000")
check(mW0 == Fraction(3445451841305859365573, 6635520000000000000000),
      "[E] L=600: mean(C G A^14) = 3445451841305859365573/6635520000000000000000")
check(mF0 > Fraction(1, 2) and mW0 > Fraction(1, 2),
      "[E] L=600: two distinct offset-0 words both above 1/2")
R600 = R_mass(L600)
check(R600 == Fraction(37736242496541452827489, 6635520000000000000000),
      "[E] L=600: exact R = 37736242496541452827489/6635520000000000000000 = 5.687...")
D600 = kl_lo(Fraction(1, 2400), mF0 / 600)
check(D600 * 2400 * 5 >= Fraction(7, 10) * 5,
      "[E] L=600: [0,L] exponent D(1/(4L)||mean/L)*4L(u+2) >= 0.7(u+2) at u=3")

# A^399 C: not in the R <= 1/4 class
check(Counter(windows(S400, 16))["A" * 16] == 384, "[E] A^399 C: A^16 occurs 384 times")
R400 = R_mass(S400)
check(R400 == Fraction(5833547812900836967421, 122880000000000000000),
      "[E] A^399 C: exact R = 5833547812900836967421/122880000000000000000 = 47.47...")
check(R400 > Fraction(1, 4), "[E] A^399 C: R > 1/4 (outside the class, so the MC abstention is no counterexample)")

# R unbounded: the explicit family A^{L-1} C
for L in (100, 1000):
    S = "A" * (L - 1) + "C"
    lower = 15 * (L - 16) * Fraction(19, 20) ** 15 / 60
    check(R_mass(S) >= lower,
          "[E] A^{L-1} C: R >= 15(L-16)(19/20)^15/60 = %s (grows with L)" % float(lower))
check(R_mass("A" * 999 + "C") > 100, "[E] A^{999} C: R > 100 (R is unbounded)")

# ===================================================================== [F]
print("=== [F] error budget ===")
u = 3
check(Fraction(1, 2 ** (u + 1)) + 2 * Fraction(1, 2 ** (u + 3))
      == Fraction(3, 4) * Fraction(1, 2 ** u),
      "[F] 2^-(u+1) + 2*2^-(u+3) = 3/4 * 2^-u")
R = Fraction(1, 4)
Eg = (p_loc - R) * Fraction(19, 20)
Ev = (1 - p_loc) + Fraction(1, 20)
margin = Eg - Ev
check(margin > 0, "[F] R = 1/4: margin = %s > 0" % margin)
check(margin == Fraction(11242425903960578776913, 52428800000000000000000),
      "[F] R = 1/4: exact margin = 11242425903960578776913/52428800000000000000000 = 0.21443...")
R0 = p_loc - ((1 - p_loc) + Fraction(1, 20)) / Fraction(19, 20)
check(R0 == Fraction(23694265903960578776913, 49807360000000000000000),
      "[F] the margin vanishes exactly at R0 = 0.475718...")
check(margin_at := (p_loc - R0) * Fraction(19, 20) - (1 - p_loc) - Fraction(1, 20) == 0,
      "[F] margin(R0) = 0")

# Hoeffding union L exp(-n margin^2/2) <= 2^-(u+3), n = 4L(u+2):
# the ratio is decreasing in L >= 17 and in u >= 3, so L = 17, u = 3 decides.
check(34 * margin ** 2 > Fraction(7, 10), "[F] 2*17*margin^2 > 0.7 > ln 2")
check(10 * margin ** 2 * 17 > 1, "[F] the ratio's L-maximum 1/(2(u+2)m^2) is below 17")
L0, u0 = 17, 3
n0 = 4 * L0 * (u0 + 2)
check(n0 * margin ** 2 / 2 >= ln_hi(L0) + (u0 + 3) * ln_hi(2),
      "[F] L = 17, u = 3: n margin^2/2 >= ln L + (u+3) ln 2")

# FKG-free margin (see the audit): E[G] >= E[C] - n/20 gives
# margin_safe = 2 p_loc - 1 - R - 1/10.
ms = 2 * p_loc - 1 - R - Fraction(1, 10)
check(ms > 0, "[F] FKG-free margin at R = 1/4 is %s > 0" % ms)
check(ms == Fraction(249617894973348173767, 1310720000000000000000),
      "[F] FKG-free margin = 249617894973348173767/1310720000000000000000 = 0.19044...")
for L in (400, 10 ** 4):
    check(4 * L * (3 + 2) * ms ** 2 / 2 >= ln_hi(L) + 6 * ln_hi(2),
          "[F] FKG-free union holds at L = %d, u = 3" % L)

# ------------------------------------------------------------------ [F2]
# R-AO1: the monotonicity of C = {located at p-x} used for FKG is false in
# an exact small analogue, while the conditional uncorrupted bound >= 19/20
# survives the exact toy search.
print("=== [F2] the FKG monotonicity step (R-AO1) ===")


def toy_located_at(y, x, S, p, k):
    L = len(S)
    W = [(S + S)[(p - j) % L:(p - j) % L + k] for j in range(k)]
    y2 = y + y
    hits = []
    for t in range(L):
        w = y2[t:t + k]
        for j in range(k):
            if w == W[j]:
                hits.append((t + j) % L)
    if not hits:
        return None
    return hits[0] if len(set(hits)) == 1 else "SKIP"


def toy_read(truth, D):
    return "".join(("C" if truth[q] == "A" else "A") if D[q] else truth[q]
                   for q in range(len(truth)))


S_toy, p_toy, k_toy, x_toy = "AAACAAA", 3, 3, 0
truth = S_toy
D_bad = (1, 1, 0, 0, 0, 1, 1)
check(toy_located_at(toy_read(truth, D_bad), x_toy, S_toy, p_toy, k_toy) == (p_toy - x_toy) % len(S_toy),
      "[F2] analogue: C holds with the corruption set %s" % (D_bad,))
D_less = tuple(0 if q == 0 else D_bad[q] for q in range(len(D_bad)))
check(toy_located_at(toy_read(truth, D_less), x_toy, S_toy, p_toy, k_toy) != (p_toy - x_toy) % len(S_toy),
      "[F2] analogue: C fails after removing the corruption at 0 (C is not decreasing)")


def toy_conditional_search(maxL=7):
    eps = Fraction(1, 20)
    best = None
    for L in range(4, maxL + 1):
        for tup in itertools.product("AC", repeat=L):
            S = "".join(tup)
            if S.count("C") != 1:
                continue
            p = S.index("C")
            for k in (2, 3, 4):
                if k > L:
                    continue
                W = [(S + S)[(p - j) % L:(p - j) % L + k] for j in range(k)]
                if len(set(W)) < k:
                    continue
                PC = Fraction(0)
                joint = {r: Fraction(0) for r in range(L)}
                for x in range(L):
                    tr = (S + S)[x:x + L]
                    for D in itertools.product([0, 1], repeat=L):
                        pr = Fraction(1)
                        for q, d in enumerate(D):
                            pr *= eps if d else (1 - eps)
                        y = toy_read(tr, D)
                        if toy_located_at(y, x, S, p, k) != (p - x) % L:
                            continue
                        PC += pr
                        for r in range(L):
                            if D[(p - x + r) % L] == 0:
                                joint[r] += pr
                if PC == 0:
                    continue
                for r in range(L):
                    ratio = joint[r] / PC
                    if best is None or ratio < best[0]:
                        best = (ratio, S, k, r)
    return best


best = toy_conditional_search()
check(best[0] >= Fraction(19, 20),
      "[F2] toy search: min P[not corrupted at r | C] = %s >= 19/20 (at %s, k=%d, r=%d)"
      % (best[0], best[1], best[2], best[3]))
check(best[0] == Fraction(361, 363),
      "[F2] toy search: the minimum is the recorded 361/363")

# ===================================================================== [G]
print("=== [G] seeded Monte Carlo of the located gate on A^399 C (evidence only) ===")


def gen_reads(S, n, rng):
    L = len(S)
    out = []
    for _ in range(n):
        x = rng.randrange(L)
        y = list(S[x:] + S[:x])
        for i in range(L):
            if rng.random() < 1 / 20:
                old = y[i]
                y[i] = rng.choice([ch for ch in SIGMA if ch != old])
        out.append("".join(y))
    return out


def located_fraction(reads, L):
    n = len(reads)
    Na = Counter()
    for y in reads:
        Na.update(y)
    mhat = {a: round((Na[a] / n - L / 60) / (14 / 15)) for a in SIGMA}
    cands = [a for a in SIGMA if mhat[a] == 1]
    if not cands:
        return 0.0, 0
    c = min(cands)
    cnt = Counter()
    for y in reads:
        y2 = y + y
        for t in range(L):
            cnt[y2[t:t + 16]] += 1
    Ahat = {w for w, k in cnt.items() if c in w and k >= n / 4}
    located = 0
    for y in reads:
        idx = None
        ok = True
        y2 = y + y
        for t in range(L):
            w = y2[t:t + 16]
            if w in Ahat:
                offs = [j for j in range(16) if w[j] == c]
                if len(offs) != 1:
                    ok = False
                    break
                i = (t + offs[0]) % L
                if idx is None:
                    idx = i
                elif idx != i:
                    ok = False
                    break
        if ok and idx is not None:
            located += 1
    return located / n, len(Ahat)


rng = random.Random(506)
reads = gen_reads(S400, 2000, rng)
frac, na = located_fraction(reads, 400)
check(na == 16 and frac < 0.5,
      "[G] MC (evidence only): A^399 C, |Ahat| = %d, located fraction %.4f < 1/2" % (na, frac))

print("all checks passed (%d recorded checks)" % CHECKS)
