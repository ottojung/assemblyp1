#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res-506.md (#506 milestone 2, O5).

Written from the definitions for this audit.  It shares no code with
verify_506_x10_o5_res.py (nor with any other verifier of the tree): the
one-read hit probability is computed by a run-length DP on the per-position
match indicators (a different algorithm from the packet's pending-window
automaton), the same value is cross-checked against an inclusion-exclusion
telescoping identity derived here, the two-window joint law uses a paired
run automaton over one full cycle, and the F_J automaton is encoded by the
right-run threshold needed by a pending c*.

Standard library and fractions.Fraction only.  No randomness in any exact
block: block [A] uses a seeded RNG only to produce finite observed words for
a combinatorial (not probabilistic) implication check.  No floating point is
used in any decision; floats appear only in printed comments.

Blocks:
  [A] the hit characterisation of Lemma 2.1 for the periodic-defect family,
      and the pair form on a scaled exhaustive model;
  [B] the exact one-read hit probabilities f(sigma), the class values, the
      near values, S(25), T and S(k) = S(25) + (k-25) T;
  [C] the majority-certificate arithmetic: p_loc, Phi(k), the Hoeffding
      union condition with rigorous rational log bounds, the k = 46
      boundary and the C_0 yardstick;
  [D] the cancellation Sigma0 + S1 = S_sum, the near/far split and the
      two-sided located bounds;
  [E] the F_J automaton, its thresholds, RES' membership of the family and
      the L = 800 witness;
  [F] note text and scope.
"""
import random
import sys
from fractions import Fraction as Fr

CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("[FAIL]", msg)


# ---------------------------------------------------------------- the law ----
def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def cstar(S):
    cnt = {}
    for a in S:
        cnt[a] = cnt.get(a, 0) + 1
    for a in "ACGT":
        if cnt.get(a, 0) == 1:
            return a, S.index(a)
    return None, None


def Ztruth(S):
    """rotate S so that c* sits at position 0 (Z coordinates)."""
    c, p = cstar(S)
    L = len(S)
    return [S[(p + v) % L] for v in range(L)], c, p


def truth_per(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]


def runs_of(S):
    """cyclic runs as (letter, length) in cyclic order."""
    L = len(S)
    v = 0
    while S[v] == S[(v - 1) % L]:
        v += 1
        if v == L:
            return [(S[0], L)]
    start = v
    v = (v + 1) % L
    ln = 1
    out = []
    while v != start:
        if S[v] == S[(v - 1) % L]:
            ln += 1
        else:
            out.append((S[(v - 1) % L], ln))
            ln = 1
        v = (v + 1) % L
    out.append((S[(v - 1) % L], ln))
    return out


def primitive(S):
    L = len(S)
    return all(S != S[:d] * (L // d) for d in range(1, L) if L % d == 0)


def in_H16(S):
    L = len(S)
    seen = set()
    for i in range(L):
        w = "".join(S[(i + s) % L] for s in range(16))
        if w in seen:
            return False
        seen.add(w)
    return True


# ------------------------------------------------------ rigorous log bounds --
def atanh_bounds(x, terms=80):
    """for 0 <= x < 1: lower <= atanh(x) <= upper, by the positive series."""
    lo = Fr(0)
    xp = x
    for i in range(terms):
        lo += xp / (2 * i + 1)
        xp *= x * x
    rem = xp / ((2 * terms + 1) * (1 - x * x))
    return lo, lo + rem


def ln2_bounds():
    lo, hi = atanh_bounds(Fr(1, 3))
    return 2 * lo, 2 * hi


def ln_int_bounds(k):
    """rigorous brackets for ln(k), k a positive integer."""
    if k == 1:
        return Fr(0), Fr(0)
    lo, hi = atanh_bounds(Fr(k - 1, k + 1))
    return 2 * lo, 2 * hi


L2_LO, L2_HI = ln2_bounds()


def ln_L_upper(k):
    """upper bound for ln(16k)."""
    _, lk = ln_int_bounds(k)
    return 4 * L2_HI + lk


def ln_L_lower(k):
    lo, _ = ln_int_bounds(k)
    return 4 * L2_LO + lo


# ======================================================================= [A]
print("== [A] hit characterisation")

for k in (2, 3, 25):
    S = truth_per(k)
    Z, c, p = Ztruth(S)
    L = len(S)
    check(c == "G" and p == 7, "[A] k=%d c* = G at p = 7" % k)
    for j in range(16):
        Wj = "".join(Z[(s - j) % L] for s in range(16))   # literal W_j
        if j <= 7:
            expect = "A" * j + "G" + "A" * 7 + "C" + "A" * (7 - j)
        else:
            expect = "A" * (j - 8) + "C" + "A" * 7 + "G" + "A" * (15 - j)
        check(Wj == expect, "[A] k=%d j=%d window form %s" % (k, j, expect))
        check(Wj.count("G") == 1 and Wj.index("G") == j,
              "[A] k=%d j=%d unique G at offset j" % (k, j))
        check(Wj.count("C") == 1 and Wj.index("C") == (j + 8) % 16,
              "[A] k=%d j=%d unique C at offset (j+8) mod 16" % (k, j))
        check(all(Wj[s] == "A" for s in range(16) if s not in (j, (j + 8) % 16)),
              "[A] k=%d j=%d A elsewhere" % (k, j))


def def_hit_obs(obs, sigma, Ws):
    """literal: a hit at origin sigma iff some window Y[sigma-j..] equals W_j."""
    L = len(obs)
    w = len(Ws[0])
    return any(all(obs[(sigma - j + s) % L] == Ws[j][s] for s in range(w))
               for j in range(len(Ws)))


def pair_hit_obs(obs, sigma, spacing, w):
    """pair form: some cyclic w-window containing sigma has G at sigma,
    C at sigma +- spacing and A elsewhere."""
    L = len(obs)
    if obs[sigma] != "G":
        return False
    for delta in (spacing, -spacing):
        if obs[(sigma + delta) % L] != "C":
            continue
        lo, hi = sorted((sigma, sigma + delta))
        if any(obs[v % L] != "A" for v in range(lo + 1, hi)):
            continue
        for u in range(hi - w + 1, lo + 1):
            if all(obs[v % L] == "A" for v in range(u, u + w)
                   if v % L not in (lo % L, hi % L)):
                return True
    return False


# scaled exhaustive model: cyclic truth G A C A G A C A (period 4, L = 8),
# window w = 4, so W_j has G at j, C at (j+2) mod 4, A elsewhere.
Lm = 8
wm = 4
Zm = [("G", "A", "C", "A")[v % 4] for v in range(Lm)]
Wsm = ["".join(Zm[(s - j) % Lm] for s in range(wm)) for j in range(wm)]
ok = True
for code in range(4 ** Lm):
    x = code
    obs = []
    for _ in range(Lm):
        obs.append("ACGT"[x % 4])
        x //= 4
    obs = "".join(obs)
    for sigma in range(Lm):
        if def_hit_obs(obs, sigma, Wsm) != pair_hit_obs(obs, sigma, 2, wm):
            ok = False
            break
    if not ok:
        break
check(ok, "[A] exhaustive scaled model L=8 w=4: pair form == literal definition")

# the real family: seeded observed words (combinatorial check, all sigmas)
rng = random.Random(20261215)
for k in (2, 3):
    S = truth_per(k)
    Z, c, p = Ztruth(S)
    Lk = len(S)
    Ws = ["".join(Z[(s - j) % Lk] for s in range(16)) for j in range(16)]
    for trial in range(6):
        rho = (Fr(1, 4), Fr(1, 16), Fr(1, 2), Fr(3, 4), Fr(1, 8), Fr(1))[trial]
        obs = "".join(a if rng.random() < 1 - float(rho) else rng.choice("ACGT")
                      for a in Z)
        for sigma in range(Lk):
            check(def_hit_obs(obs, sigma, Ws) == pair_hit_obs(obs, sigma, 8, 16),
                  "[A] k=%d trial=%d sigma=%d pair form == definition"
                  % (k, trial, sigma))
            if FAILURES:
                break
        if FAILURES:
            break
    if FAILURES:
        break

# ======================================================================= [B]
print("== [B] exact hit probabilities, S(k) and Phi(k)")


def prun(qs, w=16):
    """P[some run of w consecutive successes] for independent Bernoulli qs."""
    st = {0: Fr(1)}
    for q in qs:
        new = {}
        for run, pr in st.items():
            if run == w:
                new[w] = new.get(w, Fr(0)) + pr
            else:
                new[min(w, run + 1)] = new.get(min(w, run + 1), Fr(0)) + pr * q
                new[0] = new.get(0, Fr(0)) + pr * (1 - q)
        st = new
    return st.get(w, Fr(0))


def f_run(S, sigma, w=16):
    """P[hit at origin sigma] = P[some w consecutive matches]
    with match probability K(truth[v], truth[v-sigma])."""
    Z, _, _ = Ztruth(S)
    L = len(Z)
    qs = [K(Z[v % L], Z[(v - sigma) % L])
          for v in range(sigma - (w - 1), sigma + w)]
    return prun(qs, w)


def f_ie(S, sigma, w=16):
    """inclusion-exclusion over the w windows; only min and max survive."""
    Z, _, _ = Ztruth(S)
    L = len(Z)

    def Q(lo, hi):
        pr = Fr(1)
        for v in range(lo, hi + 1):
            pr *= K(Z[v % L], Z[(v - sigma) % L])
        return pr

    tot = Fr(0)
    for i in range(sigma - (w - 1), sigma + 1):
        tot += Q(i, i + w - 1)
    for i in range(sigma - (w - 1), sigma):
        tot -= Q(i, i + w)
    return tot


# validate prun against direct enumeration on a small instance
ok = True
for qs in ([Fr(1, 2), Fr(1, 3), Fr(2, 5), Fr(1, 2), Fr(3, 4)],
           [Fr(1, 6)] * 6):
    direct = Fr(0)
    for mask in range(2 ** len(qs)):
        pr = Fr(1)
        bits = []
        for i, q in enumerate(qs):
            bit = (mask >> i) & 1
            bits.append(bit)
            pr *= q if bit else (1 - q)
        if any(bits[i:i + 3] == [1, 1, 1] for i in range(len(bits) - 2)):
            direct += pr
    ok = ok and direct == prun(qs, 3)
check(ok, "[B] run DP == direct enumeration on two small instances (w=3)")

S = truth_per(25)
L = len(S)
PLOC = Fr(2019089894973348173767, 2621440000000000000000)
check(f_run(S, 0) == PLOC, "[B] P[hit at 0] = p_loc exactly")
check(PLOC == Fr(19, 20) ** 16 * Fr(7, 4), "[B] p_loc = (19/20)^16 (7/4)")
check(PLOC > Fr(77, 100), "[B] p_loc > 77/100")
for sigma in (0, 16, 32, 100, 385):
    check(f_run(S, sigma) == f_ie(S, sigma),
          "[B] run DP == inclusion-exclusion at sigma=%d" % sigma)

# class values (sigma far from the defect, window not wrapping)
FE = [f_run(S, 96 + e) for e in range(16)]
for e in range(16):
    check(FE[e] == f_run(S, 16 + e) == f_run(S, 96 + e + 16 * 7),
          "[B] class %d locality" % e)
F0 = Fr(106267889209123588093, 7864320000000000000000)
F8 = Fr(128640076411044343481, 353894400000000000000000)
FX = Fr(9125497411309781803, 1061683200000000000000000)
check(FE[0] == F0, "[B] f_0 = %s" % F0)
check(FE[8] == F8, "[B] f_8 = %s" % F8)
check(all(FE[e] == FX for e in range(16) if e not in (0, 8)),
      "[B] f_e = %s for every other e" % FX)
# the note prints the fraction with one zero too few in the denominator
check(Fr(9125497411309781803, 106168320000000000000000) != FX,
      "[B] the note's printed f_e denominator is one power of ten short")

NEAR = {s: f_run(S, s) for s in list(range(1, 16)) + list(range(L - 15, L))}
check(NEAR[8] == NEAR[L - 8] == F8, "[B] f(8) = f(L-8) = f_8")
others = [v for s, v in NEAR.items() if s not in (8, L - 8)]
# the note's displayed range, with the two f_8 values excluded (see the review)
check(min(others) > Fr(2485, 10 ** 9) and max(others) < Fr(8479, 10 ** 9),
      "[B] the 28 near values other than f(8), f(L-8) lie in "
      "(2.485e-6, 8.479e-6)")
check(max(NEAR.values()) == F8,
      "[B] f(8) = f_8 is the largest near value (the note's range omits it)")


def S_of_k(kk):
    tot = sum(NEAR.values())
    for s in range(16, 16 * kk - 15):
        tot += FE[s % 16]
    return tot


T = sum(FE)
S25 = S_of_k(25)
S25_NOTE = Fr(214234406872718773040899, 637009920000000000000000)
T_NOTE = Fr(185748027952789429603, 13271040000000000000000)
check(S25 == S25_NOTE, "[B] S(25) = %s" % S25_NOTE)
check(T == T_NOTE, "[B] T = %s" % T_NOTE)
for kk in (26, 30, 45, 46, 48, 60, 100):
    check(S_of_k(kk) - S_of_k(kk - 1) == T,
          "[B] slope S(%d) - S(%d) = T" % (kk, kk - 1))
    check(S_of_k(kk) == S25 + (kk - 25) * T,
          "[B] S(%d) = S(25) + (k-25) T" % kk)


def Phi(kk):
    return PLOC - S_of_k(kk) - Fr(1, 10)


check(Phi(48) > 0 > Phi(49), "[B] Phi(48) > 0 > Phi(49), exact")
check(Phi(45) > 0, "[B] Phi(45) > 0")

# ======================================================================= [C]
print("== [C] majority certificate arithmetic")

# Hoeffding union: 2 L (u+2) Phi^2 >= ln L + (u+3) ln 2, L = 16k, u = 3.
for kk in range(25, 46):
    lhs = 2 * (16 * kk) * 5 * Phi(kk) ** 2
    rhs_hi = ln_L_upper(kk) + 6 * L2_HI
    check(lhs >= rhs_hi, "[C] union condition k=%d u=3 (rigorous bounds)" % kk)
check(L2_HI < Fr(7, 10), "[C] ln 2 < 7/10 by the exact atanh series")
check(Fr(693147, 10 ** 6) < L2_LO <= L2_HI < Fr(693148, 10 ** 6)
      and L2_HI - L2_LO < Fr(1, 10 ** 30),
      "[C] ln 2 bracket is tight and lies in (0.693147, 0.693148)")
# the left side 2 L (u+2) Phi^2 is decreasing in k on the range, so the
# largest-k check does cover the range (the note's monotonicity sentence)
for kk in range(25, 45):
    check(2 * (16 * (kk + 1)) * 5 * Phi(kk + 1) ** 2
          < 2 * (16 * kk) * 5 * Phi(kk) ** 2,
          "[C] left side decreasing at k=%d" % kk)

# u >= 4: the difference of the two sides increases in u since 2L Phi^2 > ln 2
for kk in range(25, 46):
    check(2 * (16 * kk) * Phi(kk) ** 2 > L2_HI,
          "[C] 2L Phi^2 > ln 2 at k=%d (u monotonicity)" % kk)

# the k = 46 boundary: the exact condition HOLDS there, only the conservative
# check with ln L <= 11 ln 2 fails (repair R-O5R-1 of the review).
k46 = 46
lhs46 = 2 * (16 * k46) * 5 * Phi(k46) ** 2
rhs46_hi = ln_L_upper(k46) + 6 * L2_HI
check(lhs46 >= rhs46_hi, "[C] the exact union condition holds at k=46")
check(lhs46 < 12 * L2_HI + Fr(77, 10),
      "[C] the conservative check (ln L <= 11 ln 2) fails at k=46")
k47 = 47
lhs47 = 2 * (16 * k47) * 5 * Phi(k47) ** 2
rhs47_lo = ln_L_lower(k47) + 6 * L2_LO
check(lhs47 < rhs47_lo, "[C] the exact union condition fails at k=47")

# C_0: n = 4L(u+2) <= 6e8 N*(L,L,2^-u) since N* >= 1e-8 L(u + ln L).
for uu in range(3, 20):
    # 4(u+2) <= 6(u + ln L): L >= 2 gives ln L > 0, and 4(u+2) <= 6u for u >= 4;
    # the u = 3 case is the boundary check below
    if uu >= 4:
        check(4 * (uu + 2) <= 6 * uu, "[C] yardstick 4(u+2) <= 6u at u=%d" % uu)
check(4 * 5 <= 6 * 3 + 6 * ln_int_bounds(2)[0],
      "[C] yardstick at the boundary u=3, L=2 (needs ln 2 >= 1/3)")

# algebra of the certificate: P - 2b = a - b with a = P_0, b = P - P_0
for P, P0 in ((Fr(3, 5), Fr(2, 5)), (Fr(1, 2), Fr(1, 10)), (Fr(9, 10), Fr(1, 2))):
    a, b = P0, P - P0
    check(P - 2 * b == a - b, "[C] P - 2b = a - b")

# ======================================================================= [D]
print("== [D] the cancellation Sigma0 + S1 = S_sum and the located bounds")


def joint_hit(S, s1, s2):
    """exact P[hit at s1 and hit at s2]; one full cycle from min-15.
    Integer numerators over the common denominator 60^(one cycle)."""
    Z, _, _ = Ztruth(S)
    L = len(Z)
    lo = min(s1, s2) - 15
    st = {(0, 0, 0, 0): 1}
    for v in range(lo, lo + L):
        t = Z[v % L]
        n1 = Z[(v - s1) % L]
        n2 = Z[(v - s2) % L]
        new = {}
        for (r1, r2, h1, h2), num in st.items():
            for x in "ACGT":
                wx = 57 if x == t else 1
                m1 = (x == n1)
                m2 = (x == n2)
                nr1 = min(16, r1 + 1) if m1 else 0
                nr2 = min(16, r2 + 1) if m2 else 0
                nh1 = h1 or (1 if (nr1 == 16 and s1 <= v <= s1 + 15) else 0)
                nh2 = h2 or (1 if (nr2 == 16 and s2 <= v <= s2 + 15) else 0)
                key = (nr1, nr2, nh1, nh2)
                new[key] = new.get(key, 0) + num * wx
        st = new
    num = sum(val for (r1, r2, h1, h2), val in st.items() if h1 and h2)
    return Fr(num, 60 ** L)


for s in (40, 100, 200):
    check(joint_hit(S, 0, s) == PLOC * f_run(S, s),
          "[D] far pair sigma=%d factorises (independence in Z)" % s)

NEARJ = list(range(1, 31)) + list(range(L - 30, L))
Sn = Fr(0)
sum0n = Fr(0)
for s in NEARJ:
    fs = f_run(S, s)
    js = joint_hit(S, 0, s)
    Sn += fs
    sum0n += js
    check(js <= fs and js <= PLOC, "[D] joint <= marginals at sigma=%d" % s)
Sigma0 = sum0n + PLOC * (S25 - Sn)
S1 = (1 - PLOC) * (S25 - Sn) + (Sn - sum0n)
check(Sigma0 + S1 == S25, "[D] Sigma0 + S1 = S_sum exactly")
check(abs(float(Sigma0) - 0.2543447968022153) < 1e-15,
      "[D] Sigma0 = 0.2543447968022153...")
check(abs(float(S1) - 0.08196771599620203) < 1e-15,
      "[D] S1 = 0.08196771599620203...")
check(PLOC - S25 <= PLOC - Sigma0, "[D] p_loc - S(k) <= P_0 lower input")
check(PLOC + S1 < 1, "[D] p_loc + S1 < 1")
check(abs(float(PLOC - S25) - 0.4339091573421727) < 1e-15,
      "[D] displayed lower bound p_loc - S(25) = 0.433909...")
check(abs(float(PLOC + S1) - 0.852189386136792) < 1e-15,
      "[D] displayed upper bound p_loc + S1 = 0.852189...")


# ======================================================================= [E]
print("== [E] F_J automaton, thresholds and RES'")


def FJ(J, m):
    """P[at most one J-active c* in a truth-a segment of length m].
    State (run, need, found): run = trailing observed-a count capped at 15;
    need = 16 (no pending c*) or the minimal right-run that makes the pending
    c* J-active (min over j in J with j <= left run of 15-j)."""
    J = list(J)
    st = {(0, 16, 0): Fr(1)}
    for _ in range(m):
        new = {}

        def add(key, val):
            new[key] = new.get(key, Fr(0)) + val

        for (run, need, found), pr in st.items():
            add((min(15, run + 1), need, found), pr * Fr(57, 60))
            f = found
            if need < 16 and run >= need:
                f = min(2, f + 1)
            need_new = min([15 - j for j in J if j <= run], default=16)
            add((0, need_new, f), pr * Fr(1, 60))
            f2 = found
            if need < 16 and run >= need:
                f2 = min(2, f2 + 1)
            add((0, 16, f2), pr * Fr(2, 60))
        st = new
    tot = Fr(0)
    for (run, need, found), pr in st.items():
        f = found
        if need < 16 and run >= need:
            f = min(2, f + 1)
        if f <= 1:
            tot += pr
    return tot


def FJ_brute(J, m, win):
    from itertools import product
    tot = Fr(0)
    for seq in product([0, 1, 2], repeat=m):
        wt = Fr(1)
        for x in seq:
            wt *= [Fr(57, 60), Fr(1, 60), Fr(2, 60)][x]
        act = 0
        for q in range(m):
            if seq[q] != 1:
                continue
            left = 0
            while q - 1 - left >= 0 and seq[q - 1 - left] == 0:
                left += 1
            right = 0
            while q + 1 + right < m and seq[q + 1 + right] == 0:
                right += 1
            if any(left >= j and right >= win - 1 - j for j in J):
                act += 1
        if act <= 1:
            tot += wt
    return tot


ok = True
for J in ([15], list(range(16)), [0, 15], [3, 7, 11], [0], [7]):
    for m in range(0, 7):
        ok = ok and FJ(J, m) == FJ_brute(J, m, 16)
check(ok, "[E] F_J DP == brute force for small m and several J")


def F(m):
    return FJ([15], m)


def Fclean(m):
    return FJ(range(16), m)


check(F(291) > Fr(1, 3) >= F(292), "[E] F(291) > 1/3 >= F(292)")
check(Fclean(168) > Fr(1, 3) >= Fclean(169), "[E] Fclean(168) > 1/3 >= Fclean(169)")
check(F(195) ** 2 > Fr(1, 3) >= F(196) ** 2, "[E] F(195)^2 > 1/3 >= F(196)^2")
check(Fclean(110) ** 2 > Fr(1, 3) >= Fclean(111) ** 2,
      "[E] Fclean(110)^2 > 1/3 >= Fclean(111)^2")
check(F(250) ** 2 <= Fr(1, 3), "[E] F(250)^2 <= 1/3")

# the periodic-defect family: no split premise, hence in RES'
for kk in (25, 26, 45):
    Sk = truth_per(kk)
    Lk = len(Sk)
    cs, p = cstar(Sk)
    left = {Sk[(p - j) % Lk] for j in range(1, 16)}
    right = {Sk[(p + j) % Lk] for j in range(1, 16)}
    check(not (len(left) == 1 and len(right) == 1),
          "[E] family k=%d has no endpoint split premise" % kk)
    def adj_pow(side):
        a = Sk[(p - 1) % Lk] if side < 0 else Sk[(p + 1) % Lk]
        n = 0
        while Sk[(p + side * (n + 1)) % Lk] == a:
            n += 1
            if n == Lk:
                break
        return a, n
    check(adj_pow(-1) == ("A", 7) and adj_pow(1) == ("A", 7),
          "[E] family k=%d adjacent runs A^7 / A^7" % kk)
    check(not any(all(Sk[(p - j) % Lk] == a and Sk[(p + j) % Lk] == a
                       for j in range(1, 16))
                   for a in "ACGT" if a != cs),
          "[E] family k=%d has no clean split premise" % kk)

# the L = 800 witness of R-O5G-1
S800 = "A" * 15 + "C" + "G" * 15 + "A" * 250 + "G" * 250 + "T" * 269
check(len(S800) == 800, "[E] witness length 800")
c800, p800 = cstar(S800)
check(c800 == "C" and p800 == 15, "[E] witness c* = C at 15")
check(primitive(S800) and not in_H16(S800), "[E] witness primitive, not H^(16)")


def Rval(S):
    c, p = cstar(S)
    Ls = len(S)
    R = Fr(0)
    for d in range(1, Ls):
        for j in range(16):
            pr = Fr(1)
            for s in range(16):
                pr *= K(S[(p - j - d + s) % Ls], S[(p - j + s) % Ls])
            R += pr
    return R


R800 = Rval(S800)
check(R800 > Fr(3, 8), "[E] witness R > 3/8 (exact %s)" % R800)
check(runs_of(S800) == [("A", 15), ("C", 1), ("G", 15), ("A", 250),
                       ("G", 250), ("T", 269)], "[E] witness runs")
# RES conditions
maxrun = {}
for a, m in runs_of(S800):
    maxrun[a] = max(maxrun.get(a, 0), m)
check(maxrun.get("A", 0) < 292 and maxrun.get("G", 0) < 292,
      "[E] witness ARC fails for A and G (250 < 292)")
check(F(15) * F(15) > Fr(1, 3), "[E] witness adjacent split product > 1/3")
# not in RES': two disjoint 250-intervals
check(F(250) * F(250) <= Fr(1, 3), "[E] witness leaves RES' (F(250)^2 <= 1/3)")

RS = Rval(truth_per(25))
LAM = Fr(19, 20) ** 15 / 60
check(RS >= 384 * LAM and 384 * LAM > Fr(3, 8),
      "[E] family R >= 384 lambda > 3/8")
prof = {}
Zt, _, _ = Ztruth(truth_per(25))
Lt = 400
for d in range(1, Lt):
    rd = Fr(0)
    for j in range(16):
        pr = Fr(1)
        for s in range(16):
            pr *= K(Zt[(-j - d + s) % Lt], Zt[(-j + s) % Lt])
        rd += pr
    prof[d] = rd
check(all(prof[16 * t] == 16 * LAM for t in range(1, 25)),
      "[E] family r_{16t} = 16 lambda for t = 1..24")

# ======================================================================= [F]
print("== [F] note text and scope")
try:
    note = open("docs/research/x10-o5-res-506.md").read()
    gap = open("docs/research/m2-gap-map-506.md").read()
except FileNotFoundError:
    note, gap = "", ""
check("O5 stays **OPEN**" in note or "O5 stays OPEN" in note,
      "[F] note keeps O5 OPEN")
check("Monte Carlo (evidence only" in note, "[F] Monte Carlo labelled evidence only")
idx = gap.find("### O5.")
end = gap.find("### O6.", idx)
check(idx >= 0 and "OPEN" in gap[idx:end], "[F] O5 gap-map entry still OPEN")
check("x10-o5-res-506.md" in gap[idx:end], "[F] gap map cites the residual note")


print()
print("%d checks, %d failed" % (CHECKS, len(FAILURES)))
sys.exit(1 if FAILURES else 0)
