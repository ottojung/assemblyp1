#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res2-506.md (#506 M2, eps = 1/20, O5, slice B = L).

Written from the definitions with no code shared with the packet verifier
verify_506_x10_o5_res2.py (or any other verifier in the tree).

Method.  In Z-coordinates (I-Z) the read is a product measure: Z[t] is
independent over t with P[Z[t] = S[p+t]] = 19/20 and P[Z[t] = b] = 1/60 for
b != S[p+t].  A hit at origin o is a pair (j, t) with Y[t..t+15] = W_j and
t + j = o; since W_j = S[p-j..p-j+15], requiring the window [o-j, o-j+15]
to match W_j is the same as requiring Z[t] = S[p+t-o] on that window, and
the 16 windows for j = 0..15 are the 16 sub-windows of [o-15, o+15].  Hence

    hit at o  <=>  some run of 16 consecutive t in [o-15, o+15] has
                   Z[t] = S[p+t-o],

which is computed here by a run DP with integer weights over 60^span
(match weight 57 or 1).  The same construction gives the joint law
J(0, s) with a two-run DP and per-position joint match weights.  F_J is
recomputed from its defining event (a pending c* with left run L and right
run R is J-active iff L >= j and R >= 15-j for some j in J) with a
delayed-decision DP.  Every DP is cross-validated against brute-force
enumeration at generalised window length K = 2, 3, 4.

Blocks:
  [A] read model against audited family/anchor constants;
  [B] R-profile from the literal definition (I-R);
  [C] F_J DP validations and the SPLIT/ARC threshold values;
  [D] RES' membership of the nine candidates;
  [E] per-word statistics and the note's displayed values;
  [F] lemmas 3.1/4.1, union conditions, obstruction verdicts;
  [G] note text, naming and scope.

Prints a check count and OK on success.  Peak memory is far below 2 GB (no
CRT, no modular matmuls, all states O(1) except exact integers).
"""
import sys
sys.dont_write_bytecode = True

import itertools
import pathlib
from fractions import Fraction as Fr

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


def close6(x, disp):
    """The displayed 6-decimal value rounds x (all displays are truncation-free
    roundings of exact values; agreement to 5 x 10^-7 is the claim)."""
    return abs(Fr(disp) - x) <= Fr(1, 2 * 10 ** 6)


ALPH = "ACGT"


def anchor(S):
    """(p, c*) for a SING word: the unique letter of multiplicity one."""
    from collections import Counter
    cnt = Counter(S)
    ones = sorted(a for a in ALPH if cnt.get(a, 0) == 1)
    assert len(ones) == 1, ("not SING", cnt)
    cstar = ones[0]
    return S.index(cstar), cstar


# ---------------------------------------------------------------------------
# General window-K read model (K = 16 in the real claims).
# ---------------------------------------------------------------------------
def hit_counts(S, p, o, K):
    """Integer (hit, nonhit) counts over 60^(2K-1) for P[hit at origin o]."""
    L = len(S)
    dp = [0] * (K + 1)
    dp[0] = 1
    for t in range(o - (K - 1), o + K):
        truth = S[(p + t) % L]
        target = S[(p + t - o) % L]
        wm = 57 if target == truth else 1
        nd = [0] * (K + 1)
        for r, v in enumerate(dp):
            if not v:
                continue
            if r == K:
                nd[K] += v * 60
            else:
                nd[min(K, r + 1)] += v * wm
                nd[0] += v * (60 - wm)
        dp = nd
    return dp[K], sum(dp[:K])


def hit_prob(S, p, o, K=16):
    h, nh = hit_counts(S, p, o, K)
    return Fr(h, 60 ** (2 * K - 1))


def joint_counts(S, p, s, K):
    """Integer (both, span) over 60^span for P[hit at 0 and hit at s], s != 0.

    A run of K matches ending at t is a valid hit at origin o iff t is in
    [o, o+K-1] (the window [t-K+1, t] must be one of the K windows of o).
    Runs are kept alive past K so that a longer run can still contain a
    valid window later; hits are absorbing flags.
    """
    assert s != 0
    L = len(S)
    lo = min(0, s) - (K - 1)
    hi = max(0, s) + (K - 1)
    span = hi - lo + 1
    dp = {(0, 0, False, False): 1}
    for t in range(lo, hi + 1):
        truth = S[(p + t) % L]
        v0 = S[(p + t) % L]
        vs = S[(p + t - s) % L]
        if v0 == vs:
            if vs == truth:
                outc = ((1, 1, 57), (0, 0, 3))
            else:
                outc = ((1, 1, 1), (0, 0, 59))
        else:
            outc = ((1, 0, 57), (0, 1, 1), (0, 0, 2))
        nd = {}
        for (r0, rs, h0, hs), pr in dp.items():
            for m0, ms, w in outc:
                if h0:
                    nr0, nh0 = K, True
                else:
                    nr0 = min(K, r0 + 1) if m0 else 0
                    nh0 = nr0 == K and 0 <= t <= K - 1
                    if nh0:
                        nr0 = K
                if hs:
                    nrs, nhs = K, True
                else:
                    nrs = min(K, rs + 1) if ms else 0
                    nhs = nrs == K and s <= t <= s + K - 1
                    if nhs:
                        nrs = K
                key = (nr0, nrs, nh0, nhs)
                nd[key] = nd.get(key, 0) + pr * w
        dp = nd
    both = 0
    for (r0, rs, h0, hs), pr in dp.items():
        if h0 and hs:
            both += pr
    return both, span


def joint_prob(S, p, s, K=16):
    b, span = joint_counts(S, p, s, K)
    return Fr(b, 60 ** span)


# ---------------------------------------------------------------------------
# General window-K F_J (Lemma 2.2 event, recomputed).
# ---------------------------------------------------------------------------
def F_J_dp(J, m, K):
    """P[# J-active positions in a truth-a segment of length m <= 1]."""
    J = sorted(set(J))
    # state (run, pend, found): run capped K; pend = left a-run before a
    # pending c* (capped K) or -1; found capped 2.
    dp = {(0, -1, 0): 1}
    for _ in range(m):
        nd = {}
        for (run, pend, found), pr in dp.items():
            # observe a (weight 57): run extends, pending unchanged
            key = (min(K, run + 1), pend, found)
            nd[key] = nd.get(key, 0) + pr * 57
            # observe non-a: decide pending with R = run
            act = 0
            if pend >= 0:
                for j in J:
                    if pend >= j and run >= K - 1 - j:
                        act = 1
                        break
            nf = min(2, found + act)
            # observe c* (weight 1): new pending run = run, run resets
            key = (0, run, nf)
            nd[key] = nd.get(key, 0) + pr
            # observe other letter (weight 2): pending cleared
            key = (0, -1, nf)
            nd[key] = nd.get(key, 0) + pr * 2
        dp = nd
    tot = 0
    for (run, pend, found), pr in dp.items():
        act = 0
        if pend >= 0:
            for j in J:
                if pend >= j and run >= K - 1 - j:
                    act = 1
                    break
        if min(2, found + act) <= 1:
            tot += pr
    return Fr(tot, 60 ** m)


def F_J_brute(J, m, K):
    """Direct enumeration over {a, c*, other}^m with weights 57:1:2."""
    J = set(J)
    tot = Fr(0)
    good = Fr(0)
    for seq in itertools.product(range(3), repeat=m):
        w = Fr(1)
        for c in seq:
            w *= Fr((57, 1, 2)[c], 60)
        tot += w
        # active positions
        act = 0
        for q in range(m):
            if seq[q] != 1:
                continue
            # left a-run
            left = 0
            i = q - 1
            while i >= 0 and seq[i] == 0:
                left += 1
                i -= 1
            right = 0
            i = q + 1
            while i < m and seq[i] == 0:
                right += 1
                i += 1
            ok = False
            for j in J:
                if j <= left and K - 1 - j <= right and q - j >= 0 and q - j + K - 1 <= m - 1:
                    ok = True
                    break
            if ok:
                act += 1
        if act <= 1:
            good += w
    return good / tot


def F15(m):
    return F_J_dp([15], m, 16)


def Fclean(m):
    return F_J_dp(range(16), m, 16)


# ---------------------------------------------------------------------------
# R-profile from the literal definition (I-R).
# ---------------------------------------------------------------------------
def r_profile_num(S, p):
    """Integer numerators r_d * 60^16 for d = 0..L-1."""
    L = len(S)
    W = ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]
    nums = []
    for d in range(L):
        tot = 0
        for j in range(16):
            prod = 1
            for i in range(16):
                if S[(p - j - d + i) % L] == W[j][i]:
                    prod *= 57
            tot += prod
        nums.append(tot)
    return nums


def R_of(S, p):
    nums = r_profile_num(S, p)
    return Fr(sum(nums[1:]), 60 ** 16)


# ---------------------------------------------------------------------------
# Rigorous log brackets (atanh series, own implementation).
# ---------------------------------------------------------------------------
def _atanh_bounds(z, terms):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln_bounds(x, terms=80):
    x = Fr(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo, hi = _atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = _atanh_bounds(Fr(1, 3), terms)
    if m >= 0:
        return lo + m * l2lo, hi + m * l2hi
    return lo + m * l2hi, hi + m * l2lo


# ===========================================================================
# [V] brute-force validation of the general machinery at K = 2, 3, 4
# ===========================================================================
print("== [V] brute-force validation at generalised window length K")


def brute_hit(S, p, o, K):
    L = len(S)
    positions = list(range(o - (K - 1), o + K))
    lo = positions[0]
    total = Fr(0)
    for obs in itertools.product(ALPH, repeat=len(positions)):
        w = Fr(1)
        for t, b in zip(positions, obs):
            tr = S[(p + t) % L]
            w *= Fr(19, 20) if b == tr else Fr(1, 60)
        hit = False
        for j in range(K):
            ok = True
            for i in range(K):
                t = o - j + i
                if obs[t - lo] != S[(p - j + i) % L]:
                    ok = False
                    break
            if ok:
                hit = True
                break
        if hit:
            total += w
    return total


def brute_joint(S, p, s, K):
    L = len(S)
    lo = min(0, s) - (K - 1)
    hi = max(0, s) + (K - 1)
    positions = list(range(lo, hi + 1))
    total = Fr(0)
    for obs in itertools.product(ALPH, repeat=len(positions)):
        w = Fr(1)
        for t, b in zip(positions, obs):
            tr = S[(p + t) % L]
            w *= Fr(19, 20) if b == tr else Fr(1, 60)

        def hit(o):
            for j in range(K):
                ok = True
                for i in range(K):
                    t = o - j + i
                    if obs[t - lo] != S[(p - j + i) % L]:
                        ok = False
                        break
                if ok:
                    return True
            return False

        if hit(0) and hit(s):
            total += w
    return total


SV = "AACGTACGTACG"
pV = 5
for K in (2, 3, 4):
    for o in (0, 1, 2, K - 1, K, K + 1):
        check(hit_prob(SV, pV, o, K) == brute_hit(SV, pV, o, K),
              "[V] hit DP = brute force at K=%d o=%d" % (K, o))
for K in (2, 3):
    for s in (1, 2, 3):
        check(joint_prob(SV, pV, s, K) == brute_joint(SV, pV, s, K),
              "[V] joint DP = brute force at K=%d s=%d" % (K, s))
print("[V] done")

# ===========================================================================
# [A] read model against audited constants
# ===========================================================================
print("== [A] read model against audited family/anchor constants")

P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
check(P_LOC > Fr(77, 100), "[A] p_loc > 77/100")

# independent closed form for origin 0: hit = run of 16 matches, p = 19/20
run_p = Fr(1)
dp = {0: Fr(1)}
for _ in range(31):
    nd = {}
    for r, pr in dp.items():
        if r == 16:
            nd[16] = nd.get(16, 0) + pr
            continue
        nd[min(16, r + 1)] = nd.get(min(16, r + 1), 0) + pr * Fr(19, 20)
        nd[0] = nd.get(0, 0) + pr * Fr(1, 20)
    dp = nd
run0 = 1 - sum(pr for r, pr in dp.items() if r < 16)
check(run0 == Fr(19, 20) ** 16 * Fr(7, 4), "[A] p_loc closed form (19/20)^16 7/4")
check(run0 == P_LOC, "[A] p_loc equals the imported fraction")

FAM = ("A" * 15 + "C") * 25
FAM = FAM[:7] + "G" + FAM[8:]
Lfam = len(FAM)
pF, cF = anchor(FAM)
check(Lfam == 400 and cF == "G" and pF == 7, "[A] family L=400, c*=G at 7")
Wfam = ["".join(FAM[(pF - j + i) % Lfam] for i in range(16)) for j in range(16)]
check(len(set(Wfam)) == 16, "[A] 16 distinct family anchor windows")
check(hit_prob(FAM, pF, 0) == P_LOC, "[A] family f(0) = p_loc")

check(hit_prob(FAM, pF, 16) == Fr(106267889209123588093, 7864320000000000000000),
      "[A] family f(16) equals the audited fraction")
f8 = hit_prob(FAM, pF, 8)
check(f8 == Fr(128640076411044343481, 353894400000000000000000),
      "[A] family f(8) equals the audited fraction")
check(hit_prob(FAM, pF, Lfam - 8) == f8, "[A] family f(L-8) = f(8)")
fe = hit_prob(FAM, pF, 35)
check(fe == Fr(9125497411309781803, 1061683200000000000000000),
      "[A] family f_e equals the audited fraction")
for sig in (53, 75, 95, 97):
    check(hit_prob(FAM, pF, sig) == fe, "[A] family class uniformity at %d" % sig)
check(hit_prob(FAM, pF, 1) == Fr(7917027465499657897, 3185049600000000000000000),
      "[A] family f(1) equals the audited fraction")
check(hit_prob(FAM, pF, 2) == Fr(1657772874380554589, 637009920000000000000000),
      "[A] family f(2) equals the audited fraction")
for sig in list(range(1, 16)) + list(range(Lfam - 15, Lfam)):
    if sig in (8, Lfam - 8):
        continue
    f = hit_prob(FAM, pF, sig)
    check(Fr(2485, 10 ** 9) < f < Fr(8479, 10 ** 9),
          "[A] family near f(%d) in the audited range" % sig)

S25 = sum(hit_prob(FAM, pF, sig) for sig in range(1, Lfam))
check(S25 == Fr(214234406872718773040899, 637009920000000000000000),
      "[A] S(25) equals the audited fraction")
Ttot = sum(hit_prob(FAM, pF, 48 + e) for e in range(16))
check(Ttot == Fr(185748027952789429603, 13271040000000000000000),
      "[A] T equals the audited fraction")

# joint reflection symmetry and far factorization (I-Z independence)
for s in (1, 8, 16, 30):
    check(joint_prob(FAM, pF, s) == joint_prob(FAM, pF, -s),
          "[A] joint reflection at s=%d" % s)
check(joint_prob(FAM, pF, 100) == P_LOC * hit_prob(FAM, pF, 100),
      "[A] far joint factorises J(0,100) = p_loc f(100)")
print("[A] done")

# ===========================================================================
# [B] R profile from the definition
# ===========================================================================
print("== [B] R profile from the literal definition")

SA = "A" * 399 + "C"
pA, cA = anchor(SA)
numA = r_profile_num(SA, pA)
check(Fr(sum(numA[1:]), 60 ** 16) == Fr(5833547812900836967421, 122880000000000000000),
      "[B] R(A^399C) equals the audited fraction")
check(Fr(numA[16], 60 ** 16) == Fr(15181127029874798299, 122880000000000000000),
      "[B] r_16(A^399C) equals the audited fraction")
SB = "A" * 398 + "C" + "G"
pB = 398
check(R_of(SB, pB) == Fr(24792334186858730067289, 6635520000000000000000),
      "[B] R(A^398CG) equals the audited fraction")
check(Fr(numA[0], 60 ** 16) == 16 * Fr(19, 20) ** 16,
      "[B] r_0 = 16 (19/20)^16 (self-hit sanity)")

CANDS = {
    "R4030": "A" * 40 + "C" + "G" * 30 + "T" * 329,
    "R4050": "A" * 40 + "C" + "G" * 50 + "T" * 309,
    "R6030": "A" * 60 + "C" + "G" * 30 + "T" * 309,
    "R6050": "A" * 60 + "C" + "G" * 50 + "T" * 289,
    "R8030": "A" * 80 + "C" + "G" * 30 + "T" * 289,
    "X8050": "A" * 80 + "C" + "G" * 50 + "T" * 269,
    "X6080": "A" * 60 + "C" + "G" * 80 + "T" * 259,
    "X10030": "A" * 100 + "C" + "G" * 30 + "T" * 269,
    "XGEN": "A" * 80 + "C" + "G" * 80 + "T" * 239,
}
R_DISP = {"R4030": "0.318788", "R4050": "0.475977", "R6030": "0.475977",
          "R6050": "0.633165", "R8030": "0.633165", "X8050": "0.790353",
          "X6080": "0.868947", "X10030": "0.790353", "XGEN": "1.026135"}
INFO = {}
for name, S in CANDS.items():
    p, c = anchor(S)
    R = R_of(S, p)
    INFO[name] = dict(S=S, p=p, c=c, R=R)
    check(close6(R, R_DISP[name]), "[B] %s R rounds to %s" % (name, R_DISP[name]))
check(INFO["R4030"]["R"] <= Fr(3, 8), "[B] R4030 R <= 3/8")
for name in ("R4050", "R6030", "R6050", "R8030", "X8050", "X6080", "X10030", "XGEN"):
    check(INFO[name]["R"] > Fr(3, 8), "[B] %s R > 3/8" % name)
print("[B] done")

# ===========================================================================
# [C] F_J
# ===========================================================================
print("== [C] F_J DP and thresholds")

# brute-force validation at generalised K
for K in (2, 3, 4):
    for J in ([0], [K - 1], list(range(K)), [0, K - 1]):
        J = sorted(set(j for j in J if 0 <= j < K))
        if not J:
            continue
        for m in (1, 2, 3, 5, 8):
            if m > 8:
                continue
            check(F_J_dp(J, m, K) == F_J_brute(J, m, K),
                  "[C] F_J DP = brute force at K=%d J=%s m=%d" % (K, J, m))

check(F15(291) > Fr(1, 3) >= F15(292), "[C] F(291) > 1/3 >= F(292)")
check(F_J_dp([0], 291, 16) == F15(291) and F_J_dp([0], 292, 16) == F15(292),
      "[C] F_{0} = F_{15} (reversal), so M(0,15) = M(15,0) = 292")
check(F15(195) ** 2 > Fr(1, 3) >= F15(196) ** 2, "[C] F(195)^2 > 1/3 >= F(196)^2")
check(Fclean(168) > Fr(1, 3) >= Fclean(169), "[C] Fclean(168) > 1/3 >= Fclean(169)")
check(F15(80) ** 2 > Fr(1, 3), "[C] F(80)^2 > 1/3")
check(Fclean(110) ** 2 > Fr(1, 3) >= Fclean(111) ** 2,
      "[C] Fclean(110)^2 > 1/3 >= Fclean(111)^2")
# the products used for the witness SPLITF' decisions
check(F15(80) * F15(50) > Fr(1, 3), "[C] F(80)F(50) > 1/3")
check(F15(100) * F15(30) > Fr(1, 3), "[C] F(100)F(30) > 1/3")
check(F15(60) * F15(80) > Fr(1, 3), "[C] F(60)F(80) > 1/3")
# monotonicity sanity
check(F15(80) > F15(100) and F15(50) > F15(80), "[C] F decreasing sanity")
print("[C] done")

# ===========================================================================
# [D] RES' membership of the candidates
# ===========================================================================
print("== [D] RES' membership of the candidates")


def props(S):
    from collections import Counter
    L = len(S)
    cnt = Counter(S)
    p, cstar = anchor(S)
    prim = True
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            prim = False
            break
    wins = set()
    h16 = True
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in wins:
            h16 = False
            break
        wins.add(w)
    runs = {}
    for a in ALPH:
        if a == cstar:
            continue
        ll = 0
        while S[(p - 1 - ll) % L] == a:
            ll += 1
        rl = 0
        while S[(p + 1 + rl) % L] == a:
            rl += 1
        runs[a] = (ll, rl)
    maxrun = {}
    for a in ALPH:
        best = 0
        for i in range(L):
            if S[i] == a:
                ln = 0
                while S[(i + ln) % L] == a:
                    ln += 1
                best = max(best, ln)
        maxrun[a] = best
    return dict(cnt=dict(cnt), p=p, cstar=cstar, prim=prim, h16=h16,
                runs=runs, maxrun=maxrun)


for name, S in CANDS.items():
    pp = props(S)
    check(len(S) == 400, "[D] %s length 400" % name)
    check(pp["cstar"] == "C" and pp["p"] == len(S) - len(S.lstrip("A")),
          "[D] %s c*=C at p=%d" % (name, pp["p"]))
    check(pp["prim"], "[D] %s primitive" % name)
    check(not pp["h16"], "[D] %s outside H^(16)" % name)
    cap = lambda x: min(15, x)
    check(tuple(map(cap, pp["runs"]["A"])) == (15, 0), "[D] %s A adjacency (15,0)" % name)
    check(tuple(map(cap, pp["runs"]["G"])) == (0, 15), "[D] %s G adjacency (0,15)" % name)
    check(tuple(map(cap, pp["runs"]["T"])) == (0, 0), "[D] %s T adjacency (0,0)" % name)
    check(pp["maxrun"]["A"] < 292 and pp["maxrun"]["G"] < 292,
          "[D] %s A/G longest runs < M(15,0) = 292" % name)
    W = ["".join(S[(pp["p"] - j + i) % len(S)] for i in range(16)) for j in range(16)]
    check(W[15] == "A" * 15 + "C", "[D] %s W_15 = A^15 C" % name)
    check(W[0] == "C" + "G" * 15, "[D] %s W_0 = C G^15" % name)
    check(not any(tuple(map(cap, pp["runs"][z])) == (15, 15) for z in "AGT"),
          "[D] %s SPLITCLEAN' premise vacuous" % name)
    check(F15(pp["maxrun"]["A"]) * F15(pp["maxrun"]["G"]) > Fr(1, 3),
          "[D] %s F(maxA)F(maxG) > 1/3" % name)
print("[D] done")

# ===========================================================================
# [E] per-word statistics
# ===========================================================================
print("== [E] per-word statistics")

STAT = {}
for name in ["FAM25"] + list(CANDS):
    if name == "FAM25":
        S, p = FAM, pF
    else:
        S, p = INFO[name]["S"], INFO[name]["p"]
    L = len(S)
    f = {}
    for sig in range(1, L):
        f[sig] = hit_prob(S, p, sig)
    S_sum = sum(f.values())
    S_near = sum(f[s] for s in range(1, L) if min(s, L - s) <= 30)
    S_far = S_sum - S_near
    J_near = sum(joint_prob(S, p, s) for s in list(range(1, 31)) + list(range(-30, 0)))
    Sig0 = J_near + P_LOC * S_far
    P0l = P_LOC - Sig0
    Phi = P_LOC - S_sum - Fr(1, 10)
    S1 = S_sum - Sig0
    Pupper = P_LOC + S1
    STAT[name] = dict(S_sum=S_sum, S_near=S_near, S_far=S_far, J_near=J_near,
                      Sig0=Sig0, P0l=P0l, Phi=Phi, S1=S1, Pupper=Pupper)
    print("[E] %-6s S_sum=%.6f S_near=%.6f S_far=%.6f J_near=%.6f "
          "Sig0=%.6f P0l=%.6f Phi=%+.6f Pupper=%.6f"
          % (name, float(S_sum), float(S_near), float(S_far), float(J_near),
             float(Sig0), float(P0l), float(Phi), float(Pupper)))

check(STAT["FAM25"]["S_sum"] == S25, "[E] family S_sum = S(25)")
# exact equalities observed on the grid (R-A5; not proved)
check(STAT["R6050"]["S_sum"] == STAT["R8030"]["S_sum"], "[E] S_sum(R6050) = S_sum(R8030) exact")
check(STAT["R4050"]["S_sum"] == STAT["R6030"]["S_sum"], "[E] S_sum(R4050) = S_sum(R6030) exact")
check(STAT["X8050"]["S_sum"] == STAT["X10030"]["S_sum"], "[E] S_sum(X8050) = S_sum(X10030) exact")
check(STAT["R6050"]["Phi"] == STAT["R8030"]["Phi"], "[E] Phi(R6050) = Phi(R8030) exact")
check(STAT["FAM25"]["Phi"] > 0 and close6(STAT["FAM25"]["Phi"], "0.333909"),
      "[E] family Phi rounds to 0.333909")
check(close6(STAT["FAM25"]["Sig0"], "0.259392"), "[E] family Sig0 rounds to 0.259392")
check(close6(STAT["FAM25"]["P0l"], "0.510829"), "[E] family P0l rounds to 0.510829")

# note displays
check(close6(STAT["R4030"]["S_sum"], "0.309881"), "[E] R4030 S_sum = 0.309881")
check(STAT["R4030"]["S_sum"] <= S25, "[E] R4030 S_sum <= S(25) (dominance door)")
for name in ("R4050", "R6030"):
    check(close6(STAT[name]["Phi"], "0.205772"), "[E] %s Phi = +0.205772" % name)
for name in ("R6050", "R8030"):
    check(close6(STAT[name]["Phi"], "0.051204"), "[E] %s Phi = +0.051204" % name)
    check(STAT[name]["P0l"] > Fr(1, 3), "[E] %s gate fails: P0l > 1/3" % name)
check(close6(STAT["R6050"]["P0l"], "0.334418"), "[E] R6050 P0l = 0.334418")
check(close6(STAT["R8030"]["P0l"], "0.334421"), "[E] R8030 P0l = 0.334421")

WIT = ("X8050", "X10030", "X6080", "XGEN")
for name in WIT:
    check(STAT[name]["Phi"] <= 0, "[E] %s Phi <= 0 exact" % name)
    check(STAT[name]["P0l"] <= Fr(1, 3), "[E] %s P0l <= 1/3" % name)
    check(STAT[name]["Pupper"] > Fr(1, 3), "[E] %s best proved P-upper > 1/3" % name)
check(close6(STAT["X8050"]["Phi"], "-0.103364") and close6(STAT["X10030"]["Phi"], "-0.103364"),
      "[E] X8050/X10030 Phi = -0.103364")
check(close6(STAT["X6080"]["Phi"], "-0.180649"), "[E] X6080 Phi = -0.180649")
check(close6(STAT["XGEN"]["Phi"], "-0.335217"), "[E] XGEN Phi = -0.335217")
check(close6(STAT["X8050"]["P0l"], "0.215366") and close6(STAT["X10030"]["P0l"], "0.215369"),
      "[E] X8050/X10030 P0l = 0.215366/0.215369")
check(close6(STAT["X6080"]["P0l"], "0.155840"), "[E] X6080 P0l = 0.155840")
check(close6(STAT["XGEN"]["P0l"], "0.036788"), "[E] XGEN P0l = 0.036788")
check(close6(STAT["X8050"]["Pupper"], "0.988952") and close6(STAT["X10030"]["Pupper"], "0.988955"),
      "[E] X8050/X10030 Pupper = 0.988952/0.988955")
check(close6(STAT["X6080"]["Pupper"], "1.006710"), "[E] X6080 Pupper = 1.006710")
# exact 1.042226536...; the note printed 1.042226 (truncation) and is
# repaired to 1.042227 by R-A1
check(close6(STAT["XGEN"]["Pupper"], "1.042227"), "[E] XGEN Pupper = 1.042227")
check(close6(STAT["X8050"]["S_far"], "0.309689") and close6(STAT["X10030"]["S_far"], "0.425339"),
      "[E] X8050/X10030 S_far = 0.309689/0.425339")
check(close6(STAT["X6080"]["S_far"], "0.386973"), "[E] X6080 S_far = 0.386973")
check(close6(STAT["XGEN"]["S_far"], "0.541541"), "[E] XGEN S_far = 0.541541")
check(close6(STAT["R6030"]["S_near"], "0.348247") and close6(STAT["R6050"]["S_near"], "0.463897"),
      "[E] S_near = 0.348247/0.463897")
check(close6(STAT["R6030"]["J_near"], "0.227248") and close6(STAT["R6050"]["J_near"], "0.316327"),
      "[E] J_near = 0.227248/0.316327")
print("[E] done")

# ===========================================================================
# [F] lemmas, union conditions, verdicts
# ===========================================================================
print("== [F] lemmas, union conditions, verdicts")

LN400_LO, LN400_HI = ln_bounds(400)
LN2_LO, LN2_HI = ln_bounds(2)
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000), "[F] ln 400 bracket")
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6), "[F] ln 2 bracket")
check(LN400_HI + 6 * LN2_HI < Fr(10151, 1000), "[F] ln 400 + 6 ln 2 < 10.151")


def union_u3(Phi):
    return Fr(4000) * Phi * Phi >= LN400_HI + 6 * LN2_HI


check(Fr(169368, 1000) <= Fr(4000) * STAT["R4050"]["Phi"] ** 2 < Fr(169369, 1000),
      "[F] R4050 4000 Phi^2 = 169.368... (the note's 169.4... is a 1-decimal display, R-A1)")
check(Fr(4000) * STAT["R6050"]["Phi"] ** 2 < Fr(10488, 1000) and
      Fr(4000) * STAT["R6050"]["Phi"] ** 2 > Fr(10487, 1000),
      "[F] R6050 4000 Phi^2 = 10.487...")
for name in ("FAM25", "R4050", "R6030", "R6050", "R8030"):
    check(union_u3(STAT[name]["Phi"]), "[F] %s union condition at u=3" % name)

# Lemma 4.1 constants
BOUND = (P_LOC - Fr(1, 3)) / P_LOC
check(BOUND < Fr(5673, 10000), "[F] Lemma 4.1 constant (p_loc-1/3)/p_loc < 0.5673")
check(close6(BOUND, "0.567224"), "[F] Lemma 4.1 constant rounds to 0.567224")
check(Fr(6703, 10000) > P_LOC - Fr(1, 10), "[F] 0.6703 > p_loc - 1/10")
# coupling instances
for name in ("FAM25", "R4030", "R4050", "R6030", "R6050", "R8030"):
    st = STAT[name]
    check(st["P0l"] > Fr(1, 3), "[F] %s P0l > 1/3" % name)
    check(st["S_far"] < (P_LOC - Fr(1, 3) - st["J_near"]) / P_LOC,
          "[F] %s coupling: S_far below the exact bound" % name)
    check(st["S_far"] < Fr(5673, 10000), "[F] %s S_far < 0.5673" % name)
# the second sentence of Lemma 4.1 (proved form: > 0.1030; the note's
# displayed gloss 0.1031 is narrowed by repair R-A1)
for name in WIT:
    st = STAT[name]
    check(st["S_sum"] >= Fr(6703, 10000) and st["S_far"] < Fr(5673, 10000),
          "[F] %s in the both-fail regime" % name)
    check(st["S_near"] > Fr(103, 1000), "[F] %s S_near > 0.1030" % name)
check(Fr(6703, 10000) - Fr(5673, 10000) == Fr(103, 1000), "[F] 0.6703-0.5673 = 0.1030")
# the exact sharper constant: S_near > p_loc - 1/10 - 0.5673
for name in WIT:
    check(STAT[name]["S_near"] > P_LOC - Fr(1, 10) - Fr(5673, 10000),
          "[F] %s S_near > p_loc - 1/10 - 0.5673" % name)
check(P_LOC - Fr(1, 10) - Fr(5673, 10000) < Fr(1031, 10000),
      "[F] the sharp lower bound is below 0.1031")
check(Fr(3, 8) - S25 == Fr(3, 8) - STAT["FAM25"]["S_sum"], "[F] dominance door threshold")
check(Fr(3, 8) - S25 > Fr(386, 10000) and Fr(3, 8) - S25 < Fr(387, 10000),
      "[F] dominance-door necessary R - S_sum > 0.0386 (R-A6)")

# RES'' definition and the nonemptiness issue (repair R-A2): the witnesses
# are in RES' \ RED; whether they are in {P <= 1/3} is open, so RES''
# nonemptiness is not proved by them.
for name in WIT:
    check(INFO[name]["R"] > Fr(3, 8), "[F] %s in RES' (R > 3/8)" % name)
    check(STAT[name]["Phi"] <= 0, "[F] %s not in RED (Phi <= 0)" % name)
    check(not (STAT[name]["P0l"] > Fr(1, 3)), "[F] %s not gate-proved (P0l <= 1/3)" % name)
    check(not (STAT[name]["Pupper"] <= Fr(1, 3)), "[F] %s P > 1/3 not proved (Pupper > 1/3)" % name)
print("[F] done")

# ===========================================================================
# [G] note text, naming, scope
# ===========================================================================
print("== [G] note text, naming and scope")
HERE = pathlib.Path(__file__).resolve().parent
NOTE = HERE / "x10-o5-res2-506.md"
MAP = HERE / "m2-gap-map-506.md"
OLDRES = HERE / "x10-o5-res-506.md"
check(NOTE.is_file(), "[G] note x10-o5-res2-506.md exists")
check(OLDRES.is_file(), "[G] the Dec 15 x10-o5-res-506.md still exists (not clobbered)")
if NOTE.is_file():
    t = NOTE.read_text()
    check("O5 stays **OPEN**" in t, "[G] note keeps O5 OPEN")
    check("no general lower bound" in t, "[G] note disclaims a general lower bound")
    check("no milestone completion is claimed" in t or "no milestone is completed" in t,
          "[G] note disclaims milestone completion")
    check("verify_506_x10_o5_res2.py" in t, "[G] note cites its verifier")
    check("RES''" in t, "[G] note defines RES''")
    check("x10-o5-res2-506.md" in str(NOTE), "[G] deliverable is named res2")
    check("x10-o5-far-506.md" in t and "x10-o5-gate-506.md" in t,
          "[G] note cites the far and gate packets")
    check("no leaf is upgraded" in t or "nothing is upgraded" in t
          or ("label is unchanged" in t and "O5 stays **OPEN**" in t),
          "[G] note disclaims leaf upgrades")
    check("O5 is proved" not in t and "closes O5" not in t,
          "[G] note does not claim O5 is proved")
if MAP.is_file():
    m = MAP.read_text()
    check("x10-o5-res2-506.md" in m, "[G] gap map cites the res2 note")
    check("O5 stays **OPEN**" in m, "[G] gap map keeps O5 OPEN")
    check("verify_506_x10_o5_res2.py" in m, "[G] gap map names the res2 verifier")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
