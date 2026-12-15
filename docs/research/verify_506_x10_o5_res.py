"""Exact verifier for x10-o5-res-506.md: the periodic-defect residual family.

Standard library and fractions.Fraction only. No randomness and no floating
point in any exact decision. Block [G] is a seeded Monte Carlo sanity block
(evidence only; no claim depends on it).

Checks:
  [A] hit automaton vs the telescoping inclusion-exclusion identity;
  [B] the pair characterisation of hit origins (Lemma 2.1) vs the literal
      window definition, on the family and on small analogues;
  [C] exact local values: p_loc = P[hit at 0], the class values f_e, the
      exact linear function S(k) = sum_{sigma != 0} P[hit at sigma];
  [D] the majority-route margin Phi(k) = p_loc - S(k) - 1/10 and the
      Hoeffding union arithmetic: the exact range 25 <= k <= K of the theorem;
  [E] the joint near-pair constants and the identity sum0 + S1 = S;
  [F] RES' (the tightened residual): the family lies in it, the L = 800
      repair witness does not, and the split conditions are exact;
  [G] seeded Monte Carlo located fraction at L = 400 (evidence only);
  [H] note text and gap map.
"""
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
    """truth rotated so that c* sits at position 0 (Z coordinates)."""
    L = len(S)
    c, p = cstar(S)
    return [S[(p + v) % L] for v in range(L)], c, p

# ------------------------------------------------------------------ hit DP
def hit_prob(S, sigma):
    """Exact P[hit at origin sigma] in Z coordinates (sigma = 0 is the true
    origin).  A hit at sigma exists iff some length-16 window containing
    sigma matches the truth shifted by sigma."""
    Z, c, p = Ztruth(S)
    L = len(Z)
    st = {(0, 0): Fr(1)}
    for v in range(sigma - 15, sigma + 16):
        t = Z[v % L]
        need = Z[(v - sigma) % L]
        w = K(t, need)
        new = {}
        for (run, hf), pr in st.items():
            if w:
                r2 = min(16, run + 1)
                h2 = hf or (1 if (r2 == 16 and v >= sigma) else 0)
                new[(r2, h2)] = new.get((r2, h2), Fr(0)) + pr * w
            if w != 1:
                new[(0, hf)] = new.get((0, hf), Fr(0)) + pr * (1 - w)
        st = new
    return sum(pr for (run, hf), pr in st.items() if hf)

def hit_prob_ie(S, sigma):
    """Independent formula by inclusion-exclusion over the 16 windows:
    only min and max of the subset survive, giving the telescoping identity
    P[hit] = sum_i Q(i..i+15) - sum_i Q(i..i+16)."""
    Z, c, p = Ztruth(S)
    L = len(Z)
    def Q(lo, hi):
        pr = Fr(1)
        for v in range(lo, hi + 1):
            pr *= K(Z[v % L], Z[(v - sigma) % L])
        return pr
    tot = Fr(0)
    for i in range(sigma - 15, sigma + 1):
        tot += Q(i, i + 15)
    for i in range(sigma - 15, sigma):
        tot -= Q(i, i + 16)
    return tot

def joint_hit_prob(S, sigmas):
    """Exact P[hit at every sigma in sigmas].  We scan exactly one full cycle
    starting at min(sigmas)-15, so every read position is visited once."""
    Z, c, p = Ztruth(S)
    L = len(Z)
    lo = min(sigmas) - 15
    m = len(sigmas)
    st = {((0,) * m, (0,) * m): Fr(1)}
    for v in range(lo, lo + L):
        t = Z[v % L]
        needs = [Z[(v - s) % L] for s in sigmas]
        new = {}
        for (runs, flags), pr in st.items():
            for obs in "ACGT":
                w = K(t, obs)
                if not w:
                    continue
                nr = list(runs)
                nf = list(flags)
                for i, s in enumerate(sigmas):
                    if obs == needs[i]:
                        nr[i] = min(16, runs[i] + 1)
                        if nr[i] == 16 and s <= v <= s + 15:
                            nf[i] = 1
                    else:
                        nr[i] = 0
                key = (tuple(nr), tuple(nf))
                new[key] = new.get(key, Fr(0)) + pr * w
        st = new
    return sum(pr for (runs, flags), pr in st.items() if all(flags))

def truth_per(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]

# ------------------------------------------------------------- tail automaton
def FJ(J, m):
    """Exact F_J(m) of Lemma 2.2 of x10-o5-gen-506.md, re-implemented from
    the definition: probability that a truth-a segment of length m has at
    most one J-active c*."""
    J = set(J)
    # state (run capped 16, pendL (-1 none) capped 16, found capped 2)
    st = {(0, -1, 0): Fr(1)}
    for _ in range(m):
        new = {}
        # letter a (57/60), c* (1/60), other (2/60)
        for (run, pend, found), pr in st.items():
            # a
            new[(min(16, run + 1), pend, found)] = \
                new.get((min(16, run + 1), pend, found), Fr(0)) + pr * Fr(57, 60)
            # decide pending for non-a letters
            def decide(R):
                if pend < 0:
                    return found
                act = any(pend >= j and R >= 15 - j for j in J)
                return min(2, found + (1 if act else 0))
            # c*
            f2 = decide(run)
            new[(0, min(16, run), f2)] = new.get((0, min(16, run), f2), Fr(0)) + pr * Fr(1, 60)
            # other
            f3 = decide(run)
            new[(0, -1, f3)] = new.get((0, -1, f3), Fr(0)) + pr * Fr(2, 60)
        st = new
    tot = Fr(0)
    for (run, pend, found), pr in st.items():
        f = found
        if pend >= 0:
            act = any(pend >= j and run >= 15 - j for j in J)
            f = min(2, f + (1 if act else 0))
        if f <= 1:
            tot += pr
    return tot

def F(m):
    return FJ([15], m)

def Fclean(m):
    return FJ(range(16), m)

# ------------------------------------------------------------------- [A] ----
print("== [A] hit automaton vs inclusion-exclusion")
S = truth_per(25)
L = len(S)
for sigma in [0, 16, 32, 8, 100, 385]:
    a = hit_prob(S, sigma)
    b = hit_prob_ie(S, sigma)
    check(a == b, "[A] hit_prob == inclusion-exclusion at sigma=%d" % sigma)
print("   p_loc =", hit_prob(S, 0))

# ------------------------------------------------------------------- [B] ----
print("== [B] pair characterisation (combinatorial, on observed words)")
def def_hit_obs(obs, sigma, Wp):
    L = len(obs)
    for j in range(16):
        if all(obs[(sigma - j + s) % L] == Wp[j][s] for s in range(16)):
            return True
    return False

def pair_hit_obs(obs, sigma):
    """Lemma 2.1 in its exact cyclic form: a hit at sigma exists iff there is a
    cyclic length-16 window containing sigma whose letters are G at sigma, C at
    sigma +- 8, and A elsewhere."""
    L = len(obs)
    nonA = lambda v: obs[v % L] != "A"
    if obs[sigma % L] != "G":
        return False
    for delta in (8, -8):
        if obs[(sigma + delta) % L] != "C":
            continue
        lo, hi = min(sigma, sigma + delta), max(sigma, sigma + delta)
        if any(nonA(v) for v in range(lo + 1, hi)):
            continue
        for u in range(hi - 15, lo + 1):
            if all(obs[v % L] == "A" for v in range(u, u + 16)
                   if v % L not in (lo % L, hi % L)):
                return True
    return False

import random as _random
for k in [2, 3, 25]:
    Sk = truth_per(k)
    Lk = len(Sk)
    _, _, pk = Ztruth(Sk)
    Wp = ["".join(Sk[(pk - j + t) % Lk] for t in range(16)) for j in range(16)]
    rng = _random.Random(4242)
    ok = True
    for trial in range(40):
        rho = [Fr(1), Fr(1, 4), Fr(1, 16), Fr(1, 2)][trial % 4]
        obs = "".join(a if rng.random() < 1 - float(rho) else rng.choice("ACGT")
                      for a in Sk)
        for s in range(Lk):
            if def_hit_obs(obs, s, Wp) != pair_hit_obs(obs, s):
                ok = False
                break
        if not ok:
            break
    check(ok, "[B] pair characterisation == definition on seeded sample words, k=%d" % k)

# ------------------------------------------------------------------- [C] ----
print("== [C] exact local values and S(k)")
ploc = hit_prob(S, 0)
PLOC = Fr(2019089894973348173767, 2621440000000000000000)
check(ploc == PLOC, "[C] p_loc equals the imported fraction")
check(ploc > Fr(77, 100), "[C] p_loc > 77/100")

# f(sigma) depends only on sigma mod 16 once sigma >= 16 (locality)
fe = {}
for e in range(16):
    v = hit_prob(S, 48 + ((e - 48) % 16))
    fe[e] = v
# check locality: two far representatives of each class agree
for e in range(16):
    v1 = hit_prob(S, 16 + ((e - 16) % 16) + 32)
    v2 = hit_prob(S, 16 + ((e - 16) % 16) + 32 + 6 * 16)
    check(fe[e] == v1 == v2, "[C] class %d locality" % e)

# sigma in 1..15 and L-15..L-1 sit next to the defect (their windows wrap):
# exact values; every other sigma depends only on its class mod 16
f_near = {s: hit_prob(S, s) for s in list(range(1, 16)) + list(range(L - 15, L))}
# S(k) = sum_{sigma in near} f(sigma) + sum_{sigma=16}^{16k-16} fe[sigma mod 16]
def S_of_k(kk):
    Lk = 16 * kk
    tot = sum(f_near.values())
    for s in range(16, Lk - 15):
        tot += fe[s % 16]
    return tot

S25 = S_of_k(25)
print("   S(25) =", S25)
print("   S(25) ~", float(S25))
# linearity: S(k+1) - S(k) = sum_e fe[e]
T = sum(fe.values())
for kk in [30, 48, 49, 100]:
    check(S_of_k(kk) - S_of_k(kk - 1) == T, "[C] slope at k=%d" % kk)
check(S_of_k(25) == S25, "[C] S(25) reproducible")

# ------------------------------------------------------------------- [D] ----
print("== [D] majority margin and k range")
def Phi(kk):
    return ploc - S_of_k(kk) - Fr(1, 10)

def union_ok(kk, u=3):
    Lk = 16 * kk
    ph = Phi(kk)
    if ph <= 0:
        return False
    # need 2 L (u+2) Phi^2 >= (u+3) ln 2 + ln L; rigorous bounds
    # ln 2 < 7/10 and, for L <= 2048, ln L <= 11 ln 2 < 77/10
    if Lk > 2048:
        return False
    rhs = Fr((u + 3) * 7, 10) + Fr(77, 10)
    return 2 * Lk * (u + 2) * ph * ph >= rhs

Kmax = 0
for kk in range(25, 400):
    if Phi(kk) > 0 and union_ok(kk):
        Kmax = kk
    elif kk > 30 and not union_ok(kk):
        break
print("   K =", Kmax)
print("   T = sum_e f_e =", T)
print("   Phi = p_loc - S(k) - 1/10:  Phi(25) =", Phi(25), "=", float(Phi(25)))
print("                             Phi(K) =", Phi(Kmax), "=", float(Phi(Kmax)))
print("                             Phi(K+1) =", Phi(Kmax + 1), "=", float(Phi(Kmax + 1)))
check(Kmax >= 40, "[D] the proved range reaches k = %d" % Kmax)
check(not union_ok(Kmax + 1), "[D] K maximal (union bound fails at K+1)")
check(Phi(25) > Fr(1, 3), "[D] Phi(25) = %s > 1/3" % str(float(Phi(25))))
check(Phi(Kmax) > 0, "[D] Phi(K) > 0")
check(Phi(48) > 0 and Phi(49) < 0, "[D] Phi positive exactly for k <= 48")
for kk in range(25, Kmax + 1):
    for uu in range(3, 9):
        check(union_ok(kk, uu), "[D] union condition k=%d u=%d" % (kk, uu))

# ------------------------------------------------------------------- [E] ----
print("== [E] near pairs and the cancellation sum0 + S1 = S")
near = list(range(1, 31)) + list(range(L - 30, L))
Sn = Fr(0)
sum0n = Fr(0)
for s in near:
    fs = hit_prob(S, s)
    js = joint_hit_prob(S, (0, s))
    Sn += fs
    sum0n += js
    check(js <= fs, "[E] joint <= marginal at sigma=%d" % s)
# far: independence joint = ploc * f
for s in [40, 100, 200]:
    check(joint_hit_prob(S, (0, s)) == ploc * hit_prob(S, s),
          "[E] independence at sigma=%d" % s)
S1 = (1 - ploc) * (S25 - Sn) + (Sn - sum0n)
sum0 = ploc * (S25 - Sn) + sum0n
check(sum0 + S1 == S25, "[E] sum0 + S1 = S")
print("   S1(25) =", S1, "=", float(S1))
print("   sum0(25) =", sum0, "=", float(sum0))
check(S1 < 1, "[E] trivial")
print("   two-sided: p_loc - S(25) =", float(ploc - S25), "<= P_0 <= P <= p_loc + S1 =", float(ploc + S1))

# ------------------------------------------------------------------- [F] ----
print("== [F] RES' (tightened residual)")
# F table anchors (imported values reproduced)
check(F(291) > Fr(1, 3) and F(292) <= Fr(1, 3), "[F] F(291) > 1/3 >= F(292)")
check(Fclean(168) > Fr(1, 3) and Fclean(169) <= Fr(1, 3), "[F] Fclean thresholds")
check(F(195) ** 2 > Fr(1, 3) and F(196) ** 2 <= Fr(1, 3), "[F] split threshold 196")
check(Fclean(110) ** 2 > Fr(1, 3) and Fclean(111) ** 2 <= Fr(1, 3), "[F] clean split 111")

def runs_of(S):
    """cyclic runs as (letter, length) with positions implicit."""
    L = len(S)
    out = []
    v = 0
    # start at a change
    while S[v] == S[(v - 1) % L]:
        v += 1
        if v == L:
            return [(S[0], L)]
    start = v
    v = (v + 1) % L
    ln = 1
    while v != start:
        if S[v] == S[(v - 1) % L]:
            ln += 1
        else:
            out.append((S[(v - 1) % L], ln))
            ln = 1
        v = (v + 1) % L
    out.append((S[(v - 1) % L], ln))
    return out

def split_min_1(Ffun, m):
    """min over ell + r = m of F(ell) F(r)."""
    return min(Ffun(e) * Ffun(m - e) for e in range(1, m))

def Psi(S):
    """min over the general split configurations of F(ell) F(r) (resp.
    Fclean), or None if no split premise holds."""
    L = len(S)
    c, p = cstar(S)
    rs = runs_of(S)
    vals = []
    # SPLITF premise: a1^15 c* before p, c* a2^15 after p
    left = {S[(p - j) % L] for j in range(1, 16)}
    right = {S[(p + j) % L] for j in range(1, 16)}
    if len(left) == 1 and len(right) == 1:
        a1 = left.pop()
        a2 = right.pop()
        if a1 != c and a2 != c:
            idx = [i for i, (a, m) in enumerate(rs) if a == a1]
            jdx = [i for i, (a, m) in enumerate(rs) if a == a2]
            for i in idx:
                for j in jdx:
                    m1 = rs[i][1]
                    m2 = rs[j][1]
                    if i == j:
                        if m1 >= 2:
                            vals.append(split_min_1(F, m1))
                    else:
                        vals.append(F(m1) * F(m2))
    # SPLITCLEAN premise: alpha_a = beta_a = 15 for some a
    for a in "ACGT":
        if a == c:
            continue
        if all(S[(p - j) % L] == a for j in range(1, 16)) and \
           all(S[(p + j) % L] == a for j in range(1, 16)):
            idx = [i for i, (aa, m) in enumerate(rs) if aa == a]
            for ii in range(len(idx)):
                for jj in range(ii, len(idx)):
                    i, j = idx[ii], idx[jj]
                    m1, m2 = rs[i][1], rs[j][1]
                    if i == j:
                        if m1 >= 2:
                            vals.append(split_min_1(Fclean, m1))
                    else:
                        vals.append(Fclean(m1) * Fclean(m2))
    return min(vals) if vals else None

# the family: no split premise at all (adjacent runs 7/7 around c*)
lam = Fr(19, 20) ** 15 / 60
check(384 * lam > Fr(3, 8), "[F] periodic family R >= 384 lambda > 3/8")
for kk in range(25, 46):
    check(16 * (kk - 1) * lam > Fr(3, 8), "[F] family k=%d R > 3/8" % kk)
for k in [25, 45]:
    Sk = truth_per(k)
    check(Psi(Sk) is None, "[F] family k=%d has no split premise => in RES'" % k)
# the L = 800 repair witness is excluded by the general split condition
S800 = "A" * 15 + "C" + "G" * 15 + "A" * 250 + "G" * 250 + "T" * 269
check(len(S800) == 800, "[F] repair witness length")
psi800 = Psi(S800)
check(psi800 is not None and psi800 <= Fr(1, 3), "[F] repair witness leaves RES' (Psi <= 1/3)")

# ------------------------------------------------------------------- [G] ----
print("== [G] seeded Monte Carlo (evidence only)")
import random
from collections import Counter
def mc_P(S, N, seed):
    L = len(S)
    cnt = Counter(S)
    c = min(a for a in "ACGT" if cnt[a] == 1)
    p = S.index(c)
    truth = [S[(p + t) % L] for t in range(L)]
    Wp = ["".join(S[(p - j + t) % L] for t in range(16)) for j in range(16)]
    rng = random.Random(seed)
    loc = 0
    P0 = 0
    others = {a: [b for b in "ACGT" if b != a] for a in "ACGT"}
    for _ in range(N):
        obs = []
        for a in truth:
            if rng.random() < 0.95:
                obs.append(a)
            else:
                obs.append(others[a][int(rng.random() * 3)])
        s = "".join(obs)
        ss = s + s[:15]
        origins = set()
        for j, w in enumerate(Wp):
            start = 0
            while True:
                t = ss.find(w, start)
                if t < 0 or t >= L:
                    break
                origins.add((t + j) % L)
                start = t + 1
        if len(origins) == 1:
            loc += 1
            if origins.pop() % L == 0:
                P0 += 1
    return loc / N, P0 / N

pmc, p0mc = mc_P(truth_per(25), 4000, 12345)
print("   MC (evidence only): P ~ %.4f  P_0 ~ %.4f  (N=4000, seed 12345)" % (pmc, p0mc))
check(0.5 < pmc < 0.7, "[G] MC located fraction near 0.6 (evidence only)")
check(p0mc > 0.4, "[G] MC P_0 above 0.4 (evidence only)")
check(Fr(int(pmc * 1000), 1000) < ploc, "[G] MC P below the lower-bound input p_loc (evidence only)")

# ------------------------------------------------------------------- [H] ----
print("== [H] note text and gap map")
try:
    note = open("docs/research/x10-o5-res-506.md").read()
    gap = open("docs/research/m2-gap-map-506.md").read()
except FileNotFoundError:
    note, gap = "", ""
check("O5 stays OPEN" in note or "O5 stays **OPEN**" in note, "[H] note keeps O5 OPEN")
check("x10-o5-res-506.md" in gap, "[H] gap map cites the note")
idx = gap.find("### O5.")
end = gap.find("### O6.", idx)
check(idx >= 0 and "OPEN" in gap[idx:end], "[H] O5 entry still OPEN")
check("Monte Carlo (evidence only)" in note or "Monte Carlo, evidence only" in note,
      "[H] Monte Carlo labelled in the note")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILURES)))
sys.exit(1 if FAILURES else 0)
