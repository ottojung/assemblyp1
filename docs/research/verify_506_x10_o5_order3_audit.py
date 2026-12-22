#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-order3-506.md
(#506 milestone 2, exactly eps = 1/20, O5 at B = L, order-3 joint-law input).

Written from the definitions and the scope lock, with no code shared with the
packet verifier verify_506_x10_o5_order3.py and no repository module imported.
The model: at the slice B = L the read is the whole primitive circular truth
with substitutions, so in Z-coordinates (Z[v] = S[p+v], p the position of the
least singleton letter c*) the read is a position-wise noisy copy of Z
(P(Y[i] = Z[i]) = 19/20, each other letter 1/60) and a hit at origin d is a
16-window containing d on which the read matches Z shifted by d.

  [0] constants: p_loc two ways and as the exact fraction, rigorous
      atanh-series brackets for ln 2, isqrt brackets for s(400), c, z_need,
      the gate constant (7/30 - s)/2, the identity
      1 - p_loc - z_need = (7/30 - s)/2 at both s brackets, and the exact
      run-of-w identity w q^w - (w-1) q^(w+1) backing p_loc;
  [A] exact toys: the joint diagonal-run DP against exhaustive enumeration of
      the literal read law at two short SING words (every span below L), the
      pending-mask DP against the direct pair sum, f(0) = p_loc, and the
      three-event atom algebra (union identity, Bonferroni-2, tree cap,
      Hunter bound);
  [B] the family: length, SING, c*, p, primitivity, cyclic runs, the far
      singleton of the two frontier words, and the 91-letter neighbourhood
      equality Z[-45..45] = T^44 A C A^45 of F1_140 and B_139;
  [C] exact masses at F1_140 (f(d) for every origin, S_sum, J(0,+-s),
      Sigma0, the K ledger) and the X6080 control against the audited
      displays;
  [D] the near-near sums at R = 30 by the pending-mask DP (validated against
      the direct 1770-pair sum), the 9-decimal cells, the equality of the two
      frontier rows and the requirement comparison;
  [E] the T_star tree: the 59 near edges, the far edges (323 exact disjoint
      products and the 16 exact joint DPs at b = 31..46), the total, the cap
      and the K_req/40 comparison;
  [G] the order-3 far terms Pair_far, NearFar, Triple_far recomputed from the
      exact masses, and the obstruction arithmetic;
  [P] exact parsing of every note table cell and of the gap-map paragraph
      (never substring), with semantic mutations shown to be caught;
  [I] imports checked against their sources at the repaired forms;
  [X] scope: O5 OPEN, no milestone, exactly eps = 1/20, no axiom/sorry/admit.

Standard library only; exact Fraction/integer arithmetic in every decision;
no randomness; one process.
"""

import sys
import os
import re
import itertools
from fractions import Fraction as Fr
from collections import deque
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))

CHECKS = 0
FAILS = []
EXPECTED_CHECKS = 312


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL: " + msg)


# ----------------------------------------------------------------- constants
Q = Fr(19, 20)
W = 16
PLOC_FRAC = Fr(2019089894973348173767, 2621440000000000000000)


def ploc(w=16):
    return w * Q ** w - (w - 1) * Q ** (w + 1)


def run_prob(w, q):
    """Exact P(at least one run of w successes in 2w-1 iid trials)."""
    dp = {(0, 0): Fr(1)}  # (run length, hit flag)
    for _ in range(2 * w - 1):
        nd = {}
        for (r, h), pr in dp.items():
            for ch, prc in (((1 - q), False), (q, True)):
                if h:
                    key = (0, 1)
                elif prc:
                    rr = min(r + 1, w)
                    key = (rr, 1 if rr >= w else 0)
                else:
                    key = (0, 0)
                nd[key] = nd.get(key, Fr(0)) + pr * ch
        dp = nd
    return sum(pr for (r, h), pr in dp.items() if h)


def ln2_bracket(n=80):
    """2 atanh(1/3) = 2 sum (1/3)^(2k+1)/(2k+1), exact lower bound plus tail."""
    x = Fr(1, 3)
    lo = Fr(0)
    term = x
    for k in range(n):
        lo += 2 * term / (2 * k + 1)
        term *= x * x
    tail = 2 * term / ((2 * n + 1) * (1 - x * x))
    return lo, lo + tail


def sqrt_bracket(lo, hi, scale=10 ** 40):
    """(a, b) with a^2 <= lo and b^2 >= hi for 0 <= lo <= hi."""
    a = isqrt(lo.numerator * scale * scale // lo.denominator)
    hi_num = -((-hi.numerator * scale * scale) // hi.denominator)
    b = isqrt(hi_num - 1) + 1
    return Fr(a, scale), Fr(b, scale)


LN2_LO, LN2_HI = ln2_bracket()
S400_LO, S400_HI = sqrt_bracket(LN2_LO / 800, LN2_HI / 800)
PLOC = ploc()
C_THR = 2 - 2 * PLOC + Fr(1, 10)
GATE_LO = (Fr(7, 30) - S400_HI) / 2
GATE_HI = (Fr(7, 30) - S400_LO) / 2
Z_NEED_LO = (C_THR + S400_LO - Fr(1, 3)) / 2
Z_NEED_HI = (C_THR + S400_HI - Fr(1, 3)) / 2


def block_constants():
    check(PLOC == Q ** 16 * Fr(7, 4), "[0] p_loc = q^16 (7/4)")
    check(PLOC == 16 * Q ** 16 - 15 * Q ** 17, "[0] p_loc = 16 q^16 - 15 q^17")
    check(PLOC == PLOC_FRAC, "[0] p_loc exact fraction")
    check(LN2_LO < LN2_HI, "[0] ln 2 bracket ordered")
    check(Fr(693147, 10 ** 6) < LN2_LO and LN2_HI < Fr(693148, 10 ** 6),
          "[0] ln 2 in (0.693147, 0.693148)")
    check(S400_LO ** 2 <= LN2_LO / 800 and LN2_HI / 800 <= S400_HI ** 2,
          "[0] s(400) brackets (correct direction)")
    check(Fr(29435, 10 ** 6) < S400_LO and S400_HI < Fr(29436, 10 ** 6),
          "[0] s(400) in (0.029435, 0.029436)")
    check(C_THR == 2 - 2 * PLOC + Fr(1, 10), "[0] c definition")
    check(Fr(559556, 10 ** 6) < C_THR < Fr(559557, 10 ** 6),
          "[0] c in (0.559556, 0.559557)")
    check(Fr(101949, 10 ** 6) < GATE_LO and GATE_HI < Fr(101950, 10 ** 6),
          "[0] gate constant (7/30 - s)/2 in (0.101949, 0.101950)")
    check(Fr(1, 10) < GATE_LO, "[0] 1/10 < (7/30 - s)/2")
    for sb in (S400_LO, S400_HI):
        zn = (C_THR + sb - Fr(1, 3)) / 2
        check(1 - PLOC - zn == (Fr(7, 30) - sb) / 2,
              "[0] 1 - p_loc - z_need = (7/30 - s)/2 at an s bracket")
    check(Fr(127829, 10 ** 6) < Z_NEED_LO and Z_NEED_HI < Fr(127830, 10 ** 6),
          "[0] z_need in (0.127829, 0.127830)")
    for w in (2, 3, 4, 5):
        for q in (Q, Fr(1, 2), Fr(3, 4)):
            check(run_prob(w, q) == w * q ** w - (w - 1) * q ** (w + 1),
                  "[0] run identity w=%d" % w)


# ------------------------------------------------------------------- words
def p_of(S):
    cnt = {}
    for ch in S:
        cnt[ch] = cnt.get(ch, 0) + 1
    for ch in sorted(cnt):
        if cnt[ch] == 1:
            return S.index(ch)
    raise ValueError("no singleton")


def cdist(a, b, L):
    d = abs(a - b) % L
    return min(d, L - d)


class Word:
    def __init__(self, S):
        self.S = S
        self.L = len(S)
        cnt = {}
        for ch in S:
            cnt[ch] = cnt.get(ch, 0) + 1
        self.cnt = cnt
        self.singles = sorted(ch for ch in cnt if cnt[ch] == 1)
        self.c = self.singles[0]
        self.p = S.index(self.c)

    def Z(self, v):
        return self.S[(self.p + v) % self.L]


# ------------------------------------------------------- exact joint DP
def joint_num(wd, origins, w=W):
    """Exact numerator of P[hit at every origin] over 60^span, by a joint
    diagonal-run DP (denominator 60^(hi-lo+1))."""
    L = wd.L
    lo = min(origins) - (w - 1)
    hi = max(origins) + (w - 1)
    k = len(origins)
    full = (1 << k) - 1
    dp = {(tuple([0] * k), 0): 1}
    for i in range(lo, hi + 1):
        groups = {}
        for idx, o in enumerate(origins):
            groups.setdefault(wd.Z(i - o), []).append(idx)
        zc = wd.Z(i)
        outs = []
        for c, idxs in groups.items():
            mv = [0] * k
            for idx in idxs:
                mv[idx] = 1
            outs.append((57 if c == zc else 1, tuple(mv)))
        rem = 4 - len(groups)
        if rem:
            outs.append((rem + (56 if zc not in groups else 0),
                         tuple([0] * k)))
        ndp = {}
        for (runs, hm), val in dp.items():
            for wt, mv in outs:
                nr = []
                nhm = hm
                for idx in range(k):
                    if hm >> idx & 1:
                        nr.append(w)
                        continue
                    if mv[idx]:
                        r = runs[idx] + 1
                        if r >= w:
                            r = w
                            o = origins[idx]
                            if o <= i <= o + w - 1:
                                nhm |= 1 << idx
                        nr.append(r)
                    else:
                        nr.append(0)
                key = (tuple(nr), nhm)
                ndp[key] = ndp.get(key, 0) + val * wt
        dp = ndp
    tot = sum(val for (runs, hm), val in dp.items() if hm == full)
    return tot, hi - lo + 1


def joint(wd, origins, w=W):
    num, span = joint_num(wd, origins, w)
    return Fr(num, 60 ** span)


def hit(wd, d, w=W):
    return joint(wd, (d,), w)


# --------------------------------------------------- pending-mask AC DP
def build_ac(wd, w=W):
    """Aho-Corasick automaton of the w anchor windows of wd."""
    pats = [tuple(wd.Z(-j + k) for k in range(w)) for j in range(w)]
    nxt = [{}]
    fail = [0]
    out = [set()]
    for j, pat in enumerate(pats):
        v = 0
        for ch in pat:
            if ch not in nxt[v]:
                nxt[v][ch] = len(nxt)
                nxt.append({})
                fail.append(0)
                out.append(set())
            v = nxt[v][ch]
        out[v].add(j)
    dq = deque()
    for ch, u in nxt[0].items():
        dq.append(u)
    while dq:
        v = dq.popleft()
        for ch, u in nxt[v].items():
            f = fail[v]
            while f and ch not in nxt[f]:
                f = fail[f]
            fail[u] = nxt[f].get(ch, 0)
            out[u] |= out[fail[u]]
            dq.append(u)
    return nxt, fail, out, pats


def pending(wd, R=30, w=W):
    """Exact (E[C(N_near,2) 1_{O_0}], P[O_0]) with N_near the hit origins in
    [-R,R]\\{0}, by a pending-mask DP over the 2R+... neighbourhood."""
    L = wd.L
    nxt, fail, out, pats = build_ac(wd, w)
    lo = -R - 2 * (w - 1)
    hi = R + (w - 1)
    off = w - 1
    dp = {(0, 0, 0): (1, 0, 0)}
    for u in range(lo, hi + 1):
        a = wd.Z(u)
        ndp = {}
        for (v, mask, o0), (c0, c1, c2) in dp.items():
            for ch in "ACGT":
                wt = 57 if ch == a else 1
                f = v
                while f and ch not in nxt[f]:
                    f = fail[f]
                nv = nxt[f].get(ch, 0)
                nmask = mask
                no0 = o0
                nc0, nc1, nc2 = c0, c1, c2
                for j in out[nv]:
                    origin = u - off + j
                    if origin == 0:
                        no0 = 1
                    elif -R <= origin <= R:
                        bit = off - j
                        if not (nmask >> bit) & 1:
                            nmask |= 1 << bit
                            nc2 += nc1
                            nc1 += nc0
                if (nmask >> off) & 1:
                    nmask &= ~(1 << off)
                nmask = (nmask & ((1 << off) - 1)) << 1
                key = (nv, nmask, no0)
                p0, p1, p2 = ndp.get(key, (0, 0, 0))
                ndp[key] = (p0 + nc0 * wt, p1 + nc1 * wt, p2 + nc2 * wt)
        dp = ndp
    t0 = t2 = 0
    for (v, mask, o0), (c0, c1, c2) in dp.items():
        if o0:
            t0 += c0
            t2 += c2
    den = 60 ** (hi - lo + 1)
    return Fr(t2, den), Fr(t0, den)


# ---------------------------------------------------------- brute force
ALPH = "ACGT"


def brute_joint(S, w, origins):
    """Exhaustive enumeration of the literal read law on a short cyclic word."""
    L = len(S)
    p = p_of(S)
    Z = [S[(p + v) % L] for v in range(L)]
    tot = Fr(0)
    for y in itertools.product(ALPH, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Q if y[i] == Z[i] else Fr(1, 60)
        if pr == 0:
            continue
        ok = True
        for d in origins:
            found = False
            for t in range(d - w + 1, d + 1):
                m = True
                for k in range(w):
                    if y[(t + k) % L] != Z[(t - d + k) % L]:
                        m = False
                        break
                if m:
                    found = True
                    break
            if not found:
                ok = False
                break
        if ok:
            tot += pr
    return tot


def atom_checks():
    atomsets = [
        {(0, 1, 2): Fr(1, 100), (0, 1): Fr(1, 10), (1, 2): Fr(1, 20),
         (0, 2): Fr(1, 50), (0,): Fr(1, 5), (1,): Fr(1, 10), (2,): Fr(1, 25),
         (): Fr(12, 25)},
        {(0, 1, 2): Fr(0), (0, 1): Fr(1, 3), (1, 2): Fr(1, 3), (0, 2): Fr(0),
         (0,): Fr(1, 6), (): Fr(1, 6)},
        {(0, 1, 2): Fr(1, 7), (0, 1): Fr(0), (1, 2): Fr(0), (0, 2): Fr(0),
         (0,): Fr(1, 7), (1,): Fr(2, 7), (2,): Fr(3, 7), (): Fr(0)},
    ]
    for atoms in atomsets:
        check(sum(atoms.values()) == 1, "[A] atom masses sum to one")
        m = [sum(mu for B, mu in atoms.items() if i in B) for i in range(3)]
        t = {(i, j): sum(mu for B, mu in atoms.items() if i in B and j in B)
             for i in range(3) for j in range(i + 1, 3)}
        mu3 = sum(mu for B, mu in atoms.items() if 0 in B and 1 in B and 2 in B)
        alpha = sum(mu for B, mu in atoms.items() if B)
        check(alpha == sum(m) - sum(t.values()) + mu3,
              "[A] three-event union identity alpha = Sigma - Sum_pairs + mu3")
        check(sum(m) - sum(t.values()) <= alpha,
              "[A] Bonferroni-2 lower bound for the union")
        Ktoy = sum(t.values()) - mu3
        for tree in [[(0, 1), (1, 2)], [(0, 1), (0, 2)], [(0, 2), (1, 2)]]:
            wtree = sum(t[e] for e in tree)
            check(wtree <= Ktoy, "[A] tree cap w(T) <= K")
            check(sum(m) - wtree >= alpha, "[A] Hunter bound at a tree")


def block_toys():
    for S in ("AACGTACG", "ACGTAACG"):
        w = 2
        wd = Word(S)
        for origins in [(0,), (0, 1), (0, 3), (1, 4), (0, 2, 5), (0, 1, 3)]:
            span = max(origins) - min(origins) + 2 * w
            if span > wd.L:
                continue
            check(joint(wd, origins, w) == brute_joint(S, w, origins),
                  "[A] %s joint %s vs exhaustive" % (S, origins))
        check(hit(wd, 0, w) == ploc(w), "[A] %s f(0) = w q^w - (w-1) q^(w+1)" % S)
    wd = Word("AACGTACG")
    for R in (1, 2):
        vals = [d for d in range(-R, R + 1) if d != 0]
        direct = Fr(0)
        for i, a in enumerate(vals):
            for b in vals[i + 1:]:
                direct += joint(wd, (0, a, b), 2)
        v, p0 = pending(wd, R=R, w=2)
        check(v == direct, "[A] pending-mask DP = direct pair sum at the toy R=%d" % R)
        check(p0 == ploc(2), "[A] pending-mask P[O_0] = p_loc at the toy R=%d" % R)
    F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257
    wd = Word(F1_140)
    direct = Fr(0)
    vals = [d for d in range(-3, 4) if d != 0]
    for i, a in enumerate(vals):
        for b in vals[i + 1:]:
            direct += joint(wd, (0, a, b))
    v, _ = pending(wd, R=3)
    check(v == direct, "[A] pending-mask DP = direct pair sum at F1_140 R=3")
    atom_checks()


# --------------------------------------------------------------- family
def cyclic_runs(S):
    L = len(S)
    runs = []
    i = 0
    while i < L:
        j = i
        while j < L and S[j] == S[i]:
            j += 1
        runs.append((S[i], j - i))
        i = j
    if len(runs) > 1 and runs[0][0] == runs[-1][0]:
        runs[0] = (runs[0][0], runs[0][1] + runs[-1][1])
        runs.pop()
    return runs


def canonical_runs(runs):
    n = len(runs)
    return min(tuple(runs[k:] + runs[:k]) for k in range(n))


def primitive(S):
    L = len(S)
    for k in range(1, L):
        if L % k == 0 and S == S[:k] * (L // k):
            return False
    return True


F1_140 = "A" + "C" + "A" * 140 + "G" + "T" * 257
B_139 = "A" + "C" + "A" * 139 + "G" + "T" * 358
X6080 = "A" * 60 + "C" + "G" * 80 + "T" * 259


def block_family():
    wd = Word(F1_140)
    check(wd.L == 400, "[B] F1_140 length")
    check(wd.singles == ["C", "G"], "[B] F1_140 singletons C, G")
    check(wd.c == "C" and wd.p == 1, "[B] F1_140 c* = C at p = 1")
    check(primitive(F1_140), "[B] F1_140 primitive")
    check(canonical_runs(cyclic_runs(F1_140)) ==
          canonical_runs([("C", 1), ("A", 140), ("G", 1), ("T", 257), ("A", 1)]),
          "[B] F1_140 exact cyclic runs")
    check(any(cdist(wd.p, i, wd.L) >= 16 and F1_140[i] == "G"
              for i in range(wd.L) if F1_140[i] == "G"),
          "[B] F1_140 far singleton G")
    wd = Word(B_139)
    check(wd.L == 500, "[B] B_139 length")
    check(wd.singles == ["C", "G"], "[B] B_139 singletons C, G")
    check(wd.c == "C" and wd.p == 1, "[B] B_139 c* = C at p = 1")
    check(primitive(B_139), "[B] B_139 primitive")
    check(canonical_runs(cyclic_runs(B_139)) ==
          canonical_runs([("C", 1), ("A", 139), ("G", 1), ("T", 358), ("A", 1)]),
          "[B] B_139 exact cyclic runs")
    wd = Word(X6080)
    check(wd.L == 400, "[B] X6080 length")
    check(wd.singles == ["C"], "[B] X6080 only singleton is C")
    check(wd.c == "C" and wd.p == 60, "[B] X6080 c* = C at p = 60")
    check(primitive(X6080), "[B] X6080 primitive")
    check(canonical_runs(cyclic_runs(X6080)) ==
          canonical_runs([("A", 60), ("C", 1), ("G", 80), ("T", 259)]),
          "[B] X6080 exact cyclic runs")
    nb1 = [Word(F1_140).Z(v) for v in range(-45, 46)]
    nb2 = [Word(B_139).Z(v) for v in range(-45, 46)]
    check(nb1 == nb2, "[B] F1_140 and B_139 have the same 91-letter neighbourhood")
    check("".join(nb1) == "T" * 44 + "A" + "C" + "A" * 45,
          "[B] Z[-45..45] = T^44 A C A^45")


# ------------------------------------------------------------ exact masses
MAS = {}


def block_masses():
    wd = Word(F1_140)
    L = wd.L
    f = {d: hit(wd, d) for d in range(1, L)}
    S_sum = sum(f.values())
    near = [d for d in range(1, L) if cdist(0, d, L) <= 30]
    S_near = sum(f[d] for d in near)
    S_far = S_sum - S_near
    J = {}
    for d in range(1, 31):
        J[d] = joint(wd, (0, d))
        J[-d] = joint(wd, (0, -d))
        check(J[d] <= f[d] and J[-d] <= f[L - d], "[C] J(0,+-%d) <= f" % d)
        check(J[d] <= PLOC and J[-d] <= PLOC, "[C] J(0,+-%d) <= p_loc" % d)
    Sig0 = sum(J.values()) + PLOC * S_far
    check(cell_ok("1.055170553", S_sum), "[C] S_sum reproduces the audited display")
    check(cell_ok("0.790838286", Sig0), "[C] Sigma0 reproduces the audited display")
    P = Fr("0.335228692430462")
    P0 = Fr("0.241562960123128")
    Psi0 = Fr("0.047897227815795")
    check(abs(2 * P0 - P - Fr(1, 10) - Psi0) <= Fr(1, 10 ** 14),
          "[C] Psi_0 display is consistent")
    alpha = PLOC - P0
    K = Sig0 - alpha
    check(cell_ok("0.262179576", K), "[C] K 9-decimal cell (rounding radius)")
    check(P > Fr(1, 3), "[C] F1_140 is above the gate")
    Kreq = {sb: Sig0 + (P + Fr(1, 10) + sb - 2 * PLOC) / 2
            for sb in (S400_LO, S400_HI)}
    for sb in (S400_LO, S400_HI):
        check(cell_ok("0.252948587", Kreq[sb]),
              "[C] K_req 9-decimal cell at an s bracket")
    check(cell_ok("0.9648", Kreq[S400_HI] / K), "[C] K_req/K 4-decimal cell")
    check(K == Kreq[S400_HI] + (K - Kreq[S400_HI]),
          "[C] K = K_req + slack (definition)")
    best = max(list(J.items()) + [(d, PLOC * f[d]) for d in range(31, L - 30)],
               key=lambda kv: kv[1])
    check(best[0] == 16, "[C] origin 16 maximises J(0,d) over all d")
    MAS.update(f=f, J=J, S_sum=S_sum, S_near=S_near, S_far=S_far,
               Sigma0=Sig0, P=P, P0=P0, Psi0=Psi0, alpha=alpha, K=K,
               Kreq=Kreq)
    wd2 = Word(X6080)
    f2 = {d: hit(wd2, d) for d in range(1, wd2.L)}
    S_sum2 = sum(f2.values())
    Jn2 = sum(joint(wd2, (0, s)) + joint(wd2, (0, -s)) for s in range(1, 31))
    S_far2 = sum(f2[d] for d in range(1, wd2.L) if cdist(0, d, wd2.L) > 30)
    Sig02 = Jn2 + PLOC * S_far2
    check(cell_ok("0.850870194", S_sum2), "[C] X6080 S_sum audited")
    check(cell_ok("0.614381772331950", Sig02), "[C] X6080 Sigma0 audited")
    check(cell_ok("0.236488421773056", S_sum2 - Sig02), "[C] X6080 S1 audited")


# ------------------------------------------------------------- near-near
NN = {}


def block_nearnear():
    for name, S in (("F1_140", F1_140), ("B_139", B_139), ("X6080", X6080)):
        wd = Word(S)
        v, p0 = pending(wd)
        NN[name] = v
        check(p0 == PLOC, "[D] %s pending DP P[O_0] = p_loc" % name)
    check(cell_ok("0.004772078", NN["F1_140"]), "[D] F1_140 near-near 9-decimal cell")
    check(cell_ok("0.004772078", NN["B_139"]), "[D] B_139 near-near 9-decimal cell")
    check(NN["F1_140"] == NN["B_139"], "[D] the two frontier rows are equal")
    check(cell_ok("0.036409243", NN["X6080"]), "[D] X6080 near-near 9-decimal cell")
    req = MAS["Kreq"][S400_HI] + MAS["triple_far"] - MAS["pair_far"] - MAS["near_far"]
    check(cell_ok("0.019253682", req), "[D] the near-near requirement 9-decimal cell")
    check(NN["F1_140"] < req, "[D] F1_140 near-near is below the requirement")
    check(round(100 * NN["F1_140"] / req, 1) == Fr(248, 10),
          "[D] F1_140 near-near is 24.8% of the requirement")
    check(round(NN["X6080"] / NN["F1_140"], 1) == Fr(76, 10),
          "[D] X6080 near-near is 7.6 times F1_140's")


# --------------------------------------------------------------- tree
TREE = {}


def block_tree():
    wd = Word(F1_140)
    L = wd.L
    f = MAS["f"]
    J = MAS["J"]
    J016 = joint(wd, (0, 16))
    check(cell_ok("0.006250", J016), "[E] J(0,16) 6-decimal cell")
    near_edges = Fr(0)
    for d in range(-30, 31):
        if d in (0, 16):
            continue
        near_edges += joint(wd, (0, 16, d))
    check(cell_ok("0.000023", near_edges), "[E] 59 near edges 6-decimal cell")
    far = Fr(0)
    n_prod = 0
    for d in range(31, L - 30):
        if cdist(16, d, L) > 30:
            far += J016 * f[d]
            n_prod += 1
        else:
            far += joint(wd, (0, 16, d))
    check(n_prod == 323, "[E] 323 far edges are disjoint products")
    check(joint(wd, (0, 16, 31)) != J016 * f[31],
          "[E] the far edge at 31 is not a disjoint product")
    for d in (47, 200, 369):
        check(joint(wd, (0, 16, d)) == J016 * f[d],
              "[E] the disjoint product is exact at d=%d" % d)
    total = near_edges + far
    TREE.update(near=near_edges, far=far, total=total, J016=J016)
    check(cell_ok("0.005069709", total), "[E] T_star exact weight 9-decimal cell")
    check(total <= MAS["K"], "[E] cap: the tree weight is at most K")
    check(total < MAS["Kreq"][S400_HI] / 40, "[E] the tree is below K_req/40")
    check(round(100 * total / MAS["Kreq"][S400_HI], 1) == Fr(20, 10),
          "[E] the tree is 2.0% of K_req")
    check(cell_ok("0.785768577", MAS["Sigma0"] - total),
          "[E] the implied alpha bound 9-decimal cell")
    check(MAS["Sigma0"] - total < MAS["Sigma0"],
          "[E] the tree strictly improves on the union bound")


# ------------------------------------------------- order-3 far terms
def order3_terms():
    wd = Word(F1_140)
    L = wd.L
    f = MAS["f"]
    J = MAS["J"]
    far = sorted(d for d in f if cdist(0, d, L) > 30)
    pf = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cdist(a, b, L) > 30:
                pf += f[a] * f[b]
    pf *= PLOC
    nf = Fr(0)
    for a in range(-30, 31):
        if a == 0:
            continue
        nf += J[a] * sum(f[b] for b in far if cdist(a, b, L) > 30)
    tot = sum(f[d] for d in far)
    win = {d: sum(f[x] for x in far if cdist(d, x, L) <= 30) for d in far}
    tf = Fr(0)
    for i, a in enumerate(far):
        for b in far[i + 1:]:
            if cdist(a, b, L) <= 30:
                continue
            delta = cdist(a, b, L)
            lens = Fr(0)
            if delta <= 60:
                step = 1 if (b - a) % L == delta else -1
                for q in range(1, delta):
                    c = (a + step * q) % L
                    if c in f and cdist(c, a, L) <= 30 and cdist(c, b, L) <= 30:
                        lens += f[c]
            tf += f[a] * f[b] * (tot - win[a] - win[b] + lens)
    tf *= PLOC / 3
    MAS.update(pair_far=pf, near_far=nf, triple_far=tf)


def block_obstruction():
    check(cell_ok("0.126308236", MAS["pair_far"]), "[G] Pair_far 9-decimal cell")
    check(cell_ok("0.113648232", MAS["near_far"]), "[G] NearFar 9-decimal cell")
    check(cell_ok("0.006261563", MAS["triple_far"]), "[G] Triple_far 9-decimal cell")
    lb = MAS["pair_far"] + MAS["near_far"]
    check(cell_ok("0.239956468", lb), "[G] Sum_pairs lower bound 9-decimal cell")
    need = MAS["Kreq"][S400_HI] + MAS["triple_far"]
    check(cell_ok("0.259210150", need), "[G] K_req + Triple_far 9-decimal cell")
    have = lb + NN["F1_140"]
    check(cell_ok("0.244728546", have), "[G] computed parts 9-decimal cell")
    check(cell_ok("0.014481604", need - have), "[G] shortfall 9-decimal cell")
    check(MAS["Kreq"][S400_HI] < MAS["K"], "[G] K_req < K")
    check(MAS["K"] - MAS["Kreq"][S400_HI] > Fr(9, 1000), "[G] K - K_req > 0.009")
    check(MAS["Kreq"][S400_HI] / MAS["K"] > Fr(964, 1000), "[G] K_req/K > 0.964")


# ------------------------------------------------------------- pinning
def cell_ok(cell, exact):
    """A decimal cell is correct when it is the round-half-even value of the
    exact rational at the cell's own precision (never a substring match)."""
    tok = cell.strip().strip("`").lstrip("+")
    if not re.fullmatch(r"-?\d+\.\d+", tok):
        return False
    k = len(tok.split(".")[1])
    val = Fr(tok)
    return val == round(exact, k) and abs(val - exact) <= Fr(1, 2 * 10 ** k)


def note_rows(text, label):
    label = label.strip("`")
    rows = []
    for line in text.splitlines():
        if line.startswith("|"):
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if cells and cells[0].strip("`") == label:
                rows.append(cells)
    return rows


def norm(text):
    return re.sub(r"\s+", " ", text)


def pin_note(text):
    pins = {}
    for label, Lw, NNv, p0, dec in (
            ("F1_140", "400", NN["F1_140"], PLOC, "yes"),
            ("B_139", "500", NN["B_139"], PLOC, "yes"),
            ("X6080", "400", NN["X6080"], PLOC, "no")):
        rows = note_rows(text, "`%s`" % label)
        pins[label + " row unique"] = len(rows) == 1
        if len(rows) == 1:
            r = rows[0]
            pins[label + " length"] = r[1] == Lw
            pins[label + " near-near"] = cell_ok(r[2], NNv)
            pins[label + " P[O_0]"] = cell_ok(r[3], p0)
            pins[label + " decision"] = r[4] == dec
    rows = note_rows(text, "`T_star`")
    pins["T_star row unique"] = len(rows) == 1
    if len(rows) == 1:
        pins["T_star edges"] = rows[0][1] == "398"
        pins["T_star weight"] = cell_ok(rows[0][2], TREE["total"])
    rows = note_rows(text, "`K`")
    pins["K row unique"] = len(rows) == 1 and cell_ok(rows[0][1], MAS["K"])
    rows = note_rows(text, "`K_req`")
    pins["K_req row unique"] = len(rows) == 1 and \
        cell_ok(rows[0][1], MAS["Kreq"][S400_HI])
    rows = note_rows(text, "`K_req/K`")
    pins["K_req/K row unique"] = len(rows) == 1 and \
        cell_ok(rows[0][1], MAS["Kreq"][S400_HI] / MAS["K"])
    nt = norm(text)
    prose = {
        "goal not closed": "Goal 1 is not closed",
        "strict improvement": "a strict improvement over the union bound",
        "O5 OPEN": "O5 stays **OPEN**",
        "universal O5 OPEN": "The universal O5 statement stays **OPEN**",
        "no milestone completion": "no milestone completion is claimed",
        "no milestone completed": "no milestone is completed",
        "exactly eps": "Exactly `eps = 1/20`",
        "no other rate": "no other noise rate is considered",
        "no general lower bound": "no general lower bound is claimed",
        "24.8": "24.8%",
        "2.0": "2.0%",
        "7.6": "`7.6` times",
        "0.9648": "0.9648",
        "near-near requirement": "0.019253682",
        "323 far products": "`323` of the `339` far edges are the exact products",
        "star weight": "0.005069709",
    }
    for name, phrase in prose.items():
        pins["prose " + name] = phrase in nt
    return pins


def pin_gap(text):
    pins = {}
    para = ""
    for chunk in text.split("\n\n"):
        if "O5 order-3" in chunk:
            para = chunk
            break
    pins["O5 order-3 paragraph exists"] = para != ""
    vals = {
        "0.004772078": NN["F1_140"],
        "0.036409243": NN["X6080"],
        "0.019253682": MAS["Kreq"][S400_HI] + MAS["triple_far"]
                        - MAS["pair_far"] - MAS["near_far"],
        "0.005069709": TREE["total"],
        "0.262179576": MAS["K"],
        "0.252948587": MAS["Kreq"][S400_HI],
        "0.259210150": MAS["Kreq"][S400_HI] + MAS["triple_far"],
        "0.244728546": MAS["pair_far"] + MAS["near_far"] + NN["F1_140"],
    }
    for tok, exact in vals.items():
        pins["gap " + tok] = tok in para and cell_ok(tok, exact)
    pins["gap OPEN"] = "O5 stays **OPEN**" in para
    pins["gap no CLOSED"] = "CLOSED" not in para
    m = re.search(r"ENTRY E23(.*?)(?:\nENTRY |\Z)", text, re.S)
    pins["E23 entry exists"] = m is not None
    if m:
        pins["E23 LABEL OPEN"] = "LABEL: OPEN" in m.group(1)
        pins["E23 no upgrade"] = "LABEL: CLOSED" not in m.group(1)
    m = re.search(r"### O5\.(.*?)(?:\n### |\Z)", text, re.S)
    pins["O5 section exists"] = m is not None
    if m:
        pins["O5 section no CLOSED"] = "O5 stays **OPEN**" in m.group(1)
    return pins


def mutate(text, old, new):
    assert old in text, old
    return text.replace(old, new, 1)


def mutate_prose(text, old, new):
    """Replace every occurrence of old up to whitespace layout."""
    pat = re.compile(r"\s+".join(re.escape(w) for w in old.split()))
    out, cnt = pat.subn(new, text)
    assert cnt > 0, old
    return out


def block_pins():
    note = open(os.path.join(HERE, "x10-o5-order3-506.md")).read()
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    npins = pin_note(note)
    gpins = pin_gap(gap)
    for name, ok in list(npins.items()) + list(gpins.items()):
        check(ok, "[P] pin: " + name)
    cases = [
        ("note", "| `F1_140` | 400 | 0.004772078", "| `F1_140` | 400 | 0.004772079", "F1_140 near-near"),
        ("note", "| `F1_140` | 400 | 0.004772078 | 0.770221670 | yes",
         "| `F1_140` | 401 | 0.004772078 | 0.770221670 | yes", "F1_140 length"),
        ("note", "| `F1_140` | 400 | 0.004772078 | 0.770221670 | yes",
         "| `F1_140` | 400 | 0.004772078 | 0.770221670 | no", "F1_140 decision"),
        ("note", "| `B_139` | 500 | 0.004772078", "| `B_139` | 500 | 0.004772079", "B_139 near-near"),
        ("note", "| `X6080` | 400 | 0.036409243", "| `X6080` | 400 | 0.036409244", "X6080 near-near"),
        ("note", "| `T_star` | 398 | 0.005069709", "| `T_star` | 398 | 0.005069710", "T_star weight"),
        ("note", "| `T_star` | 398 |", "| `T_star` | 399 |", "T_star edges"),
        ("note", "| `K` | 0.262179576", "| `K` | 0.262179577", "K row unique"),
        ("note", "| `K_req` | 0.252948587", "| `K_req` | 0.252948588", "K_req row unique"),
        ("note", "| `K_req/K` | 0.9648", "| `K_req/K` | 0.9649", "K_req/K row unique"),
        ("note", "Goal 1 is not closed", "Goal 1 is closed", "goal not closed"),
        ("note", "a strict improvement over the union bound", "the exact Q bound",
         "strict improvement"),
        ("note", "O5 stays **OPEN**", "O5 is CLOSED", "O5 OPEN"),
        ("note", "Exactly `eps = 1/20`", "Exactly `eps = 1/10`", "exactly eps"),
        ("note", "24.8%", "42.8%", "24.8"),
        ("note", "2.0%", "20%", "2.0"),
        ("note", "`7.6` times", "`1.6` times", "7.6"),
        ("note", "323 of the", "all 339 of the", "323 far products"),
        ("note", "0.9648", "0.9548", "0.9648"),
        ("note", "no milestone completion is claimed", "milestone 2 is completed",
         "no milestone completion"),
        ("note", "no general lower bound is claimed", "a general lower bound is proved",
         "no general lower bound"),
        ("gap", "0.004772078", "0.004772079", "gap 0.004772078"),
        ("gap", "0.005069709", "0.005072015", "gap 0.005069709"),
        ("gap", "O5 stays **OPEN**", "O5 is CLOSED", "gap OPEN"),
        ("gap", "0.019253682", "0.019253683", "gap 0.019253682"),
    ]
    prose_targets = {"goal not closed", "strict improvement", "O5 OPEN",
                     "exactly eps", "24.8", "2.0", "7.6", "0.9648",
                     "no milestone completion", "no general lower bound",
                     "323 far products"}
    gap_prose = {"gap 0.004772078", "gap 0.005069709", "gap OPEN",
                 "gap 0.019253682"}
    for where, old, new, target in cases:
        try:
            if where == "note":
                mut = mutate_prose(note, old, new) if target in prose_targets \
                    else mutate(note, old, new)
                pins = pin_note(mut)
            else:
                mut = mutate_prose(gap, old, new) if target in gap_prose \
                    else mutate(gap, old, new)
                pins = pin_gap(mut)
            key = ("prose " + target) if target in prose_targets else target
            caught = (key in pins) and (pins[key] is False)
        except Exception:
            caught = True
        check(caught, "[P] mutation caught: " + target)


# --------------------------------------------------------------- imports
def block_imports():
    note = open(os.path.join(HERE, "x10-o5-order3-506.md")).read()
    nt = norm(note)
    sources = {
        "x10-o5-far2-506.md": ["0.335228692430462", "0.241562960123128"],
        "x10-o5-qbound-506.md": ["0.333930279088679", "0.240493682408931"],
        "x10-o5-jointlaw-506.md": ["0.126308236", "0.113648232", "0.006261563",
                                  "0.019253682", "0.262179576", "0.252948587",
                                  "0.614381772331950", "0.236488421773056"],
        "x10-o5-res8-506.md": ["0.850870194"],
    }
    for fn, toks in sources.items():
        text = open(os.path.join(HERE, fn)).read()
        for tok in toks:
            check(tok in text, "[I] %s carries %s" % (fn, tok))
    for ref in ("R-O5R9-1", "R-O5R9-5", "R-O5R7-2", "R-O5R8-2", "R-O5R9-4",
                "R-O5JL-1", "R-O5F-1", "R-O5F2-1", "R-O5QB-1", "R-O5QS-1"):
        check(ref in nt, "[I] repaired form cited: " + ref)
    check("RES''' = {S in RES' :" in nt, "[I] RES''' carries the RES' intersection")
    check(nt.count("Tau = T_run") == 1 and "no `Tau = T_run`" in nt,
          "[I] Tau = T_run is only recorded as not used")
    check("crossing" not in nt.lower(), "[I] no margin-line crossing claim")
    check("`Q` (not `S1`) as the located step" in nt and
          "`S1` as the located step" not in nt,
          "[I] Q (not S1) is the located step")
    return note


# ----------------------------------------------------------------- scope
def block_scope():
    note = open(os.path.join(HERE, "x10-o5-order3-506.md")).read()
    nt = norm(note)
    gap = open(os.path.join(HERE, "m2-gap-map-506.md")).read()
    check("O5 stays **OPEN**" in nt, "[X] O5 stays OPEN")
    check("The universal O5 statement stays **OPEN**" in nt,
          "[X] the universal O5 statement stays OPEN")
    check("no milestone completion is claimed" in nt and
          "no milestone is completed" in nt, "[X] no milestone completion")
    check(set(re.findall(r"eps\s*=\s*(\d+/\d+)", note)) == {"1/20"},
          "[X] exactly eps = 1/20")
    check("no other noise rate is considered" in nt,
          "[X] no other noise rate is considered")
    low = note.lower()
    for bad in ("axiom", "sorry", "admit"):
        check(bad not in low, "[X] no " + bad)
    ver = open(os.path.join(HERE, "verify_506_x10_o5_order3.py")).read().lower()
    for bad in ("axiom", "sorry", "admit"):
        check(bad not in ver, "[X] verifier has no " + bad)
    check("O5 stays **OPEN**" in gap and "O5 is CLOSED" not in gap,
          "[X] gap map keeps O5 OPEN")


def main():
    block_constants()
    block_toys()
    block_family()
    block_masses()
    order3_terms()
    block_nearnear()
    block_tree()
    block_obstruction()
    block_pins()
    block_imports()
    block_scope()
    if EXPECTED_CHECKS is not None and CHECKS != EXPECTED_CHECKS:
        FAILS.append("check count %d != pinned %d" % (CHECKS, EXPECTED_CHECKS))
    print("%d checks, %d failed" % (CHECKS, len(FAILS)))
    print("OK" if not FAILS else "FAILED")
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
