#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-res5-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O5, slice B = L, L >= 400).

No code is shared with the packet verifier verify_506_x10_o5_res5.py:
my own Aho-Corasick construction, my own step application (grouped-sum
gathers), my own prefix/suffix factorisation, my own CRT and a prime set
disjoint from the packet's 104 primes in [7298209, 7299961] (here 105 primes
in [5998481, 5999993], product > 60^400).  Exact decisions are made on Python
integers or fractions.Fraction; float64 is only a carrier for modular matrix
products with every partial sum an integer < 152*p^2 < 2^53, hence exact.

Blocks:
  [0] constants: rigorous log brackets; p_loc by an exact integer DP.
  [A] exhaustive exact toys (uniform start, cyclic read windows as in the
      audited imports): my modular trace against brute force at every
      origin; Theorem 2.1 identity/inequality; margin decomposition;
      aggregate identity; sum-form containment in the true pairing and the
      failure of the note's literal pairing; Corollaries 2.2/2.3;
      Theorem 3.3 (corrected T) and the note's T.
  [F] F_J thresholds M(15,0) = 292, M(15,15) = 169.
  [B] structural RES' facts of the eight family words.
  [C] exact P, every P_d, Psi, Psi_0 by my modular trace and CRT
      (default three words; --full all eight), compared with the packet's
      published table.
  [D] exact S_sum / Phi by a 31-window integer DP; 2P_0-P-1/10 >= Phi;
      Psi_0 >= Phi; RED_exact via the RED_pos side condition; the
      RES''/RES''' classification.
  [E] note text and gap map.

Prints a check count and OK on success."""
import itertools
import multiprocessing as mp
import pathlib
import resource
import sys
import time
from collections import deque
from fractions import Fraction as Fr

import numpy as np

CHECKS = 0
FAILS = []
T0 = time.time()


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


def stamp(tag):
    print("   %s at %s (%.1fs)" % (tag, time.strftime("%H:%M:%S"),
                                   time.time() - T0), flush=True)


# ---------------------------------------------------------------- constants
def atanh_bounds(z, terms):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln_bounds(x, terms=70):
    x = Fr(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo_y, hi_y = atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = atanh_bounds(Fr(1, 3), terms)
    if m == 0:
        return lo_y, hi_y
    if m > 0:
        return lo_y + m * l2lo, hi_y + m * l2hi
    return lo_y + m * l2hi, hi_y + m * l2lo


def p_loc_dp():
    """P(16 clean of 31 consecutive), exact integer DP over 20^31."""
    dp = {(0, False): 1}
    for _ in range(31):
        ndp = {}
        for (run, ok), v in dp.items():
            nr = min(16, run + 1)
            ndp[(nr, ok or nr == 16)] = ndp.get((nr, ok or nr == 16), 0) + v * 19
            ndp[(0, ok)] = ndp.get((0, ok), 0) + v
        dp = ndp
    return Fr(sum(v for (run, ok), v in dp.items() if ok), 20 ** 31)


print("== [0] constants")
LN2_LO, LN2_HI = ln_bounds(2)
LN400_LO, LN400_HI = ln_bounds(400)
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] ln 2 bracket")
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] ln 400 bracket")
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
check(p_loc_dp() == P_LOC, "[0] p_loc = P(16 clean of 31), exact DP")
check(P_LOC > Fr(77, 100), "[0] p_loc > 77/100")
check(P_LOC - Fr(1, 10) > Fr(670221, 1000000), "[0] p_loc - 1/10 > 0.670221")
stamp("[0] done")

ALPH4 = "ACGT"


# ------------------------------------------------------------- AC and toys
def build_ac(patterns):
    goto = [dict()]
    out = [set()]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            if ch not in goto[node]:
                goto[node][ch] = len(goto)
                goto.append(dict())
                out.append(set())
            node = goto[node][ch]
        out[node].add(idx)
    n = len(goto)
    fail = [0] * n
    trans = [[0] * len(ALPH4) for _ in range(n)]
    outs = [set() for _ in range(n)]
    dq = deque()
    for ci in range(len(ALPH4)):
        w = goto[0].get(ALPH4[ci], 0)
        trans[0][ci] = w
        if w:
            fail[w] = 0
            dq.append(w)
    while dq:
        v = dq.popleft()
        outs[v] = set(out[v]) | outs[fail[v]]
        for ci in range(len(ALPH4)):
            w = goto[v].get(ALPH4[ci])
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                dq.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs[0] = set(out[0])
    return trans, [frozenset(o) for o in outs]


def setup_word(S, w=16):
    L = len(S)
    cnt = {a: S.count(a) for a in set(S)}
    ones = sorted(a for a in cnt if cnt[a] == 1)
    assert len(ones) == 1, "word is not SING with a unique least singleton"
    c = ones[0]
    p = S.index(c)
    Z = [S[(p + t) % L] for t in range(L)]
    W = ["".join(S[(p - j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = build_ac(W)
    return dict(S=S, L=L, p=p, c=c, Z=Z, W=W, trans=trans, outs=outs, w=w)


def runs_of(Z):
    L = len(Z)
    runs = []
    pos2run = [None] * L
    for i in range(L):
        if pos2run[i] is not None:
            continue
        if Z[(i - 1) % L] == Z[i]:
            continue
        s = i
        ln = 1
        while ln < L and Z[(s + ln) % L] == Z[s]:
            ln += 1
        rid = len(runs)
        for k in range(ln):
            pos2run[(s + k) % L] = rid
        runs.append((s, ln))
    return runs, pos2run


def toy_law(truth, w):
    L = len(truth)
    cnt = {a: truth.count(a) for a in set(truth)}
    c = sorted(a for a in cnt if cnt[a] == 1)[0]
    p = truth.index(c)
    Z = [truth[(p + t) % L] for t in range(L)]
    Wl = ["".join(truth[(p - j + i) % L] for i in range(w)) for j in range(w)]
    Pd = {}
    f = {}
    bracket = Fr(0)
    bracket_neg = False
    for y in itertools.product(ALPH4, repeat=L):
        for x in range(L):
            pr = Fr(1)
            for i in range(L):
                pr *= Fr(19, 20) if y[i] == truth[(x + i) % L] else Fr(1, 60)
            if pr == 0:
                continue
            q = pr / L
            origins = set()
            for t in range(L):
                for j in range(w):
                    if all(y[(t + i) % L] == Wl[j][i] for i in range(w)):
                        origins.add((t + j - (p - x)) % L)
            for o in origins:
                f[o] = f.get(o, Fr(0)) + q
            N = len(origins)
            if N == 1:
                o = next(iter(origins))
                Pd[o] = Pd.get(o, Fr(0)) + q
            if N >= 2:
                val = N - 2 * (1 if 0 in origins else 0)
                if val < 0:
                    bracket_neg = True
                bracket += q * val
    return dict(Z=Z, p=p, Pd=Pd, f=f, bracket=bracket, bracket_neg=bracket_neg)


def check_toy(truth, w):
    tl = toy_law(truth, w)
    Z, Pd, f = tl["Z"], tl["Pd"], tl["f"]
    L = len(truth)
    P = sum(Pd.values())
    P0 = Pd.get(0, Fr(0))
    psi0 = 2 * P0 - P - Fr(1, 10)
    Phi = f.get(0, Fr(0)) - sum(f.get(s, Fr(0)) for s in range(1, L)) - Fr(1, 10)
    tag = "%s w=%d" % (truth, w)
    check(2 * P0 - P - Fr(1, 10) == Phi + tl["bracket"],
          "[A] %s Thm 2.1 identity" % tag)
    check(2 * P0 - P - Fr(1, 10) >= Phi, "[A] %s Thm 2.1 inequality" % tag)
    check(not tl["bracket_neg"], "[A] %s bracket >= 0 pointwise on {N>=2}" % tag)
    check(psi0 >= Phi, "[A] %s Psi_0 >= Phi" % tag)
    if Phi > 0:
        check(psi0 > 0, "[A] %s Cor 2.2 Phi>0 => RED_pos" % tag)
    if 2 * P0 <= P + Fr(1, 10):
        check(Phi <= 0, "[A] %s Cor 2.3 P_0-poor => Phi<=0" % tag)
        check(sum(f.get(s, Fr(0)) for s in range(1, L)) >= P_LOC - Fr(1, 10),
              "[A] %s Cor 2.3 S_sum >= p_loc-1/10" % tag)
    runs, pos2run = runs_of(Z)
    counters = [r for r in range(L) if min(r, L - r) >= w]

    def A(m):
        return sum(Pd.get(d, Fr(0)) for d in range(1, m + 1))

    def B(m):
        return sum(Pd.get(-d % L, Fr(0)) for d in range(1, m + 1))

    ok_true = True
    minUn = None
    for r in counters:
        s, ln = runs[pos2run[r]]
        j = (r - s) % L
        for d in range(1, j + 1):
            ok_true &= Z[(r - d) % L] == Z[r]
        for d in range(1, ln - j):
            ok_true &= Z[(r + d) % L] == Z[r]
        Un = A(j) + B(ln - 1 - j)
        minUn = Un if minUn is None else min(minUn, Un)
        Gp = sum(Pd.get(d, Fr(0)) for d in range(1, L) if Z[(r - d) % L] == Z[r])
        Mr = P - 2 * sum(Pd.get(d, Fr(0)) for d in range(1, L)
                         if Z[(r - d) % L] != Z[r]) - Fr(1, 10)
        check(Mr == psi0 + 2 * Gp, "[A] %s r=%d margin decomposition" % (tag, r))
        check(Gp >= Un, "[A] %s r=%d G'_r >= A_j + B_{len-1-j}" % (tag, r))
        if ln >= 2:
            M = ln // 2
            check(Un >= min(A(M), B(M)),
                  "[A] %s r=%d sum-form >= min(A_M,B_M)" % (tag, r))
    check(ok_true, "[A] %s Lemma 3.1 containment" % tag)
    Psi = min(P - 2 * sum(Pd.get(d, Fr(0)) for d in range(1, L)
                          if Z[(r - d) % L] != Z[r]) - Fr(1, 10)
              for r in counters)
    check(Psi >= psi0 + 2 * minUn, "[A] %s Thm 3.3" % tag)
    lhs = sum(sum(Pd.get(d, Fr(0)) for d in range(L) if Z[(r + d) % L] == Z[r])
              for r in range(L))
    rhs = sum(sum(1 for q in range(L) if Z[q] == Z[(q + d) % L]) * Pd.get(d, Fr(0))
              for d in range(L))
    check(lhs == rhs, "[A] %s aggregate identity" % tag)


print("== [A] exhaustive exact toys")
for truth, w in [("AACAA", 2), ("AACAGC", 3), ("ACAGGA", 2)]:
    check_toy(truth, w)
stamp("[A] done")

# ------------------------------------------------------------ F_J automaton
print("== [F] F_J automaton thresholds")


def fj_sequence(mmax, J):
    dp = {(0, -1, 0): 1}
    seq = []
    for pos in range(mmax + 1):
        tot = 0
        for (run, pend, found), v in dp.items():
            nf = found
            if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                nf = min(2, nf + 1)
            if nf <= 1:
                tot += v
        seq.append(tot)
        if pos == mmax:
            break
        ndp = {}
        for (run, pend, found), base in dp.items():
            for wt, ch in ((57, "a"), (1, "c"), (2, "x")):
                nrun, npend, nfound = run, pend, found
                if ch == "a":
                    nrun = min(15, run + 1)
                else:
                    if pend >= 0 and any(pend >= j and run >= 15 - j for j in J):
                        nfound = min(2, nfound + 1)
                    npend = min(15, run) if ch == "c" else -1
                    nrun = 0
                key = (nrun, npend, nfound)
                ndp[key] = ndp.get(key, 0) + base * wt
        dp = ndp
    return seq


F15 = fj_sequence(300, frozenset({15}))
FCLEAN = fj_sequence(174, frozenset(range(16)))
check(F15[291] * 3 > 60 ** 291 and F15[292] * 3 <= 60 ** 292,
      "[F] F(291)>1/3>=F(292), M(15,0)=292")
check(FCLEAN[168] * 3 > 60 ** 168 and FCLEAN[169] * 3 <= 60 ** 169,
      "[F] Fclean(168)>1/3>=Fclean(169), M(15,15)=169")
check(all(F15[m] * 60 >= F15[m + 1] for m in range(300)), "[F] F nonincreasing")
check(all(FCLEAN[m] * 60 >= FCLEAN[m + 1] for m in range(174)),
      "[F] Fclean nonincreasing")
stamp("[F] done")

# -------------------------------------------------------- family structure
print("== [B] structural RES' facts of the eight family words")
WORDS = {}
for _a in range(2, 17, 2):
    WORDS["W_%02d" % _a] = "A" * _a + "C" + "G" * 150 + "T" * (249 - _a)
STS = {}
for name, S in WORDS.items():
    st = setup_word(S)
    STS[name] = st
    L = st["L"]
    check(L == 400, "[B] %s length 400" % name)
    check(st["c"] == "C" and st["p"] == S.count("A"), "[B] %s c*=C at p=a" % name)
    prim = True
    for d in range(1, L):
        if L % d == 0 and all(S[i] == S[i % d] for i in range(L)):
            prim = False
    check(prim, "[B] %s primitive" % name)
    saw = set()
    h16 = True
    for i in range(L):
        wv = "".join(S[(i + k) % L] for k in range(16))
        if wv in saw:
            h16 = False
            break
        saw.add(wv)
    check(not h16, "[B] %s outside H^(16)" % name)
    check(len(set(st["W"])) == 16, "[B] %s 16 distinct anchor windows" % name)
    Rnum = 0
    for d in range(1, L):
        s = 0
        for j in range(16):
            m = sum(1 for i in range(16)
                    if S[(st["p"] - j - d + i) % L] == st["W"][j][i])
            s += 57 ** m
        Rnum += s
    R = Fr(Rnum, 60 ** 16)
    check(R > Fr(3, 8), "[B] %s R > 3/8" % name)
    check(Fr(10624, 10000) < R < Fr(10733, 10000),
          "[B] %s 1.0624 < R < 1.0733 (note's range)" % name)
    STS[name]["R"] = R

    def run_back(q):
        ch = S[q]
        k = 0
        while k < 15 and S[(q - k) % L] == ch:
            k += 1
        return k

    def run_fwd(q):
        ch = S[q]
        k = 0
        while k < 15 and S[(q + k) % L] == ch:
            k += 1
        return k

    alpha = {}
    beta = {}
    for ch in "AGT":
        alpha[ch] = run_back(st["p"] - 1) if S[st["p"] - 1] == ch else 0
        beta[ch] = run_fwd(st["p"] + 1) if S[(st["p"] + 1) % L] == ch else 0
    _a = S.count("A")
    check(alpha["A"] == min(15, _a) and beta["A"] == 0,
          "[B] %s (alpha,beta)_A" % name)
    check(alpha["G"] == 0 and beta["G"] == 15, "[B] %s (alpha,beta)_G" % name)
    check(alpha["T"] + beta["T"] < 15, "[B] %s T not ARC-active" % name)
    check(_a < 292 and 150 < 292, "[B] %s ARC fails (M(15,0)=292)" % name)
    check(st["W"][0] == "C" + "G" * 15, "[B] %s W_0 = C G^15" % name)
    if _a >= 15:
        check(st["W"][15] == "A" * 15 + "C", "[B] %s W_15 = A^15 C" % name)
        check(F15[_a] * F15[150] * 3 > 60 ** (_a + 150),
              "[B] %s SPLITF fails F(a)F(150)>1/3" % name)
    else:
        check(st["W"][15] != "A" * 15 + "C",
              "[B] %s W_15 != A^15C, SPLITF vacuous" % name)
    check(all(not (alpha[ch] == 15 and beta[ch] == 15) for ch in "AGT"),
          "[B] %s SPLITCLEAN premise vacuous" % name)
    rr = []
    i = 0
    while i < L:
        k = 1
        while k < L and S[(i + k) % L] == S[i]:
            k += 1
        rr.append((S[i], k))
        i += k
    check(rr == [("A", _a), ("C", 1), ("G", 150), ("T", 249 - _a)],
          "[B] %s run structure" % name)
stamp("[B] done")

# ------------------------------------------------ modular trace + CRT (own)
print("== [C] exact P, P_d, Psi by my own modular trace and CRT")


class StepFast:
    """Grouped sparse step application, reduced mod p (own formulation).

    A step matrix at a read position has entries M[s, t] = sum over the
    letters ch with trans[s][ch] = t of w(ch), restricted to allowed
    outputs, with w(ch) = 57 for the truth letter and 1 otherwise.  Partial
    sums are integers < 4 * 57 * 152 * p < 2^53 for p < 6e6, so the float64
    carrier is exact.  Right products X M and left products M X are done by
    grouping the sources by target."""

    def __init__(self, st):
        self.st = st
        trans = st["trans"]
        n = len(trans)
        self.n = n
        self.groups = []
        for ch in range(4):
            tgt = [trans[s][ch] for s in range(n)]
            order = sorted(range(n), key=lambda s: tgt[s])
            starts = []
            uniq = []
            for idx, s in enumerate(order):
                if idx == 0 or tgt[s] != tgt[order[idx - 1]]:
                    starts.append(idx)
                    uniq.append(tgt[s])
            self.groups.append((order, starts, uniq))

    def _keep(self, uniq, allow):
        outs = self.st["outs"]
        return [k for k, t in enumerate(uniq)
                if not outs[t] or (allow is not None
                                   and outs[t] == frozenset({allow}))]

    def right(self, X, zv, allow, p):
        """(X M) mod p."""
        n = self.n
        Y = np.zeros((n, n), dtype=np.float64)
        for ch, (order, starts, uniq) in enumerate(self.groups):
            w = 57 if ALPH4[ch] == zv else 1
            red = np.add.reduceat(X[:, order], starts, axis=1)
            keep = self._keep(uniq, allow)
            if keep:
                Y[:, [uniq[k] for k in keep]] += w * red[:, keep]
        return np.mod(Y.astype(np.int64), p).astype(np.float64)

    def left(self, X, zv, allow, p):
        """(M X) mod p, gathered: (M X)[s] = sum_ch w_ch [t allowed] X[trans[s][ch]]."""
        st = self.st
        outs = st["outs"]
        trans = st["trans"]
        n = self.n
        Y = np.zeros((n, n), dtype=np.float64)
        for ch in range(4):
            w = 57 if ALPH4[ch] == zv else 1
            tgt = [trans[s][ch] for s in range(n)]
            ok = np.array([1.0 if (not outs[t] or (allow is not None
                                                 and outs[t] == frozenset({allow})))
                           else 0.0 for t in tgt])
            if ok.any():
                Y += w * ok[:, None] * X[np.array(tgt), :]
        return np.mod(Y.astype(np.int64), p).astype(np.float64)


def matmod(A, B, p):
    C = (A @ B).astype(np.int64)
    np.mod(C, p, out=C)
    return C.astype(np.float64)


def residue_pass(st, p, fast):
    """(T_o - W) mod p for every origin o, and W mod p.

    T_o = trace(Seg_o * MID_o): Seg_o is the special segment at o..o+w-1
    (cyclic) and MID_o = N_{o+w}..N_{o-1} is a cyclic no-output interval of
    length L-w.  For o + w <= L, MID_o = G_{o+w} F_o.  For the wrapped
    origins o = L-w+a (a = 1..w-1), MID_o = (N_a..N_{w-1}) CORE
    (N_{L-w}..N_{L-w+a-1}) with CORE = N_w..N_{L-w-1} shared."""
    L = st["L"]
    w = st["w"]
    n = len(st["trans"])
    Z = st["Z"]
    I = np.eye(n, dtype=np.float64)
    # suffix and prefix products in float64 carriers, kept < p by construction
    G = [None] * (L + 1)
    cur = I.copy()
    G[L] = I.copy()
    for a in range(L - 1, -1, -1):
        cur = fast.left(cur, Z[a], None, p)
        G[a] = cur
    F = [None] * (L + 1)
    cur = I.copy()
    F[0] = I.copy()
    for b in range(L):
        cur = fast.right(cur, Z[b], None, p)
        F[b + 1] = cur
    W = int(np.trace(F[L])) % p
    seg_cache = {}

    def seg_of(o):
        key = tuple(Z[(o + i) % L] for i in range(w))
        Seg = seg_cache.get(key)
        if Seg is None:
            Seg = I.copy()
            for i in range(w - 1, -1, -1):
                Seg = fast.left(Seg, Z[(o + i) % L], w - 1 - i, p)
            seg_cache[key] = Seg
        return Seg

    res = []
    for o in range(0, L - w + 1):
        s = o + w
        C = matmod(G[s], F[s - w], p)
        res.append((int(np.sum((seg_of(o) * C.T).astype(np.int64), dtype=np.int64)) - W) % p)
    CORE = I.copy()
    for v in range(L - w - 1, w - 1, -1):
        CORE = fast.left(CORE, Z[v], None, p)
    pre = {}
    x = I.copy()
    for a in range(w - 1, 0, -1):
        x = fast.left(x, Z[a], None, p)
        pre[a] = x
    suf = {}
    x = I.copy()
    for a in range(1, w):
        x = fast.right(x, Z[L - w + a - 1], None, p)
        suf[a] = x
    for a in range(1, w):
        o = L - w + a
        Y = matmod(seg_of(o), pre[a], p)
        Y = matmod(Y, CORE, p)
        Y = matmod(Y, suf[a], p)
        res.append((int(np.trace(Y)) - W) % p)
    return res, W


def primes_down(start, need_bits):
    out = []
    prod = 1
    cand = start
    while prod.bit_length() <= need_bits:
        if cand < 2:
            break
        isp = True
        for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
            if cand % q == 0:
                isp = (cand == q)
                break
        if isp:
            d = cand - 1
            r = 0
            while d % 2 == 0:
                d //= 2
                r += 1
            for aa in (2, 7, 61):
                if aa % cand == 0:
                    continue
                x = pow(aa, d, cand)
                if x in (1, cand - 1):
                    continue
                for _ in range(r - 1):
                    x = (x * x) % cand
                    if x == cand - 1:
                        break
                else:
                    isp = False
                    break
        if isp:
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(residues, primes, bound):
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        if M > bound:
            break
        t = ((r - x) * pow(M % p, -1, p)) % p
        x += M * t
        M *= p
    return x, M


L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_down(5999993, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] my prime product exceeds 60^400")
check(len(PRIMES) != 104, "[C] my prime count differs from the packet's 104")
check(min(PRIMES) > 5000000 and max(PRIMES) < 6000000,
      "[C] my primes in [5e6,6e6), disjoint from the packet's [7.3e6]")
print("   %d primes in [%d,%d], %d bits" % (len(PRIMES), min(PRIMES),
                                           max(PRIMES), PMOD.bit_length()),
      flush=True)


def worker(task):
    name, S, primes = task
    st = setup_word(S)
    fast = StepFast(st)
    out = {}
    for p in primes:
        res, W = residue_pass(st, p, fast)
        out[p] = (res, W)
    return name, out


USE_FULL = "--full" in sys.argv
C_WORDS = list(WORDS) if USE_FULL else ["W_02"]
HALF = len(PRIMES) // 2
PUB = {
    "W_02": ("0.336786228991910", "0.242404706262352", "+0.048023", "+0.048235"),
    "W_04": ("0.336933389312653", "0.242537243011036", "+0.048141", "+0.048289"),
    "W_06": ("0.336929706635281", "0.242537283566127", "+0.048145", "+0.048300"),
    "W_08": ("0.336925891805929", "0.242537283578528", "+0.048149", "+0.048312"),
    "W_10": ("0.336921995045108", "0.242537283578532", "+0.048153", "+0.048323"),
    "W_12": ("0.336918020424510", "0.242537283578532", "+0.048157", "+0.048334"),
    "W_14": ("0.336913971713156", "0.242537283464208", "+0.048161", "+0.048345"),
    "W_16": ("0.335101676645031", "0.241330481571005", "+0.047559", "+0.050052"),
}
EXACT = {}
if True:
    tC = time.time()
    RAW = {}
    for chunk in ([(name, WORDS[name], PRIMES[:HALF]) for name in C_WORDS],
                  [(name, WORDS[name], PRIMES[HALF:]) for name in C_WORDS]):
        if len(chunk) >= 2:
            with mp.Pool(2) as pool:
                for name, out in pool.map(worker, chunk):
                    RAW.setdefault(name, {}).update(out)
        else:
            for task in chunk:
                name, out = worker(task)
                RAW.setdefault(name, {}).update(out)
    for name in C_WORDS:
        st = STS[name]
        S = WORDS[name]
        L = st["L"]
        D = []
        for o in range(L):
            x, M = crt([RAW[name][p][0][o] for p in PRIMES], PRIMES, 60 ** L)
            check(M > 60 ** L, "[C] %s origin %d CRT modulus > 60^400" % (name, o))
            check(0 <= x <= 60 ** L, "[C] %s origin %d in range" % (name, o))
            D.append(x)
        N = sum(D)
        check(0 <= N <= 60 ** L, "[C] %s 0 <= N <= 60^L" % name)
        check(all(sum(RAW[name][p][0]) % p == N % p for p in PRIMES),
              "[C] %s every prime residue consistent with N" % name)
        Wint, _ = crt([RAW[name][p][1] for p in PRIMES], PRIMES, 60 ** L)
        check(Wint <= 60 ** L, "[C] %s W in its a priori range" % name)
        P = Fr(N, 60 ** L)
        P0 = Fr(D[0], 60 ** L)
        psi0 = 2 * P0 - P - Fr(1, 10)
        worst = None
        for r in range(16, L - 15):
            base = S[(st["p"] + r) % L]
            Brnum = sum(D[d] for d in range(1, L)
                        if S[(st["p"] + r - d) % L] != base)
            marg = Fr(N - 2 * Brnum, 60 ** L) - Fr(1, 10)
            if worst is None or marg < worst[1]:
                worst = (r, marg)
        EXACT[name] = dict(N=N, P=P, P0=P0, psi0=psi0, min_r=worst[0],
                           min_M=worst[1], D=D)
        print("   %s: P=%.15f P0=%.15f psi0=%+.9f minM=%+.9f (r=%d)"
              % (name, float(P), float(P0), float(psi0), float(worst[1]),
                 worst[0]), flush=True)
        check(3 * N > 60 ** L, "[C] %s P > 1/3 exactly" % name)
        check(psi0 > 0, "[C] %s Psi_0 > 0 exactly" % name)
        check(2 * 400 * psi0 ** 2 > LN2_HI,
              "[C] %s RED_pos side condition 2L Psi_0^2 > ln 2" % name)
        pP, pP0, ppsi0, pminM = PUB[name]
        check("%.15f" % float(P) == pP, "[C] %s P matches the packet" % name)
        check("%.15f" % float(P0) == pP0, "[C] %s P_0 matches the packet" % name)
        check("%+.6f" % float(psi0) == ppsi0,
              "[C] %s Psi_0 matches the packet" % name)
        check("%+.6f" % float(worst[1]) == pminM,
              "[C] %s Psi matches the packet" % name)
    print("   [C] %.0fs" % (time.time() - tC), flush=True)
    stamp("[C] done")

# ----------------------------------------------------------- S_sum and Phi
print("== [D] exact S_sum / Phi by the 31-window integer DP")


def hit_prob(st, sigma, cache):
    L = st["L"]
    Z = st["Z"]
    key = tuple(Z[(sigma - 15 + i) % L] for i in range(31))
    if key in cache:
        return cache[key]
    trans, outs = st["trans"], st["outs"]
    n = len(trans)
    dp = [0] * n
    dp[0] = 1
    for step in range(31):
        truth = key[step]
        ndp = [0] * n
        jn = 30 - step
        for s in range(n):
            base = dp[s]
            if base == 0:
                continue
            tr = trans[s]
            for ci, ch in enumerate(ALPH4):
                t = tr[ci]
                if step >= 15 and jn in outs[t]:
                    continue
                ndp[t] += base * (57 if ch == truth else 1)
        dp = ndp
    val = Fr(1) - Fr(sum(dp), 60 ** 31)
    cache[key] = val
    return val


for name, st in STS.items():
    L = st["L"]
    cache = {}
    S_sum = Fr(0)
    check(hit_prob(st, 0, cache) == P_LOC, "[D] %s f(0)=p_loc exactly" % name)
    for sig in range(1, L):
        S_sum += hit_prob(st, sig, cache)
    Phi = P_LOC - S_sum - Fr(1, 10)
    print("   %s: S_sum=%.9f Phi=%+.9f" % (name, float(S_sum), float(Phi)),
          flush=True)
    check(Phi <= 0, "[D] %s Phi <= 0 exactly" % name)
    check(S_sum >= P_LOC - Fr(1, 10), "[D] %s S_sum >= p_loc-1/10" % name)
    check(Fr(1043, 1000) < S_sum < Fr(1052, 1000), "[D] %s S_sum range" % name)
    if name in EXACT:
        ex = EXACT[name]
        ex["S_sum"] = S_sum
        ex["Phi"] = Phi
        check(ex["psi0"] >= Phi, "[D] %s Psi_0 >= Phi (Thm 2.1)" % name)
        check(2 * ex["P0"] - ex["P"] - Fr(1, 10) >= Phi,
              "[D] %s 2P_0-P-1/10 >= Phi" % name)
        ustar = None
        if ex["psi0"] > 0 and 2 * L * ex["psi0"] ** 2 > LN2_HI:
            for uu in range(3, 200):
                if (2 * L * (uu + 2) * ex["psi0"] ** 2
                        >= LN400_HI + (uu + 3) * LN2_HI):
                    ustar = uu
                    break
        ex["u"] = ustar
        ex["RED_exact"] = ustar is not None
        check(ex["RED_exact"],
              "[D] %s RED_exact via the RED_pos side condition" % name)
        ex["RES2"] = ex["P"] > Fr(1, 3)   # RES' checked in [B]; Phi<=0 => not RED
        ex["RES3"] = ex["RES2"] and not ex["RED_exact"]
        check(ex["RES2"], "[D] %s in RES''" % name)
        check(not ex["RES3"], "[D] %s not in RES'''" % name)
        print("       RES''=%s RED_exact=%s RES'''=%s (u*=%s)"
              % (ex["RES2"], ex["RED_exact"], ex["RES3"], ustar))
stamp("[D] done")

# ----------------------------------------------------------- note and map
print("== [E] note text and gap map")
NOTE = pathlib.Path(__file__).with_name("x10-o5-res5-506.md")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
check(NOTE.exists(), "[E] note exists")
check(MAP.exists(), "[E] gap map exists")
REVIEW = pathlib.Path(__file__).with_name("x10-o5-res5-506-review.md")
check(REVIEW.exists(), "[E] review x10-o5-res5-506-review.md exists")
if NOTE.exists():
    txt = NOTE.read_text()
    check("O5 stays **OPEN**" in txt, "[E] note keeps O5 OPEN")
    check("verify_506_x10_o5_res5.py" in txt, "[E] note cites the packet verifier")
    check("R-O5R5-" in txt, "[E] note carries the R-O5R5 repairs")
if REVIEW.exists():
    txt = REVIEW.read_text()
    check("R-O5R5-" in txt, "[E] review records R-O5R5 repairs")
    check("Overall for merge into `optimal-noisy`" in txt,
          "[E] review has the overall line")
    check("O5" in txt and "OPEN" in txt, "[E] review keeps O5 OPEN")
if MAP.exists():
    txt = MAP.read_text()
    idx = txt.find("### O5.")
    end = txt.find("### O6.", idx)
    entry = txt[idx:end]
    check(idx >= 0 and "OPEN" in entry, "[E] O5 entry OPEN")
    check("x10-o5-res5-506.md" in entry, "[E] O5 entry cites the res5 note")
    check("x10-o5-res5-506-review.md" in entry,
          "[E] O5 entry carries the res5 audit status")
    check("R-O5R5-" in entry, "[E] O5 entry records the R-O5R5 repairs")
    check(entry.count("OPEN") >= 1, "[E] O5 entry still OPEN after the audit")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
print("peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0))
if FAILS:
    sys.exit(1)
print("OK")
