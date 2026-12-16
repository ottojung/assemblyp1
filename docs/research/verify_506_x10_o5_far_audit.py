#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-far-506.md (written from the
definitions for the audit; no code is shared with the packet's verifier).

Scope: #506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L,
L >= 400.  The audited claims are the k = 76 blocker decomposition, Lemma
3.1 and Bworst16, the certified range with the exact P_0 by CRT, the
K0 = 414 obstruction, the scope, and the packet's 705 checks.

Blocks:
  [1] the family, the rotated truth Z, the periodic-block equality, types
  [2] near law f, J by a run-length DP derived here; reflection; far class
      values; p_loc; f_0
  [3] the Aho-Corasick automaton of the 16 anchor windows
  [4] the trace formula on toy models (exhaustive enumeration)
  [5] the period decomposition checked by a direct full-length product
  [6] exact P_0(k), 25 <= k <= 146, by CRT over my own prime prefix
  [7] the bound profile, class sums, Bmax_ub(76) decomposition, Bworst16
  [8] Psi*(k), the union condition, the exact minimal u for every k, the
      A < ln 2 stop, the K0 = 414 obstruction and its monotonicity
  [9] note and gap-map text

Standard library plus numpy float64 modular matmuls whose exactness is
argued (208 * p^2 < 2^53) and validated against Python integers.  Threads
pinned to 1.  No randomness.  Floats printed are display only.
"""
import os as _os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    _os.environ[_v] = "1"

import sys
from collections import Counter, deque
from fractions import Fraction as F

import numpy as np

CHECKS = 0
FAILED = []


def ck(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILED.append(msg)
        print("[FAIL]", msg)


def show(x, digits=9):
    return ("%." + str(digits) + "f") % float(x)


# ---------------------------------------------------------------- [1] family
print("== [1] the family S_k, its rotation Z, period blocks and letter types")


def family(k):
    base = ("A" * 15 + "C") * k
    return base[:7] + "G" + base[8:]


def rotated(S):
    """Z[v] = S[(p+v) mod L] where p is the position of the least
    multiplicity-one letter (Definition 2.1's c)."""
    cnt = Counter(S)
    singles = [a for a in "ACGT" if cnt.get(a, 0) == 1]
    c = min(singles)
    p = S.index(c)
    L = len(S)
    return [S[(p + v) % L] for v in range(L)], c, p


def signed_in(d, mod):
    """signed representative of d modulo mod in [-mod//2, mod//2)"""
    d %= mod
    if d > mod // 2:
        d -= mod
    elif d == mod // 2 and mod % 2 == 0:
        d -= mod
    return d


S25 = family(25)
L25 = len(S25)
Z25, C25, P25 = rotated(S25)
ck((C25, P25) == ("G", 7), "[1] c* = G at p = 7")
for k in (25, 26, 76, 146):
    S = family(k)
    Z, c, p = rotated(S)
    ck(len(S) == 16 * k and c == "G" and p == 7,
       "[1] k=%d: L = 16k, c* = G at 7" % k)
    # periodic blocks: [16b, 16b+15], b = 1..k-1, equals [16, 31]
    ok = True
    for b in range(1, k):
        for j in range(16):
            if Z[16 * b + j] != Z[16 + j]:
                ok = False
    ck(ok, "[1] k=%d: every block [16b,16b+15], b>=1, equals [16,31]" % k)
    # letter types in S coordinates: G iff q = 7, C iff q = 15 mod 16
    okT = all(
        (S[q] == "G" and q == 7)
        or (S[q] == "C" and q != 7 and q % 16 == 15)
        or (S[q] == "A" and q != 7 and q % 16 != 15)
        for q in range(len(S)))
    ck(okT, "[1] k=%d: S[q] is G/ C/ A exactly by q = 7 / q = 15 mod 16" % k)
# the exact period string of Z on [16, 31]
ck("".join(Z25[16:32]) == "A" * 8 + "C" + "A" * 7,
   "[1] Z[16..31] = A^8 C A^7 (the note displays A^9 C A^6)")

# ------------------------------------------------------------- [2] near law
print("== [2] near law by an independent run-length DP")


def hit(S, sigma):
    """P[hit at origin sigma] for one read: a run of 16 observed letters
    matching Z[w-sigma] ending at v in [sigma, sigma+15]."""
    Z, c, p = rotated(S)
    L = len(Z)
    sigma %= L
    st = {(0, 0): F(1)}
    for v in range(sigma - 15, sigma + 16):
        ref = Z[(v - sigma) % L]
        t = Z[v % L]
        w = F(19, 20) if t == ref else F(1, 60)
        new = {}
        for (run, flag), pr in st.items():
            r2 = min(16, run + 1)
            f2 = 1 if (flag or (r2 == 16 and v >= sigma)) else 0
            key = (r2, f2)
            new[key] = new.get(key, F(0)) + pr * w
            if w != 1:
                key0 = (0, flag)
                new[key0] = new.get(key0, F(0)) + pr * (1 - w)
        st = new
    return sum(pr for (run, flag), pr in st.items() if flag)


def joint(S, sigmas):
    """P[hit at every origin in sigmas] by the same run DP, one run per
    origin, on the integer interval covering every window."""
    Z, c, p = rotated(S)
    L = len(Z)
    base = sigmas[0]
    reps = []
    for s in sigmas:
        reps.append(base + (((s - base + L // 2) % L) - L // 2))
    m = len(reps)
    lo, hi = min(reps) - 15, max(reps) + 15
    st = {((0,) * m, (0,) * m): F(1)}
    for v in range(lo, hi + 1):
        t = Z[v % L]
        needs = [Z[(v - s) % L] for s in reps]
        new = {}
        for (runs, flags), pr in st.items():
            for y in "ACGT":
                w = F(19, 20) if y == t else F(1, 60)
                nr = list(runs)
                nf = list(flags)
                for i in range(m):
                    if y == needs[i]:
                        nr[i] = min(16, runs[i] + 1)
                        if nr[i] == 16 and reps[i] <= v <= reps[i] + 15:
                            nf[i] = 1
                    else:
                        nr[i] = 0
                key = (tuple(nr), tuple(nf))
                new[key] = new.get(key, F(0)) + pr * w
        st = new
    return sum(pr for (runs, flags), pr in st.items() if all(flags))


ploc = hit(S25, 0)
ck(ploc == F(2019089894973348173767, 2621440000000000000000),
   "[2] p_loc equals the imported fraction exactly")
f_near = {t: hit(S25, t) for t in range(1, 31)}
J_near = {t: joint(S25, (0, t)) for t in range(1, 31)}
for t in range(1, 31):
    ck(J_near[t] <= f_near[t], "[2] J(0,%d) <= f(%d)" % (t, t))
    ck(hit(S25, L25 - t) == f_near[t],
       "[2] reflection f(%d) = f(L-%d)" % (t, t))
    ck(joint(S25, (0, L25 - t)) == J_near[t],
       "[2] reflection J(0,%d) = J(0,L-%d)" % (t, t))
S26 = family(26)
for t in (1, 2, 8, 15, 16, 29, 30):
    ck(hit(S26, t) == hit(S25, t), "[2] f(%d) k-independent at k=26" % t)
    ck(joint(S26, (0, t)) == J_near[t], "[2] J(0,%d) k-independent at k=26" % t)
fe = {e: hit(S25, 16 + e) for e in range(16)}
f0 = fe[0]
ck(F(13512, 10 ** 6) < f0 < F(13513, 10 ** 6), "[2] f_0 = f(16) = 0.013512...")
for e in range(16):
    ck(hit(S25, 48 + e) == fe[e],
       "[2] far class value f(16+e) = f(48+e), e=%d" % e)
    ck(hit(S26, 48 + e) == fe[e],
       "[2] far class value e=%d k-independent at k=26" % e)

# --------------------------------------------------------- [3] AC automaton
print("== [3] Aho-Corasick automaton of the 16 anchor windows")
ALPHA = "ACGT"


def ac(patterns):
    go = [{}]
    fail = [0]
    out = [0]
    for idx, pat in enumerate(patterns):
        a = 0
        for ch in pat:
            if ch not in go[a]:
                go[a][ch] = len(go)
                go.append({})
                fail.append(0)
                out.append(0)
            a = go[a][ch]
        out[a] |= 1 << idx
    q = deque()
    for ch, b in go[0].items():
        fail[b] = 0
        q.append(b)
    while q:
        a = q.popleft()
        out[a] |= out[fail[a]]
        for ch, b in go[a].items():
            x = fail[a]
            while x and ch not in go[x]:
                x = fail[x]
            fail[b] = go[x].get(ch, 0)
            q.append(b)
    tr = [[0] * 4 for _ in go]
    for a in range(len(go)):
        for ci, ch in enumerate(ALPHA):
            x = a
            while x and ch not in go[x]:
                x = fail[x]
            tr[a][ci] = go[x].get(ch, 0)
    return tr, out


W = ["".join(Z25[(-j + i) % L25] for i in range(16)) for j in range(16)]
ck(len(set(W)) == 16, "[3] the 16 anchor windows are pairwise distinct")
TR, OUT = ac(W)
NS = len(TR)
ck(NS == 208, "[3] the automaton has 208 states (with root)")
outs = [a for a in range(NS) if OUT[a]]
ck(len(outs) == 16 and all(OUT[a] & (OUT[a] - 1) == 0 for a in outs),
   "[3] exactly 16 output states, each a single pattern")

# ---------------------------------------------------- [4] trace on toys
print("== [4] trace formula on toy models (exhaustive enumeration)")


def toy(truth, w, alphabet):
    L = len(truth)
    pats = ["".join(truth[(-j + i) % L] for i in range(w))
            for j in range(w)]
    tr, out = ac(pats)
    nst = len(tr)
    m = len(alphabet)

    def prod(d):
        M = [[0] * nst for _ in range(nst)]
        for i in range(nst):
            M[i][i] = 1
        for t in range(L):
            if d is None:
                allow = -1
            else:
                jj = (d - t + w - 1) % L
                allow = jj if jj < w else -2
            new = [[0] * nst for _ in range(nst)]
            for a in range(nst):
                for ci, ch in enumerate(alphabet):
                    b = tr[a][ci]
                    ob = out[b]
                    if ob and (allow < 0 or ob != (1 << allow)):
                        continue
                    wt = (m - 1) if ch == truth[t] else 1
                    for i in range(nst):
                        if M[i][a]:
                            new[i][b] += M[i][a] * wt
            M = new
        return sum(M[i][i] for i in range(nst))

    Wt = prod(None)
    exact = [F(0)] * L
    import itertools
    for obs in itertools.product(alphabet, repeat=L):
        pr = F(1)
        for i in range(L):
            pr *= F(m - 1, m) if obs[i] == truth[i] else F(1, m)
        origins = set()
        for tt in range(L):
            for j, pat in enumerate(pats):
                if all(obs[(tt + i) % L] == pat[i] for i in range(w)):
                    origins.add((tt + j) % L)
        if len(origins) == 1:
            exact[next(iter(origins))] += pr
    return all(F(prod(d) - Wt, m ** L) == exact[d] for d in range(L))


ck(toy("AACACC", 2, "AC"), "[4] toy w=2 L=6 binary: (T_d-W)/4^L = P_d for all d")
ck(toy("AAACAACAC", 3, "AC"), "[4] toy w=3 L=9 binary: (T_d-W)/4^L = P_d for all d")
ck(toy("ACGTAC", 2, "ACG"), "[4] toy w=2 L=6 ternary: (T_d-W)/9^L = P_d for all d")

# ------------------------------------------- [5] period decomposition check
print("== [5] period decomposition T_0 = trace(B_spec Q^{k-1}), W = trace(B_no Q^{k-1})")


def modmul(A, B, p):
    """float64 modular matmul; exact because every partial sum is an
    integer < 208 * p^2 < 2^53 for p <= 6.5e6."""
    C = A @ B
    return np.mod(C, p)


def mat_np(entries):
    M = np.zeros((NS, NS), dtype=np.int64)
    for (a, b), v in entries.items():
        M[a, b] += v
    return M


N_M = {}
for letter in ALPHA:
    ent = {}
    for a in range(NS):
        for ci, ch in enumerate(ALPHA):
            b = TR[a][ci]
            if OUT[b] == 0:
                ent[(a, b)] = ent.get((a, b), 0) + (57 if ch == letter else 1)
    N_M[letter] = mat_np(ent)
S_M = []
for t in range(16):
    bit = 1 << (15 - t)
    ent = {}
    for a in range(NS):
        for ci, ch in enumerate(ALPHA):
            b = TR[a][ci]
            if OUT[b] == 0 or OUT[b] == bit:
                ent[(a, b)] = ent.get((a, b), 0) + (57 if ch == Z25[t] else 1)
    S_M.append(mat_np(ent))
# every factor has row sums <= 60 (a priori bound)
rowsums_ok = all(int(M.sum(axis=1).max()) <= 60
                 for M in list(N_M.values()) + S_M)
ck(rowsums_ok, "[5] every factor matrix has row sums <= 60")


def matprod_mod(mats, p):
    M = np.eye(NS, dtype=np.float64)
    for A in mats:
        M = modmul(M, A.astype(np.float64) % p, p)
    return M


def full_product_mod(k, p):
    Z, c, pp = rotated(family(k))
    L = 16 * k
    M = np.eye(NS, dtype=np.float64)
    for t in range(L):
        A = S_M[t] if t < 16 else N_M[Z[t]]
        M = modmul(M, A.astype(np.float64) % p, p)
    return M


def full_product_mod_no(k, p):
    Z, c, pp = rotated(family(k))
    L = 16 * k
    M = np.eye(NS, dtype=np.float64)
    for t in range(L):
        M = modmul(M, N_M[Z[t]].astype(np.float64) % p, p)
    return M


P_TEST = 6499991


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


ck(is_prime(P_TEST), "[5] the test modulus %d is prime" % P_TEST)
for k in (2, 3, 5, 8, 25):
    p = P_TEST
    Bs = matprod_mod(S_M, p)
    Bn = matprod_mod([N_M[Z25[t]] for t in range(16)], p)
    Q = matprod_mod([N_M[Z25[t]] for t in range(16, 32)], p)
    Qp = np.eye(NS, dtype=np.float64)
    for _ in range(k - 1):
        Qp = modmul(Qp, Q, p)
    tr_direct = int(np.sum(np.diag(full_product_mod(k, p)))) % p
    tr_dec = int(np.sum(np.diag(modmul(Bs, Qp, p)))) % p
    ck(tr_direct == tr_dec,
       "[5] k=%d: direct full product trace = trace(B_spec Q^{k-1}) mod p" % k)
    tr_no = int(np.sum(np.diag(modmul(Bn, Qp, p)))) % p
    tr_no_direct = int(np.sum(np.diag(full_product_mod_no(k, p)))) % p
    ck(tr_no == tr_no_direct,
       "[5] k=%d: W = trace(B_no Q^{k-1}) mod p" % k)

# --------------------------------------------- [6] exact P_0 by my own CRT
print("== [6] exact P_0(k), 25 <= k <= 146, CRT over my own prime prefix")
KMAX = 146
BOUND_BITS = (208 * 60 ** (16 * KMAX)).bit_length()
PRIMES = []
_prod = 1
_cand = 6500000
while _prod.bit_length() <= BOUND_BITS:
    if is_prime(_cand):
        PRIMES.append(_cand)
        _prod *= _cand
    _cand -= 1
ck(_prod > 208 * 60 ** (16 * KMAX), "[6] prime product exceeds the a priori bound")
ck(all(p * p * 208 < 2 ** 53 for p in PRIMES),
   "[6] every modulus satisfies 208 p^2 < 2^53")
ck(all(is_prime(p) for p in PRIMES[:50]) and is_prime(PRIMES[-1]),
   "[6] moduli are prime")
print("   %d primes, %d bits (bound %d bits)"
      % (len(PRIMES), _prod.bit_length(), BOUND_BITS))

# exactness of the float64 modular matmul on deterministic integer data
for sz, pp in ((7, 6499987), (16, 4321), (208, 101)):
    A = np.array([[(i * 37 + j * 101 + 5) % pp for j in range(sz)]
                  for i in range(sz)], dtype=np.float64)
    B = np.array([[(i * 53 + j * 17 + 3) % pp for j in range(sz)]
                  for i in range(sz)], dtype=np.float64)
    C = modmul(A, B, pp)
    okm = all(int(C[i, j]) == sum(int(A[i, t]) * int(B[t, j])
                                  for t in range(sz)) % pp
              for i in range(sz) for j in range(sz))
    ck(okm, "[6] float64 modmatmul exact vs Python ints, size %d mod %d"
       % (sz, pp))

MAIN_KS = list(range(25, 147))
RES = {k: [] for k in MAIN_KS}
NEEDED_M = max(MAIN_KS) - 1
t0 = __import__("time").time()
for p in PRIMES:
    pf = float(p)
    Bs = matprod_mod(S_M, p)
    Bn = matprod_mod([N_M[Z25[t]] for t in range(16)], p)
    Q = matprod_mod([N_M[Z25[t]] for t in range(16, 32)], p)
    Dm = np.mod(Bs - Bn, p)
    Dm64 = Dm.astype(np.int64)
    cur = np.eye(NS, dtype=np.float64)
    for m in range(1, NEEDED_M + 1):
        cur = modmul(cur, Q, p)
        if m + 1 in RES:
            cur64 = cur.astype(np.int64)
            tr = int(np.sum(Dm64 * cur64.T, dtype=np.int64)) % p
            RES[m + 1].append(tr)
print("   modular pass done in %.1fs" % (__import__("time").time() - t0))
CRT_P0 = {}
for k in MAIN_KS:
    bound = 208 * 60 ** (16 * k)
    x, M = 0, 1
    for r, p in zip(RES[k], PRIMES):
        if M > bound:
            break
        x += M * (((r - x) * pow(M % p, -1, p)) % p)
        M *= p
    ck(M > bound, "[6] k=%d: reconstruction modulus exceeds 208*60^{16k}" % k)
    ck(0 <= x <= bound, "[6] k=%d: D_k in the a priori range" % k)
    CRT_P0[k] = F(x, 60 ** (16 * k))
# cross-checks against the note's displays (brackets, exact rationals)
for k, lo, hi in ((25, F(548783, 10 ** 6), F(548784, 10 ** 6)),
                  (76, F(267536, 10 ** 6), F(267537, 10 ** 6)),
                  (100, F(190787, 10 ** 6), F(190788, 10 ** 6)),
                  (126, F(132276, 10 ** 6), F(132277, 10 ** 6)),
                  (132, F(121555, 10 ** 6), F(121556, 10 ** 6)),
                  (133, F(119855, 10 ** 6), F(119856, 10 ** 6)),
                  (140, F(108600, 10 ** 6), F(108601, 10 ** 6)),
                  (141, F(107081, 10 ** 6), F(107082, 10 ** 6)),
                  (146, F(99798, 10 ** 6), F(99799, 10 ** 6))):
    ck(lo <= CRT_P0[k] < hi, "[6] P_0(%d) = %s (note bracket)" % (k, show(CRT_P0[k])))

# ------------------------------------- [7] bound profile and Bworst16
print("== [7] bound profile, class sums, Bmax_ub(76) decomposition, Bworst16")


def srep(d, L):
    d %= L
    return d - L if d > L // 2 else d


def chain_lengths(k):
    """chain_len(d) = #{t in 1..M : 32t is far from 0 and from d}, M =
    (L-31)//32, counted by prefix sums over the forbidden near arcs."""
    L = 16 * k
    M = (L - 31) // 32
    diff = [0] * (L + 1)
    for t in range(1, M + 1):
        a = (32 * t - 30) % L          # d with (32t - d) mod L in [0, 30]
        if a + 60 < L:
            diff[a] += 1
            diff[a + 61] -= 1
        else:
            diff[a] += 1
            diff[L] -= 1
            diff[0] += 1
            diff[(a + 61) % L] -= 1
    out = []
    cur = 0
    for d in range(L):
        cur += diff[d]
        out.append(M - cur)
    return out


def chain_direct(d, k):
    L = 16 * k
    c = 0
    for t in range(1, (L - 31) // 32 + 1):
        u = 32 * t
        if min(u, L - u) >= 31 and min((u - d) % L, L - (u - d) % L) >= 31:
            c += 1
    return c


for k in (25, 76, 146):
    cl = chain_lengths(k)
    ck(all(cl[d] == chain_direct(d, k) for d in range(16 * k)),
       "[7] k=%d: chain_len by prefix sums equals the direct definition" % k)

NEAR_B = {t: min(f_near[t] - J_near[t], F(1, 60)) for t in range(1, 31)}
FE = {e: fe[e] * (1 - ploc) for e in range(16)}


def profile(k):
    L = 16 * k
    bnd = [F(0)] * L
    for t in range(1, 31):
        bnd[t] = NEAR_B[t]
        bnd[L - t] = NEAR_B[t]
    cl = chain_lengths(k)
    M = (L - 31) // 32
    P1 = [(1 - f0) ** c for c in range(M + 1)]
    for d in range(31, L - 30):
        bnd[d] = FE[d % 16] * P1[cl[d]]
    return bnd


PROF = {k: profile(k) for k in MAIN_KS}


def class_sums(bnd):
    cs = [F(0)] * 16
    for d in range(1, len(bnd)):
        cs[d % 16] += bnd[d]
    return cs


def worst16(k):
    L = 16 * k
    bnd = PROF[k]
    cs = class_sums(bnd)
    tot = sum(bnd[1:])
    BC = tot - cs[0]
    best, arg = BC, ("C", None)
    S = family(k)
    for q in range(L):
        r = srep(q - 7, L)
        if abs(r) < 16 or q == 7:
            continue
        if S[q] == "C":
            val = BC
        else:
            e = (q - 15) % 16
            dG = (q - 7) % L
            val = cs[e] + bnd[dG]
        if val > best:
            best, arg = val, (S[q], r)
    return best, arg, BC, tot, cs


W16 = {}
for k in MAIN_KS:
    W16[k] = worst16(k)
ck(F(7145, 10 ** 6) < W16[76][0] < F(7146, 10 ** 6),
   "[7] Bworst16(76) = 0.007145644...")
ck(W16[76][1][0] == "A" and W16[76][1][1] == 16,
   "[7] the worst counter at k=76 is an A-counter r=16")
ck(F(5774, 10 ** 6) < W16[76][2] < F(5775, 10 ** 6),
   "[7] B_C(76) = Bmax_ub - classsum_0 = 0.005774164... < Bworst16(76)")
ck(F(7640, 10 ** 6) < W16[100][0] < F(7641, 10 ** 6),
   "[7] Bworst16(100) = 0.007640583...")
ck(F(7947, 10 ** 6) < W16[132][0] < F(7948, 10 ** 6),
   "[7] Bworst16(132) = 0.007947348...")

# the k = 76 decomposition of the old r = 0 bound
b76 = PROF[76]
L76 = 16 * 76
near76 = sum(b76[d] for d in range(1, L76) if min(d, L76 - d) < 31)
far = [F(0)] * 16
for d in range(1, L76):
    if min(d, L76 - d) >= 31:
        far[d % 16] += b76[d]
tot76 = sum(b76[1:])
ck(near76 + sum(far) == tot76, "[7] Bmax_ub(76) = near + far class sums exactly")
ck(F(6273, 10 ** 6) < near76 < F(6274, 10 ** 6),
   "[7] near part of Bmax_ub(76) = 0.006273414...")
ck(F(139827, 10 ** 6) < far[0] < F(139828, 10 ** 6),
   "[7] far class-0 part of Bmax_ub(76) = 0.139827049...")
ck(F(3735, 10 ** 6) < far[8] < F(3736, 10 ** 6),
   "[7] far class-8 part of Bmax_ub(76) = 0.003735487...")
ck(F(1237, 10 ** 6) < sum(far) - far[0] - far[8] < F(1238, 10 ** 6),
   "[7] remaining 14 far classes of Bmax_ub(76) = 0.001237841...")
ck(F(145299, 10 ** 6) < W16[76][4][0] < F(145300, 10 ** 6),
   "[7] class-0 total (near + far) of Bmax_ub(76) = 0.145299627...")
ck(F(151073, 10 ** 6) < tot76 < F(151074, 10 ** 6),
   "[7] Bmax_ub(76) = 0.151073791...")
ck(F(181138, 10 ** 6) < W16[132][3] < F(181139, 10 ** 6),
   "[7] Bmax_ub(132) = 0.181138328...")
ck(20 < tot76 / W16[76][0] < 22, "[7] Bmax_ub(76)/Bworst16(76) is about 21")
# the descriptive counts of Section 2
mult0 = [d for d in range(1, L76) if min(d, L76 - d) >= 31 and d % 16 == 0]
ck(len(mult0) == 76 - 3, "[7] far class-0 has k-3 = 73 multiples of 16 at k=76")
print("   far class-0: %d terms, mean %.6f, min %.6f, max %.6f"
      % (len(mult0), float(far[0] / len(mult0)),
         float(min(b76[d] for d in mult0)), float(max(b76[d] for d in mult0))))

# brute-force worst counter at k = 25, 26 (exact sums over bad sets)
for k in (25, 26):
    L = 16 * k
    S = family(k)
    best = F(-1)
    for q in range(L):
        r = srep(q - 7, L)
        if abs(r) < 16:
            continue
        bad = [d for d in range(1, L) if S[(q - d) % L] != S[q]]
        val = sum(PROF[k][d] for d in bad)
        if val > best:
            best = val
    ck(best == W16[k][0],
       "[7] k=%d: brute-force max over |r|>=16 equals the type formula" % k)

# bad-set identities at k = 76, 146
for k in (76, 146):
    L = 16 * k
    S = family(k)
    ok = True
    ng = 0
    for q in range(L):
        r = srep(q - 7, L)
        if abs(r) < 16:
            continue
        bad = {d for d in range(1, L) if S[(q - d) % L] != S[q]}
        if S[q] == "C":
            form = {d for d in range(1, L) if d % 16 != 0}
        elif S[q] == "A":
            e = (q - 15) % 16
            form = {d for d in range(1, L) if d % 16 == e} | {(q - 7) % L}
        else:
            ng += 1
            continue
        if bad != form:
            ok = False
    ck(ok, "[7] k=%d: bad-set type formulas exact at every |r|>=16 counter" % k)
    ck(ng == 0, "[7] k=%d: no G-counter with |r|>=16 (only r=0)" % k)

# ------------------------------------------------ [8] Psi* and the union
print("== [8] Psi*(k), the union condition and the exact minimal u")


def atanh_b(x, n):
    """rigorous [lo, hi] for 2 atanh(x) = 2 sum x^(2i+1)/(2i+1), 0 < x < 1"""
    s = F(0)
    xp = x
    for i in range(n):
        s += xp / (2 * i + 1)
        xp *= x * x
    return 2 * s, 2 * (s + xp / ((2 * n + 1) * (1 - x * x)))


def ln2_b(n=70):
    return atanh_b(F(1, 3), n)


def ln_b(x, n=70):
    x = F(x)
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo, hi = atanh_b((y - 1) / (y + 1), n)
    l2lo, l2hi = ln2_b(n)
    if m >= 0:
        return lo + m * l2lo, hi + m * l2hi
    return lo + m * l2hi, hi + m * l2lo


LN2_L, LN2_U = ln2_b()
ck(LN2_L < LN2_U and LN2_U - LN2_L < F(1, 10 ** 20), "[8] ln 2 bracket is tight")
_alt = atanh_b(F(1, 5), 70)[0] + atanh_b(F(1, 7), 70)[0]
ck(LN2_L < _alt < LN2_U, "[8] ln 2 = 2 atanh(1/5) + 2 atanh(1/7) agrees")
LN_L_L = {}
LN_L_U = {}
for k in MAIN_KS:
    lo, hi = ln_b(16 * k)
    LN_L_L[k] = lo
    LN_L_U[k] = hi
    ck(hi - lo < F(1, 10 ** 20), "[8] ln(%d) bracket is tight" % (16 * k))


def holds(k, u, psi):
    L = 16 * k
    return 2 * L * (u + 2) * psi * psi >= LN_L_U[k] + (u + 3) * LN2_U


def fails(k, u, psi):
    L = 16 * k
    return 2 * L * (u + 2) * psi * psi < LN_L_L[k] + (u + 3) * LN2_L


PSI = {}
for k in MAIN_KS:
    PSI[k] = CRT_P0[k] - W16[k][0] - F(1, 10)
ck(all(PSI[k] > 0 for k in range(25, 141)), "[8] Psi*(k) > 0 for 25 <= k <= 140")
ck(all(PSI[k] < 0 for k in range(141, 147)), "[8] Psi*(k) < 0 for 141 <= k <= 146")
ck(F(160390, 10 ** 6) < PSI[76] < F(160391, 10 ** 6),
   "[8] Psi*(76) = 0.160390676...")
ck(F(13608, 10 ** 6) < PSI[132] < F(13609, 10 ** 6),
   "[8] Psi*(132) = 0.013608157...")
ck(F(11872, 10 ** 6) < PSI[133] < F(11873, 10 ** 6),
   "[8] Psi*(133) = 0.011872815...")
ck(F(624, 10 ** 6) < PSI[140] < F(625, 10 ** 6),
   "[8] Psi*(140) = 0.000624607...")
ck(F(-928, 10 ** 6) < PSI[141] < F(-927, 10 ** 6),
   "[8] Psi*(141) = -0.000927659...")
ck(F(-8189, 10 ** 6) < PSI[146] < F(-8188, 10 ** 6),
   "[8] Psi*(146) = -0.008188192...")

# exact minimal u for every evaluated k, with two-sided brackets
THRESH = {}
for k in MAIN_KS:
    psi = PSI[k]
    if psi <= 0:
        THRESH[k] = None
        continue
    u = 0
    while u < 400 and not holds(k, u, psi):
        u += 1
    THRESH[k] = u
    if u == 400:
        continue
    if u > 0:
        ck(fails(k, u - 1, psi),
           "[8] k=%d: union fails at u=%d (one below the threshold)" % (k, u - 1))
    ck(holds(k, u, psi), "[8] k=%d: union holds at u=%d" % (k, u))
    ck(2 * 16 * k * psi * psi > LN2_U,
       "[8] k=%d: A > ln 2, so the threshold is exact" % k)
for k in range(25, 127):
    ck(THRESH[k] is not None and THRESH[k] <= 3,
       "[8] k=%d: threshold <= 3 (so every u >= 3 works)" % k)
EXPECTED = {127: 5, 128: 6, 129: 9, 130: 14, 131: 27, 132: 92}
for k, thr in EXPECTED.items():
    ck(THRESH[k] == thr, "[8] k=%d: exact threshold u = %d" % (k, thr))
for k in range(133, 141):
    A = 2 * 16 * k * PSI[k] * PSI[k]
    ck(PSI[k] > 0 and A < LN2_L,
       "[8] k=%d: Psi* > 0 but A < ln 2 (nothing certified)" % k)
    ck(LN_L_L[k] + 3 * LN2_L - 2 * A > 0,
       "[8] k=%d: ln L + 3 ln 2 - 2A > 0, so no u certifies" % k)
print("   thresholds: " + ", ".join(
    "k=%d:%s" % (k, THRESH[k]) for k in range(110, 147)
    if THRESH[k] is not None and THRESH[k] > 0))

# the located-mass obstruction at K0 = 414
m414 = (16 * 414 - 31) // 32
ck(m414 == 206, "[8] m(414) = 206")


def locmass(m):
    return (1 - f0) ** m + m * f0 * (1 - ploc) * (1 - f0) ** (m - 1)


ck(locmass(m414) < F(1, 10), "[8] the located-mass bound at k=414 is < 1/10")
ck(locmass(205) >= F(1, 10), "[8] the located-mass bound at k=413 is >= 1/10")
ck((1 - f0) < F(74, 75), "[8] (1-f0) < 74/75")
ck(m414 > 74, "[8] m(414) > 74")
ck(locmass(m414 + 1) < locmass(m414),
   "[8] the located-mass bound is decreasing at m = 206")
# hence decreasing for every m >= 206
ck((m414 + 1) * (1 - f0) < m414,
   "[8] (m+1)(1-f0) < m at m = 206, so the ratio stays < 1 for all m >= 206")

# every displayed decimal of the note that I can recompute (tolerance 1e-9)
print("== [8b] the note's displayed constants")


def disp(x, text, tol=1e-9):
    ck(abs(float(x) - float(text)) <= tol,
       "[8b] display %s (exact %s)" % (text, show(x, 12)))


disp(W16[76][3], "0.151073791")
disp(near76, "0.006273414")
disp(far[0], "0.139827049")
disp(far[8], "0.003735487")
disp(W16[76][0], "0.007145644")
disp(W16[100][0], "0.007640583")
disp(W16[132][0], "0.007947348")
disp(W16[132][3], "0.181138328")
disp(CRT_P0[76], "0.267536320")
disp(CRT_P0[100], "0.190787844")
disp(CRT_P0[126], "0.132276485")
disp(CRT_P0[132], "0.121555506")
disp(CRT_P0[133], "0.119855131")
disp(CRT_P0[140], "0.108600198")
disp(CRT_P0[141], "0.107081049")
disp(CRT_P0[146], "0.099798176")
disp(PSI[76], "0.160390676")
disp(PSI[100], "0.083147261")
disp(PSI[126], "0.024361664")
disp(PSI[132], "0.013608157")
disp(PSI[133], "0.011872815")
disp(PSI[140], "0.000624607")
disp(PSI[141], "-0.000927659")
disp(PSI[146], "-0.008188192")
for k in (76, 100, 126, 132, 133, 140, 141, 146):
    print("   k=%3d  P_0 = %.12f  Bworst16 = %.12f  Psi* = %+.12f"
          % (k, float(CRT_P0[k]), float(W16[k][0]), float(PSI[k])))
disp(W16[126][0], "0.007914821")
disp(W16[133][0], "0.007982316")
disp(W16[140][0], "0.007975591")
disp(W16[141][0], "0.008008707")
disp(W16[146][0], "0.007986368")
Psi_lb76 = CRT_P0[76] - W16[76][3] - F(1, 10)
disp(Psi_lb76, "0.016462528")
disp(2 * 16 * 76 * Psi_lb76 * Psi_lb76, "0.659108", 1e-6)
disp(2 * 16 * 133 * PSI[133] * PSI[133], "0.5999", 1e-4)
ck(92 <= round(100 * far[0] / tot76) <= 93,
   "[8b] far class-0 is 92.6%% of Bmax_ub(76)")
ck(96 <= round(100 * W16[76][4][0] / tot76) <= 97,
   "[8b] class-0 total is 96.2%% of Bmax_ub(76)")

# ------------------------------------------------------ [9] note and map
print("== [9] note and gap-map text (mechanical)")
AUDIT_QUOTE = ("AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: "
               "**PASS with repairs** R-O5F-1--R-O5F-4 (applied on this review branch); "
               "the blocker decomposition, the counter-type grouping, the extended "
               "certified range with the exact `P_0` trace, the `K0 = 414` obstruction "
               "and the scope pass after the repairs, and the universal O5 statement "
               "stays **OPEN**.>>")
try:
    note = open("docs/research/x10-o5-far-506.md").read()
    flat = " ".join(note.split())
    ck("O5 stays **OPEN**" in note, "[9] far note keeps O5 OPEN")
    ck("unknown" in note, "[9] far note labels the 133..413 margin unknown")
    ck("0.001237841" in flat, "[9] R-O5F-1: the remaining far class sum is repaired")
    ck("there are `k-3` of them" in flat,
       "[9] R-O5F-1: the far class-0 count is repaired")
    ck("1, 1, 1, 2, 3, 3" in flat, "[9] R-O5F-2: the exact thresholds are stated")
    ck("not proved for the family on `133 <= k <= 413`" in flat,
       "[9] R-O5F-3: the gate scope is narrowed")
    ck("Cor. 4.2" in flat and "Corollary 4.2" in flat,
       "[9] R-O5F-4: the K0 = 414 statement cites Corollary 4.2")
except FileNotFoundError:
    ck(False, "[9] far note exists")
try:
    gap = open("docs/research/m2-gap-map-506.md").read()
    ck("x10-o5-far-506.md" in gap, "[9] gap map cites the far note")
    ck("### O5. `X10'` slice `(P-sound)` at `B = L` (E23)" in gap
       and "ENTRY E23\nNODE: X10' slice (P-sound) at B=L\nLABEL: OPEN" in gap,
       "[9] gap-map O5 entry is still labelled OPEN")
    ck(AUDIT_QUOTE.split("AUDIT-STATUS: ", 1)[1] in gap.replace("\n", " ")
       or AUDIT_QUOTE in gap,
       "[9] my AUDIT-STATUS quote is present in the gap map")
except FileNotFoundError:
    ck(False, "[9] gap map exists")
try:
    review = open("docs/research/x10-o5-far-506-review.md").read()
    ck(AUDIT_QUOTE.split("AUDIT-STATUS: ", 1)[1] in review.replace("\n", " ")
       or AUDIT_QUOTE in review,
       "[9] my AUDIT-STATUS quote is present verbatim in the review")
except FileNotFoundError:
    ck(False, "[9] review note exists")

print("== SUMMARY: %d checks, %d failed" % (CHECKS, len(FAILED)))
for msg in FAILED:
    print("   FAILED:", msg)
sys.exit(1 if FAILED else 0)
