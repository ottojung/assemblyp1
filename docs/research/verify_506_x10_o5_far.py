"""Exact verifier for x10-o5-far-506.md: pushing the certified range of the
periodic-defect family S_k past k = 75 at eps = 1/20 (#506 milestone 2,
gap-map leaf O5, slice B = L).

What is new here versus verify_506_x10_o5_trace.py:
  * P_0(k) exact by the same CRT cyclic trace, now for 25 <= k <= 146
    (614 primes < 6*10^6; a priori bound 0 <= D_k <= 208 * 60^{16k}).
  * The bad-shift bound is grouped by counter type for counters |r| >= 16
    (the counters |r| < 16 need no majority bound: rigidity, imported).
    The old uniform bound Bmax_ub(k) was the r = 0 bound (bad(0) = every
    d != 0); for |r| >= 16 the worst bound is ~20x smaller.  The type
    formulas are validated by exact set equality at k = 76, 146 and by
    brute-force exact sums at k = 25, 26.
  * Psi*(k) = P_0(k) - Bworst16(k) - 1/10 and the Hoeffding union condition
    with rigorous rational log brackets: certified range, exact u
    thresholds at the top, and the exact stop (A < ln 2 at 133..140,
    Psi* < 0 at 141..146 in the evaluated range).
  * Decomposition of the old Bmax_ub(76) into near / far class sums, and a
    recheck of the imported located-mass obstruction value at K0 = 414.

Threads pinned to 1 before importing numpy (deterministic, and the BLAS
path is slower at 208x208).  Exact-integer float64 matmuls only
(partial sums < 208 * (6*10^6)^2 < 2^53).  No randomness in any exact
decision.  Floats printed are display only.
"""
import os as _os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    _os.environ[_v] = "1"

import itertools
import sys
import time
from collections import deque
from fractions import Fraction as Fr

import numpy as np

CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------------------------ basics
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
    L = len(S)
    c, p = cstar(S)
    return [S[(p + v) % L] for v in range(L)], c, p


def truth_per(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]


def letter_per(k, q):
    if q == 7:
        return "G"
    return "C" if q % 16 == 15 else "A"


def hit_prob(S, sigma):
    Z, c, p = Ztruth(S)
    L = len(Z)
    st = {(0, 0): Fr(1)}
    for v in range(sigma - 15, sigma + 16):
        t = Z[v % L]
        need = Z[(v - sigma) % L]
        w = K(t, need)
        new = {}
        for (run, hf), pr in st.items():
            r2 = min(16, run + 1)
            h2 = hf or (1 if (r2 == 16 and v >= sigma) else 0)
            new[(r2, h2)] = new.get((r2, h2), Fr(0)) + pr * w
            if w != 1:
                new[(0, hf)] = new.get((0, hf), Fr(0)) + pr * (1 - w)
        st = new
    return sum(pr for (run, hf), pr in st.items() if hf)


def joint_prob(S, sigmas):
    Z, c, p = Ztruth(S)
    L = len(Z)
    base = sigmas[0]
    reps = []
    for s in sigmas:
        delta = ((s - base + L // 2) % L) - L // 2
        reps.append(base + delta)
    lo = min(reps) - 15
    hi = max(reps) + 15
    m = len(sigmas)
    st = {((0,) * m, (0,) * m): Fr(1)}
    for v in range(lo, hi + 1):
        t = Z[v % L]
        needs = [Z[(v - s) % L] for s in reps]
        new = {}
        for (runs, flags), pr in st.items():
            for obs in "ACGT":
                w = K(t, obs)
                nr = list(runs)
                nf = list(flags)
                for i, s in enumerate(reps):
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


# ------------------------------------------------------- rigorous logarithms
_LN_CACHE = {}


def _atanh_bounds(z, terms):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln2_bounds(terms=70):
    if ("ln2", terms) not in _LN_CACHE:
        _LN_CACHE[("ln2", terms)] = _atanh_bounds(Fr(1, 3), terms)
    return _LN_CACHE[("ln2", terms)]


def ln_bounds(x, terms=70):
    x = Fr(x)
    key = (x, terms)
    if key in _LN_CACHE:
        return _LN_CACHE[key]
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo_y, hi_y = _atanh_bounds((y - 1) / (y + 1), terms)
    l2lo, l2hi = ln2_bounds(terms)
    if m == 0:
        out = (lo_y, hi_y)
    elif m > 0:
        out = (lo_y + m * l2lo, hi_y + m * l2hi)
    else:
        out = (lo_y + m * l2hi, hi_y + m * l2lo)
    _LN_CACHE[key] = out
    return out


LN2 = ln2_bounds()
check(LN2[0] < LN2[1], "[0] ln 2 bracket nonempty")
check(LN2[1] - LN2[0] < Fr(1, 10 ** 20), "[0] ln 2 bracket width < 1e-20")

S25 = truth_per(25)
L25 = len(S25)
Z25, _c, _p = Ztruth(S25)
ploc = hit_prob(S25, 0)
check(ploc == Fr(2019089894973348173767, 2621440000000000000000),
      "[0] p_loc equals the imported fraction")

# ------------------------------------------------------------- [A] near law
print("== [A] near joints: cyclic computation and reflection symmetry")
near_signed = list(range(-30, 0)) + list(range(1, 31))
J_signed = {t: joint_prob(S25, (0, t % L25)) for t in near_signed}
f_signed = {t: hit_prob(S25, t % L25) for t in near_signed}
fe = {e: hit_prob(S25, 16 + e) for e in range(16)}
f0 = fe[0]
for t in near_signed:
    check(J_signed[t] <= f_signed[t], "[A] J(0,%d) <= f(%d)" % (t, t))
for s in range(1, 31):
    check(J_signed[s] == J_signed[-s],
          "[A] reflection J(0,%d) = J(0,L-%d) exact" % (s, s))
    check(f_signed[s] == f_signed[-s],
          "[A] reflection f(%d) = f(L-%d) exact" % (s, s))
    check(joint_prob(S25, (0, s)) == J_signed[s],
          "[A] joint_prob cyclic at s=%d" % s)
S26 = truth_per(26)
for t in (1, 8, 16, 30, -1, -8, -16, -30):
    check(joint_prob(S26, (0, t % len(S26))) == J_signed[t],
          "[A] near joint k-independent at t=%d" % t)
for s in (40, 100, 200):
    check(joint_prob(S25, (0, s)) == ploc * hit_prob(S25, s),
          "[A] far factorisation at s=%d" % s)
check(Fr(13512, 10 ** 6) < f0 < Fr(13513, 10 ** 6) + Fr(1, 10 ** 9),
      "[A] f(16) = 0.013512...")

# ---------------------------------------------------------- [B] AC automaton
print("== [B] Aho-Corasick automaton of the 16 anchor windows")
LETTERS = "ACGT"


def build_ac(patterns, alphabet):
    nxt = [{}]
    fail = [0]
    out = [0]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            if ch not in nxt[node]:
                nxt[node][ch] = len(nxt)
                nxt.append({})
                fail.append(0)
                out.append(0)
            node = nxt[node][ch]
        out[node] |= (1 << idx)
    q = deque()
    for ch, node in nxt[0].items():
        fail[node] = 0
        q.append(node)
    while q:
        v = q.popleft()
        out[v] |= out[fail[v]]
        for ch, u in nxt[v].items():
            f = fail[v]
            while f and ch not in nxt[f]:
                f = fail[f]
            fail[u] = nxt[f].get(ch, 0)
            q.append(u)
    trans = [[0] * len(alphabet) for _ in range(len(nxt))]
    for v in range(len(nxt)):
        for ci, ch in enumerate(alphabet):
            f = v
            while f and ch not in nxt[f]:
                f = fail[f]
            trans[v][ci] = nxt[f].get(ch, 0)
    return trans, out


patterns25 = ["".join(Z25[(-j + i) % L25] for i in range(16)) for j in range(16)]
check(len(set(patterns25)) == 16, "[B] 16 anchor windows pairwise distinct")
TRANS, OUT = build_ac(patterns25, LETTERS)
NST = len(TRANS)
check(NST == 208, "[B] AC trie has 208 nodes (with root)")
out_states = [v for v in OUT if v]
check(len(out_states) == 16 and all(v & (v - 1) == 0 for v in out_states),
      "[B] exactly 16 output states, each a single pattern")
seqB = [Z25[t] for t in range(16)]
seqQ = [Z25[t] for t in range(16, 32)]
Z146, _c146, _p146 = Ztruth(truth_per(146))
check(all(Z146[16 * b:16 * b + 16] == seqQ for b in range(1, 146)),
      "[B] defect-free period blocks identical for k=146")
check(all(letter_per(146, q) == truth_per(146)[q] for q in range(16 * 146)),
      "[B] letter_per matches truth_per(146) at every position")


def nooutput_int(truth_letter):
    M = np.zeros((NST, NST), dtype=np.int64)
    for a in range(NST):
        for ci, ch in enumerate(LETTERS):
            b = TRANS[a][ci]
            if OUT[b] == 0:
                M[a, b] += 57 if ch == truth_letter else 1
    return M


def special_int(truth_letter, j):
    M = np.zeros((NST, NST), dtype=np.int64)
    bit = 1 << j
    for a in range(NST):
        for ci, ch in enumerate(LETTERS):
            b = TRANS[a][ci]
            if OUT[b] == 0 or OUT[b] == bit:
                M[a, b] += 57 if ch == truth_letter else 1
    return M


N_MATS = {c: nooutput_int(c) for c in "ACGT"}
S_MATS = [special_int(Z25[t], 15 - t) for t in range(16)]

# ------------------------------------------- [C] trace formula on toy models
print("== [C] trace formula vs brute-force enumeration (toy models)")


def toy_check(truth, w):
    L = len(truth)
    alphabet = "AC"
    pats = ["".join(truth[(-j + i) % L] for i in range(w)) for j in range(w)]
    Pd_brute = [Fr(0)] * L
    for obs in itertools.product(alphabet, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(3, 4) if obs[i] == truth[i] else Fr(1, 4)
        origins = set()
        for tt in range(L):
            for j, pat in enumerate(pats):
                if all(obs[(tt + i) % L] == pat[i] for i in range(w)):
                    origins.add((tt + j) % L)
        if len(origins) == 1:
            Pd_brute[next(iter(origins))] += pr
    trans, out = build_ac(pats, alphabet)
    nn = len(trans)

    def trace_prod(d):
        M = [[0] * nn for _ in range(nn)]
        for i in range(nn):
            M[i][i] = 1
        for t in range(L):
            if d is None:
                allow = -1
            else:
                jj = (d - t + w - 1) % L
                allow = jj if jj < w else -2
            new = [[0] * nn for _ in range(nn)]
            for a in range(nn):
                for ci, ch in enumerate(alphabet):
                    b = trans[a][ci]
                    ob = out[b]
                    if ob:
                        if allow < 0 or ob != (1 << allow):
                            continue
                    wt = 3 if ch == truth[t] else 1
                    for i in range(nn):
                        if M[i][a]:
                            new[i][b] += M[i][a] * wt
            M = new
        return sum(M[i][i] for i in range(nn))

    W = trace_prod(None)
    ok = True
    for d in range(L):
        formula = Fr(trace_prod(d) - W, 4 ** L)
        if formula != Pd_brute[d]:
            ok = False
    return ok


check(toy_check("AACACC", 2), "[C] toy w=2 L=6: (T_d - W)/4^L = brute P_d, all d")
check(toy_check("AAACAACAC", 3), "[C] toy w=3 L=9: (T_d - W)/4^L = brute P_d, all d")

# ---------------------------------------------------------- [D] CRT for P_0
print("== [D] exact P_0 by CRT modular traces (k = 2..8 validation, 25..146 main)")


def modmatmul(A, B, p):
    Ci = (A @ B).astype(np.int64)
    np.mod(Ci, p, out=Ci)
    return Ci.astype(np.float64)


def _is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if nn % q == 0:
            return nn == q
    d = nn - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 7, 61):
        if a % nn == 0:
            continue
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(r - 1):
            x = (x * x) % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_down(start, need_bits):
    out = []
    prod = 1
    cand = start
    while prod.bit_length() <= need_bits:
        if _is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


_rng = np.random.default_rng(12345)
for trial, (sz, pp) in enumerate([(5, 5999993), (9, 5999993), (17, 101),
                                  (17, 5999993)]):
    A = _rng.integers(0, pp, size=(sz, sz)).astype(np.float64)
    B = _rng.integers(0, pp, size=(sz, sz)).astype(np.float64)
    C = modmatmul(A, B, pp)
    ok = True
    for i in range(sz):
        for j in range(sz):
            exp = sum(int(A[i, t]) * int(B[t, j]) for t in range(sz)) % pp
            if int(C[i, j]) != exp:
                ok = False
    check(ok, "[D] float64 modmatmul exact vs Python integers, trial %d" % trial)


def compute_P0_nums(ks, kmax):
    need = int(np.ceil(np.log2(NST) + 16 * kmax * np.log2(60))) + 2
    primes, prod = primes_down(5999990, need)
    small = [q for q in range(2, 2450) if _is_prime(q)]
    for p in primes:
        if any(p % q == 0 for q in small if q * q <= p):
            check(False, "[D] modulus %d composite" % p)
    residues = {k: [] for k in ks}
    t0 = time.time()
    for p in primes:
        Bs = np.eye(NST)
        for t in range(16):
            Bs = modmatmul(Bs, S_MATS[t].astype(np.float64), p)
        Bn = np.eye(NST)
        for t in range(16):
            Bn = modmatmul(Bn, N_MATS[seqB[t]].astype(np.float64), p)
        Q = np.eye(NST)
        for t in range(16):
            Q = modmatmul(Q, N_MATS[seqQ[t]].astype(np.float64), p)
        powers = [np.eye(NST, dtype=np.int64)]
        cur = np.eye(NST)
        for _m in range(1, kmax):
            cur = modmatmul(cur, Q, p)
            powers.append(cur.astype(np.int64))
        Bsi = Bs.astype(np.int64)
        Bni = Bn.astype(np.int64)
        for k in ks:
            Qp = powers[k - 1]
            t1 = int(np.sum(Bsi * Qp.T, dtype=np.int64)) % p
            t2 = int(np.sum(Bni * Qp.T, dtype=np.int64)) % p
            residues[k].append((t1 - t2) % p)
    out = {}
    for k in ks:
        bound = NST * 60 ** (16 * k)
        x = 0
        M = 1
        for r, p in zip(residues[k], primes):
            if M > bound:
                break
            t = ((r - x) * pow(M % p, -1, p)) % p
            x += M * t
            M *= p
        check(M > bound, "[D] CRT modulus exceeds a priori bound at k=%d" % k)
        check(0 <= x <= bound, "[D] reconstructed D_k in a priori range at k=%d" % k)
        out[k] = x
    print("   CRT pass kmax=%d: %d primes in %.1fs" % (kmax, len(primes), time.time() - t0))
    return out


MAIN_KS = list(range(25, 147))
all_nums = compute_P0_nums(list(range(2, 9)) + MAIN_KS, 146)
P0 = {k: Fr(all_nums[k], 60 ** (16 * k)) for k in MAIN_KS}
check(Fr(548783, 10 ** 6) < P0[25] < Fr(548784, 10 ** 6),
      "[D] P_0(25) = 0.548783...")
check(Fr(267536, 10 ** 6) < P0[76] < Fr(267537, 10 ** 6),
      "[D] P_0(76) = 0.267536...")
check(Fr(252877, 10 ** 6) < P0[80] < Fr(252878, 10 ** 6),
      "[D] P_0(80) = 0.252877...")
check(Fr(121554, 10 ** 6) < P0[132] < Fr(121558, 10 ** 6),
      "[D] P_0(132) = 0.121556...")
check(Fr(99797, 10 ** 6) < P0[146] < Fr(99800, 10 ** 6),
      "[D] P_0(146) = 0.099798...")

# --------------------------------------- [E] direct big-integer trace checks
print("== [E] direct big-integer traces vs CRT (small k)")


def trace_direct(k, d):
    Zk, _c, _p = Ztruth(truth_per(k))
    Lk = 16 * k
    M = [[0] * NST for _ in range(NST)]
    for i in range(NST):
        M[i][i] = 1
    for t in range(Lk):
        if d is None:
            allow = -1
        else:
            o = (t - d) % Lk
            allow = 15 - o if o <= 15 else -2
        new = [[0] * NST for _ in range(NST)]
        zt = Zk[t]
        for a in range(NST):
            row = TRANS[a]
            for ci, ch in enumerate(LETTERS):
                b = row[ci]
                ob = OUT[b]
                if ob and (allow < 0 or ob != (1 << allow)):
                    continue
                w = 57 if ch == zt else 1
                for i in range(NST):
                    v = M[i][a]
                    if v:
                        new[i][b] += v * w
        M = new
    return sum(M[i][i] for i in range(NST))


for kk in (3, 5):
    Dd = trace_direct(kk, 0) - trace_direct(kk, None)
    check(Dd == all_nums[kk],
          "[E] direct trace P_0 numerator = CRT at k=%d" % kk)
W3 = trace_direct(3, None)
check(trace_direct(3, 1) - W3 == trace_direct(3, 47) - W3,
      "[E] direct trace reflection P_1 = P_47 at k=3")

# ------------------------------------------------- [F] per-counter bound
print("== [F] bound profile, class sums, per-counter-type worst bound (|r|>=16)")

POW1MF0 = [(1 - f0) ** c for c in range(220)]
FARBASE = {e: fe[e] * (1 - ploc) for e in range(16)}


def chain_len(d, Lk):
    c = 0
    for t in range(1, (Lk - 31) // 32 + 1):
        u = 32 * t
        if min(u, Lk - u) >= 31 and min((u - d) % Lk, Lk - (u - d) % Lk) >= 31:
            c += 1
    return c


def bound_profile(kk):
    Lk = 16 * kk
    bound = [Fr(0)] * Lk
    for d in range(1, Lk):
        if min(d, Lk - d) >= 31:
            bound[d] = FARBASE[d % 16] * POW1MF0[chain_len(d, Lk)]
        else:
            t = d if d <= 30 else d - Lk
            bound[d] = min(f_signed[t] - J_signed[t], Fr(1, 60))
    return bound


def signed_r(q, Lk):
    r = q - 7
    if r > Lk // 2:
        r -= Lk
    return r


def Bworst16(kk, bound):
    """Worst per-counter bound over |r| >= 16 (counter-type formulas)."""
    Lk = 16 * kk
    total = sum(bound[1:])
    classsum = [Fr(0)] * 16
    for d in range(1, Lk):
        classsum[d % 16] += bound[d]
    BC = total - classsum[0]
    worstA, wrA = Fr(-1), None
    for q in range(Lk):
        if letter_per(kk, q) != "A":
            continue
        if abs(signed_r(q, Lk)) < 16:
            continue
        val = classsum[(q - 15) % 16] + bound[(q - 7) % Lk]
        if val > worstA:
            worstA, wrA = val, signed_r(q, Lk)
    BCw, wrC = BC, None
    for q in range(Lk):
        if letter_per(kk, q) != "C":
            continue
        if abs(signed_r(q, Lk)) < 16:
            continue
        wrC = signed_r(q, Lk)
        break
    if BC >= worstA:
        return BC, wrC, total, classsum
    return worstA, wrA, total, classsum


BW16, BOLD, CLASS76 = {}, {}, None
for kk in MAIN_KS:
    bnd = bound_profile(kk)
    w16, _wr, tot, cs = Bworst16(kk, bnd)
    BW16[kk] = w16
    BOLD[kk] = tot
    if kk == 76:
        CLASS76 = (bnd, tot, cs)
check(Fr(68331, 10 ** 6) < BOLD[25] < Fr(68332, 10 ** 6),
      "[F] old r=0 bound Bmax_ub(25) = 0.068331... (reproduced)")
check(Fr(151073, 10 ** 6) < BOLD[76] < Fr(151075, 10 ** 6),
      "[F] old r=0 bound Bmax_ub(76) = 0.151073...")
check(Fr(7145, 10 ** 6) < BW16[76] < Fr(7147, 10 ** 6),
      "[F] worst |r|>=16 bound at k=76 is 0.007146..., not 0.151073...")

# brute-force exact validation at k = 25, 26 (|r| >= 16)
for kk in (25, 26):
    Lk = 16 * kk
    bnd = bound_profile(kk)
    S = truth_per(kk)
    brute = Fr(0)
    for q in range(Lk):
        if abs(signed_r(q, Lk)) < 16:
            continue
        bs = sum(bnd[d] for d in range(1, Lk) if S[(q - d) % Lk] != S[q])
        if bs > brute:
            brute = bs
    check(brute == BW16[kk],
          "[F] brute-force max over |r|>=16 = type-formula worst at k=%d" % kk)

# exact bad-set validation at k = 76, 146 (all counters |r| >= 16)
for kk in (76, 146):
    Lk = 16 * kk
    S = truth_per(kk)
    ok = True
    for q in range(Lk):
        if abs(signed_r(q, Lk)) < 16:
            continue
        brute = {d for d in range(1, Lk) if S[(q - d) % Lk] != S[q]}
        let = letter_per(kk, q)
        if let == "C":
            formula = {d for d in range(1, Lk) if d % 16 != 0}
        elif let == "A":
            e = (q - 15) % 16
            formula = ({d for d in range(1, Lk) if d % 16 == e}
                       | {(q - 7) % Lk})
        else:
            continue
        if brute != formula:
            ok = False
            break
    check(ok, "[F] bad-set type formulas exact at every |r|>=16 counter, k=%d" % kk)

# decomposition of the old r=0 bound at k = 76
bnd76, tot76, cs76 = CLASS76
L76 = 16 * 76
near76 = sum(bnd76[d] for d in range(1, L76) if min(d, L76 - d) < 31)
far0_76 = sum(bnd76[d] for d in range(1, L76)
              if min(d, L76 - d) >= 31 and d % 16 == 0)
far8_76 = sum(bnd76[d] for d in range(1, L76)
              if min(d, L76 - d) >= 31 and d % 16 == 8)
check(near76 + sum(sum(bnd76[d] for d in range(1, L76)
                       if min(d, L76 - d) >= 31 and d % 16 == e)
                   for e in range(16)) == tot76,
      "[F] old Bmax_ub(76) decomposes exactly into near + far class sums")
check(far0_76 > Fr(9, 10) * tot76,
      "[F] far class-0 origins are >90%% of the old r=0 bound at k=76")
check(Fr(13982, 10 ** 5) < far0_76 < Fr(13984, 10 ** 5),
      "[F] far class-0 part at k=76 is 0.13983...")
print("   k=76 decomposition: old total=%.9f near=%.9f far0=%.9f far8=%.9f "
      "class0(all)=%.9f worst16=%.9f"
      % (float(tot76), float(near76), float(far0_76), float(far8_76),
         float(cs76[0]), float(BW16[76])))

# K0 located-mass obstruction value recheck (imported statement, arithmetic here)
m414 = (16 * 414 - 31) // 32
Pup414 = POW1MF0[m414] + m414 * f0 * (1 - ploc) * POW1MF0[m414 - 1]
check(Pup414 < Fr(1, 10), "[F] Prop.4.1 bound at K0=414 is < 1/10 (exact)")

# ------------------------------------------------------------- [G] Psi*
print("== [G] Psi*(k) = P_0(k) - Bworst16(k) - 1/10 and union condition")
PSI = {k: P0[k] - BW16[k] - Fr(1, 10) for k in MAIN_KS}
for k in MAIN_KS:
    print("   k=%3d  P_0 = %.9f  Bworst16 = %.9f  Bold(r=0) = %.9f  Psi* = %+.9f"
          % (k, float(P0[k]), float(BW16[k]), float(BOLD[k]), float(PSI[k])))
check(all(PSI[k] > 0 for k in range(25, 141)), "[G] Psi* > 0 for 25 <= k <= 140")
check(all(PSI[k] < 0 for k in range(141, 147)), "[G] Psi* < 0 for 141 <= k <= 146")
for k in range(141, 147):
    check(PSI[k] <= 0, "[G] Psi* <= 0 at k=%d (bound gives nothing)" % k)
check(Fr(160390, 10 ** 6) < PSI[76] < Fr(160392, 10 ** 6),
      "[G] Psi*(76) = 0.160390...")
check(Fr(13607, 10 ** 6) < PSI[132] < Fr(13609, 10 ** 6),
      "[G] Psi*(132) = 0.013608...")


def A_of(kk, psi):
    return 2 * 16 * kk * psi * psi


def holds_upper(kk, u, psi):
    if psi <= 0:
        return False
    Lk = 16 * kk
    return 2 * Lk * (u + 2) * psi * psi >= ln_bounds(Lk)[1] + (u + 3) * LN2[1]


def fails_lower(kk, u, psi):
    if psi <= 0:
        return True
    Lk = 16 * kk
    return 2 * Lk * (u + 2) * psi * psi < ln_bounds(Lk)[0] + (u + 3) * LN2[0]


for kk in range(25, 127):
    check(holds_upper(kk, 3, PSI[kk]),
          "[G] union at Psi* holds at u=3, k=%d" % kk)
    check(A_of(kk, PSI[kk]) > LN2[1],
          "[G] A > ln 2 (u-increasing), k=%d" % kk)
EXPECTED_THR = {127: 5, 128: 6, 129: 9, 130: 14, 131: 27, 132: 92}
for kk, thr in EXPECTED_THR.items():
    check(holds_upper(kk, thr, PSI[kk]),
          "[G] union at Psi* holds at threshold u=%d, k=%d" % (thr, kk))
    check(fails_lower(kk, thr - 1, PSI[kk]),
          "[G] union at Psi* fails at u=%d, k=%d" % (thr - 1, kk))
    check(A_of(kk, PSI[kk]) > LN2[1],
          "[G] A > ln 2, so threshold u=%d is exact, k=%d" % (thr, kk))
for kk in range(133, 141):
    A = A_of(kk, PSI[kk])
    check(A < LN2[0], "[G] A < ln 2 at k=%d (no u for this bound)" % kk)
    check(ln_bounds(16 * kk)[0] + 3 * LN2[0] - 2 * A > 0,
          "[G] ln L + 3 ln 2 - 2A > 0 at k=%d" % kk)

# --------------------------------- [H] note and gap-map text (mechanical)
print("== [H] note / gap-map text checks")
try:
    note = open("docs/research/x10-o5-far-506.md").read()
    check("O5 stays **OPEN**" in note, "[H] note keeps O5 OPEN")
    check("Psi*" in note, "[H] note states the per-counter margin")
    check("K0 = 414" in note or "K0=414" in note or "414" in note,
          "[H] note states the K0 obstruction")
except FileNotFoundError:
    check(False, "[H] note file exists")
try:
    gap = open("docs/research/m2-gap-map-506.md").read()
    check("x10-o5-far-506.md" in gap, "[H] gap map cites the far note")
except FileNotFoundError:
    check(False, "[H] gap map exists")

print("== SUMMARY: %d checks, %d failed" % (CHECKS, len(FAILURES)))
for msg in FAILURES:
    print("   FAILED:", msg)
sys.exit(1 if FAILURES else 0)
