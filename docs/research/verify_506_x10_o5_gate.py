"""Exact verifier for x10-o5-gate-506.md: the O5 gate route on the
periodic-defect family at eps = 1/20 (slice B = L, L >= 400).

Exact parts (every decision in integer int64-modular, Python integer or
`fractions.Fraction` arithmetic; float64 only in the exact modular matmuls
-- partial sums < 208*(6*10^6)^2 < 2^53 -- and in the labelled float
evidence block [G], whose values decide nothing):
  [A] integer period matrices Q, Bno, Bspec, M_r, Msum, near blocks by
      sparse steps;
  [B] the decomposition vs direct per-origin traces modulo two primes at
      k = 3, 5, ten per-origin spot checks, and a P_0 spot check;
  [C] exact near joints / f_e / p_loc (Fractions) for the Bworst16 bound,
      chain_fast vs brute chain_len, Bworst16 formula vs brute force at
      k = 25, 26, and bad-set type identities at k = 133, 206;
  [D] exact total located mass P(k) for 133 <= k <= 206 by CRT cyclic
      traces (far augmented sum + one summed near block - L*no-hit trace),
      a priori bound 60^L, every reconstruction checked in range and
      against every residue;
  [E] exact Bworst16(k), margin lower/upper bounds, the union condition at
      u = 3 (lower bound), the first P <= 1/10 (upper bound zero crossing);
  [F] Pup(m) gate bound for k >= 206 (exact Fractions, monotonicity);
  [G] float64 evidence block: total mass to k = 413, residue-class sums
      (far plus near) and the true worst counter at sampled k, with the
      class-sum identity checked (display/sanity only; no proof line uses
      a float value);
  [H] note / gap-map text checks.

Threads pinned to 1.  Prints a check count and OK on success.
"""
import os as _os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    _os.environ[_v] = "1"

import math
import resource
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


def _is_prime(nn):
    if nn < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


# ------------------------------------------------------------- AC automaton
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


def truth_per(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]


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


def truth_Z(k):
    S = truth_per(k)
    L = len(S)
    return [S[(7 + t) % L] for t in range(L)]


S25 = truth_per(25)
L25 = len(S25)
Z25, _c, _p = Ztruth(S25)
PATTERNS = ["".join(Z25[(-j + i) % L25] for i in range(16)) for j in range(16)]
TRANS, OUT = build_ac(PATTERNS, LETTERS)
NST = len(TRANS)
SEQB = [Z25[t] for t in range(16)]
SEQq = [Z25[t] for t in range(16, 32)]


def off_letter(i):
    return "C" if i % 16 == 8 else "A"


OFF = [off_letter(i) for i in range(16)]


def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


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


# ------------------------------------------------- sparse step (int / obj)
def _step_info(truth, allowed):
    rows, cols, wts = [], [], []
    for a in range(NST):
        for ci, ch in enumerate(LETTERS):
            b = TRANS[a][ci]
            ob = OUT[b]
            if ob == 0 or (allowed is not None and ob == (1 << allowed)):
                rows.append(a)
                cols.append(b)
                wts.append(57 if ch == truth else 1)
    return np.array(rows), np.array(cols), np.array(wts, dtype=np.int64)


INFO = {}
for _tr in "ACGT":
    INFO[(_tr, None)] = _step_info(_tr, None)
    for _j in range(16):
        INFO[(_tr, _j)] = _step_info(_tr, _j)


def sparse_step_obj(M, truth, allowed):
    rows, cols, wts = INFO[(truth, allowed)]
    res = np.zeros((NST, NST), dtype=object)
    vals = M[:, rows] * wts[None, :].astype(object)
    np.add.at(res.T, cols, vals.T)
    return res


def prod_obj(steps):
    M = np.eye(NST, dtype=object)
    for tr, aj in steps:
        M = sparse_step_obj(M, tr, aj)
    return M


def sparse_step_int(M, truth, allowed, p):
    rows, cols, wts = INFO[(truth, allowed)]
    res = np.zeros_like(M)
    vals = (M[:, rows] * wts[None, :]) % p
    np.add.at(res.T, cols, vals.T)
    return res % p


def Mr_steps(r):
    steps = []
    for i in range(r):
        steps.append((OFF[i], None))
    for i in range(16):
        steps.append((OFF[(r + i) % 16], 15 - i))
    for i in range(r, 16):
        steps.append((OFF[i], None))
    return steps


def near_steps_case1(sigma):
    seq = SEQB + SEQq
    steps = []
    for t in range(32):
        aj = 15 - (t - sigma) if sigma <= t <= sigma + 15 else None
        steps.append((seq[t], aj))
    return steps


def near_steps_case2(u):
    steps = []
    for i in range(16):
        aj = 15 - (i - u) if i >= u else None
        steps.append((SEQq[i], aj))
    for t in range(16):
        aj = (u - 1 - t) if t < u else None
        steps.append((SEQB[t], aj))
    return steps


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


def rss_mb():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024


def main():
    t_start = time.time()
    check(len(set(PATTERNS)) == 16, "[A] 16 anchor windows pairwise distinct")
    check(NST == 208, "[A] AC trie has 208 nodes")
    out_states = [v for v in OUT if v]
    check(len(out_states) == 16 and all(v & (v - 1) == 0 for v in out_states),
          "[A] exactly 16 singleton output states")
    check("".join(SEQB) == "GAAAAAAACAAAAAAA", "[A] defect block letters")
    check("".join(SEQq) == "AAAAAAAA" + "C" + "AAAAAAA", "[A] period block letters")
    check(OFF == SEQq, "[A] defect-free offset letters = period block")

    # ---------------------------------------------------- [A] integer matrices
    print("== [A] integer period matrices (sparse steps)", flush=True)
    t0 = time.time()
    Qint = prod_obj([(SEQq[i], None) for i in range(16)])
    Bno_int = prod_obj([(SEQB[i], None) for i in range(16)])
    Bspec_int = prod_obj([(SEQB[t], 15 - t) for t in range(16)])
    Mr_ints = []
    Msum_int = np.zeros((NST, NST), dtype=object)
    for r in range(16):
        Mr = prod_obj(Mr_steps(r))
        Mr_ints.append(Mr)
        Msum_int = Msum_int + Mr
    Anear_int = np.zeros((NST, NST), dtype=object)
    Anear_case1 = []
    Anear_case2 = []
    for sigma in range(16):
        A_ = prod_obj(near_steps_case1(sigma))
        Anear_case1.append(A_)
        Anear_int = Anear_int + A_
    for u in range(16):
        A_ = prod_obj(near_steps_case2(u))
        Anear_case2.append(A_)
        Anear_int = Anear_int + A_
    print("   integer matrices in %.1fs (maxrss %d MB)"
          % (time.time() - t0, rss_mb()), flush=True)
    qrowsums = [sum(Qint[a]) for a in range(NST)]
    check(all(0 < s <= 60 ** 16 for s in qrowsums), "[A] Q row sums in (0, 60^16]")
    check(max(qrowsums) < 60 ** 16, "[A] Q row sums < 60^16 (some output forbidden)")

    # ------------------------------------------- batched CRT residue engine
    def compute_residues(primes, ks, batch=16, verbose=True):
        ks_set = set(ks)
        max_n = max(ks) - 3
        residues = {k: [None] * len(primes) for k in ks}

        def red_int(Mobj, plist):
            return np.stack([np.mod(Mobj, int(p)).astype(np.int64)
                             for p in plist])

        for b0 in range(0, len(primes), batch):
            plist = primes[b0:b0 + batch]
            if verbose:
                print("   CRT batch primes %d..%d (maxrss %d MB)"
                      % (b0 + 1, min(b0 + batch, len(primes)), rss_mb()),
                      flush=True)
            BS = len(plist)
            parr = np.array(plist, dtype=np.int64)
            pf = parr.astype(np.float64)
            Qi = red_int(Qint, plist)
            Bi = red_int(Bno_int, plist)
            Mi = red_int(Msum_int, plist)
            Ai = red_int(Anear_int, plist)
            Qf = Qi.astype(np.float64)
            Mf = Mi.astype(np.float64)
            eye_f = np.broadcast_to(np.eye(NST), (BS, NST, NST)).copy()
            eye_i = np.broadcast_to(np.eye(NST, dtype=np.int64),
                                   (BS, NST, NST)).copy()

            def modmatmul(Af, Bf):
                Cf = np.mod(Af @ Bf, pf[:, None, None])
                return Cf, Cf.astype(np.int64)

            def trace_batch(Xi, Yi):
                s = (Xi * np.transpose(Yi, (0, 2, 1))).sum(axis=(1, 2),
                                                          dtype=np.int64)
                return s % parr

            Qp_f, Qp_i = eye_f.copy(), eye_i.copy()
            Top_f, Top_i = Mf.copy(), Mi.copy()
            Qp1_f, Qp1_i = modmatmul(Qp_f, Qf)
            for n in range(max_n + 1):
                k = n + 3
                Qp2_f, Qp2_i = modmatmul(Qp1_f, Qf)
                if k in ks_set:
                    farT = trace_batch(Bi, Top_i)
                    nearT = trace_batch(Ai, Qp1_i)
                    W = trace_batch(Bi, Qp2_i)
                    L = 16 * k
                    res = (farT + nearT - (L % parr) * W) % parr
                    for j in range(BS):
                        residues[k][b0 + j] = int(res[j])
                if n == max_n:
                    break
                T1f, T1i = modmatmul(Top_f, Qf)
                T2f, T2i = modmatmul(Qp1_f, Mf)
                Ci = (T1i + T2i) % parr[:, None, None]
                Top_f, Top_i = Ci.astype(np.float64), Ci
                Qp_f, Qp_i = Qp1_f, Qp1_i
                Qp1_f, Qp1_i = Qp2_f, Qp2_i
        return residues

    def crt_reconstruct(primes, res_list, bound):
        x = 0
        M = 1
        used = 0
        for p, r in zip(primes, res_list):
            if M > bound:
                break
            t = ((r - x) * pow(M % p, -1, p)) % p
            x += M * t
            M *= p
            used += 1
        return x, M, used

    # ---------------------------------------------------- [B] validation
    print("== [B] decomposition vs direct traces (k = 3, 5)", flush=True)
    test_primes = [1000003, 999983]
    for p in test_primes:
        check(_is_prime(p), "[B] %d is prime" % p)

    def direct_T(sigma, k, p):
        L = 16 * k
        Z = truth_Z(k)
        M = np.eye(NST, dtype=np.int64)
        for t in range(L):
            tt = (t - sigma) % L
            aj = 15 - tt if tt <= 15 else None
            M = sparse_step_int(M, Z[t], aj, p)
        return int(np.trace(M) % p)

    def direct_W(k, p):
        Z = truth_Z(k)
        M = np.eye(NST, dtype=np.int64)
        for t in range(len(Z)):
            M = sparse_step_int(M, Z[t], None, p)
        return int(np.trace(M) % p)

    val_res = compute_residues(test_primes, [3, 5], batch=2, verbose=False)
    for p in test_primes:
        for k in (3, 5):
            L = 16 * k
            direct_sum = sum(direct_T(s, k, p) for s in range(L)) % p
            direct_P = (direct_sum - L * direct_W(k, p)) % p
            check(val_res[k][test_primes.index(p)] == direct_P,
                  "[B] decomp residue = direct sum at k=%d p=%d" % (k, p))
    p0t = 1000003

    def modmat1(Ai, Bi, p):
        C = (Ai.astype(np.float64) @ Bi.astype(np.float64)).astype(np.int64)
        return C % p

    def matpow1(Mi, n, p):
        R = np.eye(NST, dtype=np.int64)
        for _ in range(n):
            R = modmat1(R, Mi, p)
        return R

    Qm = np.mod(Qint, p0t).astype(np.int64)
    Bm = np.mod(Bno_int, p0t).astype(np.int64)
    k = 5
    L = 16 * k
    for sigma in (0, 1, 15, 16, 17, 31, 32, 63, 64, 79):
        if sigma < 16:
            A_ = np.mod(Anear_case1[sigma], p0t).astype(np.int64)
            Td = int(np.trace(modmat1(A_, matpow1(Qm, k - 2, p0t), p0t)) % p0t)
        elif sigma >= L - 16:
            u = sigma - (L - 16)
            A_ = np.mod(Anear_case2[u], p0t).astype(np.int64)
            Td = int(np.trace(modmat1(A_, matpow1(Qm, k - 2, p0t), p0t)) % p0t)
        else:
            a = sigma // 16
            r = sigma % 16
            Mr = np.mod(Mr_ints[r], p0t).astype(np.int64)
            Td = int(np.trace(modmat1(
                Bm, modmat1(matpow1(Qm, a - 1, p0t),
                            modmat1(Mr, matpow1(Qm, k - a - 2, p0t), p0t),
                            p0t), p0t)) % p0t)
        check(Td == direct_T(sigma, k, p0t),
              "[B] per-origin decomp sigma=%d k=5" % sigma)
    Bsm = np.mod(Bspec_int, p0t).astype(np.int64)
    T0_dec = int(np.trace(modmat1(Bsm, matpow1(Qm, k - 1, p0t), p0t)) % p0t)
    check(T0_dec == direct_T(0, k, p0t), "[B] P_0 Bspec formula at k=5")

    # ---------------------------------------------------- [C] near joints
    print("== [C] near joints, f_e, p_loc (exact Fractions)", flush=True)
    t0 = time.time()
    ploc = hit_prob(S25, 0)
    check(ploc == Fr(2019089894973348173767, 2621440000000000000000),
          "[C] p_loc equals imported fraction")
    f_abs = {}
    J_abs = {}
    for t in range(1, 31):
        f_abs[t] = hit_prob(S25, t)
        J_abs[t] = joint_prob(S25, (0, t))
    for t in (1, 8, 16, 30):
        check(hit_prob(S25, L25 - t) == f_abs[t],
              "[C] reflection f(-%d) = f(%d)" % (t, t))
        check(joint_prob(S25, (0, L25 - t)) == J_abs[t],
              "[C] reflection J(0,-%d) = J(0,%d)" % (t, t))
    fe = {e: hit_prob(S25, 16 + e) for e in range(16)}
    f0 = fe[0]
    check(Fr(13512, 10 ** 6) < f0 < Fr(13513, 10 ** 6),
          "[C] f_0 = 0.013512...")
    print("   near joints in %.1fs" % (time.time() - t0), flush=True)

    POW1MF0 = [(1 - f0) ** c for c in range(220)]
    FARBASE = {e: fe[e] * (1 - ploc) for e in range(16)}
    FARVAL = [[FARBASE[e] * POW1MF0[c] for c in range(220)] for e in range(16)]
    NEARBOUND = {t: min(f_abs[t] - J_abs[t], Fr(1, 60)) for t in range(1, 31)}

    def chain_fast(d, L):
        M = (L - 31) // 32
        cnt = 0
        for lo0, hi0 in ((d - 30, d + 30), (d - 30 + L, d + 30 + L)):
            lo = max(lo0, 32)
            hi = min(hi0, 32 * M)
            if hi >= lo:
                cnt += hi // 32 - (lo + 31) // 32 + 1
        return M - cnt

    def chain_brute(d, L):
        c = 0
        for t in range(1, (L - 31) // 32 + 1):
            u = 32 * t
            if min(u, L - u) >= 31 and min((u - d) % L, L - (u - d) % L) >= 31:
                c += 1
        return c

    for kk in (25,):
        Lk = 16 * kk
        ok = all(chain_fast(dd, Lk) == chain_brute(dd, Lk) for dd in range(Lk))
        check(ok, "[C] chain_fast = brute chain_len at all d, k=25")
    for kk in (133, 206):
        Lk = 16 * kk
        ok = all(chain_fast(dd, Lk) == chain_brute(dd, Lk)
                 for dd in range(0, Lk, 37))
        check(ok, "[C] chain_fast = brute at sampled d, k=%d" % kk)

    def bound_profile(kk):
        Lk = 16 * kk
        bound = [Fr(0)] * Lk
        for d in range(1, Lk):
            if min(d, Lk - d) >= 31:
                bound[d] = FARVAL[d % 16][chain_fast(d, Lk)]
            else:
                t = d if d <= 30 else Lk - d
                bound[d] = NEARBOUND[t]
        return bound

    def class_sums(bound, Lk):
        cs = [Fr(0)] * 16
        for d in range(1, Lk):
            cs[d % 16] += bound[d]
        return cs

    def Bworst16_of(bound, cs, Lk):
        total = sum(bound[1:])
        worst = total - cs[0]
        for e in range(1, 16):
            mx = None
            target = (e + 8) % 16
            for d in range(1, Lk):
                if d % 16 != target:
                    continue
                if min(d, Lk - d) < 16:
                    continue
                if mx is None or bound[d] > mx:
                    mx = bound[d]
            if mx is not None:
                v = cs[e] + mx
                if v > worst:
                    worst = v
        return worst

    for kk in (25, 26):
        Lk = 16 * kk
        bnd = bound_profile(kk)
        cs = class_sums(bnd, Lk)
        bw = Bworst16_of(bnd, cs, Lk)
        S = truth_per(kk)
        brute = Fr(0)
        for q in range(Lk):
            r = q - 7
            if r > Lk // 2:
                r -= Lk
            if abs(r) < 16:
                continue
            bs = sum(bnd[d] for d in range(1, Lk) if S[(q - d) % Lk] != S[q])
            if bs > brute:
                brute = bs
        check(brute == bw, "[C] brute-force worst |r|>=16 = formula at k=%d" % kk)
    for kk in (133, 206):
        Lk = 16 * kk
        S = truth_per(kk)
        ok = True
        for q in range(Lk):
            r = q - 7
            if r > Lk // 2:
                r -= Lk
            if abs(r) < 16:
                continue
            brute = {d for d in range(1, Lk) if S[(q - d) % Lk] != S[q]}
            if q % 16 == 15:
                formula = {d for d in range(1, Lk) if d % 16 != 0}
            elif q == 7:
                continue
            else:
                ee = (q - 15) % 16
                formula = ({d for d in range(1, Lk) if d % 16 == ee}
                           | {(q - 7) % Lk})
            if brute != formula:
                ok = False
                break
        check(ok, "[C] bad-set type formulas exact at k=%d" % kk)

    # ---------------------------------------------------- [D] CRT exact P(k)
    print("== [D] exact P(k) by CRT for 133..206", flush=True)
    MAIN_KS = list(range(133, 207))
    KMAX = MAIN_KS[-1]
    bound_max = 60 ** (16 * KMAX)
    primes = []
    prod = 1
    cand = 5999999
    while prod <= bound_max:
        if _is_prime(cand):
            primes.append(cand)
            prod *= cand
        cand -= 2
    print("   %d primes, product bits %d (bound bits %d)"
          % (len(primes), prod.bit_length(), bound_max.bit_length()), flush=True)
    check(prod > bound_max, "[D] CRT product exceeds 60^L bound at k=%d" % KMAX)
    check(all(_is_prime(p) and p < 6000000 for p in primes[:50]),
          "[D] first 50 CRT moduli prime and < 6*10^6")
    t0 = time.time()
    residues = compute_residues(primes, MAIN_KS, batch=4)
    print("   CRT residue pass in %.1fs (maxrss %d MB)"
          % (time.time() - t0, rss_mb()), flush=True)
    Pnum = {}
    Pval = {}
    for k in MAIN_KS:
        L = 16 * k
        bound = 60 ** L
        x, M, used = crt_reconstruct(primes, residues[k], bound)
        check(M > bound, "[D] CRT modulus exceeds bound at k=%d" % k)
        check(0 <= x <= bound, "[D] reconstructed N_k in range at k=%d" % k)
        ok = all(x % primes[j] == residues[k][j] for j in range(used))
        check(ok, "[D] reconstruction matches residues at k=%d" % k)
        Pnum[k] = x
        Pval[k] = Fr(x, bound)
        check(3 * x <= bound, "[D] P(k) <= 1/3 exact at k=%d" % k)
        check(x > 0, "[D] P(k) > 0 at k=%d" % k)
    for k in (133, 146, 160, 175, 188, 200, 206):
        print("   k=%3d  P = %.9f" % (k, float(Pval[k])), flush=True)
    check(Pval[133] > Fr(18, 100), "[D] P(133) > 0.18 (sanity)")
    check(Pval[KMAX] < Pval[133], "[D] P(%d) < P(133)" % KMAX)

    # ---------------------------------------------------- [E] margins
    print("== [E] Bworst16 and margin bounds, union condition", flush=True)
    t0 = time.time()
    BW16 = {}
    for k in MAIN_KS:
        bnd = bound_profile(k)
        cs = class_sums(bnd, 16 * k)
        BW16[k] = Bworst16_of(bnd, cs, 16 * k)
    print("   Bworst16 profiles in %.1fs" % (time.time() - t0), flush=True)
    check(Fr(79, 10000) < BW16[146] < Fr(81, 10000),
          "[E] Bworst16(146) = 0.007986... bracket")
    MGN_LB = {k: Pval[k] - 2 * BW16[k] - Fr(1, 10) for k in MAIN_KS}
    MGN_UB = {k: Pval[k] - Fr(1, 10) for k in MAIN_KS}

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

    lb_pos = [k for k in MAIN_KS if MGN_LB[k] > 0]
    lb_pos_max = max(lb_pos) if lb_pos else 132
    print("   margin_lb > 0 for 133..%d (within the exact range)" % lb_pos_max,
          flush=True)
    for k in range(133, lb_pos_max + 1):
        check(MGN_LB[k] > 0, "[E] margin_lb > 0 at k=%d" % k)
    if lb_pos_max < KMAX:
        check(MGN_LB[lb_pos_max + 1] <= 0,
              "[E] margin_lb <= 0 first at k=%d" % (lb_pos_max + 1))
    union3_max_contig = 132
    for k in MAIN_KS:
        if k == union3_max_contig + 1 and holds_upper(k, 3, MGN_LB[k]):
            union3_max_contig = k
    print("   union(u=3) at margin_lb contiguous 133..%d" % union3_max_contig,
          flush=True)
    for k in range(133, union3_max_contig + 1):
        check(holds_upper(k, 3, MGN_LB[k]), "[E] union at u=3 (lb) k=%d" % k)
        check(A_of(k, MGN_LB[k]) > LN2[1], "[E] A > ln2 (lb) k=%d" % k)
    if union3_max_contig < KMAX:
        check(fails_lower(union3_max_contig + 1, 3, MGN_LB[union3_max_contig + 1]),
              "[E] union at u=3 (lb) fails at k=%d" % (union3_max_contig + 1))
    ub_cross = next((k for k in MAIN_KS if MGN_UB[k] <= 0), None)
    print("   margin_ub <= 0 first at k=%s" % ub_cross, flush=True)
    if ub_cross is not None:
        check(Pval[ub_cross] <= Fr(1, 10),
              "[E] P <= 1/10 at ub crossing k=%d" % ub_cross)
        check(Pval[ub_cross - 1] > Fr(1, 10),
              "[E] P > 1/10 before ub crossing k=%d" % ub_cross)
    for k in (133, 146, 175, 188, KMAX):
        print("   k=%3d  P=%.9f  BW16=%.9f  mgn_lb=%+.9f  mgn_ub=%+.9f"
              % (k, float(Pval[k]), float(BW16[k]), float(MGN_LB[k]),
                 float(MGN_UB[k])), flush=True)

    # ---------------------------------------------------- [F] Pup gate
    print("== [F] Pup bound gate for k >= 206", flush=True)

    def Pup_of_m(m):
        return POW1MF0[m] + m * f0 * (1 - ploc) * POW1MF0[m - 1]

    def m_of_k(k):
        return (16 * k - 31) // 32

    check(m_of_k(206) == 102, "[F] m(206) = 102")
    pup = Pup_of_m(102)
    check(pup <= Fr(1, 3), "[F] Pup(102) <= 1/3 exact")
    print("   Pup(102) = %.9f (<= 1/3)" % float(pup), flush=True)
    check(Fr(103, 102) * (1 - f0) < 1, "[F] h decreasing step at m=102 exact")
    check(POW1MF0[103] < POW1MF0[102], "[F] (1-f0)^m decreasing (exact)")
    cross = next(k for k in range(133, 207) if Pup_of_m(m_of_k(k)) <= Fr(1, 3))
    print("   Pup(m(k)) <= 1/3 first at k=%d (m=%d)" % (cross, m_of_k(cross)),
          flush=True)
    check(cross == 206, "[F] exact Pup crossing at k = 206")
    check(m_of_k(cross - 1) == m_of_k(cross) or
          Pup_of_m(m_of_k(cross - 1)) > Fr(1, 3),
          "[F] Pup > 1/3 just below the crossing")

    # ---------------------------------------------------- [G] float evidence
    print("== [G] float evidence block (display/sanity only)", flush=True)
    t0 = time.time()

    def step_prob(truth, allowed):
        M = np.zeros((NST, NST))
        W = np.array([19 / 20 if ch == truth else 1 / 60 for ch in LETTERS])
        for a in range(NST):
            row = TRANS[a]
            for ci in range(4):
                b = row[ci]
                ob = OUT[b]
                if ob == 0 or (allowed is not None and ob == (1 << allowed)):
                    M[a, b] += W[ci]
        return M

    STEPN_P = {c: step_prob(c, None) for c in "ACGT"}
    STEPS_P = {(c, j): step_prob(c, j) for c in "ACGT" for j in range(16)}

    def prod_float(steps):
        M = np.eye(NST)
        for tr, aj in steps:
            M = M @ (STEPN_P[tr] if aj is None else STEPS_P[(tr, aj)])
        return M

    Qf_ = prod_float([(SEQq[i], None) for i in range(16)])
    Bnof = prod_float([(SEQB[i], None) for i in range(16)])
    Bspecf = prod_float([(SEQB[t], 15 - t) for t in range(16)])
    Mrf = [prod_float(Mr_steps(r)) for r in range(16)]
    Msumf = sum(Mrf)
    Anearf = (sum(prod_float(near_steps_case1(s)) for s in range(16))
              + sum(prod_float(near_steps_case2(u)) for u in range(16)))
    KMAXF = 413
    Wp_f = {}
    P0_f = {}
    Qp = np.eye(NST)
    for k in range(1, KMAXF + 1):
        if k >= 25:
            Wp_f[k] = np.trace(Bnof @ Qp)
            P0_f[k] = np.trace(Bspecf @ Qp) - Wp_f[k]
        Qp = Qp @ Qf_
    Top_f = Msumf.copy()
    Qp1 = Qf_.copy()
    farT_f = {}
    for n in range(0, KMAXF - 2):
        k = n + 3
        if k >= 25:
            farT_f[k] = np.trace(Bnof @ Top_f)
        Qp2 = Qp1 @ Qf_
        Top_f = Top_f @ Qf_ + Qp1 @ Msumf
        Qp1 = Qp2
    Ptot_f = {}
    Qp = np.eye(NST)
    powers = [np.eye(NST)]
    for _ in range(KMAXF):
        Qp = Qp @ Qf_
        powers.append(Qp)
    for k in range(25, KMAXF + 1):
        L = 16 * k
        Ptot_f[k] = farT_f[k] + np.trace(Anearf @ powers[k - 2]) - L * Wp_f[k]
    check(0.119855 < P0_f[133] < 0.119856, "[G] float P0(133) bracket (sanity)")
    check(0.099798 < P0_f[146] < 0.099799, "[G] float P0(146) bracket (sanity)")
    for k in (133, 146, 175, 206):
        check(abs(Ptot_f[k] - float(Pval[k])) < 1e-7,
              "[G] float P(%d) agrees with exact CRT P (sanity)" % k)
    cross13 = next(k for k in range(25, KMAXF + 1) if Ptot_f[k] <= 1 / 3)
    cross110 = next(k for k in range(25, KMAXF + 1) if Ptot_f[k] <= 0.1)
    print("   float: P<=1/3 first at k=%d; P<=1/10 first at k=%d"
          % (cross13, cross110), flush=True)
    # class sums at sampled k (float; far per-r augmented sums plus the
    # 32 near origins grouped by residue class, then the true worst
    # counter over |r| >= 16 by per-origin regular traces)
    Anear1f = [prod_float(near_steps_case1(s)) for s in range(16)]
    Anear2f = [prod_float(near_steps_case2(u)) for u in range(16)]
    for k in (133, 146, 160, 175, 188, 200, 206, 215, 250, 413):
        L = 16 * k
        Wpk = Wp_f[k]
        Qk2 = powers[k - 2]
        farclasses = []
        for r in range(16):
            Top = Mrf[r].copy()
            Qp1 = Qf_.copy()
            for n in range(0, k - 3):
                Qp2 = Qp1 @ Qf_
                Top = Top @ Qf_ + Qp1 @ Mrf[r]
                Qp1 = Qp2
            farclasses.append(np.trace(Bnof @ Top) - (k - 2) * Wpk)
        nearclass = [0.0] * 16
        for s in range(16):
            nearclass[s] += np.trace(Anear1f[s] @ Qk2) - Wpk
        for u in range(16):
            nearclass[(L - 16 + u) % 16] += np.trace(Anear2f[u] @ Qk2) - Wpk
        classes = [farclasses[e] + nearclass[e] for e in range(16)]
        check(abs(sum(classes) - Ptot_f[k]) < 1e-9,
              "[G] class sums reproduce P(%d) (sanity)" % k)
        # per-origin regular traces for the A-counter maximisation
        # (one residue class at a time, to stay under the memory budget)
        Bx = [Bnof @ powers[x] for x in range(k - 1)]
        Psig = [0.0] * L
        for s in range(16):
            Psig[s] = np.trace(Anear1f[s] @ Qk2) - Wpk
            Psig[L - 16 + s] = np.trace(Anear2f[s] @ Qk2) - Wpk
        for r in range(16):
            MrQ = [Mrf[r] @ powers[y] for y in range(k - 1)]
            for a in range(1, k - 1):
                Psig[16 * a + r] = np.sum(Bx[a - 1] * MrQ[k - a - 2].T) - Wpk
            del MrQ
        del Bx
        worst = -1.0
        wr = None
        for q in range(L):
            rr = q - 7
            if rr > L // 2:
                rr -= L
            if abs(rr) < 16:
                continue
            if q % 16 == 15:
                Bv = Ptot_f[k] - classes[0]
                let = "C"
            elif q == 7:
                continue
            else:
                let = "A"
                Bv = classes[(q - 15) % 16] + Psig[(q - 7) % L]
            if Bv > worst:
                worst = Bv
                wr = (rr, let)
        margin = Ptot_f[k] - 2 * worst - 0.1
        mreq = math.sqrt((math.log(L) + 6 * math.log(2)) / (10 * L))
        print("   float k=%3d P=%.6f P0=%.6f BworstT=%.6f worst=%s"
              " margin=%+.6f mreq3=%.6f class0=%.6f class8=%.6f"
              % (k, Ptot_f[k], P0_f[k], worst, wr, margin, mreq, classes[0],
                 classes[8]), flush=True)
        if k in (133, 175, 188, 206):
            check(abs(Ptot_f[k] - float(Pval[k])) < 1e-7 if k in Pval else True,
                  "[G] float class-sum P(%d) agrees with exact (sanity)" % k)

    # ---------------------------------------------------- [H] text checks
    print("== [H] note / gap-map text checks", flush=True)
    try:
        note = open("docs/research/x10-o5-gate-506.md").read()
        check("O5 stays **OPEN**" in note, "[H] note keeps O5 OPEN")
        check("P <= 1/3" in note, "[H] note states the gate")
        check("206" in note, "[H] note states the exact range endpoint")
    except FileNotFoundError:
        check(False, "[H] note file exists")
    try:
        gap = open("docs/research/m2-gap-map-506.md").read()
        check("x10-o5-gate-506.md" in gap, "[H] gap map cites the gate note")
    except FileNotFoundError:
        check(False, "[H] gap map exists")

    print("== SUMMARY: %d checks, %d failed (%.1fs, maxrss %d MB)"
          % (CHECKS, len(FAILURES), time.time() - t_start, rss_mb()))
    for msg in FAILURES:
        print("   FAILED:", msg)
    if FAILURES:
        sys.exit(1)
    print("OK")


if __name__ == "__main__":
    main()
