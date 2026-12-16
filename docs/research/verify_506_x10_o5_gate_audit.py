"""Independent audit verifier for x10-o5-gate-506.md (O5 gate packet).

Written from the definitions for this audit; shares no code with the
packet's verifier docs/research/verify_506_x10_o5_gate.py.  Standard
library + fractions.Fraction + numpy float64 modular matmuls only where
the exactness bound 208*p^2 < 2^53 is asserted and checked (my own prime
list: primes < 5*10^6, a different prefix from the packet's < 6*10^6
list). Threads pinned to 1. No randomness.

Stages (select via argv, default all):
  setup  build AC automaton + sparse steps + integer block matrices,
         cache to /tmp/opencode/gate_audit_cache.npz
  ident  decomposition-identity validation at k=3 (exact big-int anchor
         + all-origin modular direct traces vs the recurrence residues)
  joints exact near/joint law on S25 (my own DP), p_loc, f_e, reflection,
         chain_fast vs brute, Bworst16 formula vs brute at k=25,26,
         bad-set identities at k=133,206
  crt    CRT sweeps for exact P(k), 133<=k<=206 (resumable chunks;
         --crt-chunk i/n selects a slice of my prime list)
  exact  CRT assembly + P(k)<=1/3 exact + margin/Pup/P0(25)/C0/text checks
  floats float64 evidence block (my own engine): P to 413, class sums and
         true worst counters at sampled k, agreement with exact values
  reruninfo regenerates the PACKET's prime list (count/product only, no
         matmuls) to check the "865 primes" display without running it

Each CRT chunk writes gate_audit_residues_<i>.json under /tmp/opencode
(kept out of the repo); run all chunks, then the exact stage, which
assembles them.
"""

import os as _os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_THREADS"):
    _os.environ[_v] = "1"

import json
import math
import resource
import sys
import time
from collections import deque
from fractions import Fraction as Fr

sys.set_int_max_str_digits(100000)

import numpy as np

HERE = "/tmp/opencode"
CACHE = HERE + "/gate_audit_cache.npz"

CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("[FAIL]", msg, flush=True)


def rss_mb():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024


# ------------------------------------------------------------- my primes
def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 7, 61):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_below(top, need_bits):
    """My own prime list: descending odd numbers below `top`, enough so the
    product exceeds 2^need_bits."""
    out = []
    prod = 1
    c = top if top % 2 else top - 1
    while prod.bit_length() <= need_bits:
        if is_prime(c):
            out.append(c)
            prod *= c
        c -= 2
    return out, prod


# ------------------------------------------------------------- my AC trie
ALPHA = "ACGT"


def build_ac(patterns):
    nxt = [{}]
    fail = [0]
    out = [0]
    for idx, pat in enumerate(patterns):
        v = 0
        for ch in pat:
            if ch not in nxt[v]:
                nxt[v][ch] = len(nxt)
                nxt.append({})
                fail.append(0)
                out.append(0)
            v = nxt[v][ch]
        out[v] |= (1 << idx)
    q = deque()
    for ch, u in nxt[0].items():
        fail[u] = 0
        q.append(u)
    while q:
        v = q.popleft()
        out[v] |= out[fail[v]]
        for ch, u in nxt[v].items():
            f = fail[v]
            while f and ch not in nxt[f]:
                f = fail[f]
            fail[u] = nxt[f].get(ch, 0)
            q.append(u)
    trans = [[0] * 4 for _ in range(len(nxt))]
    for v in range(len(nxt)):
        for ci, ch in enumerate(ALPHA):
            f = v
            while f and ch not in nxt[f]:
                f = fail[f]
            trans[v][ci] = nxt[f].get(ch, 0)
    return trans, out


# ------------------------------------------------------------- truth family
def truth_word(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]


def ztruth(S):
    L = len(S)
    return [S[(7 + t) % L] for t in range(L)]


S25 = truth_word(25)
L25 = len(S25)
Z25 = ztruth(S25)
PATS = ["".join(Z25[(-j + i) % L25] for i in range(16)) for j in range(16)]
TRANS, OUT = build_ac(PATS)
NST = len(TRANS)
SEQB = list("GAAAAAAACAAAAAAA")
SEQO = list("AAAAAAAACAAAAAAA")  # defect-free period block (= OFF)


def off_letter(i):
    return "C" if i % 16 == 8 else "A"


OFF = [off_letter(i) for i in range(16)]


# ------------------------------------------- sparse step tables (my own)
# For each (truth letter, allowed anchor or None): per-row list of
# (source-state, weight) incoming transitions of M @ S_step, i.e.
# res[i][b] = sum over (k,w) of M[i][k]*w where S_step[k][b] has weight w.
# Equivalently: for target state b reached from a via letter ch with
# weight w: res[i][b] += M[i][a]*w.
STEP_COLS = {}


def _build_step_cols():
    for tr in ALPHA:
        for aj in [None] + list(range(16)):
            to = [[] for _ in range(NST)]
            for a in range(NST):
                for ci, ch in enumerate(ALPHA):
                    b = TRANS[a][ci]
                    ob = OUT[b]
                    if ob == 0 or (aj is not None and ob == (1 << aj)):
                        w = 57 if ch == tr else 1
                        to[b].append((a, w))
            STEP_COLS[(tr, aj)] = to


_BUILD_STEP_COLS = None


def step_cols(tr, aj):
    global _BUILD_STEP_COLS
    if _BUILD_STEP_COLS is None:
        _build_step_cols()
        _BUILD_STEP_COLS = True
    return STEP_COLS[(tr, aj)]


def apply_int(M, tr, aj):
    """M @ S_step over Python integers (M dense NSTxNST object array)."""
    to = step_cols(tr, aj)
    R = np.zeros((NST, NST), dtype=object)
    for b in range(NST):
        rb = R[:, b] if False else None
        acc = None
        for (a, w) in to[b]:
            col = M[:, a] * w
            acc = col if acc is None else acc + col
        if acc is not None:
            R[:, b] = acc
    return R


def apply_mod(M, tr, aj, p):
    """M @ S_step mod p, M dense int64."""
    to = step_cols(tr, aj)
    R = np.zeros((NST, NST), dtype=np.int64)
    for b in range(NST):
        acc = np.zeros(NST, dtype=np.int64)
        for (a, w) in to[b]:
            acc += M[:, a] * w
        R[:, b] = acc % p
    return R


def prod_int(steps):
    M = np.eye(NST, dtype=object)
    for (tr, aj) in steps:
        M = apply_int(M, tr, aj)
    return M


def mr_steps(r):
    st = []
    for i in range(r):
        st.append((OFF[i], None))
    for i in range(16):
        st.append((OFF[(r + i) % 16], 15 - i))
    for i in range(r, 16):
        st.append((OFF[i], None))
    return st


def near1_steps(s):
    seq = SEQB + SEQO
    return [(seq[t], (15 - (t - s)) if s <= t <= s + 15 else None)
            for t in range(32)]


def near2_steps(u):
    st = [(SEQO[i], (15 - (i - u)) if i >= u else None) for i in range(16)]
    st += [(SEQB[t], (u - 1 - t) if t < u else None) for t in range(16)]
    return st


# ------------------------------------------------------------- stage setup
def stage_setup():
    print("== [audit setup] AC + integer block matrices", flush=True)
    t0 = time.time()
    check(len(set(PATS)) == 16, "[A] 16 anchor windows pairwise distinct")
    check(NST == 208, "[A] AC trie has 208 nodes")
    outs = [v for v in OUT if v]
    check(len(outs) == 16 and all(v & (v - 1) == 0 for v in outs),
          "[A] exactly 16 singleton output states")
    check("".join(SEQB) == "GAAAAAAACAAAAAAA", "[A] defect block letters")
    check("".join(SEQO) == "AAAAAAAACAAAAAAA", "[A] period block letters")
    check(OFF == SEQO, "[A] defect-free offset letters = period block")
    Q = prod_int([(SEQO[i], None) for i in range(16)])
    Bno = prod_int([(SEQB[i], None) for i in range(16)])
    Mrs = [prod_int(mr_steps(r)) for r in range(16)]
    Msum = Mrs[0]
    for r in range(1, 16):
        Msum = Msum + Mrs[r]
    Anr = np.zeros((NST, NST), dtype=object)
    for s in range(16):
        Anr = Anr + prod_int(near1_steps(s))
    for u in range(16):
        Anr = Anr + prod_int(near2_steps(u))
    rs = [sum(Q[a]) for a in range(NST)]
    check(all(0 < s <= 60 ** 16 for s in rs), "[A] Q row sums in (0,60^16]")
    check(max(rs) < 60 ** 16, "[A] Q row sums < 60^16 (some output cut)")
    np.savez(CACHE, Q=Q, Bno=Bno, Msum=Msum, Anear=Anr)
    print("   setup in %.1fs (maxrss %d MB)" % (time.time() - t0, rss_mb()),
          flush=True)


def load_cache():
    z = np.load(CACHE, allow_pickle=True)
    return z["Q"], z["Bno"], z["Msum"], z["Anear"]


# ------------------------------------------------------------- stage ident
def direct_trace_mod(sigma, k, p):
    Z = ztruth(truth_word(k))
    L = len(Z)
    M = np.eye(NST, dtype=np.int64)
    for t in range(L):
        tt = (t - sigma) % L
        aj = 15 - tt if tt <= 15 else None
        M = apply_mod(M, Z[t], aj, p)
    return int(np.trace(M) % p)


def direct_nohit_mod(k, p):
    Z = ztruth(truth_word(k))
    M = np.eye(NST, dtype=np.int64)
    for t in range(len(Z)):
        M = apply_mod(M, Z[t], None, p)
    return int(np.trace(M) % p)


def stage_ident():
    print("== [audit ident] decomposition identity at k=3", flush=True)
    Q, Bno, Msum, Anear = load_cache()
    p = 1000003
    check(is_prime(p), "[I] modulus is prime")
    k = 3
    L = 16 * k
    Qm = np.mod(Q, p).astype(np.int64)
    Bm = np.mod(Bno, p).astype(np.int64)
    Mm = np.mod(Msum, p).astype(np.int64)
    Am = np.mod(Anear, p).astype(np.int64)

    def matmul(A, B):
        return ((A.astype(np.float64) @ B.astype(np.float64))
                % float(p)).astype(np.int64)

    def matpow(M, n):
        R = np.eye(NST, dtype=np.int64)
        for _ in range(n):
            R = matmul(R, M)
        return R

    def trace2(X, Y):
        return int((X * Y.T).sum(dtype=np.int64) % p)

    # recurrence residues (my own copy of the Top recurrence)
    Top = Mm.copy()
    Qp1 = Qm.copy()          # Q^1
    Qp2 = matmul(Qp1, Qm)    # Q^2
    farT = trace2(Bm, Top)   # Top_0, k = 3
    nearT = trace2(Am, Qp1)
    W = trace2(Bm, Qp2)
    decomp = (farT + nearT - (L % p) * W) % p
    direct = (sum(direct_trace_mod(s, k, p) for s in range(L))
              - L * direct_nohit_mod(k, p)) % p
    check(decomp == direct, "[I] total decomp residue = direct sum at k=3")
    # every single origin: recurrence shape vs direct trace
    Qpw = [np.eye(NST, dtype=np.int64)]
    for _ in range(k):
        Qpw.append(matmul(Qpw[-1], Qm))
    Mrs_mod = []
    for r in range(16):
        Mrs_mod.append(np.mod(prod_int(mr_steps(r)), p).astype(np.int64))
    ok = True
    for s in range(L):
        if s < 16:
            A_ = np.mod(prod_int(near1_steps(s)), p).astype(np.int64)
            td = trace2(A_, Qpw[k - 2])
        elif s >= L - 16:
            u = s - (L - 16)
            A_ = np.mod(prod_int(near2_steps(u)), p).astype(np.int64)
            td = trace2(A_, Qpw[k - 2])
        else:
            a, r = s // 16, s % 16
            td = int(np.trace(matmul(
                Bm, matmul(matpow(Qm, a - 1),
                           matmul(Mrs_mod[r], matpow(Qm, k - a - 2))))) % p)
        if td != direct_trace_mod(s, k, p):
            ok = False
            print("   origin mismatch at s=%d" % s, flush=True)
            break
    check(ok, "[I] all 48 per-origin shapes match direct traces at k=3")
    # exact big-int anchor (no modular arithmetic at all)
    Wbig = int(np.trace(prod_int(
        [(ztruth(truth_word(k))[t], None) for t in range(L)])))
    check(Wbig % p == direct_nohit_mod(k, p),
          "[I] exact big-int no-hit trace agrees with mod-p engine")
    check(0 < Wbig <= 60 ** L, "[I] exact W in range at k=3")


# ------------------------------------------------------------- stage joints
def hit_prob_single(S, sigma):
    Z = [S[(7 + v) % len(S)] for v in range(len(S))]
    L = len(Z)
    st = {(0, 0): Fr(1)}
    for v in range(sigma - 15, sigma + 16):
        t = Z[v % L]
        need = Z[(v - sigma) % L]
        w = Fr(19, 20) if t == need else Fr(1, 60)
        new = {}
        for (run, hf), pr in st.items():
            r2 = min(16, run + 1)
            h2 = hf or (1 if (r2 == 16 and v >= sigma) else 0)
            new[(r2, h2)] = new.get((r2, h2), Fr(0)) + pr * w
            if w != 1:
                new[(0, hf)] = new.get((0, hf), Fr(0)) + pr * (1 - w)
        st = new
    return sum(pr for (run, hf), pr in st.items() if hf)


def joint_prob_pair(S, s0, s1):
    Z = [S[(7 + v) % len(S)] for v in range(len(S))]
    L = len(Z)
    d0 = ((s0 - s1 + L // 2) % L) - L // 2
    reps = [s1 + d0, s1]
    lo = min(reps) - 15
    hi = max(reps) + 15
    st = {((0, 0), (0, 0)): Fr(1)}
    for v in range(lo, hi + 1):
        t = Z[v % L]
        needs = [Z[(v - s) % L] for s in reps]
        new = {}
        for (runs, fl), pr in st.items():
            for obs in ALPHA:
                w = Fr(19, 20) if t == obs else Fr(1, 60)
                nr = list(runs)
                nf = list(fl)
                for i in range(2):
                    if obs == needs[i]:
                        nr[i] = min(16, runs[i] + 1)
                        if nr[i] == 16 and reps[i] <= v <= reps[i] + 15:
                            nf[i] = 1
                    else:
                        nr[i] = 0
                key = (tuple(nr), tuple(nf))
                new[key] = new.get(key, Fr(0)) + pr * w
        st = new
    return sum(pr for (runs, fl), pr in st.items() if all(fl))


def stage_joints():
    print("== [audit joints] exact near/joint law (Fractions)", flush=True)
    t0 = time.time()
    ploc = hit_prob_single(S25, 0)
    check(ploc == Fr(2019089894973348173767, 2621440000000000000000),
          "[J] p_loc equals the imported fraction")
    fabs = {}
    Jabs = {}
    for t in range(1, 31):
        fabs[t] = hit_prob_single(S25, t)
        Jabs[t] = joint_prob_pair(S25, 0, t)
    for t in (1, 8, 16, 30):
        check(hit_prob_single(S25, L25 - t) == fabs[t],
              "[J] reflection f(-%d)=f(%d)" % (t, t))
        check(joint_prob_pair(S25, 0, L25 - t) == Jabs[t],
              "[J] reflection J(0,-%d)=J(0,%d)" % (t, t))
    fe = {e: hit_prob_single(S25, 16 + e) for e in range(16)}
    f0 = fe[0]
    check(Fr(13512, 10 ** 6) < f0 < Fr(13513, 10 ** 6),
          "[J] f_0 = 0.013512...")
    check(abs(float(f0) - 0.013512660879) < 1e-12,
          "[J] f_0 = 0.013512660879... (display agrees)")
    print("   near joints in %.1fs" % (time.time() - t0), flush=True)

    POW = [(1 - f0) ** c for c in range(220)]
    FARB = {e: fe[e] * (1 - ploc) for e in range(16)}
    FARV = [[FARB[e] * POW[c] for c in range(220)] for e in range(16)]
    NEARB = {t: min(fabs[t] - Jabs[t], Fr(1, 60)) for t in range(1, 31)}

    def chain_len(d, L):
        M = (L - 31) // 32
        n = 0
        for t in range(1, M + 1):
            u = 32 * t
            if min((u - d) % L, (d - u) % L) < 31:
                continue
            # far position: cyclic distance from 0 at least 31
            if min(u, L - u) < 31:
                continue
            n += 1
        return n

    def chain_bruteforce(d, L):
        c = 0
        for t in range(1, (L - 31) // 32 + 1):
            u = 32 * t
            if min(u, L - u) >= 31 and min((u - d) % L,
                                           L - (u - d) % L) >= 31:
                c += 1
        return c

    for kk in (25,):
        Lk = 16 * kk
        check(all(chain_len(d, Lk) == chain_bruteforce(d, Lk)
                  for d in range(Lk)),
              "[J] chain_len = direct definition at all d, k=25")
    for kk in (133, 206):
        Lk = 16 * kk
        check(all(chain_len(d, Lk) == chain_bruteforce(d, Lk)
                  for d in range(0, Lk, 37)),
              "[J] chain_len = direct definition at sampled d, k=%d" % kk)

    def profile(kk):
        Lk = 16 * kk
        b = [Fr(0)] * Lk
        for d in range(1, Lk):
            if min(d, Lk - d) >= 31:
                b[d] = FARV[d % 16][chain_len(d, Lk)]
            else:
                t = d if d <= 30 else Lk - d
                b[d] = NEARB[t]
        return b

    def class_sums(b, Lk):
        cs = [Fr(0)] * 16
        for d in range(1, Lk):
            cs[d % 16] += b[d]
        return cs

    def bworst16(b, cs, Lk):
        tot = sum(b[1:])
        w = tot - cs[0]
        for e in range(1, 16):
            tgt = (e + 8) % 16
            mx = None
            for d in range(1, Lk):
                if d % 16 != tgt:
                    continue
                if min(d, Lk - d) < 16:
                    continue
                if mx is None or b[d] > mx:
                    mx = b[d]
            if mx is not None and cs[e] + mx > w:
                w = cs[e] + mx
        return w

    for kk in (25, 26):
        Lk = 16 * kk
        b = profile(kk)
        cs = class_sums(b, Lk)
        bw = bworst16(b, cs, Lk)
        S = truth_word(kk)
        brute = Fr(0)
        for q in range(Lk):
            r = q - 7
            if r > Lk // 2:
                r -= Lk
            if abs(r) < 16:
                continue
            v = sum(b[d] for d in range(1, Lk) if S[(q - d) % Lk] != S[q])
            if v > brute:
                brute = v
        check(brute == bw, "[J] worst |r|>=16 = formula at k=%d" % kk)
    for kk in (133, 206):
        Lk = 16 * kk
        S = truth_word(kk)
        ok = True
        for q in range(Lk):
            r = q - 7
            if r > Lk // 2:
                r -= Lk
            if abs(r) < 16:
                continue
            literal = {d for d in range(1, Lk) if S[(q - d) % Lk] != S[q]}
            if q % 16 == 15:
                shape = {d for d in range(1, Lk) if d % 16 != 0}
            elif q == 7:
                continue
            else:
                ee = (q - 15) % 16
                shape = ({d for d in range(1, Lk) if d % 16 == ee}
                         | {(q - 7) % Lk})
            if literal != shape:
                ok = False
                break
        check(ok, "[J] bad-set type identities exact at k=%d" % kk)
    # stash for later stages
    json.dump({"ploc": str(ploc), "f0": str(f0)},
              open(HERE + "/gate_audit_joints.json", "w"))


# ------------------------------------------------------------- stage crt
def crt_sweep(primes, ks, tag):
    Q, Bno, Msum, Anear = load_cache()
    ks_set = set(ks)
    top_n = max(ks) - 3
    out = {k: [None] * len(primes) for k in ks}
    parr = np.array(primes, dtype=np.int64)
    pf = parr.astype(np.float64)
    Qi = np.stack([np.mod(Q, int(p)).astype(np.int64) for p in primes])
    Bi = np.stack([np.mod(Bno, int(p)).astype(np.int64) for p in primes])
    Mi = np.stack([np.mod(Msum, int(p)).astype(np.int64) for p in primes])
    Ai = np.stack([np.mod(Anear, int(p)).astype(np.int64) for p in primes])
    Qf = Qi.astype(np.float64)
    Mf = Mi.astype(np.float64)
    BS = len(primes)
    eye = np.broadcast_to(np.eye(NST), (BS, NST, NST)).copy()
    Qpi, Topi = eye.copy(), Mi.copy()
    Qpf, Topf = eye.astype(np.float64), Mf.copy()
    Q1i = np.mod(Qpi @ Qf, parr[:, None, None]).astype(np.int64)
    Q1f = (Qpf @ Qf) % pf[:, None, None]
    for n in range(top_n + 1):
        k = n + 3
        Q2f = (Q1f @ Qf) % pf[:, None, None]
        Q2i = Q2f.astype(np.int64)
        if k in ks_set:
            farT = (Bi * np.transpose(Topi, (0, 2, 1))).sum(
                axis=(1, 2), dtype=np.int64) % parr
            nearT = (Ai * np.transpose(Q1i, (0, 2, 1))).sum(
                axis=(1, 2), dtype=np.int64) % parr
            W = (Bi * np.transpose(Q2i, (0, 2, 1))).sum(
                axis=(1, 2), dtype=np.int64) % parr
            res = (farT + nearT - (16 * k % parr) * W) % parr
            for j in range(BS):
                out[k][j] = int(res[j])
        if n == top_n:
            break
        T1f = (Topf @ Qf) % pf[:, None, None]
        T2f = (Q1f @ Mf) % pf[:, None, None]
        Ci = (T1f.astype(np.int64) + T2f.astype(np.int64)) % parr[:, None, None]
        Topf, Topi = Ci.astype(np.float64), Ci
        Q1f, Q1i = Q2f, Q2i
    return out


def stage_crt(which, total):
    need_bits = int(math.ceil(16 * 206 * math.log2(60)))
    primes, prod = primes_below(4999999, need_bits)
    print("== [audit crt] chunk %d/%d: %d audit primes below 5*10^6, "
          "product bits %d (need %d)"
          % (which + 1, total, len(primes), prod.bit_length(),
             (60 ** (16 * 206)).bit_length()), flush=True)
    check(all(p < 5000000 for p in primes), "[D] audit moduli < 5*10^6")
    check(all(is_prime(p) for p in primes[:50]),
          "[D] first 50 audit moduli prime")
    check(prod > 60 ** (16 * 206), "[D] audit CRT product exceeds 60^L")
    check(208 * (4999999 ** 2) < 2 ** 53, "[D] float64 partial-sum bound")
    n = len(primes)
    lo = (n * which) // total
    hi = (n * (which + 1)) // total
    sub = primes[lo:hi]
    t0 = time.time()
    res = crt_sweep(sub, list(range(133, 207)), "c%d" % which)
    json.dump({"primes": sub, "res": res},
              open(HERE + "/gate_audit_residues_%d.json" % which, "w"))
    print("   chunk %d: %d primes in %.1fs (maxrss %d MB)"
          % (which, len(sub), time.time() - t0, rss_mb()), flush=True)


def crt_reconstruct(primes, residues, bound):
    x = 0
    M = 1
    for p, r in zip(primes, residues):
        if M <= bound:
            t = ((r - x) * pow(M % p, -1, p)) % p
            x += M * t
            M *= p
    return x, M


# ------------------------------------------------------------- stage exact
def _atanh(z, terms=70):
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


_LNC = {}


def ln_bounds(x, terms=70):
    x = Fr(x)
    key = (x, terms)
    if key in _LNC:
        return _LNC[key]
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo, hi = _atanh((y - 1) / (y + 1), terms)
    l2 = _LNC.get("ln2")
    if l2 is None:
        l2 = _atanh(Fr(1, 3), terms)
        _LNC["ln2"] = l2
    l2lo, l2hi = l2
    out = (lo + m * l2lo, hi + m * l2hi) if m >= 0 else \
        (lo + m * l2hi, hi + m * l2lo)
    _LNC[key] = out
    return out


def stage_exact():
    import glob
    print("== [audit exact] CRT assembly + margins + Pup + scope", flush=True)
    files = sorted(glob.glob(HERE + "/gate_audit_residues_*.json"))
    check(len(files) > 0, "[D] residue chunks present")
    primes = []
    res = {k: [] for k in range(133, 207)}
    for f in files:
        d = json.load(open(f))
        primes += d["primes"]
        for k in range(133, 207):
            res[k] += d["res"][str(k)]
    Pnum, Pval = {}, {}
    for k in range(133, 207):
        bound = 60 ** (16 * k)
        x, M = crt_reconstruct(primes, res[k], bound)
        check(M > bound, "[D] audit CRT modulus exceeds bound at k=%d" % k)
        check(0 <= x <= bound, "[D] reconstructed N_k in range at k=%d" % k)
        check(all(x % primes[j] == res[k][j] for j in range(len(primes))),
              "[D] reconstruction matches all residues at k=%d" % k)
        check(3 * x <= bound, "[D] P(k) <= 1/3 exact at k=%d" % k)
        check(x > 0, "[D] P(k) > 0 at k=%d" % k)
        Pnum[k], Pval[k] = x, Fr(x, bound)
    for k in (133, 150, 170, 188, 206):
        print("   audit k=%3d  P = %.9f" % (k, float(Pval[k])), flush=True)
    check(abs(float(Pval[133]) - 0.186871) < 5e-7,
          "[D] P(133) = 0.186871... (display agrees)")
    check(abs(float(Pval[206]) - 0.080085) < 5e-7,
          "[D] P(206) = 0.080085... (display agrees)")
    check(Pval[133] == max(Pval[k] for k in Pval),
          "[D] maximum on the range is at k=133")
    check(all(Pval[k + 1] < Pval[k] for k in range(133, 206)),
          "[D] P(k) strictly decreasing on 133..206")

    # ---- margins with exact Bworst16 (recompute bound profiles)
    jd = json.load(open(HERE + "/gate_audit_joints.json"))
    ploc, f0 = Fr(jd["ploc"]), Fr(jd["f0"])
    POW = [(1 - f0) ** c for c in range(220)]
    S25loc = S25
    fab = {t: hit_prob_single(S25loc, t) for t in range(1, 31)}
    Jab = {t: joint_prob_pair(S25loc, 0, t) for t in range(1, 31)}
    fee = {e: hit_prob_single(S25loc, 16 + e) for e in range(16)}
    FARB = {e: fee[e] * (1 - ploc) for e in range(16)}
    FARV = [[FARB[e] * POW[c] for c in range(220)] for e in range(16)]
    NEARB = {t: min(fab[t] - Jab[t], Fr(1, 60)) for t in range(1, 31)}

    def chain_len(d, L):
        M = (L - 31) // 32
        n = 0
        for t in range(1, M + 1):
            u = 32 * t
            if min((u - d) % L, (d - u) % L) < 31:
                continue
            if min(u, L - u) < 31:
                continue
            n += 1
        return n

    def bworst16_of(kk):
        Lk = 16 * kk
        b = [Fr(0)] * Lk
        for d in range(1, Lk):
            if min(d, Lk - d) >= 31:
                b[d] = FARV[d % 16][chain_len(d, Lk)]
            else:
                t = d if d <= 30 else Lk - d
                b[d] = NEARB[t]
        cs = [Fr(0)] * 16
        for d in range(1, Lk):
            cs[d % 16] += b[d]
        w = sum(b[1:]) - cs[0]
        for e in range(1, 16):
            tgt = (e + 8) % 16
            mx = None
            for d in range(1, Lk):
                if d % 16 != tgt or min(d, Lk - d) < 16:
                    continue
                if mx is None or b[d] > mx:
                    mx = b[d]
            if mx is not None and cs[e] + mx > w:
                w = cs[e] + mx
        return w

    BW = {k: bworst16_of(k) for k in range(133, 207)}
    check(Fr(79, 10000) < BW[146] < Fr(81, 10000),
          "[E] Bworst16(146) = 0.007986... bracket")
    LB = {k: Pval[k] - 2 * BW[k] - Fr(1, 10) for k in Pval}
    UB = {k: Pval[k] - Fr(1, 10) for k in Pval}

    def holds(kk, u, psi):
        if psi <= 0:
            return False
        Lk = 16 * kk
        return (2 * Lk * (u + 2) * psi * psi
                >= ln_bounds(Lk)[1] + (u + 3) * _LNC["ln2"][1])

    def fails(kk, u, psi):
        if psi <= 0:
            return True
        Lk = 16 * kk
        return (2 * Lk * (u + 2) * psi * psi
                < ln_bounds(Lk)[0] + (u + 3) * _LNC["ln2"][0])

    lbpos = [k for k in range(133, 207) if LB[k] > 0]
    check(lbpos == list(range(133, max(lbpos) + 1)),
          "[E] margin_lb > 0 contiguously from k=133")
    print("   margin_lb > 0 for 133..%d" % max(lbpos), flush=True)
    u3 = 132
    for k in range(133, 207):
        if k == u3 + 1 and holds(k, 3, LB[k]):
            u3 = k
    print("   union(u=3) at margin_lb contiguous 133..%d" % u3, flush=True)
    check(u3 == 159, "[E] union at u=3 (lb) contiguous exactly to 159")
    for k in range(133, u3 + 1):
        check(holds(k, 3, LB[k]), "[E] union at u=3 (lb) k=%d" % k)
        check(2 * 16 * k * LB[k] * LB[k] > _LNC["ln2"][1],
              "[E] A > ln2 (lb) k=%d" % k)
    check(fails(u3 + 1, 3, LB[u3 + 1]),
          "[E] union at u=3 (lb) fails at k=%d" % (u3 + 1))
    cross = next(k for k in range(133, 207) if UB[k] <= 0)
    print("   margin_ub <= 0 first at k=%d" % cross, flush=True)
    check(cross == 188, "[E] exact P<=1/10 crossing at k=188")
    check(Pval[187] > Fr(1, 10) and Pval[188] <= Fr(1, 10),
          "[E] P(187) > 1/10 >= P(188) exact")

    # ---- Pup gate
    def Pup(m):
        return POW[m] + m * f0 * (1 - ploc) * POW[m - 1]

    def m_of(k):
        return (16 * k - 31) // 32

    check(m_of(206) == 102, "[F] m(206) = 102")
    check(Pup(102) <= Fr(1, 3), "[F] Pup(102) <= 1/3 exact")
    print("   audit Pup(102) = %.9f" % float(Pup(102)), flush=True)
    check(abs(float(Pup(102)) - 0.329800) < 5e-7,
          "[F] Pup(102) = 0.329800... (display agrees)")
    check(Fr(103, 102) * (1 - f0) < 1, "[F] h decreasing step exact")
    check(POW[103] < POW[102], "[F] (1-f0)^m decreasing exact")
    check(Pup(101) > Fr(1, 3), "[F] Pup(101) > 1/3 (crossing is exact)")
    pcross = next(k for k in range(133, 207)
                  if Pup(m_of(k)) <= Fr(1, 3))
    check(pcross == 206, "[F] exact Pup crossing at k = 206")
    check(all(m_of(k + 1) >= m_of(k) for k in range(133, 500)),
          "[F] m(k) nondecreasing (bound valid for every k>=206)")
    # monotonicity of both Pup terms for m >= 102, in exact arithmetic:
    # (a) POW decreasing; (b) ratio h(m+1)/h(m) = (1+1/m)(1-f0) <=
    # (103/102)(1-f0) < 1 for m >= 102.
    check(all(POW[m + 1] < POW[m] for m in range(102, 219)),
          "[F] (1-f0)^m decreasing on m>=102 (exact)")
    check(all(Fr(m + 1, m) * (1 - f0) < 1 for m in range(102, 219)),
          "[F] h ratio < 1 on all m in 102..219 (exact)")
    check(Fr(103, 102) * (1 - f0) < 1,
          "[F] h ratio <= 103/102*(1-f0) < 1 for every m >= 102 (exact)")

    # ---- P0(25): gate fails at k=25
    print("== [audit k25] P0(25) by my CRT engine", flush=True)
    Q, Bno, Msum, Anear = load_cache()
    Bspec = prod_int([(SEQB[t], 15 - t) for t in range(16)])
    sub = primes[:130]
    parr = np.array(sub, dtype=np.int64)
    pf = parr.astype(np.float64)
    Bm = np.stack([np.mod(Bspec, int(p)).astype(np.int64) for p in sub])
    Qm = np.stack([np.mod(Q, int(p)).astype(np.int64) for p in sub])
    Bmf = Bm.astype(np.float64)
    Qf = Qm.astype(np.float64)
    BS = len(sub)
    eye = np.broadcast_to(np.eye(NST), (BS, NST, NST)).copy()
    Qp, Qpf = eye.copy(), eye.astype(np.float64)
    for _ in range(24):
        Qp = np.mod(Qp.astype(np.float64) @ Qf,
                    parr[:, None, None]).astype(np.int64)
        Qpf = (Qpf @ Qf) % pf[:, None, None]
    Q24i = Qp.copy()
    Q24f = Qpf.copy()
    P0r = ((Bm * np.transpose(Q24i, (0, 2, 1))).sum(axis=(1, 2),
                                                   dtype=np.int64)
           % parr).tolist()
    Bnoi = np.stack([np.mod(Bno, int(p)).astype(np.int64) for p in sub])
    Wr = ((Bnoi * np.transpose(Q24f.astype(np.int64), (0, 2, 1))).sum(
        axis=(1, 2), dtype=np.int64) % parr).tolist()
    N25r = [(a - b) % p for a, b, p in zip(P0r, Wr, sub)]
    x25, M25 = crt_reconstruct(sub, N25r, 60 ** 400)
    check(M25 > 60 ** 400, "[K] P0(25) CRT modulus exceeds bound")
    check(all(x25 % sub[j] == N25r[j] for j in range(len(sub))),
          "[K] P0(25) matches all residues")
    check(3 * x25 > 60 ** 400, "[K] P(25) >= P0(25) > 1/3 exact")
    print("   audit P0(25) = %.9f" % float(Fr(x25, 60 ** 400)), flush=True)
    check(abs(float(Fr(x25, 60 ** 400)) - 0.548783) < 5e-7,
          "[K] P0(25) = 0.548783... (imported display agrees)")

    # ---- C0 conversion (I-YARD use): 4L(u+2) <= 6*10^8 N* for the gate
    # range; N* >= 10^-8 L (u ln2 + ln L). Worst corner: smallest L, u.
    ln2lo = _LNC["ln2"][0]
    lnLlo = ln_bounds(2128)[0]
    check(Fr(4 * 5, 1) <= 6 * (3 * ln2lo + lnLlo),
          "[C0] 4(u+2) <= 6(u ln2 + ln L) at corner (u=3, L=2128)")
    check(4 * 2128 * 5 >= 8000, "[C0] n >= 8000 on the gate range")

    # ---- text / scope checks
    note = open("docs/research/x10-o5-gate-506.md").read()
    check("O5 stays **OPEN**" in note, "[H] note keeps O5 OPEN")
    check("P <= 1/3" in note, "[H] note states the gate")
    check("206" in note, "[H] note states the exact range endpoint")
    check("evidence only" in note, "[H] [G] labelled evidence only")
    gap = open("docs/research/m2-gap-map-506.md").read()
    check("x10-o5-gate-506.md" in gap, "[H] gap map cites the gate note")
    json.dump({k: str(Pval[k]) for k in Pval},
              open(HERE + "/gate_audit_Pval.json", "w"))


# ------------------------------------------------------------- stage floats
def stage_floats():
    print("== [audit floats] float64 evidence block (my own engine)",
          flush=True)
    Pval = {int(k): Fr(v)
            for k, v in json.load(open(HERE + "/gate_audit_Pval.json")).items()}

    def step_float(tr, aj):
        M = np.zeros((NST, NST))
        W = {c: (19 / 20 if c == tr else 1 / 60) for c in ALPHA}
        for a in range(NST):
            row = TRANS[a]
            for ci, c in enumerate(ALPHA):
                b = row[ci]
                ob = OUT[b]
                if ob == 0 or (aj is not None and ob == (1 << aj)):
                    M[a, b] += W[c]
        return M

    SP = {(c, j): step_float(c, j) for c in ALPHA for j in [None] + list(range(16))}

    def prod(steps):
        M = np.eye(NST)
        for (tr, aj) in steps:
            M = M @ SP[(tr, aj)]
        return M

    Qf = prod([(SEQO[i], None) for i in range(16)])
    Bnof = prod([(SEQB[i], None) for i in range(16)])
    Bspecf = prod([(SEQB[t], 15 - t) for t in range(16)])
    Mrf = [prod(mr_steps(r)) for r in range(16)]
    Msumf = sum(Mrf)
    A1 = [prod(near1_steps(s)) for s in range(16)]
    A2 = [prod(near2_steps(u)) for u in range(16)]
    Anearf = sum(A1) + sum(A2)
    KMAX = 413
    Wp, P0f, farT = {}, {}, {}
    Qp = np.eye(NST)
    Top = Msumf.copy()
    Q1 = Qf.copy()
    for k in range(1, KMAX + 1):
        if k >= 25:
            Wp[k] = np.trace(Bnof @ Qp)
            P0f[k] = np.trace(Bspecf @ Qp) - Wp[k]
        Qp = Qp @ Qf
    Qp = np.eye(NST)
    for n in range(0, KMAX - 2):
        k = n + 3
        if k >= 25:
            farT[k] = np.trace(Bnof @ Top)
        Q2 = Q1 @ Qf
        Top = Top @ Qf + Q1 @ Msumf
        Q1 = Q2
    powers = [np.eye(NST)]
    Qp = np.eye(NST)
    for _ in range(KMAX):
        Qp = Qp @ Qf
        powers.append(Qp)
    Ptot = {}
    for k in range(25, KMAX + 1):
        Ptot[k] = farT[k] + np.trace(Anearf @ powers[k - 2]) - 16 * k * Wp[k]
    for k in (133, 146, 175, 206):
        check(abs(Ptot[k] - float(Pval[k])) < 1e-9,
              "[G] float P(%d) agrees with audit exact P" % k)
    c13 = next(k for k in range(25, KMAX + 1) if Ptot[k] <= 1 / 3)
    c110 = next(k for k in range(25, KMAX + 1) if Ptot[k] <= 0.1)
    print("   float: P<=1/3 first at k=%d; P<=1/10 first at k=%d"
          % (c13, c110), flush=True)
    table = {}
    for k in (133, 146, 160, 175, 188, 200, 206, 250, 413):
        L = 16 * k
        Qk2 = powers[k - 2]
        Wpk = Wp[k]
        farc = []
        for r in range(16):
            T = Mrf[r].copy()
            q1 = Qf.copy()
            for _ in range(k - 3):
                q2 = q1 @ Qf
                T = T @ Qf + q1 @ Mrf[r]
                q1 = q2
            farc.append(np.trace(Bnof @ T) - (k - 2) * Wpk)
        nearc = [0.0] * 16
        for s in range(16):
            nearc[s] += np.trace(A1[s] @ Qk2) - Wpk
        for u in range(16):
            nearc[(L - 16 + u) % 16] += np.trace(A2[u] @ Qk2) - Wpk
        cls = [farc[e] + nearc[e] for e in range(16)]
        check(abs(sum(cls) - Ptot[k]) < 1e-9,
              "[G] class sums reproduce P(%d)" % k)
        Bx = [Bnof @ powers[x] for x in range(k - 1)]
        Ps = [0.0] * L
        for s in range(16):
            Ps[s] = np.trace(A1[s] @ Qk2) - Wpk
            Ps[L - 16 + s] = np.trace(A2[s] @ Qk2) - Wpk
        for r in range(16):
            MQ = [Mrf[r] @ powers[y] for y in range(k - 1)]
            for a in range(1, k - 1):
                Ps[16 * a + r] = np.sum(Bx[a - 1] * MQ[k - a - 2].T) - Wpk
            del MQ
        del Bx
        worst = -1.0
        worst_kind = None
        for q in range(L):
            rr = q - 7
            if rr > L // 2:
                rr -= L
            if abs(rr) < 16:
                continue
            if q % 16 == 15:
                Bv = Ptot[k] - cls[0]
                kind = "C"
            elif q == 7:
                continue
            else:
                Bv = cls[(q - 15) % 16] + Ps[(q - 7) % L]
                kind = "A"
            if Bv > worst:
                worst = Bv
                worst_kind = kind
        check(worst_kind == "C", "[G] worst counter is a C-counter at k=%d" % k)
        mgn = Ptot[k] - 2 * worst - 0.1
        mreq = math.sqrt((math.log(L) + 6 * math.log(2)) / (10 * L))
        table[k] = (Ptot[k], worst, mgn, cls[0], cls[8], tuple(cls))
        print("   float k=%3d P=%.6f BworstT=%.6f margin=%+.6f "
              "mreq3=%.6f class0=%.6f class8=%.6f"
              % (k, Ptot[k], worst, mgn, mreq, cls[0], cls[8]), flush=True)
    check(abs(table[133][0] - 0.186871) < 5e-7, "[G] P(133) display")
    check(abs(table[188][0] - 0.098985) < 5e-7, "[G] P(188) display")
    check(0.352 < Ptot[76] < 0.353, "[G] P(76) = 0.352... display")
    for k in (133, 146, 175, 188, 206):
        frac0 = table[k][3] / table[k][0]
        check(0.97 < frac0 < 0.995,
              "[G] class 0 carries ~98%% of P at k=%d (%.3f)" % (k, frac0))
    check(table[133][3] + table[133][4] < table[133][0],
          "[G] class 0 + class 8 < P at k=133")
    others = [table[133][5][e] for e in range(16) if e not in (0, 8)]
    print("   max other class at k=133: %.8f (class %d)"
          % (max(others), table[133][5].index(max(others))), flush=True)
    check(max(others) <= 0.000042,
          "[G] every other class <= 0.000042 at k=133 (note said 0.000041: "
          "rounded down, repair R-GATE-1)")
    check(all(max(table[k][5][e] for e in range(16) if e not in (0, 8))
              <= max(others) for k in table if k >= 133),
          "[G] the other-class maximum is nonincreasing on the sampled ks")
    for k, want in ((133, 0.002373), (175, 0.001718)):
        check(abs(table[k][1] - want) < 5e-7,
              "[G] Bworst^true(%d) display agrees" % k)
    # per-period decay factor of P_0 is 0.986012 (dominant eigenvalue)
    ratios = [P0f[k + 1] / P0f[k] for k in range(200, 412)]
    check(all(abs(r - 0.986012) < 2e-4 for r in ratios),
          "[G] P_0 per-period ratio ~0.986012 (max dev %.2e)"
          % max(abs(r - 0.986012) for r in ratios))
    json.dump({str(k): [float(x) for x in v[:5]] + [list(v[5])]
               for k, v in table.items()},
              open(HERE + "/gate_audit_floats.json", "w"))


# ------------------------------------------------------------- stage reruninfo
def stage_reruninfo():
    # Regenerate the PACKET's prime list (descending from 5999999) far
    # enough to count it and check its product — no matmuls, so this runs
    # in seconds and checks the "865 primes" display independently.
    print("== [audit reruninfo] packet prime-list shape", flush=True)
    need_bits = (60 ** (16 * 206)).bit_length()
    primes, prod = primes_below(5999999, need_bits)
    print("   packet-style list: %d primes, product bits %d (need %d)"
          % (len(primes), prod.bit_length(), need_bits), flush=True)
    check(len(primes) == 865, "[R] packet prime count is 865")
    check(all(p < 6000000 for p in primes), "[R] packet moduli < 6*10^6")


# ------------------------------------------------------------- stage seam
def stage_seam():
    """Item 4: the seam between the audited far packet (I-FAR) and the gate.

    Thresholds documented by the far packet: 25..126 at every u >= 3 and
    127..132 at u >= 5/6/9/14/27/92.  I re-derive the k = 132 threshold
    from the far packet's displayed exact values P_0(132) = 0.121555506,
    Bworst16(132) = 0.007947348 (each rounded to 9 decimals, so known
    within +-5e-10) by rigorous interval arithmetic on
        u_min = ceil((ln L + 3 ln 2 - 2 A)/(A - ln 2)),  A = 2 L Psi^2,
    and check the combination arithmetic for u >= 92.
    """
    print("== [audit seam] far/gate seam and the u >= 92 figure", flush=True)
    th = {127: 5, 128: 6, 129: 9, 130: 14, 131: 27, 132: 92}
    check(max(th.values()) == 92, "[S] the largest far threshold is 92")
    check(max(th.values()) <= 92,
          "[S] u >= 92 satisfies every far threshold on 127..132")
    check(all(v <= 92 for v in th.values()),
          "[S] no threshold above 92 (so u >= 92 covers 25..132)")
    # k = 132 threshold re-derived from the displayed far values
    kk = 132
    Lk = 16 * kk
    psi_lo = Fr(121555506, 10 ** 9) - Fr(7947348, 10 ** 9) - Fr(1, 10) - Fr(2, 10 ** 9)
    psi_hi = Fr(121555506, 10 ** 9) - Fr(7947348, 10 ** 9) - Fr(1, 10) + Fr(2, 10 ** 9)
    check(psi_lo > 0, "[S] Psi*(132) > 0 from the displayed far values")
    lnL = ln_bounds(Lk)
    ln2b = _LNC["ln2"]

    def ceil_frac(x):
        return -((-x.numerator) // x.denominator)

    # u_min = ceil((ln L + 3 ln 2 - 2A)/(A - ln 2)), A = 2L psi^2
    A_lo = 2 * Lk * psi_lo * psi_lo
    A_hi = 2 * Lk * psi_hi * psi_hi
    check(A_lo > ln2b[1], "[S] A(132) > ln 2 from the displayed far values")
    u_hi = ceil_frac((lnL[1] + 3 * ln2b[1] - 2 * A_lo) / (A_hi - ln2b[0]))
    u_lo = ceil_frac((lnL[0] + 3 * ln2b[0] - 2 * A_hi) / (A_lo - ln2b[1]))
    print("   re-derived k=132 threshold in [%s, %s]" % (u_lo, u_hi),
          flush=True)
    check(u_lo == 92 and u_hi == 92,
          "[S] k=132 threshold is exactly 92 from the far displays")
    # the seam: every k >= 25 is covered at u >= 92
    covered = all(k <= 126 or th.get(k, 0) <= 92 for k in range(25, 133))
    check(covered, "[S] no gap at the seam k=126..133 at u >= 92")
    # the gate covers k >= 133 at every u >= 3, so no k is left out
    check(max(th) + 1 == 133, "[S] far range ends at 132, gate starts at 133")


STAGES = {
    "setup": stage_setup,
    "ident": stage_ident,
    "joints": stage_joints,
    "seam": stage_seam,
    "exact": stage_exact,
    "floats": stage_floats,
    "reruninfo": stage_reruninfo,
}


def main():
    t0 = time.time()
    args = sys.argv[1:]
    if args[:1] == ["crt"]:
        which, total = int(args[1]), int(args[2])
        stage_crt(which, total)
    else:
        for name in (args or ["setup", "ident", "joints", "exact",
                              "floats", "reruninfo"]):
            STAGES[name]()
    print("== AUDIT SUMMARY: %d checks, %d failed (%.1fs, maxrss %d MB)"
          % (CHECKS, len(FAILURES), time.time() - t0, rss_mb()))
    for m in FAILURES:
        print("   FAILED:", m)
    sys.exit(1 if FAILURES else 0)


if __name__ == "__main__":
    main()
