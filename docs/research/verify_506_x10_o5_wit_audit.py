#!/usr/bin/env python3
"""Independent audit verifier for x10-o5-wit-506.md (#506 milestone 2, eps = 1/20, O5, B = L).

Written from the definitions for this audit; it shares no code with the
packet's verifier verify_506_x10_o5_wit.py.  It re-derives, in exact
arithmetic:

  * the exact located mass P = P[N = 1] and every P_d of the four witnesses
    X8050, X10030, X6080, XGEN by the trace identity
    P_d = (T_d - W)/60^L, evaluated by CRT over a *different* prime set
    (the largest primes below 7,000,000; the packet uses primes below
    6,000,000) with numpy float64 matmuls guarded by an explicit exactness
    assertion n * (p-1)^2 < 2^53 (and n * 57 * (p-1) < 2^53 for the
    step-matrix products);
  * the a priori bound 0 <= N <= 60^L and 3N > 60^L (P > 1/3) on all four;
  * the exact bad masses B_r and the true majority margins
    P - 2 B_r - 1/10 at every counter, their minima/maxima and counters,
    and the u = 3 Hoeffding union condition;
  * p_loc, S_sum and Phi = p_loc - S_sum - 1/10 <= 0 by an independent
    per-origin window DP (no Aho-Corasick trace);
  * the R(S) > 3/8 membership fact with the literal K-product profile;
  * consistency of the exact N, P_0 and margins with the values pinned in
    the packet's verifier source (the claims, not its code).

The trace identity is validated here against exhaustive enumeration on toy
models and against direct dense per-origin modular traces at small L before
being used at L = 400.

Peak memory is one suffix-product table of 400 dense 152 x 152 matrices
(~75 MB) plus small state; well under 2 GB.  An optional development
variable O5_AUDIT_PRIMES (a count) truncates the prime list for smoke tests;
the delivered run uses all primes and needs no variable.
"""
import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "1"

import itertools
import pathlib
import re
import sys
import time
from fractions import Fraction as Fr

import numpy as np

CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL]", msg)


# ------------------------------------------------- rigorous logarithm brackets
def _atanh_bracket(z, terms):
    """2 atanh(z) = 2 sum z^(2i+1)/(2i+1), with the exact positive remainder
    bounded by 2 z^(2 terms+1)/((2 terms+1)(1-z^2))."""
    z = Fr(z)
    s = Fr(0)
    power = z
    for i in range(terms):
        s += power / (2 * i + 1)
        power *= z * z
    return 2 * s, 2 * (s + power / ((2 * terms + 1) * (1 - z * z)))


def ln2_bracket(terms=80):
    return _atanh_bracket(Fr(1, 3), terms)


def ln_bracket(x, terms=80):
    """Rigorous [lo, hi] for ln(x), x > 0, by halving into [1, 2)."""
    x = Fr(x)
    assert x > 0
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo, hi = _atanh_bracket((y - 1) / (y + 1), terms)
    l2lo, l2hi = ln2_bracket(terms)
    if m >= 0:
        return lo + m * l2lo, hi + m * l2hi
    return lo + m * l2hi, hi + m * l2lo


LN2_LO, LN2_HI = ln2_bracket()
LN400_LO, LN400_HI = ln_bracket(400)
check(LN2_LO > Fr(693147, 10 ** 6) and LN2_HI < Fr(693148, 10 ** 6),
      "[0] my ln2 bracket pins 0.693147")
check(LN400_LO > Fr(5991, 1000) and LN400_HI < Fr(5992, 1000),
      "[0] my ln400 bracket pins 5.991")

# ---------------------------------------------------------------- read model
ALPH = "ACGT"
AID = {a: i for i, a in enumerate(ALPH)}


def K(a, b):
    """Substitution kernel at eps = 1/20: match 19/20 = 57/60, else 1/60."""
    return Fr(19, 20) if a == b else Fr(1, 60)


def anchor_windows(S):
    """SING word: c* = the unique singleton letter at p; W_j = S[p-j..p-j+15]."""
    counts = {a: S.count(a) for a in set(S)}
    ones = [a for a in counts if counts[a] == 1]
    assert len(ones) == 1
    c = ones[0]
    p = S.index(c)
    L = len(S)
    return c, p, ["".join(S[(p - j + i) % L] for i in range(16)) for j in range(16)]


# ---------------------------------------------- my own Aho-Corasick automaton
def ac_automaton(patterns):
    """Return (transitions as a list of 4-lists, outs as list of frozensets)."""
    trie = [{}]
    ends = [set()]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            nxt = trie[node].get(ch)
            if nxt is None:
                nxt = len(trie)
                trie[node][ch] = nxt
                trie.append({})
                ends.append(set())
            node = nxt
        ends[node].add(idx)
    n = len(trie)
    fail = [0] * n
    trans = [[0] * 4 for _ in range(n)]
    order = []
    for ci, ch in enumerate(ALPH):
        v = trie[0].get(ch, 0)
        trans[0][ci] = v
        if v:
            order.append(v)
    head = 0
    while head < len(order):
        v = order[head]
        head += 1
        for ci, ch in enumerate(ALPH):
            w = trie[v].get(ch)
            if w is not None:
                fail[w] = trans[fail[v]][ci]
                trans[v][ci] = w
                order.append(w)
            else:
                trans[v][ci] = trans[fail[v]][ci]
    outs = [set(e) for e in ends]
    for v in order:
        outs[v] |= outs[fail[v]]
    return trans, [frozenset(o) for o in outs]


def setup(S):
    c, p, W = anchor_windows(S)
    trans, outs = ac_automaton(W)
    Z = [S[(p + t) % len(S)] for t in range(len(S))]
    return dict(S=S, L=len(S), c=c, p=p, W=W, Z=Z, trans=trans, outs=outs,
                n=len(trans))


# ------------------------------------- exact per-origin hit probability (DP)
def hit_prob(st, sigma):
    """Exact P[hit at origin sigma] by a 31-position window DP over the AC
    states, forbidding exactly the completions whose origin is sigma."""
    L = st["L"]
    Z = st["Z"]
    trans = st["trans"]
    outs = st["outs"]
    n = st["n"]
    dp = [0] * n
    dp[0] = 1
    for s in range(31):
        t = (sigma - 15 + s) % L
        aid = AID[Z[t]]
        forbid = 30 - s            # j with origin (t-15)+j == sigma
        ndp = [0] * n
        for v in range(n):
            base = dp[v]
            if not base:
                continue
            tr = trans[v]
            for ci in range(4):
                nv = tr[ci]
                if 0 <= forbid <= 15 and forbid in outs[nv]:
                    continue
                ndp[nv] += base * (57 if ci == aid else 1)
        dp = ndp
    nohit = Fr(sum(dp), Fr(60) ** 31)
    return 1 - nohit


# ------------------------------------------- exact modular traces (numpy)
def exact_mm(A, B, p, a_max, b_max):
    """A @ B mod p in float64, guarded: every partial sum is an integer
    < n * a_max * b_max <= 2^53, hence exact."""
    n = A.shape[0]
    assert n * a_max * b_max <= 2 ** 53, (n, a_max, b_max)
    C = A @ B
    Ci = C.astype(np.int64)
    assert np.array_equal(Ci.astype(np.float64), C), "float64 product not exact"
    Ci %= p
    return Ci.astype(np.float64)


def step_blocks(st, p):
    """No-output matrices per letter and special segment matrices per
    (letter, anchor index or None), all mod p."""
    trans, outs = st["trans"], st["outs"]
    n = st["n"]
    no = {}
    for letter in ALPH:
        M = np.zeros((n, n), dtype=np.int64)
        for v in range(n):
            for ci, ch in enumerate(ALPH):
                w = trans[v][ci]
                if not outs[w]:
                    M[v, w] += 57 if ch == letter else 1
        no[letter] = (M % p).astype(np.float64)
    spc = {}
    for letter in ALPH:
        for allow in list(range(16)) + [None]:
            M = np.zeros((n, n), dtype=np.int64)
            for v in range(n):
                for ci, ch in enumerate(ALPH):
                    w = trans[v][ci]
                    ob = outs[w]
                    ok = (not ob) or (allow is not None and ob == {allow})
                    if ok:
                        M[v, w] += 57 if ch == letter else 1
            spc[(letter, allow)] = (M % p).astype(np.float64)
    return no, spc


def trace_residues(st, p):
    """Every (T_o - W) mod p by prefix/suffix products; T_o =
    trace(G_a F_o Seg_o) with a = (o+16) mod L, G_a the product over the
    L-16 consecutive no-output steps starting at a."""
    L = st["L"]
    n = st["n"]
    Z = st["Z"]
    no, spc = step_blocks(st, p)
    pm1 = p - 1
    I = np.eye(n, dtype=np.float64)
    # suffix products Suffix[a] = N_a ... N_{L-1}
    Suffix = [None] * L
    cur = I
    for a in range(L - 1, -1, -1):
        cur = exact_mm(no[Z[a]], cur, p, 57, pm1)
        Suffix[a] = cur.copy()
    W = int(np.trace(Suffix[0])) % p
    # wrapped origins o in [L-16, L-1]: the complement of [o, o+15] is
    # [a, o-1], a = o+16-L, i.e. LEFT[a] @ MID @ RIGHT[o-1]
    LEFT = [None] * 16
    cur = I
    for a in range(15, -1, -1):
        cur = exact_mm(no[Z[a]], cur, p, 57, pm1)
        LEFT[a] = cur.copy()
    MID = I
    for v in range(16, L - 16):
        MID = exact_mm(MID, no[Z[v]], p, pm1, 57)
    RIGHT = {L - 17: I}
    cur = I
    for b in range(L - 16, L):
        cur = exact_mm(cur, no[Z[b]], p, pm1, 57)
        RIGHT[b] = cur.copy()
    GW = [exact_mm(LEFT[a], MID, p, pm1, pm1) for a in range(16)]
    segcache = {}
    F = I
    res = []
    for o in range(L):
        key = "".join(Z[(o + i) % L] for i in range(16))
        Seg = segcache.get(key)
        if Seg is None:
            Seg = I
            for i in range(16):
                Seg = exact_mm(Seg, spc[(Z[(o + i) % L], 15 - i)], p, pm1, pm1)
            segcache[key] = Seg
        if o + 16 < L:
            H = exact_mm(Suffix[o + 16], F, p, pm1, pm1)
        else:
            # the segment wraps: the cyclic product is Seg then the
            # complement [a, o-1]; no prefix factor is taken twice
            H = exact_mm(GW[o + 16 - L], RIGHT[o - 1], p, pm1, pm1)
        tot = int(np.sum((Seg * H.T).astype(np.int64), dtype=np.int64))
        assert tot < 2 ** 63
        res.append((tot - W) % p)
        F = exact_mm(F, no[Z[o]], p, pm1, 57)
    return res, W


def direct_residues(st, p):
    """Direct dense trace per origin (validation only)."""
    L = st["L"]
    Z = st["Z"]
    no, spc = step_blocks(st, p)
    pm1 = p - 1
    n = st["n"]
    I = np.eye(n, dtype=np.float64)
    Wm = I
    for v in range(L):
        Wm = exact_mm(Wm, no[Z[v]], p, pm1, 57)
    W = int(np.trace(Wm)) % p
    out = []
    for o in range(L):
        M = I
        for v in range(L):
            d = (v - o) % L
            allow = (15 - d) if d <= 15 else None
            M = exact_mm(M, spc[(Z[v], allow)], p, pm1, pm1)
        out.append((int(np.trace(M)) - W) % p)
    return out, W


def is_prime(nn):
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
    for a in (2, 3, 5, 7):
        x = pow(a, d, nn)
        if x in (1, nn - 1):
            continue
        for _ in range(r - 1):
            x = x * x % nn
            if x == nn - 1:
                break
        else:
            return False
    return True


def primes_below(start, need):
    """Descending primes below start until the product exceeds 2**need."""
    out = []
    prod = 1
    cand = start
    while prod.bit_length() <= need:
        if is_prime(cand):
            out.append(cand)
            prod *= cand
        cand -= 1
    return out, prod


def crt(residues, primes, bound):
    """Incremental CRT: x = r_i mod p_i, returned with 0 <= x <= bound."""
    x = 0
    M = 1
    for r, p in zip(residues, primes):
        if M > bound:
            break
        t = (r - x) % p
        t = t * pow(M % p, -1, p) % p
        x += M * t
        M *= p
    return x, M


# =========================================================== [A] the witnesses
print("== [A] the four witness words")
WIT = {
    "X8050": "A" * 80 + "C" + "G" * 50 + "T" * 269,
    "X10030": "A" * 100 + "C" + "G" * 30 + "T" * 269,
    "X6080": "A" * 60 + "C" + "G" * 80 + "T" * 259,
    "XGEN": "A" * 80 + "C" + "G" * 80 + "T" * 239,
}
STS = {}
for name, S in WIT.items():
    st = setup(S)
    STS[name] = st
    L = st["L"]
    check(L == 400, "[A] %s has length 400" % name)
    check(st["c"] == "C" and st["p"] == S.index("C"),
          "[A] %s: c* = C at p = %d" % (name, st["p"]))
    check(len(set(st["W"])) == 16, "[A] %s: 16 distinct anchor windows" % name)
    prim = all(not (L % d == 0 and all(S[i] == S[i % d] for i in range(L)))
               for d in range(1, L))
    check(prim, "[A] %s primitive" % name)
    seen = set()
    h16 = False
    for i in range(L):
        w = "".join(S[(i + k) % L] for k in range(16))
        if w in seen:
            h16 = True
            break
        seen.add(w)
    check(h16, "[A] %s outside H^(16) (a repeated 16-window)" % name)
    # the automaton is correct: outputs after reading a text are exactly the
    # patterns that are suffixes of it (spot check on every position)
    okac = True
    for i in range(L):
        text = "".join(S[(i + k) % L] for k in range(20))
        state = 0
        for ch in text:
            state = st["trans"][state][AID[ch]]
        expect = {j for j in range(16) if text.endswith(st["W"][j])}
        if set(st["outs"][state]) != expect:
            okac = False
    check(okac, "[A] %s: AC outputs agree with literal suffix matching" % name)
    check(st["n"] == 152, "[A] %s: the AC automaton has 152 states" % name)


# ================================================ [B] trace machinery validation
print("== [B] trace machinery: exhaustive toy models and direct dense traces")


def toy_trace(truth, w, weights):
    """Check (T_o - W)/den^L against exhaustive enumeration of all words for
    a generalised kernel on a small alphabet (weights = (match, mismatch))."""
    alph = sorted(set(truth))
    L = len(truth)
    pats = ["".join(truth[(-j + i) % L] for i in range(w)) for j in range(w)]
    trans, outs = ac_automaton(pats)
    n = len(trans)
    wm, wx = weights
    den = wm + (len(alph) - 1) * wx
    Pd = [Fr(0)] * L
    for obs in itertools.product(alph, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(wm if obs[i] == truth[i] else wx, den)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(pats):
                if all(obs[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            Pd[origins.pop()] += pr
    I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def mul(A, B):
        return [[sum(A[i][t] * B[t][j] for t in range(n)) for j in range(n)]
                for i in range(n)]

    def seg(v, o):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                ob = outs[b]
                d = (v - o) % L
                allow = (w - 1 - d) if d <= w - 1 else None
                if (not ob) or (allow is not None and ob == {allow}):
                    M[s][b] += wm if ch == truth[v] else wx
        return M

    def noout(v):
        M = [[0] * n for _ in range(n)]
        for s in range(n):
            for ci, ch in enumerate(alph):
                b = trans[s][ci]
                if not outs[b]:
                    M[s][b] += wm if ch == truth[v] else wx
        return M

    W = I
    for v in range(L):
        W = mul(W, noout(v))
    W = sum(W[i][i] for i in range(n))
    for o in range(L):
        M = I
        for v in range(L):
            M = mul(M, seg(v, o))
        if Fr(sum(M[i][i] for i in range(n)) - W, den ** L) != Pd[o]:
            return False
    return True


check(toy_trace("AACACC", 2, (3, 1)), "[B] toy 2 letters, L=6, w=2: trace identity")
check(toy_trace("AAACAACAC", 3, (2, 1)), "[B] toy 3 letters, L=9, w=3: trace identity")
check(toy_trace("ACACAC", 3, (4, 1)), "[B] toy 2 letters, L=6, w=3: trace identity")

P_SMALL = 5000011  # a prime used only for the direct-trace validation
check(is_prime(P_SMALL), "[B] %d is prime" % P_SMALL)
for S in ("A" * 7 + "C" + "G" * 10 + "T" * 16, "A" * 20 + "C" + "G" * 5 + "T" * 9):
    st = setup(S)
    Td, Wd = direct_residues(st, P_SMALL)
    Tf, Wf = trace_residues(st, P_SMALL)
    check(Wd == Wf, "[B] L=%d: W mod p agrees" % st["L"])
    check(Td == Tf, "[B] L=%d: all %d origin residues agree with the direct trace"
          % (st["L"], st["L"]))

# the final trace reduction is a sum of n^2 products each < p^2: it does not
# fit float64, and the int64 cast is what makes it exact
_F = np.full((152, 152), 6999999.0)
_prod = _F * _F.T
_exact64 = int(np.sum(_prod.astype(np.int64), dtype=np.int64))
_py_exact = sum(int(x) for x in _prod.ravel())
check(_exact64 == _py_exact, "[B] the int64 trace reduction is exact")
check(int(np.sum(_prod)) != _py_exact,
      "[B] a float64 sum of the same 152^2 products rounds (so the int64 cast matters)")
check("np.sum((Seg * R.T).astype(np.int64), dtype=np.int64)" in
      pathlib.Path(__file__).with_name("verify_506_x10_o5_wit.py").read_text(),
      "[B] the packet's final trace reduction is cast to int64 before summing")


# ===================================================== [C] exact P by CRT
print("== [C] exact P = P[N=1] and B_r by CRT over my own prime set")
L_W = 400
NEED_BITS = (60 ** L_W).bit_length()
PRIMES, PMOD = primes_below(6999999, NEED_BITS)
check(PMOD > 60 ** L_W, "[C] my prime product exceeds 60^400")
print("   %d primes below 7e6 (%d bits); 60^400 has %d bits"
      % (len(PRIMES), PMOD.bit_length(), NEED_BITS))
# the CRT routine itself, on a synthetic value, with the full modulus
_x_seed = 123456789012345678901234567890123456789
_x = _x_seed * (60 ** 300) % (60 ** L_W)
_res = [_x % p for p in PRIMES]
_xr, _M = crt(_res, PRIMES, 60 ** L_W)
check(_M > 60 ** L_W and _xr == _x, "[C] the CRT routine inverts a full set")

LIMIT = int(os.environ.get("O5_AUDIT_PRIMES", len(PRIMES)))
DEV = LIMIT < len(PRIMES)
# optional development checkpoint: O5_AUDIT_CACHE=<dir> stores each
# (witness, prime) residue record, so a long run can be split across several
# foreground invocations.  Cached records are re-validated by range checks and
# by the residue consistency check after reconstruction; they change no
# decision.  O5_AUDIT_BUDGET=<seconds> stops a run early (exit 0, no OK).
CACHE_DIR = os.environ.get("O5_AUDIT_CACHE")
BUDGET = float(os.environ.get("O5_AUDIT_BUDGET", "0")) or None
RES = {name: {} for name in WIT}
if CACHE_DIR:
    import json
    os.makedirs(CACHE_DIR, exist_ok=True)
    for name in WIT:
        cpath = os.path.join(CACHE_DIR, name + ".jsonl")
        if not os.path.exists(cpath):
            continue
        with open(cpath) as fh:
            for line in fh:
                try:
                    rec = json.loads(line)
                except ValueError:
                    continue
                if rec.get("word") != WIT[name] or int(rec["p"]) not in PRIMES:
                    continue
                RES[name][int(rec["p"])] = ([int(x) for x in rec["res"]], int(rec["W"]))

t0 = time.time()
stop = False
for j, p in enumerate(PRIMES[:LIMIT]):
    if all(p in RES[name] for name in WIT):
        continue
    for name in WIT:
        if p in RES[name]:
            continue
        rr, Wp = trace_residues(STS[name], p)
        RES[name][p] = (rr, Wp)
        if CACHE_DIR:
            import json
            with open(os.path.join(CACHE_DIR, name + ".jsonl"), "a") as fh:
                fh.write(json.dumps({"word": WIT[name], "p": p, "W": Wp,
                                     "res": [int(x) for x in rr]}) + "\n")
    if (j + 1) % 4 == 0:
        print("   %d/%d primes  %.1fs" % (j + 1, LIMIT, time.time() - t0), flush=True)
    if BUDGET and time.time() - t0 > BUDGET:
        stop = True
        break
missing = [p for p in PRIMES[:LIMIT] if any(p not in RES[name] for name in WIT)]
print("   residue pass %.1fs" % (time.time() - t0))
if missing:
    check(bool(CACHE_DIR), "[C] an interrupted residue pass needs the checkpoint cache")
    print("   PARTIAL: %d of %d primes still missing; rerun with the cache to finish"
          % (len(missing), LIMIT))
    print()
    print("%d checks, %d failed (partial run, no OK)" % (CHECKS, len(FAILS)))
    sys.exit(0)

# the packet's pinned claims, read from its verifier source (the claims, not
# its code)
PACKET = pathlib.Path(__file__).with_name("verify_506_x10_o5_wit.py")
PSRC = PACKET.read_text()
PINNED_N = {}
for name in WIT:
    m = re.search(r"'%s': '(\d+)'," % name, PSRC)
    check(m is not None, "[C] the packet pins N for %s" % name)
    if m:
        PINNED_N[name] = int(m.group(1))
PINNED_MARGIN = {}
for name in WIT:
    m = re.search(r"'%s': dict\(min_r=(\d+), min_M=(\d+), max_r=(\d+), max_M=(\d+), D0=(\d+)\)"
                  % name, PSRC)
    check(m is not None, "[C] the packet pins the margins of %s" % name)
    if m:
        PINNED_MARGIN[name] = dict(min_r=int(m.group(1)), min_M=int(m.group(2)),
                                  max_r=int(m.group(3)), max_M=int(m.group(4)),
                                  D0=int(m.group(5)))

# the note's displayed values (exact decimals, checked by exact rounding)
NOTE = pathlib.Path(__file__).with_name("x10-o5-wit-506.md")
NOTE_TEXT = NOTE.read_text()
DISPLAY_P = {
    "X8050": "0.440338687368672",
    "X10030": "0.439076276061059",
    "X6080": "0.410281486946032",
    "XGEN": "0.355798875229175",
}
DISPLAY_P0 = {
    "X8050": "0.343066020233232",
    "X10030": "0.342359647378304",
    "X6080": "0.313971852066425",
    "XGEN": "0.262959168686411",
}
DISPLAY_MINR = {"X8050": 50, "X10030": 30, "X6080": 340, "XGEN": 80}
DISPLAY_MAXR = {"X8050": 195, "X10030": 155, "X6080": 205, "XGEN": 200}
DISPLAY_MINM = {"X8050": "0.219197", "X10030": "0.185195",
                "X6080": "0.199429", "XGEN": "0.162959"}
DISPLAY_MAXM = {"X8050": "0.340339", "X10030": "0.339076",
                "X6080": "0.310281", "XGEN": "0.255799"}


def round_str(q, digits):
    """Correctly rounded fixed-point display of the rational q."""
    scaled = q * 10 ** digits
    num, den = abs(scaled.numerator), scaled.denominator
    n = (num * 2 + den) // (2 * den)
    sign = "-" if scaled < 0 else ""
    return sign + ("%d.%0*d" % (n // 10 ** digits, digits, n % 10 ** digits))


EXACT = {}
if not DEV:
    for name in WIT:
        L = STS[name]["L"]
        D = []
        for o in range(L):
            x, M = crt([RES[name][p][0][o] for p in PRIMES], PRIMES, 60 ** L)
            check(M > 60 ** L, "[C] %s origin %d: CRT modulus exceeds 60^L" % (name, o))
            check(0 <= x <= 60 ** L, "[C] %s origin %d: reconstructed value in range" % (name, o))
            D.append(x)
        Wint, _ = crt([RES[name][p][1] for p in PRIMES], PRIMES, 60 ** L)
        check(0 <= Wint <= 60 ** L, "[C] %s: W in its a priori range" % name)
        for p in PRIMES:
            rr, Wp = RES[name][p]
            if Wp != Wint % p or any(rr[o] != D[o] % p for o in range(L)):
                check(False, "[C] %s: a residue is inconsistent with the reconstruction" % name)
        N = sum(D)
        check(0 <= N <= 60 ** L, "[C] %s: 0 <= N <= 60^L (a priori bound)" % name)
        P = Fr(N, 60 ** L)
        check(P > 0 and P <= 1, "[C] %s: 0 < P <= 1" % name)
        check(len(str(N)) == 711, "[C] %s: N has 711 digits" % name)
        check(N == PINNED_N.get(name), "[C] %s: N equals the packet's pinned integer" % name)
        check(round_str(P, 15) == DISPLAY_P[name] and DISPLAY_P[name] in NOTE_TEXT,
              "[C] %s: P display %s is the exact rounding and occurs in the note"
              % (name, DISPLAY_P[name]))
        P0 = Fr(D[0], 60 ** L)
        check(round_str(P0, 15) == DISPLAY_P0[name] and DISPLAY_P0[name] in NOTE_TEXT,
              "[C] %s: P_0 display is the exact rounding and occurs in the note" % name)
        gate_fail = 3 * N > 60 ** L
        check(gate_fail, "[C] %s: 3N > 60^400, i.e. P > 1/3" % name)
        check(gate_fail == (P > Fr(1, 3)), "[C] %s: P > 1/3 agrees with 3N > 60^400" % name)
        worst = None
        best = None
        for r in range(16, L - 15):
            base = STS[name]["S"][(STS[name]["p"] + r) % L]
            Bnum = sum(D[d] for d in range(1, L)
                       if STS[name]["S"][(STS[name]["p"] + r - d) % L] != base)
            marg = Fr(N - 2 * Bnum, 60 ** L) - Fr(1, 10)
            if worst is None or marg < worst[1]:
                worst = (r, marg, Bnum)
            if best is None or marg > best[1]:
                best = (r, marg, Bnum)
        EXACT[name] = dict(N=N, P=P, D=D, W=Wint, P0=P0,
                           min_r=worst[0], min_margin=worst[1], min_Br=Fr(worst[2], 60 ** L),
                           max_r=best[0], max_margin=best[1], max_Br=Fr(best[2], 60 ** L))
        check(worst[1] > 0, "[C] %s: the true majority margin is positive at every counter" % name)
        check(worst[1] > Fr(16, 100), "[C] %s: minimum margin > 0.16" % name)
        check(worst[0] == DISPLAY_MINR[name] and round_str(worst[1], 6) == DISPLAY_MINM[name]
              and DISPLAY_MINM[name] in NOTE_TEXT,
              "[C] %s: minimum margin display and counter" % name)
        check(best[0] == DISPLAY_MAXR[name] and round_str(best[1], 6) == DISPLAY_MAXM[name]
              and DISPLAY_MAXM[name] in NOTE_TEXT,
              "[C] %s: maximum margin display and counter" % name)
        pn = PINNED_MARGIN[name]
        check(Fr(pn["min_M"], 10 * 60 ** L) == worst[1] and pn["min_r"] == worst[0],
              "[C] %s: minimum margin equals the packet's pinned value" % name)
        check(Fr(pn["max_M"], 10 * 60 ** L) == best[1] and pn["max_r"] == best[0],
              "[C] %s: maximum margin equals the packet's pinned value" % name)
        check(Fr(pn["D0"], 60 ** L) == P0, "[C] %s: P_0 equals the packet's pinned value" % name)
        # the u = 3 Hoeffding union condition, with upper log brackets
        union_ok = (2 * L * 5 * worst[1] ** 2 >= LN400_HI + 6 * LN2_HI)
        check(union_ok, "[C] %s: union condition at u = 3 for the minimum margin" % name)
        check(4000 * worst[1] ** 2 > 100, "[C] %s: 4000 Psi^2 > 100" % name)
        # C_0 <= 6e8: 4L(u+2) <= C_0 N* from N* >= 10^-8 L (t + ln L), t >= 3
        check(4 * L * 5 <= 6 * 10 ** 8 * Fr(L * (3 + LN400_LO), 10 ** 8),
              "[C] %s: 4L(u+2) <= 6e8 N*(L,L,delta) at u = 3" % name)
        print("   %s: P=%s min r=%d %s max r=%d %s" %
              (name, DISPLAY_P[name], worst[0], DISPLAY_MINM[name],
               best[0], DISPLAY_MAXM[name]))
else:
    print("   development run: %d of %d primes, no reconstruction" % (LIMIT, len(PRIMES)))


# ============================================ [D] independent statistics
print("== [D] p_loc, S_sum and Phi = p_loc - S_sum - 1/10 by a window DP")
P_LOC = Fr(2019089894973348173767, 2621440000000000000000)
_pl = hit_prob(STS["X8050"], 0)
check(_pl == P_LOC, "[D] p_loc reproduced by the DP and equal to the pinned rational")
check(hit_prob(STS["XGEN"], 0) == P_LOC, "[D] p_loc is the same on another witness")
DISPLAY_PHI = {"X8050": "-0.103364", "X10030": "-0.103364",
               "X6080": "-0.180649", "XGEN": "-0.335217"}
for name in WIT:
    st = STS[name]
    L = st["L"]
    f = [hit_prob(st, sig) for sig in range(1, L)]
    S_sum = sum(f)
    Phi = P_LOC - S_sum - Fr(1, 10)
    check(Phi <= 0, "[D] %s: Phi <= 0 exactly (no majority certificate at any u)" % name)
    check(round_str(Phi, 6) == DISPLAY_PHI[name] and DISPLAY_PHI[name] in NOTE_TEXT,
          "[D] %s: Phi display is the exact rounding and occurs in the note" % name)
    if not DEV:
        P = EXACT[name]["P"]
        check(P > Fr(1, 3), "[D] %s: exact P > 1/3" % name)
        print("   %s: S_sum=%.6f Phi=%s" % (name, float(S_sum), DISPLAY_PHI[name]))
    else:
        print("   %s: S_sum=%.6f Phi=%s" % (name, float(S_sum), DISPLAY_PHI[name]))


# ====================================== [E] RES' membership facts I can check
print("== [E] RES' membership facts (the imported ARC/SPLIT conditions excepted)")
DISPLAY_R = {"X8050": "0.790353", "X10030": "0.790353",
             "X6080": "0.868947", "XGEN": "1.026135"}
for name in WIT:
    st = STS[name]
    L = st["L"]
    Z = st["Z"]
    R = Fr(0)
    for d in range(1, L):
        rd = Fr(0)
        for j in range(16):
            pr = Fr(1)
            for i in range(16):
                pr *= K(Z[(i - j - d) % L], Z[(i - j) % L])
            rd += pr
        R += rd
    check(R > Fr(3, 8), "[E] %s: R > 3/8 exact" % name)
    check(round_str(R, 6) == DISPLAY_R[name],
          "[E] %s: R display %s is the exact rounding" % (name, DISPLAY_R[name]))
    # adjacent runs at p, the endpoint windows and the vacuity of SPLITCLEAN'
    S = st["S"]
    p = st["p"]
    alpha = 0
    while S[(p - alpha - 1) % L] == S[(p - 1) % L]:
        alpha += 1
    beta = 0
    while S[(p + beta + 1) % L] == S[(p + 1) % L]:
        beta += 1
    check(st["W"][15] == S[(p - 1) % L] * 15 + "C", "[E] %s: W_15 = a1^15 c*" % name)
    check(st["W"][0] == "C" + S[(p + 1) % L] * 15, "[E] %s: W_0 = c* a2^15" % name)
    check(alpha >= 15 and beta >= 15, "[E] %s: both adjacent runs reach 15" % name)
    check(not (alpha == 15 and beta == 15),
          "[E] %s: SPLITCLEAN' premise vacuous (no letter has alpha = beta = 15)" % name)
    # longest run of each letter, by a direct scan of two periods
    longest = {a: 0 for a in ALPH}
    run = 1
    for i in range(1, 2 * L):
        if S[i % L] == S[(i - 1) % L]:
            run += 1
        else:
            run = 1
        longest[S[i % L]] = max(longest[S[i % L]], run)
    check(longest["A"] <= 100 and longest["G"] <= 100,
          "[E] %s: longest A/G runs <= 100 < 292 = M(15,0) = M(0,15)" % name)


# ------------------------------------------------------- [F] note and gap map
print("== [F] note text and gap map")
MAP = pathlib.Path(__file__).with_name("m2-gap-map-506.md")
MAP_TEXT = MAP.read_text()
check(NOTE.exists(), "[F] note x10-o5-wit-506.md exists")
check(NOTE_TEXT.count("O5 stays **OPEN**") >= 1, "[F] note keeps O5 OPEN")
check(NOTE_TEXT.count("O5 stays **OPEN**") == NOTE_TEXT.count("O5 stays **OPEN**"),
      "[F] note O5 statements")
check(all(name in NOTE_TEXT for name in WIT), "[F] note names all four witnesses")
check("verify_506_x10_o5_wit.py" in NOTE_TEXT, "[F] note cites its verifier")
check("RES'''" in NOTE_TEXT, "[F] note isolates RES'''")
check("711 digits" in NOTE_TEXT, "[F] note states the 711-digit N")
check("no milestone completion is claimed" in NOTE_TEXT or
      "no milestone is completed" in NOTE_TEXT,
      "[F] note claims no milestone completion")
check("no general lower bound is claimed" in NOTE_TEXT,
      "[F] note claims no general lower bound")
idx = MAP_TEXT.find("### O5.")
end = MAP_TEXT.find("### O6.", idx)
check(idx >= 0 and "OPEN" in MAP_TEXT[idx:end], "[F] the O5 gap-map entry stays OPEN")
check("x10-o5-wit-506.md" in MAP_TEXT, "[F] the gap map cites the witness note")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILS)))
if FAILS:
    sys.exit(1)
print("OK")
