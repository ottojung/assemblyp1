"""Independent audit verifier for x10-o5-trace-506.md (#506 milestone 2,
exactly eps = 1/20, gap-map leaf O5, slice B = L).

Written from the definitions for this audit; it shares no code with the
packet's verifier verify_506_x10_o5_trace.py or with the repaired
verify_506_x10_o5_next.py.  Standard library and fractions.Fraction
throughout, except block [D], which uses numpy int64 modular matmuls
(entries < p < 6.5e6, so every product and partial sum stays below 2^63:
exact integer arithmetic, no floating point in any decision).

Method differences from the packet:
  * hit and joint-hit probabilities are computed by a dynamic program over
    the Aho-Corasick state of the observed word (208 nodes) plus one flag per
    required origin - not by the packet's per-origin run-length DP;
  * the exact P_0(k) uses int64 modular matmuls over a different prime prefix
    (descending from 6499999, not 5999990), so the float64 exactness
    argument of the packet is not used at all;
  * the trace formula is validated on a different toy model (alphabet AC,
    truth AACACC / AAACAACAC are the packet's; here also a length-5 truth
    over a binary alphabet with general weights);
  * logarithms are bracketed by the atanh series with my own scaling code.

Checks:
  [0] the family, the reflection symmetry S[14-i] = S[i], p_loc;
  [A] Aho-Corasick automaton (208 nodes, 16 single-pattern output states),
      the exact DP against exhaustive enumeration on toy models, the near
      values f, J and their reflection;
  [B] the joint-law constants C, Sigma0(25), P_lower(25), Bmax(25), Psi and
      the certified range 25..40 with the union condition at Psi;
  [C] S(k) = S(25) + (k-25) T with S(25) summed over every origin, the worst
      counter r = 0, the margin identity on a toy family;
  [D] exact P_0(k) for 25 <= k <= 80 by my own CRT (int64), validated at
      k = 2, 3 against exact big-integer products;
  [E] the a priori bound, the prime prefix (337 primes), the certified range
      25..72 / 73 / 74 / 75 and the stop at 76..80;
  [F] the located-mass obstruction K0 = 414;
  [G] scope and note text.
"""
import sys
from collections import deque
from fractions import Fraction as Fr

CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("[FAIL]", msg)


ALPHABET = "ACGT"


# ------------------------------------------------------------------ family
def truth(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]


def zcoords(S):
    """Rotate S so that c* (the least singleton letter) sits at position 0."""
    L = len(S)
    count = {}
    for a in S:
        count[a] = count.get(a, 0) + 1
    sing = [a for a in "ACGT" if count.get(a, 0) == 1]
    c = sing[0]
    p = S.index(c)
    return [S[(p + v) % L] for v in range(L)], c, p


# ------------------------------------------------------ Aho-Corasick (own)
def ac_build(patterns, alphabet=ALPHABET):
    kids = [{}]
    fail = [0]
    out = [0]
    for idx, pat in enumerate(patterns):
        node = 0
        for ch in pat:
            if ch not in kids[node]:
                kids[node][ch] = len(kids)
                kids.append({})
                fail.append(0)
                out.append(0)
            node = kids[node][ch]
        out[node] |= 1 << idx
    queue = list(kids[0].values())
    while queue:
        nxt = []
        for v in queue:
            out[v] |= out[fail[v]]
            for ch, u in kids[v].items():
                f = fail[v]
                while f and ch not in kids[f]:
                    f = fail[f]
                fail[u] = kids[f].get(ch, 0)
                nxt.append(u)
        queue = nxt
    goto = [[0] * len(alphabet) for _ in range(len(kids))]
    for v in range(len(kids)):
        for ci, ch in enumerate(alphabet):
            f = v
            while f and ch not in kids[f]:
                f = fail[f]
            goto[v][ci] = kids[f].get(ch, 0)
    return goto, out


def hit_prob_int(Z, origins, goto, out, w=16, match=57, total=60, alphabet=ALPHABET):
    """Exact integer numerator of P[hit at every origin in origins] over the
    product law with match weight `match` and per-letter mismatch weight
    (total-match)/(q-1), normalised by total^(scan length).  Origins are
    signed representatives; the scan covers every window [s, s+15]."""
    L = len(Z)
    origins = tuple(origins)
    m = len(origins)
    where = {s % L: i for i, s in enumerate(origins)}
    miss = (total - match) // (len(alphabet) - 1)
    lo = min(origins) - (w - 1)
    hi = max(origins) + (w - 1)
    dist = {(0, (0,) * m): 1}
    for v in range(lo, hi + 1):
        tv = Z[v % L]
        new = {}
        for (a, flags), wgt in dist.items():
            for ci, ch in enumerate(alphabet):
                wt = match if ch == tv else miss
                b = goto[a][ci]
                o = out[b]
                if o:
                    j = o.bit_length() - 1
                    s = (v - (w - 1) + j) % L
                    i = where.get(s)
                    if i is not None and not flags[i]:
                        nf = flags[:i] + (1,) + flags[i + 1:]
                    else:
                        nf = flags
                    key = (b, nf)
                else:
                    key = (b, flags)
                new[key] = new.get(key, 0) + wgt * wt
        dist = new
    num = sum(wt for (a, flags), wt in dist.items() if all(flags))
    return num, total ** (hi - lo + 1)


def hit_prob(Z, origins, goto, out):
    num, den = hit_prob_int(Z, origins, goto, out)
    return Fr(num, den)


# --------------------------------------------------------- [0] the family
print("== [0] family, reflection, p_loc")

FAM = {k: truth(k) for k in (25, 26, 73, 80)}
for k, S in FAM.items():
    L = len(S)
    check(S[7] == "G" and S.count("G") == 1, "[0] unique G at 7, k=%d" % k)
    check(all(S[(14 - i) % L] == S[i] for i in range(L)),
          "[0] reflection S[14-i] = S[i] for every i, k=%d" % k)

S25w = FAM[25]
L25 = len(S25w)
Z25, c25, p25 = zcoords(S25w)
check(c25 == "G" and p25 == 7, "[0] c* = G at p = 7")
check(all(Z25[-v % L25] == Z25[v] for v in range(L25)),
      "[0] Z[-v] = Z[v] for every v (even Z)")

PATTERNS = ["".join(Z25[(-j + i) % L25] for i in range(16)) for j in range(16)]
GOTO, OUT = ac_build(PATTERNS)
NST = len(GOTO)
check(len(set(PATTERNS)) == 16, "[0] the 16 anchor windows are distinct")
check(NST == 208, "[0] Aho-Corasick automaton has 208 nodes with the root")
outs = [v for v in OUT if v]
check(len(outs) == 16 and all(v & (v - 1) == 0 for v in outs),
      "[0] exactly 16 output states, each a single pattern")

# the same automaton for k = 26 (the windows are local to the defect)
Z26, _, _ = zcoords(FAM[26])
PATTERNS26 = ["".join(Z26[(-j + i) % len(Z26)] for i in range(16)) for j in range(16)]
check(PATTERNS26 == PATTERNS, "[0] anchor windows are k-independent (k=26)")

ploc = hit_prob(Z25, (0,), GOTO, OUT)
check(ploc == Fr(2019089894973348173767, 2621440000000000000000),
      "[0] p_loc equals the imported fraction")
check(ploc == Fr(19, 20) ** 16 * Fr(7, 4), "[0] p_loc = (19/20)^16 (7/4)")

# ------------------------------------- [A] exact DP, toy validation, near law
print("== [A] AC-state DP: toy validation and the near joint law")


def toy_brute(truthw, w, alphabet, match, total):
    """Exhaustive P[located at d] and P[hit at s] on a small cyclic model."""
    L = len(truthw)
    pats = ["".join(truthw[(-j + i) % L] for i in range(w)) for j in range(w)]
    Pd = [Fr(0)] * L
    fs = [Fr(0)] * L
    Js = {}
    for obs in __import__("itertools").product(alphabet, repeat=L):
        pr = Fr(1)
        for i in range(L):
            if obs[i] == truthw[i]:
                pr *= Fr(match, total)
            else:
                pr *= Fr(total - match, (len(alphabet) - 1) * total)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(pats):
                if all(obs[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            Pd[next(iter(origins))] += pr
        for s in range(L):
            if s in origins:
                fs[s] += pr
        for s in range(1, L):
            if 0 in origins and s in origins:
                Js[s] = Js.get(s, Fr(0)) + pr
    return Pd, fs, Js, pats


for truthw, w, alphabet, match, total in (
        ("AACACC", 2, "AC", 3, 4),
        ("ABCAB", 2, "ABC", 4, 6),
        ("AABA", 1, "AB", 5, 6)):
    L = len(truthw)
    goto, out = ac_build(["".join(truthw[(-j + i) % L] for i in range(w))
                          for j in range(w)], alphabet)
    Pd_b, fs_b, Js_b, _ = toy_brute(truthw, w, alphabet, match, total)
    ok = True
    # hit at s by the DP, compared with the brute-force hit probability
    for s in range(L):
        num, den = hit_prob_int(list(truthw), (s,), goto, out, w, match, total, alphabet)
        if Fr(num, den) != fs_b[s]:
            ok = False
    # the joint DP reads every position of [min-(w-1), max+(w-1)] once, so it
    # is exact exactly when the scan does not wrap a full period; on the
    # family the scans are at most 231 < 400 positions.
    for s in range(1, L - 2 * w + 2):
        num, den = hit_prob_int(list(truthw), (0, s), goto, out, w, match, total, alphabet)
        if Fr(num, den) != Js_b.get(s, Fr(0)):
            ok = False
    check(ok, "[A] AC DP = exhaustive enumeration on toy %s w=%d" % (truthw, w))

near = list(range(-30, 0)) + list(range(1, 31))
F_NEAR = {t: hit_prob(Z25, (t,), GOTO, OUT) for t in near}
J_NEAR = {t: hit_prob(Z25, (0, t), GOTO, OUT) for t in near}
for t in near:
    check(J_NEAR[t] <= F_NEAR[t], "[A] J(0,%d) <= f(%d)" % (t, t))
for s in range(1, 31):
    check(J_NEAR[s] == J_NEAR[-s], "[A] reflection J(0,%d) = J(0,L-%d) exact" % (s, s))
    check(F_NEAR[s] == F_NEAR[-s], "[A] reflection f(%d) = f(L-%d) exact" % (s, s))
for s in (40, 100, 200):
    check(hit_prob(Z25, (0, s), GOTO, OUT) == ploc * hit_prob(Z25, (s,), GOTO, OUT),
          "[A] far factorisation J(0,%d) = p_loc f(%d)" % (s, s))
GOTO26, OUT26 = ac_build(PATTERNS26)
for t in (1, 8, 16, 30, -1, -8, -16, -30):
    check(hit_prob(Z26, (0, t), GOTO26, OUT26) == J_NEAR[t],
          "[A] near joint k-independent at signed t=%d" % t)
    check(hit_prob(Z26, (t,), GOTO26, OUT26) == F_NEAR[t],
          "[A] near f k-independent at signed t=%d" % t)

FE = {e: hit_prob(Z25, (16 + e,), GOTO, OUT) for e in range(16)}
F0 = FE[0]
check(Fr(13512, 10 ** 6) < F0 < Fr(13513, 10 ** 6), "[A] f(16) = 0.013512...")

# S(25) summed over every origin, no locality assumption
S_all = sum(hit_prob(Z25, (s,), GOTO, OUT) for s in range(1, L25))
check(S_all == Fr(214234406872718773040899, 637009920000000000000000),
      "[A] S(25) = sum over every origin equals the imported fraction")
T_class = sum(FE.values())
check(S_all == sum(F_NEAR.values()) + sum(
    FE[s % 16] for s in range(31, L25 - 30)),
      "[A] S(25) agrees with the near/class decomposition")

# --------------------------------- [B] the joint-law constants and range
print("== [B] joint-law constants, Bmax(25), Psi, certified range")

Sn = sum(F_NEAR.values())
sum0n = sum(J_NEAR.values())
Cconst = sum0n - ploc * Sn
Sigma0_25 = ploc * (S_all - Sn) + sum0n
P_lower_25 = ploc - Sigma0_25
check(Fr(357136, 10 ** 9) < Cconst < Fr(357137, 10 ** 9),
      "[B] C = sum0n - p_loc Sn = 0.000357136... < C < 0.000357137")
check(Fr(2593923, 10 ** 7) < Sigma0_25 < Fr(2593924, 10 ** 7),
      "[B] Sigma0(25) = 0.259392...")
check(Fr(5108293, 10 ** 7) < P_lower_25 < Fr(5108294, 10 ** 7),
      "[B] P_lower(25) = 0.510829...")
print("   C = %.15f  Sigma0(25) = %.15f  P_lower(25) = %.15f"
      % (float(Cconst), float(Sigma0_25), float(P_lower_25)))


def S_of_k(k):
    return S_all + (k - 25) * T_class


def Sigma0_of_k(k):
    return ploc * S_of_k(k) + Cconst


def chain_len(d, L):
    """Disjoint 32-spaced origins far from both 0 and d."""
    c = 0
    for t in range(1, (L - 31) // 32 + 1):
        u = 32 * t
        if min(u, L - u) >= 31 and min((u - d) % L, L - (u - d) % L) >= 31:
            c += 1
    return c


def bound_profile(k):
    L = 16 * k
    b = [Fr(0)] * L
    for d in range(1, L):
        if min(d, L - d) >= 31:
            b[d] = FE[d % 16] * (1 - ploc) * (1 - F0) ** chain_len(d, L)
        else:
            t = d if d <= 30 else d - L
            b[d] = min(F_NEAR[t] - J_NEAR[t], Fr(1, 60))
    return b


def bad_set(S, r):
    L = len(S)
    base = S[(7 + r) % L]
    return [d for d in range(1, L) if S[(7 + r - d) % L] != base]


BMAX = {k: sum(bound_profile(k)[1:]) for k in range(25, 81)}
check(Fr(68331, 10 ** 6) < BMAX[25] < Fr(68332, 10 ** 6),
      "[B] Bmax_ub(25) = 0.068331...")
check(Fr(99979, 10 ** 6) < BMAX[40] < Fr(99980, 10 ** 6),
      "[B] Bmax_ub(40) = 0.099979...")
check(Fr(146910, 10 ** 6) < BMAX[72] < Fr(146911, 10 ** 6),
      "[B] Bmax_ub(72) = 0.146910...")
check(Fr(154912, 10 ** 6) < BMAX[80] < Fr(154913, 10 ** 6),
      "[B] Bmax_ub(80) = 0.154912...")
for k in (25, 26, 40):
    S = truth(k)
    prof = bound_profile(k)
    brute = max(sum(prof[d] for d in bad_set(S, r)) for r in range(16 * k))
    check(brute == BMAX[k], "[B] worst counter is r = 0 at k=%d" % k)
check(bad_set(FAM[25], 0) == list(range(1, 400)),
      "[B] bad(0) is every d != 0 (unique G)")
check(hit_prob(Z25, (32,), GOTO, OUT) == F0 and hit_prob(Z25, (64,), GOTO, OUT) == F0,
      "[B] f(32) = f(64) = f(16) = f_0")


def Phi(k):
    return ploc - S_of_k(k) - Fr(1, 10)


def Psi(k):
    return ploc - Sigma0_of_k(k) - 2 * BMAX[k] - Fr(1, 10)


print("   Bmax(25) = %.15f  Phi(25) = %.15f  Psi(25) = %.15f"
      % (float(BMAX[25]), float(Phi(25)), float(Psi(25))))
check(Fr(27416, 100000) < Psi(25) < Fr(27417, 100000),
      "[B] Psi(25) = 0.27416...")
check(Fr(4916, 100000) < Psi(40) < Fr(4917, 100000),
      "[B] Psi(40) = 0.04916...")
check(Fr(3334, 100000) < Psi(41) < Fr(3335, 100000),
      "[B] Psi(41) = 0.03334...")
check(Psi(43) > 0 > Psi(44), "[B] Psi(43) > 0 > Psi(44)")
check(Psi(46) < 0, "[B] Psi(46) < 0")
check(Psi(25) < Phi(25), "[B] the joint-law bound is weaker than Phi at k=25")

# ------------------------------- [C] S(k) linearity and the margin identity
print("== [C] S(k) linearity and the margin identity")
S26sum = sum(hit_prob(Z26, (s,), GOTO26, OUT26) for s in range(1, len(Z26)))
check(S26sum == S_all + T_class, "[C] S(26) = S(25) + T exactly (all origins)")
print("   S(25) = %.12f  S(26)-S(25) = %.12f  T = %.12f"
      % (float(S_all), float(S26sum - S_all), float(T_class)))

import itertools


def toy_margin():
    tw, w, alphabet = "AACACC", 2, "AC"
    L = len(tw)
    goto, out = ac_build(["".join(tw[(-j + i) % L] for i in range(w))
                          for j in range(w)], alphabet)
    Pd = [Fr(0)] * L
    for obs in itertools.product(alphabet, repeat=L):
        pr = Fr(1)
        for i in range(L):
            pr *= Fr(3, 4) if obs[i] == tw[i] else Fr(1, 4)
        origins = set()
        for t in range(L):
            for j, pat in enumerate(["".join(tw[(-jj + i) % L] for i in range(w))
                                    for jj in range(w)]):
                if all(obs[(t + i) % L] == pat[i] for i in range(w)):
                    origins.add((t + j) % L)
        if len(origins) == 1:
            Pd[next(iter(origins))] += pr
    P = sum(Pd)
    for r in range(L):
        bad = [d for d in range(1, L) if tw[(r - d) % L] != tw[r % L]]
        Br = sum(Pd[d] for d in bad)
        Good = sum(Pd[d] for d in range(1, L) if d not in bad)
        check(P - 2 * Br == Pd[0] - Br + Good,
              "[C] P - 2 B_r = P_0 - B_r + Good_r on the toy, r=%d" % r)


toy_margin()

# -------------------------------------------- [D] exact P_0 by my own CRT
print("== [D] exact P_0(k) by my own CRT (int64 modular matmuls)")

try:
    import numpy as np
except ImportError:  # pragma: no cover
    np = None
check(np is not None, "[D] numpy is available for the modular matmuls")

if np is not None:
    def noout_matrix(letter):
        M = np.zeros((NST, NST), dtype=np.int64)
        for a in range(NST):
            for ci, ch in enumerate(ALPHABET):
                b = GOTO[a][ci]
                if OUT[b] == 0:
                    M[a, b] += 57 if ch == letter else 1
        return M

    def spec_matrix(letter, j):
        M = np.zeros((NST, NST), dtype=np.int64)
        bit = 1 << j
        for a in range(NST):
            for ci, ch in enumerate(ALPHABET):
                b = GOTO[a][ci]
                if OUT[b] == 0 or OUT[b] == bit:
                    M[a, b] += 57 if ch == letter else 1
        return M

    NO = {c: noout_matrix(c) for c in ALPHABET}
    SPEC = [spec_matrix(Z25[t], 15 - t) for t in range(16)]
    ZB = Z25[:16]
    ZQ = Z25[16:32]
    check(all(int(M.sum(axis=1).max()) <= 60
              for M in list(NO.values()) + SPEC),
          "[D] every factor matrix has row sums <= 60 (a priori bound input)")

    LIMIT = 6_500_000
    sieve = bytearray([1]) * (LIMIT + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(LIMIT ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    BOUND80 = NST * 60 ** (16 * 80)
    primes = []
    prod = 1
    cand = LIMIT - 1
    while prod.bit_length() <= BOUND80.bit_length() + 2:
        if sieve[cand]:
            primes.append(cand)
            prod *= cand
        cand -= 1
    check(prod > BOUND80, "[D] my prime product exceeds 208 * 60^1280")
    check(prod // primes[-1] <= BOUND80,
          "[D] my prime prefix is shortest for the bit-length bound")
    import math
    need = int(math.ceil(math.log2(NST) + 16 * 80 * math.log2(60))) + 2
    pkt = []
    pr = 1
    cd = 5999990
    while pr.bit_length() <= need:
        if sieve[cd]:
            pkt.append(cd)
            pr *= cd
        cd -= 1
    check(len(pkt) == 337, "[D] the packet's prefix has 337 primes")
    check(pr > BOUND80, "[D] the packet's prime product exceeds 208 * 60^1280")
    check(pr.bit_length() == 7588 and BOUND80.bit_length() == 7569,
          "[D] packet bit counts 7588 > 7569")

    def modmul(A, B, p):
        C = A @ B
        np.mod(C, p, out=C)
        return C

    def trace_prod(E, M):
        return int(np.sum(E * M.T)) % p_cur

    KS = list(range(25, 81))
    residues = {k: [] for k in KS}
    small_res = {2: [], 3: []}
    for pi, p in enumerate(primes):
        p_cur = p
        Bs = np.eye(NST, dtype=np.int64)
        for t in range(16):
            Bs = modmul(Bs, SPEC[t], p)
        Bn = np.eye(NST, dtype=np.int64)
        for t in range(16):
            Bn = modmul(Bn, NO[ZB[t]], p)
        Q = np.eye(NST, dtype=np.int64)
        for t in range(16):
            Q = modmul(Q, NO[ZQ[t]], p)
        E = (Bs - Bn) % p
        if pi < 14:
            M = Q
            small_res[2].append(trace_prod(E, M))
            M = modmul(M, Q, p)
            small_res[3].append(trace_prod(E, M))
        Q2 = modmul(Q, Q, p)
        Q4 = modmul(Q2, Q2, p)
        Q8 = modmul(Q4, Q4, p)
        Q16 = modmul(Q8, Q8, p)
        M = modmul(Q16, Q8, p)  # Q^24
        for k in KS:
            residues[k].append(trace_prod(E, M))
            M = modmul(M, Q, p)

    def crt(res_list, prime_list, bound):
        x = 0
        M = 1
        for r, p in zip(res_list, prime_list):
            if M > bound:
                break
            x += M * (((r - x) * pow(M % p, -1, p)) % p)
            M *= p
        return x, M

    D = {}
    for k in KS:
        bnd = NST * 60 ** (16 * k)
        x, M = crt(residues[k], primes, bnd)
        check(M > bnd, "[D] CRT modulus exceeds the a priori bound at k=%d" % k)
        check(0 <= x <= bnd, "[D] reconstructed D_k in the a priori range at k=%d" % k)
        D[k] = x

    def step_product(seq, allow_fn):
        """Dense Python-int product over the positions, sparse step matrices."""
        M = [[1 if i == j else 0 for j in range(NST)] for i in range(NST)]
        for t, tv in enumerate(seq):
            allow = allow_fn(t)
            new = [[0] * NST for _ in range(NST)]
            for a in range(NST):
                for ci, ch in enumerate(ALPHABET):
                    b = GOTO[a][ci]
                    o = OUT[b]
                    if o and (allow is None or o != (1 << allow)):
                        continue
                    wt = 57 if ch == tv else 1
                    for i in range(NST):
                        v = M[i][a]
                        if v:
                            new[i][b] += v * wt
            M = new
        return sum(M[i][i] for i in range(NST))

    for kk in (2, 3):
        Zk = zcoords(truth(kk))[0]
        Tk = step_product(Zk, lambda t: 15 - t if t <= 15 else None)
        Wk = step_product(Zk, lambda t: None)
        x, M = crt(small_res[kk], primes[:14], NST * 60 ** (16 * kk))
        check(M > NST * 60 ** (16 * kk),
              "[D] small-k CRT modulus exceeds the bound at k=%d" % kk)
        check(Tk - Wk == x,
              "[D] exact big-integer full product equals the CRT numerator at k=%d" % kk)
        print("   k=%d exact full product: %d (CRT agrees)" % (kk, Tk - Wk))

    P0 = {k: Fr(D[k], 60 ** (16 * k)) for k in KS}
    for k in (25, 40, 72, 80):
        print("   P_0(%d) = %.15f" % (k, float(P0[k])))

    # ------------------------------------------------ [E] the certified range
    print("== [E] log brackets and the certified range")

    def atanh_bounds(z, terms=60):
        s = Fr(0)
        zp = z
        for i in range(terms):
            s += zp / (2 * i + 1)
            zp *= z * z
        return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))

    L2A = atanh_bounds(Fr(1, 5))
    L2B = atanh_bounds(Fr(1, 7))
    LN2 = (L2A[0] + L2B[0], L2A[1] + L2B[1])
    ALT = atanh_bounds(Fr(1, 3))
    check(LN2[0] < LN2[1], "[E] ln 2 bracket nonempty")
    check(LN2[1] - LN2[0] < Fr(1, 10 ** 30), "[E] ln 2 bracket width < 1e-30")
    check(max(LN2[0], ALT[0]) < min(LN2[1], ALT[1]),
          "[E] ln 2 = 2 atanh(1/3) and 2 atanh(1/5) + 2 atanh(1/7) agree")

    _LC = {}

    def ln_bounds(x, terms=60):
        x = Fr(x)
        if x in _LC:
            return _LC[x]
        m = 0
        y = x
        while y >= 2:
            y /= 2
            m += 1
        while y < 1:
            y *= 2
            m -= 1
        lo, hi = atanh_bounds((y - 1) / (y + 1), terms)
        if m == 0:
            res = (lo, hi)
        elif m > 0:
            res = (lo + m * LN2[0], hi + m * LN2[1])
        else:
            res = (lo + m * LN2[1], hi + m * LN2[0])
        _LC[x] = res
        return res

    def holds_upper(k, u, psi):
        if psi <= 0:
            return False
        return 2 * 16 * k * (u + 2) * psi * psi >= ln_bounds(16 * k)[1] + (u + 3) * LN2[1]

    def fails_lower(k, u, psi):
        if psi <= 0:
            return True
        return 2 * 16 * k * (u + 2) * psi * psi < ln_bounds(16 * k)[0] + (u + 3) * LN2[0]

    PSI_LB = {k: P0[k] - BMAX[k] - Fr(1, 10) for k in KS}
    check(all(PSI_LB[k] > 0 for k in range(25, 80)),
          "[E] Psi_lb(k) > 0 for 25 <= k <= 79")
    check(PSI_LB[80] < 0, "[E] Psi_lb(80) < 0")
    for k in range(25, 73):
        check(holds_upper(k, 3, PSI_LB[k]),
              "[E] union at Psi_lb holds at u=3, k=%d" % k)
        check(2 * 16 * k * PSI_LB[k] ** 2 > LN2[1],
              "[E] A(k) > ln 2 (u-increasing), k=%d" % k)
    for k, thr in ((73, 4), (74, 7), (75, 25)):
        A = 2 * 16 * k * PSI_LB[k] ** 2
        check(holds_upper(k, thr, PSI_LB[k]),
              "[E] union at Psi_lb holds at threshold u=%d, k=%d" % (thr, k))
        check(fails_lower(k, thr - 1, PSI_LB[k]),
              "[E] union at Psi_lb fails at u=%d, k=%d" % (thr - 1, k))
        check(A > LN2[1], "[E] A > ln 2 at k=%d (threshold exact)" % k)
        u_max = (ln_bounds(16 * k)[1] + 3 * LN2[1] - 2 * A) / (A - LN2[0])
        u_min = (ln_bounds(16 * k)[0] + 3 * LN2[0] - 2 * A) / (A - LN2[1])
        check(thr - 1 < u_min and u_max <= thr,
              "[E] exact threshold u_0 lies in (%d, %d] at k=%d" % (thr - 1, thr, k))
    Kmax = 24
    for k in range(25, 60):
        if k == Kmax + 1 and Psi(k) > 0 and holds_upper(k, 3, Psi(k)):
            Kmax = k
    check(Kmax == 40, "[E] joint-law certificate (union at Psi) covers exactly 25..40")
    check(all(Psi(k) > Psi(k + 1) for k in range(25, 80)),
          "[E] Psi is strictly decreasing on 25..80, so Psi > 0 exactly through k=43")
    for k in range(76, 80):
        A = 2 * 16 * k * PSI_LB[k] ** 2
        check(A < LN2[0], "[E] A(k) < ln 2 at k=%d" % k)
        check(ln_bounds(16 * k)[0] + 3 * LN2[0] - 2 * A > 0,
              "[E] ln L + 3 ln 2 - 2A > 0 at k=%d" % k)
        check(fails_lower(k, 0, PSI_LB[k]),
              "[E] union condition fails for every u >= 0 at k=%d" % k)
    check(all(2 * 16 * k * PSI_LB[k] ** 2 > 2 * 16 * (k + 1) * PSI_LB[k + 1] ** 2
              for k in range(76, 79)), "[E] A(k) is decreasing on 76..79")

    def display_ok(exact, text):
        n = len(text.split(".")[1])
        shown = Fr(text)
        scale = 10 ** n
        scaled = exact * scale
        trunc = Fr(int(scaled), scale)
        half = Fr(1, 2) if scaled >= 0 else Fr(-1, 2)
        rnd = Fr(int(scaled + half), scale)
        return shown == trunc or shown == rnd

    for k in (25, 40, 46, 47, 72, 73, 74, 75, 76, 77, 78, 79, 80):
        print("   k=%2d  P_0 = %.12f  Bmax = %.12f  Psi_lb = %+.12f  A = %.9f"
              % (k, float(P0[k]), float(BMAX[k]), float(PSI_LB[k]),
                 float(2 * 16 * k * PSI_LB[k] ** 2)))
    for k in (40, 41, 42, 43, 44, 45, 46):
        print("   Psi(%d) = %.12f  A_Phi(%d) = %.9f"
              % (k, float(Psi(k)), k, float(2 * 16 * k * Psi(k) ** 2)))
    for name, exact, shown in (
            ("Psi_lb(25)", PSI_LB[25], "0.380451961"),
            ("Psi_lb(40)", PSI_LB[40], "0.244273753"),
            ("Psi_lb(46)", PSI_LB[46], "0.197410932"),
            ("Psi_lb(47)", PSI_LB[47], "0.189283335"),
            ("Psi_lb(73)", PSI_LB[73], "0.030149862"),
            ("Psi_lb(74)", PSI_LB[74], "0.026147651"),
            ("Psi_lb(72)", PSI_LB[72], "0.036134288"),
            ("Psi_lb(75)", PSI_LB[75], "0.020300584"),
            ("Psi_lb(76)", PSI_LB[76], "0.016462528"),
            ("Psi_lb(80)", PSI_LB[80], "-0.002034670"),
            ("A(72)", 2 * 16 * 72 * PSI_LB[72] ** 2, "3.008302"),
            ("A(73)", 2 * 16 * 73 * PSI_LB[73] ** 2, "2.123457"),
            ("A(74)", 2 * 16 * 74 * PSI_LB[74] ** 2, "1.619001"),
            ("A(75)", 2 * 16 * 75 * PSI_LB[75] ** 2, "0.989073"),
            ("A(76)", 2 * 16 * 76 * PSI_LB[76] ** 2, "0.659108"),
            ("P_0(25) trunc", P0[25], "0.548783257"),
            ("P_0(25) round", P0[25], "0.548783258"),
            ("P_0(40)", P0[40], "0.444253464"),
            ("P_0(46)", P0[46], "0.408246820"),
            ("P_0(47)", P0[47], "0.402536076"),
            ("P_0(72) trunc", P0[72], "0.283044523"),
            ("P_0(72) round", P0[72], "0.283044524"),
            ("P_0(73)", P0[73], "0.279085167"),
            ("P_0(74)", P0[74], "0.275181195"),
            ("P_0(75)", P0[75], "0.271331834"),
            ("P_0(76)", P0[76], "0.267536320"),
            ("P_0(80)", P0[80], "0.252877821"),
            ("Bmax(25)", BMAX[25], "0.068331296"),
            ("Bmax(46)", BMAX[46], "0.110835888"),
            ("Bmax(47)", BMAX[47], "0.113252741"),
            ("Bmax(73)", BMAX[73], "0.148935305"),
            ("Bmax(74)", BMAX[74], "0.149033545"),
            ("Bmax(75)", BMAX[75], "0.151031250"),
            ("Bmax(76)", BMAX[76], "0.151073791"),
            ("Bmax(40)", BMAX[40], "0.099979711"),
            ("Bmax(72)", BMAX[72], "0.146910236"),
            ("Bmax(80)", BMAX[80], "0.154912491"),
            ("C trunc", Cconst, "0.000357136"),
            ("C round", Cconst, "0.000357137"),
            ("Sigma0(25)", Sigma0_25, "0.259392"),
            ("P_lower(25)", P_lower_25, "0.510829"),
            ("Phi(25)", Phi(25), "0.333909157"),
            ("Psi(25)", Psi(25), "0.274166755"),
            ("Psi(40)", Psi(40), "0.049163884"),
            ("Psi(41)", Psi(41), "0.033348410"),
            ("Psi(42)", Psi(42), "0.020131"),
            ("Psi(43)", Psi(43), "0.004384"),
            ("Psi(44)", Psi(44), "-0.008665"),
            ("Psi(46)", Psi(46), "-0.037230886")):
        check(display_ok(exact, shown), "[E] display %s = %s" % (name, shown))

    # ------------------------------------------- [F] located-mass obstruction
    print("== [F] located-mass obstruction K0 = 414")

    def m_far(k):
        return (16 * k - 31) // 32

    def P_upper(k):
        mm = m_far(k)
        return (1 - F0) ** mm + mm * F0 * (1 - ploc) * (1 - F0) ** (mm - 1)

    K0 = None
    for k in range(25, 1000):
        if P_upper(k) < Fr(1, 10):
            K0 = k
            break
    check(K0 == 414, "[F] first k with P_upper < 1/10 is 414")
    check(P_upper(413) >= Fr(1, 10), "[F] P_upper(413) >= 1/10")
    check(m_far(414) == 206, "[F] m(414) = 206")
    check(75 * F0 > 1, "[F] (1-f0) < 74/75")
    def g(mm):
        return (1 - F0) ** mm + mm * F0 * (1 - ploc) * (1 - F0) ** (mm - 1)

    check(all(g(mm + 1) < g(mm) for mm in range(74, 300)),
          "[F] P_upper is decreasing in m for m >= 74")
    print("   P_upper(413) = %.9f  P_upper(414) = %.9f"
          % (float(P_upper(413)), float(P_upper(414))))

    # ------------------------------------------------------ [G] scope / text
    print("== [G] scope and note text")
    note = open("docs/research/x10-o5-trace-506.md").read()
    gap = open("docs/research/m2-gap-map-506.md").read()
    check("O5 stays **OPEN**" in note or "O5 stays OPEN" in note,
          "[G] note keeps O5 OPEN")
    check("attempted/failed" in note, "[G] the failed attempt is labelled")
    check("evidence only" in note, "[G] the Monte Carlo block is evidence only")
    check("x10-o5-trace-506.md" in gap, "[G] gap map cites the note")
    idx = gap.find("### O5.")
    end = gap.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in gap[idx:end], "[G] O5 gap-map entry is OPEN")
    import os
    for name in ("x10-o5-next-506.md", "x10-o5-next-506-review.md",
                 "x10-o5-res-506.md", "x10-o5-mass-506.md", "x10-o5-vote-506.md",
                 "x10-anchor-506.md", "x10-anchor-off-506.md",
                 "composition3-promise-506.md", "x10-o5-trace-506-review.md"):
        check(os.path.isfile("docs/research/" + name),
              "[G] cited note exists: %s" % name)
    res = open("docs/research/x10-o5-res-506.md").read()
    check("214234406872718773040899" in res,
          "[G] the S(25) numerator is in the residual packet")
    check("2019089894973348173767" in res,
          "[G] the p_loc numerator is in the residual packet")
    nxt = open("docs/research/x10-o5-next-506.md").read()
    for key in ("Lemma 2.1", "Lemma 3.1", "Lemma 3.2", "Theorem 3.3",
                "Corollary 2.3", "Proposition 4.1"):
        check(key in nxt, "[G] the next packet contains %s" % key)
    rev = open("docs/research/x10-o5-trace-506-review.md").read()
    check("AUDIT-STATUS:" in rev and "## " in rev, "[G] review has an AUDIT-STATUS")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILURES)))
sys.exit(1 if FAILURES else 0)
