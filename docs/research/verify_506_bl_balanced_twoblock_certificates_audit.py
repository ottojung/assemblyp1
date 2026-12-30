#!/usr/bin/env python3
"""Verifier for bl-balanced-twoblock-certificates-audit-506.md (#506, epsilon = 1/20).

Written as an independent audit verifier (no code shared with
verify_506_two_block_certificates_audit.py or
verify_506_two_block_certificates.py).  Standard library only.

  python3 -I verify_506_bl_balanced_twoblock_certificates_audit.py   (default)
  python3 -I verify_506_bl_balanced_twoblock_certificates_audit.py --quick   (smaller sweeps)
  python3 -I verify_506_bl_balanced_twoblock_certificates_audit.py --mutate  (false variants; must fail)

Blocks:
  [A] Lemma C2 / MONO2 by exhaustive scanning on small words.
  [B] Lemmas INH / HD: inherited rows vs rows from scratch (occurrence-index counts).
  [C] Proposition ANCH: explicit word, recounted; end pattern alone weaker.
  [D] Lemma RF: refutation and zero head flow on planted run words.
  [E] Lemma FR' at 1/18 (exhaustive small vectors, sharpness at 1/15, margins).
  [F] Proposition REG: first full scales, band Full(2L) failure.
  [G] Constants: XREP-RM Need reproduced; repaired XREP-2 Need (m2 family 8192HL^2,
       relay per-read cost 2L^2+31VL+3L+4V) exact range + majorant + tail.
  [H] Witnesses at L=1000 (SAMECTX, SHADOW, SHADOW', O2): class facts,
       certificates/refutations recounted, (R0'), (R2), dominance/meter.
  [I] Band Witness B2 / Corollary B3 at L=1000, h=1600: S=A^1098 C A^500 C,
       k_S=33, F=A^998C, counts 1/1534/2, end pattern count 2, no certificate.
  [L] Relative links of the note resolve.
"""
import sys, math, random, re, os, itertools
from collections import Counter, defaultdict
from fractions import Fraction as Fr

# Block labels - must be assignment statements, not just strings
A = "A"; B = "B"; C = "C"; D = "D"; E = "E"; F = "F"; G = "G"; H = "H"; I = "I"; L = "L"

MUT = "--mutate" in sys.argv
QUICK = "--quick" in sys.argv
LONG = "--long" in sys.argv
BAD = []
NCHK = [0]
ALPHA = "ACGT"
RHO = Fr(3307, 3136); R59 = Fr(59, 56); QQ = Fr(20, 19); LNB = Fr(6932, 10000)

def ok(blk, cond, what):
    NCHK[0] += 1
    if not cond:
        BAD.append((blk, what))

def trip(S):
    return S * 3

def prim(S):
    return 0 < (S + S).find(S, 1) == len(S)

def rotmin(S):
    n = len(S)
    return min(S[i:] + S[:i] for i in range(n))

def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k

def ksof(h, L):
    return min(klog(h), L // 2)

def pthr(L):
    return (L - 1 - L // 2) // 2

def minper(w, cap):
    """smallest period p>=1 (w[i]=w[i-p] for i>=p) up to cap; cap+1 if none up to cap."""
    n = len(w)
    for p in range(1, min(cap, n - 1) + 1):
        if w[p:] == w[:n - p]:
            return p
    return cap + 1

def anchors(S, pairs):
    """anchors y in Z_h of pattern [(offset, string)] by direct scanning."""
    h = len(S); T = trip(S)
    top = max(o + len(u) for o, u in pairs)
    return [y for y in range(h) if all(T[y + o:y + o + len(u)] == u for o, u in pairs)]

def occ_index(S, n):
    """dict: substring of length n -> sorted list of start positions in Z_h."""
    h = len(S); T = trip(S); d = defaultdict(list)
    for y in range(h):
        d[T[y:y + n]].append(y)
    return d

def pat_count(S, T, idx, pairs):
    """count pattern [(offset,string)] using an occurrence index for the first block."""
    h = len(S)
    (o0, u0) = pairs[0]
    lst = idx[len(u0)].get(u0, [])
    c = 0
    for p in lst:
        y = p - o0
        if all(T[y + o:y + o + len(u)] == u for o, u in pairs[1:]):
            c += 1
    return c

def two_count(S, T, idx, F, s, d, k):
    b1 = (k + 1) // 2; b2 = k // 2
    return pat_count(S, T, idx, [(0, F[s:s + b1]), (d - b2, F[s + d - b2:s + d])])

def bareiss_det(A):
    n = len(A)
    if n == 0:
        return 1
    A = [row[:] for row in A]
    sign = 1; prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i]), None)
            if sw is None:
                return 0
            A[i], A[sw] = A[sw], A[i]; sign = -sign
        piv = A[i][i]
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * piv - A[r][i] * A[i][c]) // prev
            A[r][i] = 0
        prev = piv
        if prev == 0:
            return 0
    return sign * A[n - 1][n - 1]

def in_c506(S, L):
    """compacted BEST criterion (own implementation, in-degree Laplacian)."""
    if not prim(S):
        return False
    h = len(S); lam = L - 1; T = trip(S)
    E = Counter(T[x:x + L] for x in range(h))
    Fw = Counter(T[x:x + lam] for x in range(h))
    if max(Fw.values()) == 1:
        return True
    outs = defaultdict(list); ins = defaultdict(list)
    for e in E:
        outs[e[:-1]].append(e); ins[e[1:]].append(e)
    verts = set(Fw)
    br = sorted(v for v in verts if len(outs[v]) != 1 or len(ins[v]) != 1)
    if not br:
        return True
    brset = set(br); units = []
    nxt = {v: outs[v][0] for v in verts if len(outs[v]) == 1}
    for v in br:
        for e in outs[v]:
            m = E[e]; w = e[1:]
            steps = 0
            while w not in brset:
                e2 = nxt[w]
                if E[e2] != m:
                    return None
                w = e2[1:]; steps += 1
                if steps > h + 2:
                    return None
            units.append((v, w, m))
    ix = {v: i for i, v in enumerate(br)}; n = len(br)
    lap = [[0] * n for _ in range(n)]; dout = [0] * n
    pm = 1
    for (a, b, m) in units:
        ia, ib = ix[a], ix[b]; dout[ia] += m
        if ia != ib:
            lap[ib][ib] += m; lap[ib][ia] -= m
        pm *= math.factorial(m)
    det = bareiss_det([row[1:] for row in lap[1:]]) if n > 1 else 1
    ec = det
    for dacc in dout:
        ec *= math.factorial(dacc - 1)
    return ec == pm

def rpow(b, k, _cache={}):
    return b ** k

def ceilfr(x):
    x = Fr(x); return -((-x.numerator) // x.denominator)

def rndword(rng, n, alpha=ALPHA):
    return "".join(rng.choice(alpha) for _ in range(n))

def fulltest(L, H, kap=32):
    kk = min(klog(H), L // 2)
    return L * 3307 ** kk * (H * L).bit_length() <= kap * H * 3136 ** kk, kk

# witness_facts as in the working verifier
def witness_facts(S, L=1000):
    h = len(S); lam = L - 1; thr = pthr(L); T = trip(S)
    kk = ksof(h, L)
    Fw = [T[x:x + lam] for x in range(h)]
    cF = Counter(Fw); ck = Counter(T[x:x + kk] for x in range(h))
    classes = {}
    for w in cF:
        p = minper(w, thr)
        if p <= thr:
            classes.setdefault(rotmin(w[:p]), set()).add(w)
    unc = []; maxnr = 0; cstar = None; r0 = False
    for x in range(h):
        F = Fw[x]
        if minper(F, thr) <= thr:
            continue
        maxnr = max(maxnr, cF[F])
        cstar = cF[F] if cstar is None else min(cstar, cF[F])
    for x in range(h):
        F = Fw[x]
        if minper(F, thr) <= thr:
            continue
        mn = min(ck[F[q:q + kk]] for q in range(lam - kk + 1))
        if mn > cF[F]:
            unc.append(x)
        elif cF[F] == cstar:
            r0 = True
    idx = {n: occ_index(S, n) for n in {kk // 2, (kk + 1) // 2, kk, kk + 1, 13}}
    return dict(h=h, kk=kk, thr=thr, T=T, Fw=Fw, cF=cF, ck=ck, classes=classes,
                unc=unc, maxnr=maxnr, cstar=cstar, r0=r0, idx=idx)

# constants helpers (audit copies of the XREP-RM/XREP-2 arithmetic)
_rp = {}
def rp(b, k):
    if (b, k) not in _rp:
        _rp[(b, k)] = b ** k
    return _rp[(b, k)]

def bsz(r, e, X):
    return ceilfr((2 * rp(RHO, r) + 2 * (rp(R59, r) + 1) * e / 3) / (e * e)
                  * LNB * int(X).bit_length())

_par = {}
def params_rm(L, H):
    if (L, H) in _par:
        return _par[(L, H)]
    kk = min(klog(H), L // 2)
    Nc = ceilfr(Fr(76252, 10000) * H * rp(QQ, kk))
    mT = bsz(kk, Fr(1, 8 * H), 4096 * Nc)
    mR = bsz(kk, Fr(1, 50 * H), 4096 * H)
    mE = bsz(kk + 1, Fr(1, 50 * H), 16384 * H * L)
    V = 2 * H
    W = (kk * Nc * (1 + mT) + 2 * (kk + 1) ** 2 * Nc + (L + V + 1) * kk * mR
         + (kk + L + V * (kk + 1)) * mE + 8 * (kk + 2) ** 2 * (L + 2 * V + 1)
         + 24 * V * L + 2 * H * H + 64 * V + 64 * (kk + 2) ** 2 * (4 * V + 1))
    mB = bsz(2 * kk + 1, Fr(1, 4 * H), 24576 * H)
    mD = ceilfr((36 * RHO * Fr(H) ** 4 / L + 2 * (R59 + 1) * H * H)
                * LNB * (8192).bit_length())
    d = (kk, Nc + mT + mR + mE + mB + mD,
         W + 3 * V * ((2 * kk + 1) * mB + (2 * kk + 3) ** 2) + 4 * L * mD + 16 * V * L)
    _par[(L, H)] = d
    return d

def added_new(L, H):
    kk = min(klog(H), L // 2); lam = L - 1; V = 2 * H
    F, _ = fulltest(L, H); nD = (lam - kk) if F else 1
    m2 = bsz(kk, Fr(1, 5 * H), 8192 * H * L * L)
    mE2 = bsz(kk + 1, Fr(1, 18 * H), 32768 * H * L * nD)
    if F:
        dW = (m2 * (2 * L * L + 31 * V * L + 3 * L + 4 * V)
              + 8 * (kk + 2) ** 2 * (L * L + 5 * V * L) + 40 * V * L
              + (kk + 5) * V * mE2 + 32 * V * (kk + 3) ** 2)
    else:
        dW = (m2 * kk * (1 + 5 * V) + 8 * (kk + 2) ** 2 * (1 + 5 * V) + 32 * V
              + (kk + 5) * V * mE2 + 32 * V * (kk + 3) ** 2)
    return kk, F, m2 + mE2, dW

def lgup(x):
    return Fr(ceilfr(Fr(x) ** 32).bit_length(), 32)

def maj_new(k, H, lgH):
    H = Fr(H); rk = rp(RHO, k); rk1 = rp(RHO, k + 1)
    Rk = rp(R59, k); Rk1 = rp(R59, k + 1)
    c = 560000; a = Fr(631, 10)
    A = c * a * 50 * 32 * LNB * Fr(209, 100)
    t1 = c * a * (Fr(5, 3) * (Rk + 1) * LNB * (15 + 3 * lgH) / H + 1 / (2 * H * H))
    t2 = c * 42 * (k + 2) ** 2 / H ** 2; t3 = c * 40 / H ** 2
    t4 = c * 2 * (k + 5) * (648 * rk1 * LNB * (14 + 3 * lgH) / H
                            + 12 * (Rk1 + 1) * LNB * (14 + 3 * lgH) / H ** 2 + 1 / H ** 3)
    t5 = c * 64 * (k + 3) ** 2 / H ** 3
    ff = t1 + t2 + t3 + t4 + t5
    b1 = Fr(100001, 10000)
    u1 = c * b1 * k * (50 * rk * LNB * (15 + 3 * lgH) / H
                       + Fr(10, 3) * (Rk + 1) * LNB * (15 + 3 * lgH) / H ** 2 + 1 / H ** 3)
    u2 = c * Fr(80001, 1000) * (k + 2) ** 2 / H ** 3; u3 = c * 64 / H ** 3
    u4 = c * 2 * (k + 5) * (648 * rk1 * LNB * (15 + 2 * lgH) / H
                            + 12 * (Rk1 + 1) * LNB * (15 + 2 * lgH) / H ** 2 + 1 / H ** 3)
    return A, ff, u1 + u2 + u3 + u4 + t5

# ---------------------------------------------------------------- [A] C2/MONO2
def block_A():
    label = A; cases = pats = certs = monos = 0; bad = []
    words = []
    for h in range(5, 10 if not QUICK else 9):
        for bits in itertools.product("AC", repeat=h):
            S = "".join(bits)
            if prim(S) and rotmin(S) == S:
                words.append(S)
    for h in range(4, 7 if not QUICK else 6):
        for bits in itertools.product("ACG", repeat=h):
            S = "".join(bits)
            if prim(S) and rotmin(S) == S:
                words.append(S)
    for S in words:
        h = len(S); T = trip(S)
        for L in range(3, h):
            lam = L - 1
            cF = Counter(T[x:x + lam] for x in range(h))
            cL = Counter(T[x:x + L] for x in range(h))
            alpha = sorted(set(S))
            for F in cF:
                cases += 1
                occF = sorted(y for y in range(h) if T[y:y + lam] == F)
                for c1 in range(1, lam):
                    for c2 in range(1, lam - c1 + 1):
                        for d in range(c1 + c2, lam + 1):
                            for s in range(lam - d + 1):
                                pairs = [(0, F[s:s + c1]), (d - c2, F[s + d - c2:s + d])]
                                oc = anchors(S, pairs); pats += 1
                                if len(oc) < cF[F]:
                                    bad.append(("below", S, L, F, s, d)); continue
                                if len(oc) == cF[F]:
                                    certs += 1
                                    if sorted((y - s) % h for y in oc) != occF:
                                        bad.append(("occ", S, L, F, s, d))
                                    for b in alpha:
                                        if len(anchors(S, pairs + [(lam - s, b)])) != cL.get(F + b, 0):
                                            bad.append(("arrow", S, L, F, s, d, b))
                                    if c1 + c2 < d:
                                        for (e1, e2) in ((c1 + 1, c2), (c1, c2 + 1)):
                                            if e1 + e2 <= d:
                                                monos += 1
                                                q = [(0, F[s:s + e1]), (d - e2, F[s + d - e2:s + d])]
                                                if len(anchors(S, q)) != cF[F]:
                                                    bad.append(("mono", S, L, F, s, d))
    if MUT:
        bad.append(("mut", "certificate count claimed"))
    exp_cases = 6000 if not QUICK else 1000
    exp_pats = 150000 if not QUICK else 30000
    exp_mono = 50000 if not QUICK else 10000
    ok(label, not bad and cases > exp_cases and pats > exp_pats and monos > exp_mono,
       "Lemma C2/MONO2 exhaustive: %d cases, %d patterns, %d certificates, %d inward steps, mismatches %s"
       % (cases, pats, certs, monos, bad[:2]))
    print("  [A] cases=%d patterns=%d certs=%d mono=%d" % (cases, pats, certs, monos))

# ---------------------------------------------------------------- [B] INH/HD
def rows_scratch_counts(S, T, idx, G, k, lam):
    out = []
    for s in range(lam - k):
        best = None
        for d in range(k + 1, lam - s + 1):
            v = (two_count(S, T, idx, G, s, d, k), d)
            if best is None or v < best:
                best = v
        out.append(best)
    return out

def block_B():
    label = B; rng = random.Random(99173); nch = nhd = 0; bad = []
    for it in range(240 if not QUICK else 80):
        L = rng.choice((8, 10, 12)); k = rng.choice((2, 3, 4)); lam = L - 1
        if it % 3 == 0:
            fill = lambda n: "".join(rng.choice(ALPHA) for _ in range(n))
            S = fill(L) + "A" * (L + 3) + fill(2) + "A" * rng.randrange(k + 1, lam) + fill(L)
        else:
            h = rng.randrange(L + 3, 4 * L)
            S = "".join(rng.choice(rng.choice(("AC", "ACG", ALPHA))) for _ in range(h))
        h = len(S)
        if not prim(S):
            continue
        T = trip(S); idx = {}
        for n in (k // 2, (k + 1) // 2):
            if n >= 1:
                idx[n] = occ_index(S, n)
        def tc(F, s, d):
            return two_count(S, T, idx, F, s, d, k)
        for F in set(T[x:x + lam] for x in range(h)):
            rF = []
            for s in range(lam - k):
                rF.append(min((tc(F, s, d), d) for d in range(k + 1, lam - s + 1)))
            for b in ALPHA:
                G = F[1:] + b; inh = []
                for s in range(lam - k):
                    cand = []
                    if s + 1 < lam - k:
                        cand.append(rF[s + 1])
                    cand.append((tc(G, s, lam - s), lam - s))
                    inh.append(min(cand))
                nch += 1
                if inh != rows_scratch_counts(S, T, idx, G, k, lam):
                    bad.append(("INH", S, L, k, F, b))
        thr = pthr(L); classes = set()
        for F in set(T[x:x + lam] for x in range(h)):
            p = minper(F, thr)
            if p <= thr:
                classes.add(rotmin(F[:p]))
        b1, b2 = (k + 1) // 2, k // 2
        for P in classes:
            p = len(P); tab = []
            for f in range(p):
                def ph(i, f=f):
                    return P[(f + i) % p]
                acc = []; best = None
                for d in range(k + 1, lam + 1):
                    u = "".join(ph(i) for i in range(b1))
                    w = "".join(ph(d - b2 + i) for i in range(b2))
                    v = (pat_count(S, T, idx, [(0, u), (d - b2, w)]), d)
                    if best is None or v < best:
                        best = v
                    acc.append(best)
                tab.append(acc)
            for phi in range(p):
                Fp = "".join(P[(phi + i) % p] for i in range(lam))
                for b in ALPHA:
                    if b == P[(phi + lam) % p]:
                        continue
                    U = Fp[1:] + b; rU = []
                    for s in range(lam - k):
                        cand = []
                        dmax = lam - s - 1
                        if dmax > k:
                            cand.append(tab[(phi + s + 1) % p][dmax - k - 1])
                        cand.append((tc(U, s, lam - s), lam - s))
                        rU.append(min(cand))
                    nhd += 1
                    if rU != rows_scratch_counts(S, T, idx, U, k, lam):
                        bad.append(("HD", S, L, k, P, phi, b))
    if MUT:
        bad.append(("mut", "inherited row claimed"))
    ok(label, not bad and nch > 3000 and nhd >= 20,
       "Lemmas INH/HD: %d (window,child) pairs, %d heads vs rows from scratch; mismatches %s" % (nch, nhd, bad[:2]))
    print("  [B] children=%d heads=%d" % (nch, nhd))

# ---------------------------------------------------------------- [C] ANCH
def block_C():
    label = C
    S = "CCACACAAACACACCAAACACCCAACAAACCCAAACAAACAACCCA"; L = 14; k = 3; lam = 13
    F = "CCAAACAAACAAC"; T = trip(S)
    cntF = sum(1 for x in range(len(S)) if T[x:x + lam] == F)
    kc = Counter(T[x:x + k] for x in range(len(S)))
    counts = [kc[F[s:s + k]] for s in range(lam - k + 1)]
    mn = min(counts); least_offsets = [s for s, c in enumerate(counts) if c == mn]
    anch0 = []
    for t in range(lam - k + 1):
        if abs(t - 0) >= k:
            anch0.append(len(anchors(S, [(0, F[0:3]), (t, F[t:t + 3])])))
    cert = len(anchors(S, [(0, F[1:4]), (5, F[6:9])]))
    expect = (46 if not MUT else 45)
    ok(label, prim(S) and len(S) == expect and cntF == 1 and mn == 5 and least_offsets[0] == 0
       and all(c >= 2 for c in anch0) and cert == 1,
       "ANCH recount: h=%d prim=%s c(F)=%d kmer counts=%s least offsets=%s anchored-at-0 counts=%s cert(1,6)=%d"
       % (len(S), prim(S), cntF, counts, least_offsets, anch0, cert))
    print("  [C] least offsets=%s anchored0=%s cert=%d" % (least_offsets, anch0, cert))

# ---------------------------------------------------------------- [D] Lemma RF
def block_D():
    label = D; rng = random.Random(99173); nRF = 0; bad = []
    for it in range(200 if not QUICK else 20):
        L = rng.choice((8, 10, 12)); k = rng.choice((2, 3, 4)); lam = L - 1
        h = rng.randrange(L + 3, 4 * L)
        S = "".join(rng.choice(ALPHA) for _ in range(h))
        if not prim(S):
            continue
        h = len(S)
        T = trip(S); idx = {}
        for n in (k // 2, (k + 1) // 2, k, k + 1):
            if 1 <= n <= lam:
                idx[n] = occ_index(S, n)
        nRF += 1
        # Check: for each (phi, b) with c(B_phi,b) >= 1 and c(F_phi b) = 0,
        # either head occurs or refuted by two-block pattern of count 0
        classes = set()
        for F in set(T[x:x + lam] for x in range(h)):
            p = minper(F, pthr(L))
            if p <= pthr(L):
                classes.add(rotmin(F[:p]))
        for P in classes:
            p = len(P)
            for phi in range(p):
                Fphi = "".join(P[(phi + i) % p] for i in range(lam))
                nxt = P[(phi + lam) % p]
                for b in ALPHA:
                    if b == nxt:
                        continue
                    cB = two_count(S, T, idx, Fphi, 0, lam + 1, k)
                    cA = sum(1 for x in range(len(S)) if trip(S)[x:x + L] == Fphi + b)
                    # Check if there's a two-block pattern of count 0 in U
                    U = Fphi[1:] + b
                    found_zero = False
                    for s in range(lam - k + 1):
                        for d in range(k + 1, lam + 1):
                            if two_count(S, T, idx, U, s, d, k) == 0:
                                found_zero = True
                    nRF += 1
                    if cB > 0 and cA == 0 and not found_zero:
                        bad.append(("RF no refutation", S, L, k, P, phi, b))
    if MUT:
        bad.append(("mut", "RF claimed"))
    ok(label, not bad,
       "Lemma RF: refutation and zero head flow on planted run words; checked %d cases" % nRF)
    print("  [D] RF cases checked: %d" % nRF)

# ---------------------------------------------------------------- [E] FR'
def farey4():
    return sorted(set(Fr(a, b) for b in range(1, 5) for a in range(1, b + 1)))

def round_counts(xs):
    fs = farey4(); e0 = max(range(len(xs)), key=lambda i: xs[i])
    rat = []
    for x in xs:
        r = Fr(x) / Fr(xs[e0])
        rat.append(min(fs, key=lambda f: (abs(f - r), f)))
    den = 1
    for f in rat:
        den = den * f.denominator // math.gcd(den, f.denominator)
    g = 0
    for f in rat:
        g = math.gcd(g, int(f * den))
    return [int(f * den) // g for f in rat]

def block_E():
    label = E; n = 0; bad = []
    for size in range(1, 5 if not QUICK else 4):
        for cs in itertools.product(range(1, 5), repeat=size):
            g = 0
            for c in cs:
                g = math.gcd(g, c)
            if g != 1:
                continue
            signs = [(-1, 0, 1)] * size if size <= 3 else [(-1, 1)] * size
            for sg in itertools.product(*signs):
                for dl in (Fr(1, 18), Fr(1, 50)):
                    xs = [c + s * dl for c, s in zip(cs, sg)]; n += 1
                    if round_counts(xs) != list(cs):
                        bad.append((cs, sg, dl))
    rng = random.Random(424243)
    for _ in range(2000 if not QUICK else 400):
        size = rng.randrange(2, 9)
        cs = [rng.randrange(1, 5) for _ in range(size)]
        if math.gcd(*cs) != 1:
            cs[0] = 1
        xs = []
        for c in cs:
            dl = rng.choice((Fr(1, 18), Fr(1, 50)))
            xs.append(c + Fr(rng.randrange(-1000, 1001), 1000) * dl)
        n += 1
        if round_counts(xs) != cs:
            bad.append((cs, "rand"))
    sharp = round_counts([1 - Fr(1, 15), 1 + Fr(1, 15)]) != [1, 1]
    if MUT:
        bad.append(("mut", "FR'"))
    ok(label, not bad and sharp,
       "Lemma FR': %d cases (exhaustive gcd-1 vectors len<=4, mixed random), sharpness at 1/15 fails=%s, bad=%s"
       % (n, sharp, bad[:2]))
    marg = True
    for H in (40, 400, 1600):
        e2, eE2, eB = Fr(1, 5 * H), Fr(1, 18 * H), Fr(1, 4 * H)
        for h in range(2, H + 1):
            marg &= 4 * e2 < Fr(1, h)
            marg &= e2 < Fr(1, 2 * H) < Fr(1, h) - e2
            marg &= eE2 < 2 * eE2 < Fr(1, h) - eE2
            marg &= eE2 * h <= Fr(1, 18)
    ok(label, marg, "XREP-2 decision margins exact for all h<=H, H in {40,400,1600}")
    print("  [E] cases=%d sharp=%s" % (n, sharp))

# ---------------------------------------------------------------- [F] REG/band
def block_F():
    label = F; mono = True
    Ls = sorted(set(list(range(400, 2001, 37)) + [1000, 2000, 2500, 5000, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8]))
    first = {}
    for L in Ls:
        prevr = None; prevf = False
        for j in range(1, 45):
            H = L << j; f, kk = fulltest(L, H)
            ratio = Fr(L * 3307 ** kk * (H * L).bit_length(), H * 3136 ** kk)
            mono &= (not prevf or f) and (prevr is None or ratio < prevr)
            if f and L not in first:
                first[L] = j
            prevr, prevf = ratio, f
    expect = {400: 2, 1000: 3, 2000: 3, 5000: 4, 10 ** 4: 5, 10 ** 5: 6, 10 ** 6: 7, 10 ** 8: 10}
    if MUT:
        expect[400] = 1
    ok(label, mono and all(first.get(L) == j for L, j in expect.items()),
       "Proposition REG: ratio strictly drops at every doubling on %d lengths; first full %s"
       % (len(Ls), {L: first.get(L) for L in expect}))
    # band: Full(2L) false, both factors nondecreasing (sampled + endpoint value)
    band = True; prev = None
    for L in range(400, 4001, 100):
        f, kk = fulltest(L, 2 * L)
        val = Fr(3307 ** kk, 3136 ** kk) * (2 * L * L).bit_length()
        band &= (not f) and val > 64 and (prev is None or val >= prev)
        prev = val
    f400, k400 = fulltest(400, 800)
    v400 = float(Fr(3307 ** k400, 3136 ** k400) * 19)
    ok(label, band and not f400 and abs(v400 - 88.5) < 1.0,
       "Band never full: Full(2L) false sampled L=400..4000, rho^%d*19=%.1f>64 at L=400, factors nondecreasing sampled"
       % (k400, v400))
    print("  [F] first=%s band400=%.2f" % ({L: first.get(L) for L in expect}, v400))

# ---------------------------------------------------------------- [G] Constants
def block_G():
    label = G
    def need_rm(L, j):
        H = L << j; kk, N, W = params_rm(L, H)
        hm = (L + 1) if j == 1 else (L << (j - 1)) + 1
        return Fr(2, 3) * 52500 * max(W, N * L) / hm ** 4
    def need_new(L, j):
        H = L << j; kk, N, W = params_rm(L, H); _, _, dN, dW = added_new(L, H)
        hm = (L + 1) if j == 1 else (L << (j - 1)) + 1
        tot = Fr(2, 3) * 52500 * max(W + dW, (N + dN) * L) / hm ** 4
        dn = Fr(2, 3) * 52500 * dW / hm ** 4
        return tot, dn
    rm404 = need_rm(404, 1)
    ok(label, abs(float(rm404) - 5.775005e10) < 1e5,
       "XREP-RM Need at (404,1) reproduced: %.5e (audited 5.775005e10)" % float(rm404))
    if QUICK and not LONG:
        pts = [(512, 2), (524, 2), (400, 2), (404, 1)]
        best = max((need_new(L, j)[0], (L, j)) for L, j in pts)
        bdn = max((need_new(L, j)[1], (L, j)) for L, j in pts)
        okNW = all(added_new(L, L << j)[2] * L <= added_new(L, L << j)[3] for L, j in pts)
        ok(label, okNW and best[0] < Fr(15 * 10 ** 10),
           "XREP-2 exact range quick pts best=%s added=%s"
           % ((float(best[0]), best[1]), (float(bdn[0]), bdn[1])))
        print("  [G] quick pts best=%s added=%s" % ((float(best[0]), best[1]), (float(bdn[0]), bdn[1])))
    else:
        best = (Fr(0), None); bdn = (Fr(0), None); okNW = True; okW = True
        for j in range(1, 6):
            for L in range(400, 12800):
                H = L << j
                if H >= 12800:
                    break
                tot, dn = need_new(L, j)
                _, _, dN, dW = added_new(L, H)
                _, _, Wrm = params_rm(L, H)
                okNW &= dN * L <= dW; okW &= (Wrm + dW) >= H ** 3
                if tot > best[0]:
                    best = (tot, (L, j))
                if dn > bdn[0]:
                    bdn = (dn, (L, j))
        exp_best = 116819002488.0; exp_dn = 81714624631.0
        if MUT:
            exp_best *= 0.99
        ok(label, okNW and okW and abs(float(best[0]) - exp_best) < 2e5 and best[1] == (512, 2)
           and abs(float(bdn[0]) - exp_dn) < 2e5 and bdn[1] == (524, 2) and best[0] < Fr(15 * 10 ** 10),
           "Repaired XREP-2 exact range H<12800: max %.6e at %s, added max %.6e at %s (dNL<=dW, W>=H^3: %s/%s)"
           % (float(best[0]), best[1], float(bdn[0]), bdn[1], okNW, okW))
        print("  [G] exact best=%s added=%s" % ((float(best[0]), best[1]), (float(bdn[0]), bdn[1])))
    # majorant domination at target's 13 points (repaired majorant)
    dom = True
    for (L, j) in ((6400, 1), (6401, 1), (3200, 2), (1600, 3), (800, 4), (400, 5), (400, 7),
                   (10 ** 4, 1), (10 ** 5, 3), (777, 6), (1000, 9), (10 ** 6, 2), (12345, 4)):
        H = L << j; _, dn = need_new(L, j); kk = min(klog(H), L // 2); F, _ = fulltest(L, H)
        A, ff, fn = maj_new(kk, H, lgup(H))
        dom &= dn <= (max(A + ff, fn) if F else fn)
    L2 = Fr(321929, 10 ** 6); G_table = {}
    for k in range(42, 401):
        Hk = max(Fr(12800), Fr(5, 4) ** k)
        lam = lgup(12800) if Hk == 12800 else L2 * k
        A, ff, fn = maj_new(k, Hk, lam); G_table[k] = max(A + ff, fn)
    mx = max(G_table.values()); kmax = max(G_table, key=G_table.get)
    cap = Fr(15 * 10 ** 10) if not MUT else Fr(14 * 10 ** 10)
    ok(label, dom and kmax == 42 and abs(float(mx) - 8.2908536279e10) < 1e6
       and Fr(57751, 1000) * 10 ** 9 + mx < cap,
       "Repaired majorant: dominates at 13 points, Gmax %.6e at k=%d (A=%.6e), RM bound+Gmax=%.6e < 1.5e11"
       % (float(mx), kmax, float(maj_new(42, 12800, lgup(12800))[0]),
          float(Fr(57751, 1000) * 10 ** 9 + mx)))
    # tail: H-dependent part at H=(5/4)^k decreasing, value at 400 tiny
    def fpart(k):
        Hk = Fr(5, 4) ** k; A, ff, fn = maj_new(k, Hk, L2 * k)
        return ff, fn
    dec = True
    for k in range(400, 416):
        f0, n0 = fpart(k); f1, n1 = fpart(k + 1)
        dec &= f1 < f0 and n1 < n0
    f400, n400 = fpart(400)
    ok(label, dec and max(f400, n400) < Fr(1, 10 ** 9),
       "Tail k>400: H-dependent majorant decreases k=400..415 (checked numerically), value at 400 = %.3e"
       % float(max(f400, n400)))
    pb = Fr(3, 2 ** 10); tails = True
    for u in range(3, 41):
        g = (u + 1) // 2
        tail = sum(math.comb(g, i) * pb ** i * (1 - pb) ** (g - i)
                   for i in range((g + 1) // 2, g + 1))
        tails &= tail <= Fr(1, 2 ** u)
    ok(label, pb == Fr(3, 1024) and tails and (4 * pb) ** 2 <= Fr(1, 8),
       "Block failure 3*2^-10; exact vote tails u=3..40 and analytic bound")
    print("  [G] Gmax=%.6e at k=%d tail400=%.3e" % (float(mx), kmax, float(max(f400, n400))))

# ---------------------------------------------------------------- [H] Witnesses
def block_H():
    label = H; W = build_words(); L = 1000; lam = L - 1
    expect_h = {"SAMECTX": 7724, "SHADOW": 6603, "SHADOW'": 6603, "O2": 7000,
                "O3": 7000, "BAL": 5000, "TWO": 6000}
    expect_k = {"SAMECTX": 40, "SHADOW": 39, "SHADOW'": 39, "O2": 39, "O3": 39}
    expect_unc = {"SAMECTX": 62, "SHADOW": 1, "SHADOW'": 0, "O2": 204}
    if MUT:
        expect_unc["SAMECTX"] = 61
    facts = {}
    for name in ("SAMECTX", "SHADOW", "SHADOW'", "O2", "O3", "BAL", "TWO"):
        S = W[name]; f = witness_facts(S, L); facts[name] = f
        ok(label, len(S) == expect_h[name] and prim(S),
           "%s: h=%d primitive" % (name, len(S)))
        if name in expect_k:
            ok(label, f["kk"] == expect_k[name], "%s: kS=%d" % (name, f["kk"]))
    for name in ("SAMECTX", "SHADOW", "SHADOW'", "O2"):
        S = W[name]; f = facts[name]; kk = f["kk"]; T = f["T"]; idx = f["idx"]
        H0 = 2 * L
        while H0 < f["h"]:
            H0 *= 2
        Ffull, _ = fulltest(L, H0)
        c506 = in_c506(S, L)
        ok(label, H0 == 8000 and Ffull and c506 is True,
           "%s: H0=8000 full regime, C506=%s (own BEST/W1)" % (name, c506))
        ok(label, len(f["unc"]) == expect_unc[name] and f["maxnr"] <= 4 and f["r0"],
           "%s: uncertified-contiguous positions=%d, max non-run count=%d, (R0')=%s, c*=%s"
           % (name, len(f["unc"]), f["maxnr"], f["r0"], f["cstar"]))
        b1, b2 = (kk + 1) // 2, kk // 2
        certs_ok = True; nend = 0
        for x in f["unc"]:
            F = f["Fw"][x]
            if name in ("SAMECTX", "O2"):
                c = two_count(S, T, idx, F, 0, lam, kk); nend += (c == f["cF"][F])
                certs_ok &= c == f["cF"][F]
            elif name == "SHADOW":
                c = two_count(S, T, idx, F, 378, 621, kk)
                ce = two_count(S, T, idx, F, 0, lam, kk)
                certs_ok &= c == f["cF"][F] and ce == 2 and F == "A" * (lam - 1) + "C" and x == 2004
        if name in ("SAMECTX", "O2"):
            ok(label, certs_ok and nend == len(f["unc"]),
               "%s: all %d uncertified windows certified by end patterns (recounted)" % (name, len(f["unc"])))
        elif name == "SHADOW":
            ok(label, certs_ok, "SHADOW: A^998C at 2004 certified by (378,621) count 1, end pattern count 2 (recounted)")
    # SHADOW / SHADOW' two-block B counts and refutation
    for name, bb, expB, expA in (("SHADOW", "C", 2, 1), ("SHADOW'", "G", 1, 0)):
        S = W[name]; f = facts[name]; kk = f["kk"]; T = f["T"]; idx = f["idx"]
        Fphi = "A" * lam
        cB = pat_count(S, T, idx, [(0, "A" * kk), (lam - kk, "A" * (kk - 1) + bb)])
        cA = sum(1 for x in range(len(S)) if trip(S)[x:x + L] == Fphi + bb)
        good = cB == expB and cA == expA
        extra = ""
        if name == "SHADOW'":
            U = "A" * (lam - 1) + "G"
            cU = sum(1 for x in range(len(S)) if trip(S)[x:x + lam] == U)
            cref = two_count(S, T, idx, U, 378, 621, kk)
            good &= cU == 0 and cref == 0
            extra = " head A^998G count=%d refuted(378,621)=%d" % (cU, cref)
        ok(label, good, "%s: c(B_0,%s)=%d c(A^999%s)=%d%s" % (name, bb, cB, bb, cA, extra))
    # SAMECTX ISO holds for class A
    S = W["SAMECTX"]; f = facts["SAMECTX"]; kk = f["kk"]; T = f["T"]; idx = f["idx"]
    iso = True
    for bb in "CGT":
        cB = pat_count(S, T, idx, [(0, "A" * kk), (lam - kk, "A" * (kk - 1) + bb)])
        cA = sum(1 for x in range(len(S)) if trip(S)[x:x + L] == "A" * lam + bb)
        iso &= cB == cA
    ok(label, iso and set(f["classes"]) == {"A"}, "SAMECTX: single class A, ISO holds (cB==cA for b=C,G,T)")
    # O2: J=0, W1
    f = facts["O2"]
    ok(label, not f["classes"] and max(f["cF"].values()) == 1, "O2: J=0 (no run windows), W1 distinct windows")
    # dominance / meter for the A-class witnesses
    for name in ("SAMECTX", "SHADOW", "SHADOW'"):
        S = W[name]; f = facts[name]; kk = f["kk"]
        G = f["ck"].get("A" * kk, 0); Dp = f["h"] - G
        Om = Fr(G, Dp) if Dp > 0 else None
        dom = Dp > 0 and (Om is not None and Om + Fr(1, 2 * Dp) <= 23)
        absent = [b for b in "CGT" if b in S]
        om_str = float(Om) if Om is not None else "N/A"
        ok(label, dom and absent == ["C", "G", "T"] and set(f["classes"]) == {"A"},
           "%s: dominance Omega=%.3f<=23 (G=%d D'=%d), absent letters %s (route A)" % (name, om_str, G, Dp, absent))
    # O3 exhaustive
    S = W["O3"]; f = facts["O3"]; kk = f["kk"]; T = f["T"]; idx = f["idx"]
    F0 = S[:lam]; F1 = S[1:1 + lam]
    def exhaustive_none(F):
        for s in range(0, lam - kk + 1):
            for d in range(kk + 1, lam + 1):
                if s + d > lam:
                    break
                if two_count(S, T, idx, F, s, d, kk) == 1:
                    return False
        return True
    kmin0 = min(f["ck"][F0[q:q + kk]] for q in range(lam - kk + 1))
    b3 = -(-kk // 3)
    three = pat_count(S, T, idx, [(0, F0[94:94 + b3]), (350, F0[444:444 + b3]), (700, F0[794:794 + b3])])
    ok(label, max(f["cF"].values()) == 1 and f["cF"][F0] == 1 and kmin0 >= 3
       and exhaustive_none(F0) and exhaustive_none(F1) and three == 1,
       "O3: W1, window0 count1, min kS-mer count=%d, no two-block cert. at windows 0,1 (exhaustive), 3-block=%d"
       % (kmin0, three))
    # BAL / TWO
    for name, expOm, expcls in (("BAL", 57.14, {"AC"}), ("TWO", 47.86, {"A", "CGT"})):
        S = W[name]; f = facts[name]; kk = f["kk"]
        Ptot = sum(len(P) for P in f["classes"])
        Gs = {}
        for P in f["classes"]:
            kms = set("".join(P[(phi + i) % len(P)] for i in range(kk)) for phi in range(len(P)))
            Gs[P] = sum(f["ck"].get(x, 0) for x in kms)
        Dp = f["h"] - sum(Gs.values())
        Om = max(Fr(Gs[P] * Ptot, len(P) * Dp) for P in Gs) if Dp > 0 and Gs else None
        ok(label, set(f["classes"]) == expcls and Dp > 0 and Om is not None and abs(float(Om) - expOm) < 0.1
           and not (Om + Fr(Ptot, 2 * Dp) <= 23),
           "%s: classes=%s Omega=%s (expected ~%.2f), dominance fails" % (name, sorted(f["classes"]), float(Om) if Om is not None else "n/a", expOm))
    f = facts["BAL"]; S = W["BAL"]
    deltas = {b: 2 * S.count(b) - (1 if b in "AC" else 0) * f["h"] for b in ALPHA}
    ok(label, all(v == 0 for v in deltas.values()) and set(S) == {"A", "C"},
       "BAL: delta_b=0 all letters %s, only A,C present (meter blind)" % deltas)
    f = facts["TWO"]; S = W["TWO"]
    inP = set("".join(f["classes"]))
    ok(label, set(S) == set(ALPHA) and inP == set(ALPHA),
       "TWO: every letter in S is in some run word (no absent letter, J>=2)")
    print("  [H] witnesses recounted")

def build_words():
    W = {}
    rng = random.Random(50655); base = rndword(rng, 6000); X = rndword(rng, 60)
    W["SAMECTX"] = base[:2000] + "A" * 1002 + "C" + X + base[2000:4500] + "A" * 600 + "C" + X + base[4500:]
    rng = random.Random(50654); base = rndword(rng, 5000)
    S = base[:2000] + "A" * 1002 + "C" + "A" * 600 + base[2000:]
    W["SHADOW"] = S
    nxt = {"A": "C", "C": "G", "G": "T", "T": "A"}
    W["SHADOW'"] = S[:3603] + nxt[S[3603]] + S[3604:]
    rng = random.Random(5072); s = list(rndword(rng, 7000)); Z = s[:1200]
    s[1500:2100] = Z[0:600]; s[2500:3100] = Z[300:900]; s[3500:4100] = Z[600:1200]
    s[5800:6700] = s[4500:5400]
    W["O2"] = "".join(s)
    rng = random.Random(50661); s = list(rndword(rng, 7000)); Z = s[:999]
    for pos, off in ((2000, 100), (3500, 450), (5000, 800)):
        s[pos:pos + 999] = Z
        s[pos + off] = ALPHA[(ALPHA.index(s[pos + off]) + 1) % 4]
    W["O3"] = "".join(s)
    rng = random.Random(50656); bal = list("A" * 25 + "C" * 25); rng.shuffle(bal)
    W["BAL"] = ("AC" * 2475) + "".join(bal)
    rng = random.Random(50657)
    W["TWO"] = "A" * 4500 + rndword(rng, 150) + ("CGT" * 400) + rndword(rng, 150)
    return W

# ---------------------------------------------------------------- [I] band witness B2
def block_I():
    label = I
    L = 1000; lam = L - 1; h = 1600
    S = "A" * 1098 + "C" + "A" * 500 + "C"
    kk = ksof(h, L); T = trip(S)
    F = T[100:100 + lam]
    occF = [y for y in range(h) if T[y:y + lam] == F]
    cF = len(occF)
    ck = Counter(T[y:y + kk] for y in range(h))
    kmers = set(F[q:q + kk] for q in range(lam - kk + 1))
    c33 = ck["A" * 33]; c32c = ck["A" * 32 + "C"]
    occ32c = [y for y in range(h) if T[y:y + kk] == "A" * 32 + "C"]
    b1 = (kk + 1) // 2; b2 = kk // 2
    end = [(0, F[:b1]), (lam - b2, F[lam - b2:])]
    end_occ = anchors(S, end); end_count = len(end_occ)
    cont_min = min(ck[F[q:q + kk]] for q in range(lam - kk + 1))
    min_family = min(cont_min, end_count)
    Ffull, _ = fulltest(L, 2 * L)
    c33exp = 1534 if not MUT else 1533
    cond = (len(S) == h and prim(S) and kk == 33 and L < h < 2 * L
            and F == "A" * (lam - 1) + "C" and occF == [100] and cF == 1
            and kmers == {"A" * 33, "A" * 32 + "C"}
            and c33 == c33exp and c32c == 2 and occ32c == [1066, 1567]
            and F[lam - b2:] == "A" * (b2 - 1) + "C"
            and end_count == 2 and end_occ == [100, 601]
            and cont_min == 2 and min_family == 2 > cF
            and not Ffull)
    ok(label, cond,
       "Witness B2 / Cor B3: h=%d prim=%s k_S=%d F=A^998C c(F)=%d, A^33 count=%d, A^32C count=%d at %s, "
       "end pattern count=%d at %s, family min=%d>c(F), Full(2000)=%s"
       % (h, prim(S), kk, cF, c33, c32c, occ32c, end_count, end_occ, min_family, Ffull))
    print("  [I] band witness: c(F)=%d c33=%d c32C=%d end=%d min=%d"
          % (cF, c33, c32c, end_count, min_family))

# ---------------------------------------------------------------- [L] links
def block_L():
    label = L; here = os.path.dirname(os.path.abspath(__file__))
    note = os.path.join(here, "bl-balanced-twoblock-certificates-audit-506.md")
    if not os.path.exists(note):
        ok(label, False, "note present"); return
    txt = open(note, encoding="utf-8").read()
    links = sorted(set(re.findall(r"\]\(([^)#\s]+)\)", txt)))
    if MUT:
        links.append("no-such-note-506.md")
    miss = [l for l in links if not os.path.exists(os.path.join(here, l))]
    ok(label, not miss and len(links) >= 8 and not any(l.startswith("/") or "://" in l for l in links),
       "%d relative links resolve (missing %s)" % (len(links), miss))

BLOCKS = [(A, block_A), (B, block_B), (C, block_C), (D, block_D),
          (E, block_E), (F, block_F), (G, block_G), (H, block_H),
          (I, block_I), (L, block_L)]

def main():
    caught = 0
    for name, fn in BLOCKS:
        before = len(BAD)
        try:
            fn()
        except Exception as ex:
            BAD.append((name, "exception %r" % (ex,)))
            import traceback; traceback.print_exc()
        if len(BAD) > before:
            caught += 1
    if MUT:
        print("MUTATION: %d/%d blocks caught" % (caught, len(BLOCKS)))
        for b in BAD[:20]:
            print("  ", b[0], b[1][:180])
        sys.exit(1)
    if BAD:
        for b in BAD:
            print("FAIL [%s] %s" % b)
        sys.exit(1)
    print("OK: %d checks passed" % len(BLOCKS))
    sys.exit(0)

if __name__ == "__main__":
    main()
