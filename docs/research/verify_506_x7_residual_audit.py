#!/usr/bin/env python3
"""Independent exact verifier for the audit of x7-residual-506.md (#506 M2, leaf O1).

Written independently of verify_506_x7_residual.py (no shared code).
Standard library only; integers and Fractions only; no floating point.
Blocks:
[A] arm constants recomputed from definitions; Q=3 scale check (repair R2);
    variance bound with the overlap correction (repair R1); exact Var(Z)
    by enumeration on small instances; Lemma 2.2 statement re-verified.
[B] (D)-guard arithmetic (analytic monotonicity, not only a grid).
[C] obstructions: vacuous periods, 1/q factor, C_req at q=L/128 and q=1,
    large-gap instance (incl. the 2p-skip caveat), full-window constant,
    count-one pinning exact range, deterministic-error interface.
[D] L=400 family: H1, m0, h0, h1 (not-(D) sibling), R3/K4, DL/h1^4 window.
[E] arm mechanism with independent per-cycle laps; mismatch in EVERY Euler
    spelling of c_{H+} on the L=3,h=9 residual truths (break attempt).
[F] censuses recomputed from scratch: (D) rows and not-(D) rows incl. zeros.
[G] scheduling bookkeeping: Qmax boundary, dispatch gate.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd

FAILURES = []


def check(cond, msg):
    if cond:
        print(f"[ok] {msg}")
    else:
        print(f"[FAIL] {msg}")
        FAILURES.append(msg)


V = Fraction(3307, 3136)

# ---------------------------------------------------------------------------
def least_absorption(K):
    # least C with 12C - 56*2^14*K >= 7
    need = 56 * (2 ** 14) * K + 7
    return -(-need // 12)


print("== [A] constants, variance, exact small-case Var(Z) ==")
Kp = 2 ** 14
Cp = least_absorption(Kp)
check(Cp == 1252698796, f"[A] C' recomputed = {Cp}")
check(12 * Cp - 56 * (2 ** 14) * Kp == 16, "[A] absorption slack at C' is exactly 16")
check(12 * (Cp - 1) - 56 * (2 ** 14) * Kp == 4, "[A] C'-1 fails absorption (slack 4 < 7): C' minimal")
c7p = 105000 * Cp
check(c7p == 131533373580000, f"[A] c_7' = 105000 C' = {c7p}")
check(52500 * Cp == 65766686790000, "[A] 52500 C' = 65766686790000")
check(125 * c7p == 16441671697500000 and 125 * c7p < 2 ** 4148,
      "[A] 125 c_7' = 16441671697500000 < 2^4148")

# source constants at Q=1,2,3 (repair R2 evidence: Q=3 exceeds C')
def CQ(Q):
    KQ = 8 * Q * Q * (16 ** Q) + 2
    return least_absorption(KQ)


check((CQ(1), CQ(2), CQ(3)) == (9939628, 626502316, 22548731222),
      f"[A] C_Q(1,2,3) = {CQ(1)}, {CQ(2)}, {CQ(3)}")
check(CQ(1) < Cp and CQ(2) < Cp < CQ(3),
      "[A] C_eff=C' exactly for Q<=2; for Q>=3, C_eff=C_Q(Q)>C' (Thm 2.3 scale needs C_eff)")

# variance bound, all L>=2, d>=1, from q >= L/128 (analytic, exact):
# 16/q <= 2048/L <= 2048 d^2/L ; d^2/q^2 <= 16384 d^2/L^2 <= 8192 d^2/L (L>=2)
# sum <= 10240 d^2/L <= K' d^2/L.
check(Fraction(2048 + 8192) <= Kp, "[A] 10240 <= K'=16384 (variance factor, all L>=2 by the chain above)")
# Chebyshev budget: 256*10240/2^28 < 1/64
check(Fraction(256 * 10240, 2 ** 28) < Fraction(1, 64),
      "[A] 256*10240/2^28 < 1/64 (Chebyshev display)")
check(Fraction(256 * 10240, 2 ** 28) == Fraction(2621440, 2 ** 28),
      "[A] 256*10240 = 2621440 (display numerator)")
# sharp form 256 * K' / 2^28 = 1/64 exactly
check(Fraction(256 * Kp, 2 ** 14 * Kp) == Fraction(1, 64), "[A] 256 K'/(2^14 K') = 1/64")

# R1 evidence: placements overlap when p < q; overlap-corrected bound still <= 16/q
def overlaps(L, p):
    q = L - p
    pairs = [{j, j + p} for j in range(q)]
    return sum(1 for a in range(q) for b in range(a + 1, q) if pairs[a] & pairs[b])


check(overlaps(400, 2) == 396 and overlaps(5, 1) == 3,
      "[A] R1: pairs {j,j+p} are NOT disjoint when p<q (396 overlaps at L=400,p=2)")
check(overlaps(400, 201) == 0 and overlaps(18, 12) == 0,
      "[A] disjoint exactly when p>=q (the audited instances)")
# each summand overlaps at most 3 others (itself, j-p, j+p); |Cov| <= (59/56)^4
check(3 * Fraction(59, 56) ** 4 <= 16,
      "[A] R1 repair: Var(Z|W) <= 3(59/56)^4/q <= 16/q (bound of Lemma 2.2 survives)")
check(Fraction(59, 56) ** 4 == Fraction(12117361, 9834496), "[A] (59/56)^4 exact value")


def exact_moments(S, L, p, a, b):
    h = len(S)
    q = L - p
    d = sum(1 for t in range(h) if S[t] == a and S[(t + p) % h] == b)
    M = lambda x, y: Fraction(59, 56) if x == y else Fraction(-1, 56)
    SS = S + S
    EZ = Fraction(0)
    EZ2 = Fraction(0)
    for s in range(h):
        W = SS[s:s + L]
        for Y in product(range(4), repeat=L):
            pr = Fraction(1)
            for i in range(L):
                pr *= Fraction(19, 20) if Y[i] == W[i] else Fraction(1, 60)
            Z = sum(M(a, Y[j]) * M(b, Y[j + p]) for j in range(q)) / q
            w = pr / h
            EZ += w * Z
            EZ2 += w * Z * Z
    return d, EZ, EZ2 - EZ * EZ


S5 = tuple([0, 1] * 6 + [2] * 4)  # L=5, h=16 ring instance
ok = True
for (p, a, b) in [(2, 0, 2), (2, 1, 2), (1, 0, 1), (1, 1, 0), (3, 0, 2)]:
    d, EZ, var = exact_moments(S5, 5, p, a, b)
    q = 5 - p
    if not (EZ == Fraction(d, 16) and var <= Fraction(16, q) + Fraction(d * d, q * q)):
        ok = False
        print("  moments fail", p, a, b, d, EZ, var)
check(ok, "[A] exact enumeration (L=5): E[Z]=d/h and Var(Z)<=16/q+d^2/q^2, incl. overlapping p<q cases")

# majority bound
check(all(2 ** (2 * (u + 4)) >= 2 ** (u + 4) for u in range(3, 300)),
      "[A] 2^{-2g} <= 2^{-u-4} for g=u+4, u>=3")
# threshold fits iff L>=128: 127L <= 128(L-1) <=> L>=128
check(all((127 * L <= 128 * (L - 1)) == (L >= 128) for L in range(2, 3000)),
      "[A] 127L/128 <= L-1 iff L>=128")

# ---------------------------------------------------------------------------
print("== [B] explicit (D) guard ==")
# f(u,L) = 122880 u L - 49152(u+2L+8); f(3,2)=0; increments positive:
# f(u+1,L)-f(u,L) = 122880L-49152 > 0 for L>=2; f(u,L+1)-f(u,L) = 122880u-98304 > 0 for u>=3.
check(122880 * 3 * 2 - 49152 * (3 + 4 + 8) == 0, "[B] guard equality at (u,L)=(3,2)")
check(122880 * 2 - 49152 > 0, "[B] increment in u positive for L>=2")
check(122880 * 3 - 98304 > 0, "[B] increment in L positive for u>=3")
# hence inequality for all u>=3, L>=2 (analytic); spot grid:
check(all(122880 * u * L >= 49152 * (u + 2 * L + 8)
          for u in (3, 4, 7, 100) for L in (2, 3, 400, 5000)),
      "[B] 122880 uL >= 49152(u+2L+8) on spot grid (all-parameter proof by increments)")
check(Cp >= 122880 and CQ(1) >= 122880, "[B] C' >= 122880 and C_Q(1) >= 122880")
check(Cp * 3 >= 4 * 92160, "[B] C_eff u >= 4*92160 already at u=3 (Corollary 2.6 density step)")
check(Cp * 3 >= 16, "[B] C_eff u >= 16/3 (Sec. 4.3 sibling step), a fortiori")

# ---------------------------------------------------------------------------
print("== [C] obstructions ==")
ok = True
for L in range(2, 601):
    W = L // 2
    for p in range(W + 1, L):
        for i in range(0, W):
            if i + p < W:
                ok = False
check(ok, "[C] p>floor(L/2): every length-W word has period p vacuously (grid L<=600)")

ok = True
for L in range(2, 1001):
    for p in range(L, 2 * L):
        if p > L // 2 and not (L - p < L):
            ok = False
check(all(Fraction(1, L - p) > Fraction(2, L) for L in range(3, 501) for p in range(L // 2 + 1, L)),
      "[C] p>L/2 gives q=L-p<L/2 so 1/q>2/L (exact)")

def Creq(L, q, u=3):
    return Fraction(32768 * (u + 4) * L * (16 * q + 1), u * q * q)


# analytic bound at q>=L/128, u=3: L(16/q+1/q^2) <= 2048+16384/L <= 2089 for L>=400
check(Fraction(32768 * 7 * 2089, 3) < 2 ** 30, "[C] C_req(q>=L/128) <= 2^30 analytic (L>=400)")
check(all(Creq(L, 1) >= 10 ** 6 * L for L in range(400, 3001)),
      "[C] C_req(q=1) >= 10^6 L (grows with L)")
check(Fraction(32768 * 7 * 17, 3) >= 10 ** 6, "[C] 32768*7*17/3 >= 10^6 (q=1 per-L factor)")

check(Fraction(625) < 49 * V ** 49, "[C] L=49,p=25: 25^2 < 49 V^49 (large-gap guard fails at Delta=p)")
check(Fraction(2500) >= 49 * V ** 49,
      "[C] R5 evidence: (2p)^2 >= 49 V^49 — a skipped gap Delta=2p WOULD pass the guard; "
      "Delta=p is therefore load-bearing and unproved in the note")

# full-window: m>=16384 D U^4, n<16 C U^4 t/L  =>  C > 1024 D L/t
check(1024 * (4 ** 400) * 400 > 2 ** 818, "[C] R6: 1024*D*L > 2^818 at L=400")
check(1024 * (4 ** 400) * 400 > (2 ** 700) * (2 ** 118),
      "[C] R6: at t<=2^700 the full-window arm needs branch constant C > 2^118")

# count-one pinning, exact range (repair R9): gaps 1/(h(h+1)) >= 1/(U(U-1)) for h<=U-1;
# disjointness of (1/h-u,1/h+u), u=1/(64U), needs 1/(h(h+1)) >= 1/(32U) for all h<U.
def pins(U):
    return all(Fraction(1, h * (h + 1)) >= Fraction(1, 32 * U) for h in range(2, U))


check([U for U in range(2, 60) if pins(U)] == list(range(2, 34)),
      "[C] R9: pinning by u=1/(64U) works exactly for U<=33 (note's 1/U^2/U<32 is off by a small constant)")
check([U for U in range(2, 100) if Fraction(1, 64 * U) < Fraction(1, 2 * U * U)] == list(range(2, 32)),
      "[C] the note's displayed comparison 1/(64U)<1/(2U^2) holds exactly for U<32")

# sharper u: C > 768 V^L L a / t, strictly increasing in L (ratio argument, exact):
# f(L+1)/f(L) = V (L+1)/L (a+2)/a > 1 since V>1.
check(V > 1, "[C] V>1 so V^L L (t+2L+8) is strictly increasing in L (ratio >1 factorwise)")
val400num = 768 * (3307 ** 400) * 400 * 811
val400den = 3 * (3136 ** 400)
check(Fraction(val400num, val400den) > 10 ** 16,
      "[C] pinning constant at L=400,t=3 exceeds 10^16 (exact integer comparison)")

# Sec. 3.5 uniform config: ell = h - p*m_w light edges; diffs ell/(h(h+p)), p/(h(h+p));
# max diff <= 2u = 1/(32U) iff 32 U max(p,ell) <= h(h+p). At U=h iff 32 max(p,ell) <= h+p.
check(all((Fraction(max(p, ell), h * (h + p)) <= Fraction(1, 32 * h)) == (32 * max(p, ell) <= h + p)
          for (h, p, ell) in [(2409, 201, 798), (101, 12, 34), (10 ** 6, 201, 798), (798, 25, 96)]),
      "[C] Sec.3.5 equivalence: maxdiff<=2u iff 32U max(p,ell)<=h(h+p) (instance check in [D] with h1)")

# ---------------------------------------------------------------------------
print("== [D] L=400 family ==")


def ceil_root4(x):
    lo, hi = 0, 1
    while hi ** 4 < x:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= x:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ceil_sqrt_ratio(L):
    # least K with K^2 >= L^2 * 3307^L / 3136^L  <=>  K^2 * 3136^L >= L^2 * 3307^L
    lo, hi = 0, 1
    while hi * hi * (3136 ** L) < L * L * (3307 ** L):
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * (3136 ** L) >= L * L * (3307 ** L):
            hi = mid
        else:
            lo = mid + 1
    return lo


L, p, g = 400, 201, 399
q = L - p
D400 = 4 ** L
H1 = ceil_root4(L * D400)
check(H1 ** 4 >= L * D400 and (H1 - 1) ** 4 < L * D400, "[D] H1 = least H with H^4>=400*4^400")
m0 = max(-(-(H1 - g) // p), -(-(L + 2 * p - 1) // p))
h0 = p * m0 + g
h1 = h0 - p
check(h0 ** 4 >= L * D400 > h1 ** 4, "[D] h0 meets (D) first clause, sibling h1=h0-201 fails it")
check((h0 - p) ** 4 < L * D400, "[D] h0 least in family meeting first clause")
K400 = ceil_sqrt_ratio(L)
K4 = max(64 * K400, ceil_root4(D400 * K400 * L))
check(K400 <= h1 < h0 < K4, "[D] both instances in R3={K<=h<K4}")
ratio = Fraction(D400 * L, h1 ** 4)
check(Fraction(1) < ratio < Fraction(4, 3), f"[D] D L/h1^4 in (1,4/3): {ratio.numerator.bit_length()}.. scaled exact check")
check(p <= 127 * L // 128 == 396, "[D] 201 <= 127*400/128 floor 396")
check(q == 199 and q >= -(-L // 128), "[D] q=199 >= ceil(400/128)=4")
check(m0 - 1 >= 4, "[D] sibling multiplicity parameter m1=m0-1 >= 4 (residue counts m1-2>=2)")
for m in (4, 5, 10, 100, m0 - 1, m0):
    heavy = (p - q + 1) * (m - 1) + (q - 1) * (m - 2)
    check(heavy == p * m - L + 1 and heavy + 2 * (L - 1) == p * m + g,
          f"[D] heavy/light mass identity at m={'m0-1' if m == m0 - 1 else ('m0' if m == m0 else m)}")
check(32 * 798 <= h1 + 201, "[D] Sec.3.5 condition at U=h1: 32*798 <= h1+201")

# ---------------------------------------------------------------------------
print("== [E] arm mechanism: independent laps + every Euler spelling ==")


def windows_of(S, L):
    h = len(S)
    SS = S + S
    return Counter(tuple(SS[i:i + L]) for i in range(h))


def heavy_cycles(cnt):
    succ = {}
    edge_of = {}
    for w, c in cnt.items():
        if c >= 2:
            u, v = w[:-1], w[1:]
            assert u not in succ or succ[u] == v
            succ[u] = v
            edge_of[u] = w
    cycles = []
    done = set()
    for st in list(succ):
        if st in done:
            continue
        path, pos, x = [], {}, st
        while x in succ and x not in pos:
            pos[x] = len(path)
            path.append(x)
            x = succ[x]
        if x in pos:
            vs = path[pos[x]:]
            cycles.append([edge_of[v] for v in vs])
        done.update(path)
    return cycles


def mechanism(S, L, plcm):
    """pattern (a,b) at distance plcm; check (i) occurs in S with d>=1,
    (ii) no edge of any cycle with length | plcm matches, (iii) d constant
    over INDEPENDENT per-cycle laps."""
    cnt = windows_of(S, L)
    cycs = heavy_cycles(cnt)
    lens = [len(c) for c in cycs]
    # find mismatch pair in S at distance plcm (occurs and a!=b guaranteed tested by caller)
    h = len(S)
    pairs = {(S[t], S[(t + plcm) % h]) for t in range(h)}
    mis = [(a, b) for (a, b) in pairs if a != b]
    if not mis:
        return False, "no mismatch in S"
    a, b = sorted(mis)[0]
    dS = sum(1 for t in range(h) if S[t] == a and S[(t + plcm) % h] == b)
    if dS < 1:
        return False, "d=0"
    # (ii)
    for c in cycs:
        if plcm % len(c) == 0:
            for w in c:
                if w[0] == a and w[plcm] == b:
                    return False, "cycle edge matches pattern"
    # (iii) independent laps: for each cycle independently subtract k=0..mincount-1
    base = dS
    # d from spectrum: sum counts of windows matching at 0,plcm equals dS by definition
    for c in cycs:
        if plcm % len(c) != 0:
            continue
        kmax = min(cnt[w] for w in c) - 1
        for k in range(kmax + 1):
            modified = dict(cnt)
            for w in c:
                modified[w] -= k
            dmod = sum(cc for w, cc in modified.items() if w[0] == a and w[plcm] == b)
            if dmod != base:
                return False, f"d changed under lap k={k}"
    return True, f"P={sorted(set(lens))} d={dS} pattern=({a},{b})@%d" % plcm


# L=18 single-period instance (source Remark 2.2 family, m=7)
S18 = tuple([0] * 11 + [1]) * 1
S18 = tuple(([0] * 11 + [1]) * 7 + [2] * 17)
ok18, info18 = mechanism(S18, 18, 12)
check(ok18, f"[E] L=18,p=12 mechanism with independent laps: {info18}")

# L=18 two-cycle {3,4} instance from x7-q3 Sec. 7.4 (h=1063)
seg1 = [0, 0, 2] * 151
seg2 = [0, 0, 0, 3] * 151
sep1 = [2, 3, 1]
sep2 = [1, 2, 3]
sep3 = [3, 2, 1]
# separators GTC, CGT, TCG with A=0,C=1,G=2,T=3: order seg1 -sep1- seg2 -sep2- (seg1 again?) Use note order:
# segments (AAG)^151,(AAAT)^151 with separators GTC, CGT (two segments, ring J=2)
S34 = tuple(seg1 + [2, 3, 1] + seg2 + [1, 2, 3])
check(len(S34) == 1063, f"[E] {{3,4}} instance length {len(S34)}")
cnt34 = windows_of(S34, 18)
lens34 = sorted(len(c) for c in heavy_cycles(cnt34))
check(sorted(set(lens34)) == [3, 4], f"[E] {{3,4}} instance P(set)={sorted(set(lens34))} (cycle lengths {lens34})")
ok34, info34 = mechanism(S34, 18, 12)
check(ok34, f"[E] {{3,4}} mechanism at p=lcm=12 with independent laps: {info34}")

# every Euler spelling of c_{H+} has a mismatch: L=3,h=9 residual truths (from census words below)
# and the L=18 instance. c_{H+} from exact frequencies eligibility.


def eligible_exact(S, L):
    h = len(S)
    cnt = windows_of(S, L)
    A = sorted(cnt)
    zmin = min(Fraction(cnt[w], h) for w in A)
    out = []
    spectra = {}
    for H in range(L, h + 1):
        if not (Fraction(7, 8) <= H * zmin <= Fraction(9, 8)):
            continue
        cH = {w: int(H * Fraction(cnt[w], h) + Fraction(1, 2)) for w in A}
        if sum(cH.values()) != H:
            continue
        bal = Counter()
        for w, c in cH.items():
            bal[w[:-1]] -= c
            bal[w[1:]] += c
        if any(bal.values()):
            continue
        out.append(H)
        spectra[H] = cH
    return out, spectra


def all_circuits(cnt, cap=5000):
    adj = defaultdict(list)
    for w, c in cnt.items():
        adj[w[:-1]].extend([w] * c)
    start = next(iter(cnt))[:-1]
    total = sum(cnt.values())
    res = []

    def dfs(u, letters, used):
        if len(res) >= cap:
            return
        if used == total:
            if u == start:
                res.append(list(letters))
            return
        seen = set()
        for w in list(adj[u]):
            if w in seen:
                continue
            seen.add(w)
            adj[u].remove(w)
            letters.append(w[-1])
            dfs(w[1:], letters, used + 1)
            letters.pop()
            adj[u].append(w)

    dfs(start, [start[0]] if start else [], 0)
    return res


# ---------------------------------------------------------------------------
print("== [F] censuses recomputed ==")


def rotations_int(v, h):
    mask = (1 << (2 * h)) - 1
    return [((v << (2 * s)) | (v >> (2 * (h - s)))) & mask if s else v for s in range(h)]


def windows_key_int(v, h, L):
    mask = (1 << (2 * L)) - 1
    ext = v | (v << (2 * h))
    return tuple(sorted((ext >> (2 * i)) & mask for i in range(h)))


def periods_of_key(key, L):
    cnt = Counter(key)
    succ = {}
    for w, c in cnt.items():
        if c >= 2:
            o = w & ((1 << (2 * (L - 1))) - 1)
            inn = w >> 2
            assert o not in succ or succ[o] == inn, "heavy functional violated"
            succ[o] = inn
    seen, P = set(), set()
    for st in list(succ):
        if st in seen:
            continue
        path, pos, x = [], {}, st
        while x in succ and x not in pos:
            pos[x] = len(path)
            path.append(x)
            x = succ[x]
        if x in pos:
            P.add(len(path) - pos[x])
        seen.update(path)
    return P


def lcmset(P):
    r = 1
    for x in P:
        r = r // gcd(r, x) * x
    return r


def census(L, h):
    """Return (singleton primitive reps [(key,P)], all reps) grouped by spectrum."""
    spec = defaultdict(list)
    for v in range(4 ** h):
        rots = rotations_int(v, h)
        if rots[0] != min(rots):
            continue
        spec[windows_key_int(v, h, L)].append((v, len(set(rots)) == h))
    reps = []
    for key, prims in spec.items():
        if len(prims) == 1 and prims[0][1]:
            reps.append((prims[0][0], key))
    return reps


def holds_D(L, h):
    return h ** 4 >= L * (4 ** L) and h * h * (3136 ** L) >= (L * L) * (3307 ** L)


def K_of(L):
    k = 0
    while k * k * (3136 ** L) < L * L * (3307 ** L):
        k += 1
    return k


EXP_D = {(2, 8): (1164, 24), (2, 10): (2334, 264), (3, 9): (23212, 12), (4, 9): (28880, 0)}
residual_words = []
for (L, h), (et, er) in sorted(EXP_D.items()):
    tot = res = 0
    rp = Counter()
    for (v, key) in census(L, h):
        if not holds_D(L, h):
            continue
        tot += 1
        P = periods_of_key(key, L)
        A = (len(P) == 0)
        B = (lcmset(P) <= L // 2)
        E = all(x * x * (3136 ** L) >= L * (3307 ** L) for x in P)
        Cinf = all(4 * x + 2 <= L for x in P)
        if not (A or B or E or Cinf):
            res += 1
            rp[tuple(sorted(P))] += 1
            residual_words.append((L, h, v, tuple(sorted(P))))
    check(tot == et and res == er, f"[F] (D) census L={L} h={h}: total {tot} residual {res}")

check(sorted((L, h, P) for (L, h, _, P) in residual_words) ==
      [(2, 8, (1, 2))] * 24 + [(2, 10, (1, 2))] * 240 + [(2, 10, (1, 3))] * 24 + [(3, 9, (1, 2))] * 12,
      "[F] residual (L,h,P) multiset matches note Sec. 6.1")

# mechanism + every-spelling test on L=3,h=9 residual truths; abstention on L=2,h=8
def word_of(v, h):
    return tuple((v >> (2 * (h - 1 - i))) & 3 for i in range(h))


cov3 = 0
spell_ok = 0
spell_total = 0
for (L, h, v, P) in residual_words:
    if (L, h) != (3, 9):
        continue
    S = word_of(v, h)
    l0 = lcmset(set(P))
    okm, _ = mechanism(S, L, l0)
    assert okm and l0 == 2
    cov3 += 1
    elig, spectra = eligible_exact(S, L)
    assert h in elig
    Hp = max(elig)
    circuits = all_circuits(spectra[Hp])
    for T in circuits:
        spell_total += 1
        assert any(T[i] != T[(i + l0) % len(T)] for i in range(len(T)))
        spell_ok += 1
check(cov3 == 12, "[F] L=3,h=9: all 12 residual truths pass independent-lap mechanism (p=2)")
check(spell_ok == spell_total and spell_total >= 12,
      f"[F] every Euler spelling of c_H+ on those truths has a distance-2 mismatch ({spell_total} circuits)")

notcov2 = 0
for (L, h, v, P) in residual_words:
    if (L, h) != (2, 8):
        continue
    assert lcmset(set(P)) == 2 > L - 1
    notcov2 += 1
check(notcov2 == 24, "[F] L=2,h=8: L0=2 > L-1, arm abstains on all 24")

# L=18 instance: every spelling of c_{H+} has a distance-12 mismatch
elig18, spectra18 = eligible_exact(S18, 18)
circ18 = all_circuits(spectra18[max(elig18)], cap=2000)
ok_spell18 = all(any(T[i] != T[(i + 12) % len(T)] for i in range(len(T))) for T in circ18)
check(ok_spell18 and len(circ18) >= 1, f"[E] L=18: mismatch in every spelling of c_H+ ({len(circ18)} circuits, elig={elig18})")

NOTD = {
    (2, 2): (6, {(): 6}),
    (3, 3): (20, {(): 20}),
    (4, 4): (60, {(): 60}), (4, 5): (204, {(): 204}),
    (5, 5): (204, {(): 204}), (5, 6): (670, {(): 670}),
    (5, 7): (2340, {(1,): 12, (): 2328}), (5, 8): (8160, {(1,): 48, (): 8112}),
    (6, 6): (670, {(): 670}), (6, 7): (2340, {(): 2340}),
    (6, 8): (8160, {(1,): 12, (): 8148}),
    (6, 9): (29120, {(1,): 48, (): 29060, (2,): 12}),
    (6, 10): (104754, {(1,): 192, (): 104514, (2,): 36, (3,): 12}),
}
for L in range(2, 7):
    K = K_of(L)
    for h in range(L, K + 3):
        nd = 0
        ndP = Counter()
        for (v, key) in census(L, h):
            if holds_D(L, h):
                continue
            nd += 1
            ndP[tuple(sorted(periods_of_key(key, L)))] += 1
        exp = NOTD.get((L, h))
        if exp is None:
            check(nd == 0, f"[F] not-(D) census L={L} h={h}: 0 (zero row)")
        else:
            check(nd == exp[0] and dict(ndP) == exp[1],
                  f"[F] not-(D) census L={L} h={h}: {nd} truths, P={dict(ndP)}")

# ---------------------------------------------------------------------------
print("== [G] scheduling ==")
check(125 * 105000 * CQ(1021) <= 2 ** 4148 < 125 * 105000 * CQ(1022),
      "[G] Qmax boundary recomputed: 125 c_7(1021) <= 2^4148 < 125 c_7(1022)")
check(Fraction(4, 3) * 10 ** 9 / Fraction(1, 52500) == 70000000000000,
      "[G] (4/3)G/c_B = 7*10^13")
check(Fraction(70000000000000) < 2 ** 4148, "[G] dispatch gate at composition scale")

print()
if FAILURES:
    print(f"{len(FAILURES)} FAILURES")
    raise SystemExit(1)
print("all checks passed")
