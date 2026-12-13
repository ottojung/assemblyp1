#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x7-tail-506.md (#506 M2, O1).

Standard library only; integers and Fractions only; no floating point is
used in any decision.  This code is written from the mathematical
definitions, independently of the note's own verifier
(verify_506_x7_tail.py); it shares no function with it.

Blocks:
[A] Constants from their definitions: C', C_Q(2), C_eff at Q=2, the
    Qmax=1021 boundary, the strip Chebyshev bracket, the general-arm
    threshold algebra, the majority bound.
[B] Ring-instance engine for S = B^m W: the abstract window multiset is
    derived, checked against a brute-force construction on small scaled
    instances, and the Lemma 7.1 ring hypotheses (heavy cycles, light
    path) are checked structurally on the abstract data.
[C] Strip instance L=400, p=398: ring, (D), R3, arm failures,
    mismatch-pair count d and annihilation, 127L/128 arithmetic.
[D] T-family L=400, p=799: ring, (D), R3, arm failures, e_T, d_T, N_T,
    threshold.
[E] Random LCG instances L=400 (p=2000) and L=30 (mechanism): ring,
    pair completeness, letters, best letter numerator, threshold;
    (D)/R3 at L=400.
[F] Part (b): nonemptiness constants, K^4 < 4DL/(3C'), the p=201
    instance at m_K: R3, not (D), D > n0 and D > n0/4.
[G] Lemma 3.1 by exact enumeration on a small truth: E[Z_P] = d_h(P)/h
    and Var(Z_P) <= r^2 alpha^{2r}/q + 1 for letter and pair patterns.
[H] Selection separation sanity: for every eligible chain containing h
    (U small), every d >= 1, the true mean d/h is farther than
    d*Delta/(2U^2) from every other candidate mean d/H.
"""

from fractions import Fraction
from collections import Counter

FAILURES = []


def check(cond, msg):
    cond = bool(cond)
    print(("[ok] " if cond else "[FAIL] ") + msg)
    if not cond:
        FAILURES.append(msg)


def ceil_div(a, b):
    return -(-a // b)


# ---------------------------------------------------------------------------
# exact integer roots
# ---------------------------------------------------------------------------

def ceil_kth_root(n, k):
    """least x >= 0 with x^k >= n (n >= 0)."""
    if n <= 0:
        return 0
    hi = 1
    while hi ** k < n:
        hi *= 2
    lo = 0
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** k >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def ceil_sqrt_ratio(num, den):
    """least x >= 0 with x^2 * den >= num, for num, den > 0."""
    return ceil_kth_root(num, 2) if den == 1 else _ceil_sqrt_ratio(num, den)


def _ceil_sqrt_ratio(num, den):
    # least x with x^2 >= num/den  <=>  x^2*den >= num
    lo, hi = 0, 1
    while hi * hi * den < num:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * den >= num:
            hi = mid
        else:
            lo = mid + 1
    return lo


V_NUM, V_DEN = 3307, 3136


def K_of(L):
    """K = ceil(L sqrt(V^L)), V = 3307/3136."""
    return _ceil_sqrt_ratio(L * L * V_NUM ** L, V_DEN ** L)


def H1_of(L):
    """H1 = ceil((L 4^L)^{1/4})."""
    return ceil_kth_root(L * 4 ** L, 4)


def K4_of(L):
    K = K_of(L)
    return max(64 * K, ceil_kth_root((4 ** L) * K * L, 4))


# ---------------------------------------------------------------------------
# [A] constants
# ---------------------------------------------------------------------------
print("== [A] constants from definitions ==")

KP = 2 ** 14
# C' = least C with 12C - 56*2^14*K' >= 7
CP = ceil_div(56 * KP * KP + 7, 12)
check(CP == 1252698796, f"[A] C' = {CP} = 1252698796")
check(12 * CP - 56 * KP * KP >= 7, "[A] C' satisfies the absorption inequality")
check(12 * (CP - 1) - 56 * KP * KP < 7, "[A] C'-1 does not (C' least)")

# C_Q(2) = least C with 12C - 56*2^14*K_Q >= 7, K_Q = 8Q^2 16^Q + 2
KQ2 = 8 * 2 ** 2 * 16 ** 2 + 2
CQ2 = ceil_div(56 * KP * KQ2 + 7, 12)
check(KQ2 == 8194, f"[A] K_Q(2) = {KQ2}")
check(CQ2 == 626502316, f"[A] C_Q(2) = {CQ2} = 626502316 (recomputed)")
check(max(CQ2, CP) == CP, "[A] C_eff = max(C_Q(2), C') = C' at Q=2")

# Qmax boundary: 125*c_7(Q) <= 2^4148 iff Q <= 1021
def CQ(Q):
    KQ = 8 * Q * Q * 16 ** Q + 2
    return ceil_div(56 * KP * KQ + 7, 12)


def c7(Q):
    return 105000 * CQ(Q)


BIG = 2 ** 4148
check(125 * c7(1021) <= BIG, "[A] 125*c_7(1021) <= 2^4148")
check(125 * c7(1022) > BIG, "[A] 125*c_7(1022) > 2^4148 (Qmax=1021 exact)")
check(125 * 105000 * CP <= BIG, "[A] 125*105000*C' <= 2^4148 (Q<=2 case of c_eff)")

# strip bracket: 17*4*(128/127)^2 < 70 and per-group < 1/64 at m >= 2^28 U^4/L
strip_factor = Fraction(17 * 4 * 128 * 128, 127 * 127)
check(strip_factor == Fraction(1114112, 16129), "[A] strip factor = 1114112/16129")
check(strip_factor < 70, "[A] strip factor < 70")
check(all(strip_factor * Fraction(L, 2 ** 28) / L / L < Fraction(1, 64) for L in (2, 3, 400)),
      "[A] strip per-group bound < 1/64 at m >= 2^28 U^4/L (L=2,3,400)")
# monotone in L: strip_factor/(2^28 L) < 70/(2^28 L) <= 70/(2^29) < 1/64
check(70 * 64 < 2 ** 29, "[A] 70/(2^28*2) < 1/64, decreasing in L")

# majority
check(all(2 * (u + 4) >= u + 4 for u in range(3, 10 ** 4)), "[A] 2^{-2g} <= 2^{-u-4}, g=u+4")

# general-arm threshold algebra
alpha = Fraction(59, 56)
check(alpha ** 4 == Fraction(12117361, 9834496), "[A] alpha^4 exact")
check(Fraction(4) * alpha ** 4 + 1 <= 6, "[A] r=2: 4 alpha^4/q + 1 <= 6 at q=1")
check(Fraction(1) * alpha ** 2 + 1 <= 6, "[A] r=1 bound <= 6")
check(6 * 7168 == 3 * 14336, "[A] 6*7168/3 = 14336 (threshold constant)")
check(224 * 64 == 14336, "[A] 224/14336 = 1/64")
check(Fraction(14336 * 87381, CP) < 1 < Fraction(14336 * 87382, CP),
      "[A] the threshold 14336 L/C' is < 1 exactly for L <= 87381")
# the part-(b) interval needs the ceiling of n: x < 4D does not imply ceil(x) < 4D
DD = 100
x = 4 * DD - Fraction(1, 2)
check(x < 4 * DD and ceil_div(x.numerator, x.denominator) == 4 * DD,
      "[A] strict h^4 < 4DL/(C_eff u) does not imply ceil(C_eff h^4 u/L) < 4D")


# ---------------------------------------------------------------------------
# generic circular-word helpers
# ---------------------------------------------------------------------------

def cyc(word, i, L):
    """length-L window of a circular word at position i."""
    n = len(word)
    out = []
    for j in range(L):
        out.append(word[(i + j) % n])
    return tuple(out)


def fourth_root_ceil(n):
    return ceil_kth_root(n, 4)


# ---------------------------------------------------------------------------
# [B] ring-instance engine
# ---------------------------------------------------------------------------

def ring_abstract(L, B, W, m):
    """Window multiset and structure data for S = B^m W (circular).

    Returns bwin (one window per cycle start), jwin (junction windows, in
    path order), path ((L-1)-mers of the light path), cnt (multiset),
    h, occ, bvert.
    """
    p, wl = len(B), len(W)
    reps = 2 + ceil_div(L, p)
    bwin = [tuple((B * reps)[s:s + L]) for s in range(p)]
    nleft = 2 + ceil_div(L, p)
    nright = 2 + ceil_div(L, p)
    seg = list(B) * nleft + list(W) + list(B) * nright
    base = p * nleft
    jwin = [tuple(seg[x:x + L]) for x in range(base - (L - 1), base + wl)]
    path = [tuple(seg[x:x + L - 1]) for x in range(base - (L - 1), base + wl + 1)]
    occ = [0] * p
    for j in range(1, L):
        occ[(-j) % p] += 1
    cnt = Counter()
    for s, w in enumerate(bwin):
        cnt[w] += m - occ[s]
    for w in jwin:
        cnt[w] += 1
    h = p * m + wl
    bvert = {w[:-1] for w in bwin}
    return dict(p=p, wl=wl, bwin=bwin, jwin=jwin, path=path, cnt=cnt,
                h=h, m=m, occ=occ, bvert=bvert)


def ring_structure(d, label, report=True):
    """Check the Lemma 7.1 hypotheses structurally on the window multiset."""
    cnt, L = d["cnt"], len(d["bwin"][0])
    h = d["h"]
    edges = sorted(cnt)
    heavy = [w for w in edges if cnt[w] >= 2]
    light = [w for w in edges if cnt[w] == 1]
    ok = True
    # every edge heavy or light
    ok &= all(cnt[w] >= 1 for w in edges)
    # heavy out/in degree at most one per vertex, and every heavy edge on a cycle
    hout, hin = Counter(), Counter()
    for w in heavy:
        hout[w[:-1]] += 1
        hin[w[1:]] += 1
    ok &= all(v <= 1 for v in hout.values()) and all(v <= 1 for v in hin.values())
    hverts = set(hout) | set(hin)
    ok &= all(hout[v] == 1 and hin[v] == 1 for v in hverts)
    # heavy components are cycles: follow
    hnext = {w[:-1]: w for w in heavy}
    seen = set()
    ncycles = 0
    for v in hverts:
        if v in seen:
            continue
        x = v
        while x not in seen:
            seen.add(x)
            if x not in hnext:
                ok = False
                break
            x = hnext[x][1:]
        if x != v:
            ok = False
        ncycles += 1
    # light out/in degree at most one, components are paths, ends on heavy
    lout, lin = {}, {}
    for w in light:
        if w[:-1] in lout or w[1:] in lin:
            ok = False
        lout[w[:-1]] = w
        lin[w[1:]] = w
    lverts = set(lout) | set(lin)
    ok &= all(v in lout for v in lverts if v not in lin)  # path starts have an out
    # paths: start where no light in, follow to no light out
    npaths = 0
    visited = set()
    for v in lverts:
        if v in lin:
            continue
        npaths += 1
        x = v
        steps = 0
        while x in lout:
            if x in visited:
                ok = False
                break
            visited.add(x)
            x = lout[x][1:]
            steps += 1
            if steps > len(light) + 1:
                ok = False
                break
        if x not in hverts:
            ok = False
        visited.add(x)
    ok &= all(v in visited for v in lverts)
    ok &= npaths == ncycles and ncycles >= 1
    # path order matches jwin order (the light path listed in d["path"])
    ok &= [w[:-1] for w in d["jwin"]] == d["path"][:-1]
    ok &= [w[1:] for w in d["jwin"]] == d["path"][1:]
    # vertices distinct along the path, internal disjoint from cycle vertices
    ok &= len(set(d["path"][1:-1])) == len(d["path"]) - 2
    ok &= not (set(d["path"][1:-1]) & d["bvert"])
    ok &= d["path"][0] in d["bvert"] and d["path"][-1] in d["bvert"]
    # count-one window exists
    ok &= len(light) > 0
    # total count
    ok &= sum(cnt.values()) == h
    if report:
        check(ok, f"{label}: Lemma 7.1 ring hypotheses hold structurally "
                 f"(J={ncycles}, light edges={len(light)}, h has {len(str(h))} digits)")
    return ok


def check_family_formula(seed_L, seed_B, seed_W, seed_m, label):
    """Brute-force check of ring_abstract's window multiset on a small instance."""
    L = seed_L
    B, W, m = seed_B, seed_W, seed_m
    S = list(B) * m + list(W)
    h = len(S)
    brute = Counter(cyc(S, x, L) for x in range(h))
    d = ring_abstract(L, B, W, m)
    check(d["h"] == h and brute == d["cnt"],
          f"{label}: abstract window multiset equals brute force (L={L}, p={len(B)}, m={m})")


print("== [B] ring engine validated on a scaled instance ==")
check_family_formula(6, [0, 0, 1], [3, 3, 3, 3], 7, "[B] scaled ring")
check_family_formula(5, [0, 1, 0, 2], [3, 3], 5, "[B] scaled ring 2")


# ---------------------------------------------------------------------------
# [C]-[F] instances
# ---------------------------------------------------------------------------

def family_m(L, p, wl):
    return ceil_div(H1_of(L) - wl, p)


def D_R3(L, h, label):
    K, K4 = K_of(L), K4_of(L)
    check(h ** 4 >= L * 4 ** L, f"{label}: (D) first clause h^4 >= L 4^L")
    check(h >= K, f"{label}: R3 lower h >= K ({len(str(K))} digits)")
    check(h < K4, f"{label}: R3 upper h < K4")
    return K, K4


print("== [C] strip instance L=400, p=398 ==")
L = 400
B = [0] * 397 + [1]          # A^397 C
W = [2] * 399               # G^399
m = family_m(L, len(B), len(W))
d = ring_abstract(L, B, W, m)
ring_structure(d, "[C] strip")
h, p = d["h"], d["p"]
check(h == p * m + 399, "[C] h = p m + |W|")
K, K4 = D_R3(L, h, "[C] strip")
check(127 * L // 128 == 396 and 127 * L < 398 * 128, "[C] 127L/128 < p (exact: 128*398 > 127*400)")
check(397 != 127 * L // 128 and 397 == ceil_div(127 * L, 128),
      "[C] 127*400//128 = 396 (not 397); 397 is its ceiling")
check(p > L // 2 and 4 * p + 2 > L, "[C] arms (B),(C_Q) fail")
check(Fraction(p * p) < L * Fraction(V_NUM, V_DEN) ** L, "[C] arm (E) fails")
check(m >= 2, "[C] multiplicity m >= 2 (heavy counts)")
dpat = sum(c for w, c in d["cnt"].items() if w[0] == 2 and w[p] == 0)
check(dpat == 397, f"[C] mismatch pair (G,A) at distance 398 has d = {dpat} = 397")
check(all(not (w[0] == 2 and w[p] == 0) for w in d["bwin"]),
      "[C] no cycle window matches the pair (annihilating)")
# the chosen mismatch can be taken at a junction window (T_i != T_{i+398})
check(any(w[0] != w[p] for w in d["jwin"]),
      "[C] a junction window has unequal letters at distance 398 (mismatch exists)")
# Delta for the true chain: every varying length is a multiple of p, so Delta >= p
check(398 * 128 > 127 * 400, "[C] Delta >= p = 398 > 127L/128 = 396.875")

print("== [D] T-family L=400, p=799 ==")
B = [0] * 398 + [1] + [0] * 399 + [2]   # A^398 C A^399 G
W = [3] * 399                          # T^399
m = family_m(L, len(B), len(W))
d = ring_abstract(L, B, W, m)
ring_structure(d, "[D] T-family")
h, p = d["h"], d["p"]
check(p == 799 and p >= L, "[D] p = 799 >= L")
K, K4 = D_R3(L, h, "[D] T-family")
check(p > L // 2 and 4 * p + 2 > L, "[D] arms (B),(C_Q) fail")
check(Fraction(p * p) < L * Fraction(V_NUM, V_DEN) ** L, "[D] arm (E) fails")
dh_T = sum(c for w, c in d["cnt"].items() if w[0] == 3)
e_T = sum(1 for w in d["bwin"] if w[0] == 3)
N_T = abs(dh_T * p - e_T * h)
check(e_T == 0, "[D] e_T = 0 (no cycle window starts with T)")
check(dh_T == L - 1, f"[D] d_T = {dh_T} = L-1")
check(N_T == (L - 1) * p == 318801, f"[D] N_T = {N_T} = (L-1)p")
varT = Fraction(1) * alpha ** 2 / L + 1
check(Fraction(N_T * N_T) >= varT * 7168 * L / (3 * CP),
      "[D] N_T^2 >= (7168/3) Var_T L/C' (general-arm threshold, sharper form)")
check(Fraction(N_T * N_T) >= Fraction(14336) * L / CP,
      "[D] N_T^2 >= 14336 L/C' (the theorem's stated form)")

print("== [E] random LCG instances ==")


def lcg(n, seed):
    x, out = seed, []
    for _ in range(n):
        x = (48271 * x) % 2147483647
        out.append(x % 4)
    return out


def pair_complete(bwin, L):
    for t in range(1, L):
        if len({(w[0], w[t]) for w in bwin}) < 16:
            return False
    return True


def letter_numerators(d):
    p, h, cnt = d["p"], d["h"], d["cnt"]
    out = {}
    for a in range(4):
        dh = sum(c for w, c in cnt.items() if w[0] == a)
        e = sum(1 for w in d["bwin"] if w[0] == a)
        out[a] = abs(dh * p - e * h)
    return out


B = lcg(2000, 1234567)
W = lcg(800, 7654321)
m = family_m(L, len(B), len(W))
d = ring_abstract(L, B, W, m)
ring_structure(d, "[E] random L=400")
h, p = d["h"], d["p"]
K, K4 = D_R3(L, h, "[E] random L=400")
check(p > L // 2 and 4 * p + 2 > L and Fraction(p * p) < L * Fraction(V_NUM, V_DEN) ** L,
      "[E] arms (B),(C_Q),(E) fail")
check(pair_complete(d["bwin"], L), "[E] every pair occurs among cycle windows at every t=1..399")
check({w[0] for w in d["bwin"]} == {0, 1, 2, 3}, "[E] every letter occurs among cycle windows")
N = letter_numerators(d)
Nbest = max(N.values())
check(Nbest == 46400, f"[E] best letter numerator N = {Nbest} = 46400")
varL = Fraction(1) * alpha ** 2 / L + 1
check(Fraction(Nbest * Nbest) >= varL * 7168 * L / (3 * CP),
      "[E] best letter satisfies the general-arm threshold")

L30 = 30
B30 = lcg(2000, 424242)
W30 = lcg(60, 425019)
d30 = ring_abstract(L30, B30, W30, 3)
ring_structure(d30, "[E] L=30 mechanism")
check(pair_complete(d30["bwin"], L30), "[E] L=30: pair completeness at every distance")

print("== [F] part (b) ==")
check(Fraction(4, 1) / Fraction(V_NUM, V_DEN) ** 2 > Fraction(359, 100), "[F] 4/V^2 > 359/100")
check(Fraction(359, 100) * Fraction(400 ** 3, 401 ** 3) > 3,
      "[F] ratio step (359/100)(L/(L+1))^3 > 3 at L=400")
check(Fraction(359, 100) ** 400 > 12 * CP * 400 ** 3, "[F] base (359/100)^400 > 12C'400^3")
L = 400
K = K_of(L)
check(K ** 4 < 4 * 4 ** L * L / (3 * CP), "[F] K^4 < 4DL/(3C') (interval nonempty at u=3)")
B = [0] * 200 + [1]
W = [2] * 399
p = len(B)
mk = ceil_div(K - 399, p)
hk = p * mk + 399
d = ring_abstract(L, B, W, mk)
ring_structure(d, "[F] part-(b)")
check(d["h"] == hk, "[F] h = p m_K + 399")
K4 = K4_of(L)
check(K <= hk < K4, "[F] K <= h < K4")
check(hk ** 4 < L * 4 ** L, "[F] not (D): h^4 < L 4^L")
n0 = ceil_div(CP * hk ** 4 * 3, L)
check(4 * 4 ** L > n0, "[F] D > n0/4")
check(4 ** L > n0, "[F] D > n0")
check(Fraction(p * p) < L * Fraction(V_NUM, V_DEN) ** L and p > L // 2,
      "[F] arms (B),(E) fail at p=201")
check(p * 128 <= 127 * L, "[F] p = 201 <= 127L/128 (span-p would apply if dense ran)")


# ---------------------------------------------------------------------------
# [G] Lemma 3.1 by exact enumeration
# ---------------------------------------------------------------------------
print("== [G] exact enumeration of the pattern statistic ==")


def M(a, y):
    return Fraction(59, 56) if a == y else Fraction(-1, 56)


def read_law(S, L):
    """all (noisy read, probability) for uniform clean start, eps=1/20."""
    h = len(S)
    eps = Fraction(1, 20)
    law = []
    for s in range(h):
        clean = [S[(s + i) % h] for i in range(L)]
        for y in range(4 ** L):
            Y, prob = [], Fraction(1, h)
            for i in range(L):
                Y.append(y % 4)
                y //= 4
            for i in range(L):
                if Y[i] == clean[i]:
                    prob *= 1 - eps
                else:
                    prob *= eps / 3
            if prob:
                law.append((tuple(Y), prob))
    return law


def stat_Y(Y, pat, q):
    # pat: list of (offset, letter); Z = (1/q) sum_j prod M(letter, Y[j+off])
    total = Fraction(0)
    for j in range(q):
        t = Fraction(1)
        for off, a in pat:
            t *= M(a, Y[j + off])
        total += t
    return total / q


def d_h(S, pat):
    h = len(S)
    span = max(off for off, _ in pat)
    cnt = 0
    for x in range(h):
        if all(S[(x + off) % h] == a for off, a in pat):
            cnt += 1
    return cnt


S = [0, 0, 2, 3]  # A A C G
Lg = 4
law = read_law(S, Lg)
for pat, q, r, name in (
    ([(0, 0)], 4, 1, "letter A"),
    ([(0, 0), (1, 2)], 3, 2, "pair (A,C) at t=1"),
    ([(0, 2), (2, 3)], 2, 2, "pair (C,G) at t=2"),
):
    Zs = [(stat_Y(Y, pat, q), pr) for Y, pr in law]
    mean = sum(z * pr for z, pr in Zs)
    var = sum((z - mean) ** 2 * pr for z, pr in Zs)
    dh = d_h(S, pat)
    check(mean == Fraction(dh, len(S)), f"[G] {name}: E[Z] = d_h/h = {dh}/{len(S)}")
    bound = Fraction(r * r) * alpha ** (2 * r) / q + 1
    check(var <= bound, f"[G] {name}: Var(Z) = {var} <= {bound}")


# ---------------------------------------------------------------------------
# [H] selection separation
# ---------------------------------------------------------------------------
print("== [H] nearest-mean separation ==")
sep_ok = True
import itertools
for U in range(3, 20):
    for h in range(1, U + 1):
        others = [x for x in range(1, U + 1) if x != h]
        for rsize in (2, 3):
            for comb in itertools.combinations(others, rsize - 1):
                Hs = sorted(set(comb) | {h})
                Delta = min(Hs[i + 1] - Hs[i] for i in range(len(Hs) - 1))
                for dd in range(1, 8):
                    mean_h = Fraction(dd, h)
                    tol = Fraction(dd * Delta, 2 * U * U)
                    for H in Hs:
                        if H != h and abs(Fraction(dd, H) - mean_h) <= tol:
                            sep_ok = False
check(sep_ok, "[H] every other candidate mean is more than d*Delta/(2U^2) away (U<20, d<8)")

# ---------------------------------------------------------------------------
# [I] the all-L T-family claim: ring structure at scaled lengths
# ---------------------------------------------------------------------------
print("== [I] T-family ring at scaled lengths ==")
scaled_ok = True
for Ls in list(range(6, 40)) + [100, 200]:
    Bs = [0] * (Ls - 2) + [1] + [0] * (Ls - 1) + [2]
    Ws = [3] * (Ls - 1)
    scaled_ok &= ring_structure(ring_abstract(Ls, Bs, Ws, 8), "", report=False)
check(scaled_ok, "[I] T-family ring hypotheses hold for every L in 6..39,100,200 "
                 "(scaled mechanism; L=400 checked exactly in [D])")

print()
if FAILURES:
    print(f"{len(FAILURES)} CHECK(S) FAILED")
    raise SystemExit(1)
print("ALL CHECKS PASSED")
