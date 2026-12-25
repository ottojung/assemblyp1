#!/usr/bin/env python3
"""Independent audit checker for list-completeness-map-v2-506.md (#506, epsilon = 1/20).

Standard library only; run with `python3 -I`.  It needs the merged research
directory (default: repo/docs/research beside this script, or --repo DIR) and
the note under audit (default: list-completeness-map-v2-506.md beside this
script, or --note FILE).  Written from the definitions in the cited merged
notes, not from the note's own verifier.

Blocks
  [A] family table: 46 rows (34 M, 7 R, 5 opt), reduced 39 (not minimal),
      retired rows; FMARK merged at HEAD with its own count 46 (R-V2-1, R-V2-4).
  [B] LC-K arithmetic: R(k), a_c(k), 4a*(k), budget, C_LO(k), LO-CP ranges,
      one-marginal range Lambda, G0', Q_LC', Q_B', rho_LC' at k = 34, 39, 45, 46.
  [C] Proposition RET-A: tau_W exact (map §3.1), a, a_h, tau_0 (sepgen §1);
      5a >= tau_W on 400..2e5 and an exact-integer grid to 1e60; the window
      sandwich dmin >= D - (h - L) by brute force; BALC_1 inside (A);
      tau_0 <= 8.7 sqrt(L ln L) but not <= 5.6 sqrt(L ln L) at L = 2 (R-V2-7).
  [D] Proposition RET-D: the H_RMm clauses of a^{h-1}c computed from the
      definitions of medium-and-dominant-runs §0/§1.4/§3.1, at small L and at
      L = 400 (several h up to 10L); a shadow analogue fails (R3M).
  [E] Proposition GP-LM: (KR) of long-genome-marker §1 for A^{L-2}CA^{L-2}G.
  [F] Proposition TR: BEST count Phi_9 = 1 for A^x C^{L-x} (cross-checked by
      Euler-circuit enumeration at small L), D(S,1) = 2, and D1 >= 2/57 for
      every once-occurring klog(L)-window at L = 400.
  [G] Proposition SPREAD: SPREAD2 and random members (f = 2..1450) at
      L = 262147: Phi_16 >= 2 by BEST, no once-occurring 55-window, R1mult
      fails, W_1 > L/10 (condition (H)), a^15 repeats, D(S,1) = 2f < tau_0;
      two letters only, so outside H_ACAG^bal (R-V2-8); a^k count L - fk >= 2.
  [H] HIGH-P (periodic-run-counts §8 construction): dmin = 149, not <= 81
      (R-V2-9), but below tau_LW(1000, 5100) = 223 and tier(1000) = 289.
  [I] monotone lap's read constant is unquantified (R-V2-5); C_Q(19) explicit.
  [J] gap map: G1, G2, G5..G14 apply once each (G3/G4 dropped), G14 is the
      old sentence plus the update (R-V2-2); patched copy passes the merged
      gap-map verifier (OK 1909) and the merged map audit checker
      verify_506_list_completeness_map_audit.py; the old G3/G4/G14 patch FAILS
      the merged map audit checker ([P] E30, [Q] O7 quote); G10/G13 wording
      and no existing leaf label changed (R-V2-6).

Prints "OK: N checks passed" and exits 0.  --mutate replaces one fact per
block by a false one; every block must then fail; exits 1 if all fail.
"""

import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ARGS = sys.argv[1:]
MUT = "--mutate" in ARGS


def argval(name, default):
    if name in ARGS:
        return ARGS[ARGS.index(name) + 1]
    return default


_default_repo = argval("--repo", None)
if _default_repo is None:
    # Default: this script lives in the research directory.
    RES = HERE
    if not os.path.isfile(os.path.join(RES, "m2-gap-map-506.md")):
        RES = os.path.join(HERE, "repo", "docs", "research")
else:
    RES = _default_repo
NOTE = argval("--note", os.path.join(HERE, "list-completeness-map-v2-506.md"))
if not os.path.isfile(os.path.join(RES, "m2-gap-map-506.md")):
    sys.exit("FAIL: research directory not found: %s" % RES)
TEXT = open(NOTE, encoding="utf-8").read()


def read(name):
    return open(os.path.join(RES, name), encoding="utf-8").read()


N = [0]


def ok(cond, msg):
    N[0] += 1
    if not cond:
        raise AssertionError(msg)


# ------------------------------------------------------------------ helpers
def klog(x):
    k = 0
    while 5 ** (k + 1) <= 4 ** (k + 1) * x:
        k += 1
    return k


def bitlen(x):
    return int(x).bit_length()


def ceil_isqrt(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def least_rot(w):
    return min(w[i:] + w[:i] for i in range(len(w)))


def cyc(S, x, n):
    h = len(S)
    x %= h
    T = S * (n // h + 2)
    return T[x:x + n]


def smallest_period(w):
    n = len(w)
    f = [0] * n
    for i in range(1, n):
        j = f[i - 1]
        while j and w[i] != w[j]:
            j = f[j - 1]
        if w[i] == w[j]:
            j += 1
        f[i] = j
    return n - f[-1]


# BEST theorem: Phi_k = T_w prod (outdeg-1)! / prod mult(e)!, exact
def det_frac(M):
    M = [[Fr(x) for x in row] for row in M]
    n = len(M)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c]:
                f = M[r][c] / M[c][c]
                for j in range(c, n):
                    M[r][j] -= f * M[c][j]
    return d


def fact_ratio(nums, dens):
    """prod(a! for a in nums) / prod(b! for b in dens), exactly, pairing large terms."""
    nums = sorted(nums, reverse=True)
    dens = sorted(dens, reverse=True)
    val = Fr(1)
    while len(nums) < len(dens):
        nums.append(0)
    while len(dens) < len(nums):
        dens.append(0)
    for a, b in zip(nums, dens):
        if a >= b:
            p = 1
            for j in range(b + 1, a + 1):
                p *= j
            val *= p
        else:
            p = 1
            for j in range(a + 1, b + 1):
                p *= j
            val /= p
    return val


def phi_k(S, k):
    h = len(S)
    T = S + S[:k]
    edges = Counter(T[x:x + k] for x in range(h))
    verts = sorted({e[:-1] for e in edges} | {e[1:] for e in edges})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    outdeg = [0] * n
    Lap = [[0] * n for _ in range(n)]
    for e, m in edges.items():
        u, v = idx[e[:-1]], idx[e[1:]]
        outdeg[u] += m
        if u != v:
            Lap[u][u] += m
            Lap[u][v] -= m
    root = idx[T[0:k - 1]]
    minor = [[Lap[i][j] for j in range(n) if j != root] for i in range(n) if i != root]
    Tw = det_frac(minor) if minor else Fr(1)
    return Tw * fact_ratio([d - 1 for d in outdeg], list(edges.values()))


def euler_classes(S, k, cap=60):
    h = len(S)
    T = S + S[:k]
    edges = Counter(T[x:x + k] for x in range(h))
    out = {}
    for e in edges:
        out.setdefault(e[:-1], []).append(e)
    start = T[:k - 1]
    rem = dict(edges)
    words = set()
    path = []

    def dfs(v, used):
        if len(words) >= cap:
            return
        if used == h:
            if v == start:
                words.add(least_rot("".join(e[0] for e in path)))
            return
        for e in out.get(v, []):
            if rem[e]:
                rem[e] -= 1
                path.append(e)
                dfs(e[1:], used + 1)
                path.pop()
                rem[e] += 1

    sys.setrecursionlimit(20000)
    dfs(start, 0)
    return words


def Dshift(S, s):
    h = len(S)
    return sum(1 for i in range(h) if S[i] != S[(i + s) % h])


def dmin_windows(S, L):
    h = len(S)
    best = None
    for s in range(1, h):
        m = [1 if a != b else 0 for a, b in zip(S, S[s:] + S[:s])]
        mm = m + m[:L]
        c = sum(mm[:L])
        mn = c
        for x in range(1, h):
            c += mm[x + L - 1] - mm[x - 1]
            if c < mn:
                mn = c
        if best is None or mn < best:
            best = mn
    return best


# ------------------------------------------------------------------ [A] family
def block_A():
    sec = TEXT.split("### 1.1 Table", 1)[1].split("### 1.2", 1)[0]
    rows = {}
    for line in sec.splitlines():
        if not re.match(r"^\| \d", line):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        num, state = cells[0], cells[-1]
        a, b = (num.split("–") + [num])[:2] if "–" in num else (num, num)
        for n in range(int(a), int(b) + 1):
            ok(n not in rows, "duplicate row %d" % n)
            rows[n] = (state, cells[1])
    ok(sorted(rows) == list(range(1, 47)), "rows 1..46")
    if MUT:
        rows[46] = ("P", rows[46][1])
    st = Counter(s for s, _ in rows.values())
    ok(st == Counter({"M": 34, "R": 7, "opt": 5}), "state counts %s" % st)
    retired = sorted(n for n, (s, _) in rows.items() if s == "R")
    ok(retired == [16, 17, 18, 26, 28, 41, 43], "retired rows")
    ok(46 - len(retired) == 39 and 39 - 5 == 34 and 46 - 4 == 42, "39 / 34 / 42")
    # FMARK is merged at HEAD (R-V2-4)
    fm = read("full-length-marker-proposer-506.md")
    ok("45 + 1 = 46" in fm, "merged FMARK note counts 46")
    ok("(The unaudited note counted `44 + 1 = 45`" in fm, "merged FMARK note records the old 45")
    ok(rows[46][0] == "M", "row 46 FMARK is merged (M), got %s" % rows[46][0])
    ok("**M** merged and counted at `9b85b6e`" in TEXT, "merged-state legend")
    ok("The `FMARK` note, merged at `9b85b6e`, also counts 46" in TEXT,
       "FMARK merged count sentence")
    ok("The `FMARK` note's own count (`44 + 1 = 45`" not in TEXT and "one too low" not in TEXT,
       "stale FMARK count sentence present")
    # the reduced-family sentence and non-minimality caveat (R-V2-1)
    m = re.search(r"The \*\*reduced family\*\* `F_min` is rows ([0-9–, ]+): \*\*`k = 39`\*\*", TEXT)
    ok(m is not None, "reduced-family sentence (R-V2-1)")
    keep = []
    for part in m.group(1).split(","):
        part = part.strip()
        if "–" in part:
            a, b = part.split("–")
            keep += list(range(int(a), int(b) + 1))
        else:
            keep.append(int(part))
    ok(keep == [n for n in range(1, 47) if n not in retired], "reduced rows sentence")
    ok("### 2.3 The reduced family" in TEXT, "reduced-family heading")
    ok("minimal family" not in TEXT, "stale 'minimal family' wording")
    ok("It is not minimal: `BRA_Q ∩ P_L ⊆ H_NP0` is also a proved containment, "
       "and the five `BRA` rows are kept only because `NPOW0` is numerical beyond `L = 2000`." in TEXT,
       "reduced-family non-minimality caveat")
    ok("so at `h = L` it is then listed through `NPOW0` (numerical beyond `L = 2000`, R-SEPG-4) "
       "unless `FMARK` or `BRA` lists it" in TEXT, "row 17 NPOW0 caveat")
    ok("(the same `h = L` caveat)" in TEXT, "row 18 NPOW0 caveat")
    ok("Seven of them are redundant: every genome each one handles lies in the class of another kept proposer. "
       "For the genomes one read long that two of them handle, that other proposer is `NPOW0`, "
       "whose guarantee is checked by computer, not proved, for reads longer than 2000 letters." in TEXT,
       "plain-summary reduced-family caveat")
    return "46 rows (34 M, 7 R, 5 opt), reduced 39 (not minimal); FMARK merged at HEAD with count 46"


# ------------------------------------------------------------------ [B] LC-K arithmetic
def block_B():
    ln2 = math.log(2)
    cB = ln2 / (684 * 45472 / 855)
    cA = 0.0154

    def R(k):
        return 4.02 / ln2 + 42 + 6 * math.log2(k)

    def ac(k):
        return (1.005 + 0.5 * math.log(64 * k) + math.log(8 * k)) / 3 + 1.5 * ln2

    def budget(k):
        k = Fr(k)
        return Fr(1, 2) + (k - 1) * (Fr(3) / (64 * k) + Fr(1, 1024) + 1 / (8 * k)) + (k - 1) / (8 * k) + (k - 1) / (16 * k * k)

    def CLO(k):
        astar = max(4.52, ac(k))
        terms = [3e14 * astar / 4.52, 17500 * k * 1e9,
                 2 * (math.ceil(math.log(8 * k * 8) / 0.0162)) / 3e-8,
                 R(k), 52 + 4 * math.log2(k),
                 4 * (math.log(64 * k) + 1 + 2 * math.log(8 * k)) / ln2 + 36]
        ok(max(terms) == terms[1], "guard term maximal at k = %d" % k)
        return terms[1]

    table = {34: (78.3244, 4.5242, 18.097, 0.8222, 5.950e14),
             39: (79.5120, 4.5928, 18.371, 0.8279, 6.825e14),
             45: (80.7508, 4.6643, 18.657, 0.8346, 7.875e14),
             46: (80.9410, 4.6753, 18.701, 0.8357, 8.050e14)}
    for k, (r, a, fa, bud, clo) in table.items():
        ok(abs(R(k) - r) < 6e-5, "R(%d)" % k)
        ok(abs(ac(k) - a) < 6e-5, "a_c(%d)" % k)
        ok(abs(4 * max(4.52, ac(k)) - fa) < 6e-4, "4a*(%d)" % k)
        b = float(budget(k))
        if MUT and k == 39:
            b += 0.01
        ok(abs(b - bud) < 6e-5, "budget(%d) = %.5f" % (k, b))
        ok(abs(CLO(k) - clo) < 1, "C_LO(%d)" % k)
    ok(budget(128) < Fr(92, 100) and budget(210) <= 1 < budget(211), "LC-K budget range")
    # LO-CP ranges, at C_LO and at the family lower bound C = 18*2^4140 + 1
    for k, val, l2 in ((39, 8.58e12, 4137.857), (46, 9.95e12, 4137.831)):
        C = CLO(k)
        rng = (1 - 1e-6) * (1 - 1 / C) * C / R(k)
        ok(abs(rng / val - 1) < 6e-4, "LO-CP at C_LO(%d)" % k)
        ok(abs(math.log2(18) + 4140 - math.log2(R(k)) - l2) < 6e-4, "log2 LO-CP family (%d)" % k)
    # one-marginal range and menu thresholds
    menu = {39: (1.02e9, 4124.82, 0.00901, 3.41e-4, 5.63e-8, 45.15),
            46: (1.18e9, 4124.79, 0.00884, 3.34e-4, 5.51e-8, 46.10)}
    for k, (lam, laml2, g0, qlc, qb, rho) in menu.items():
        a8 = (math.log(8 * k) + 0.5) / 3 + ln2
        fac = (49 / 225) * cB / (a8 + 0.004)
        ok(abs(fac * CLO(k) / lam - 1) < 6e-3, "Lambda(C_LO(%d))" % k)
        ok(abs(math.log2(18 * fac) + 4140 - laml2) < 6e-3, "log2 Lambda (%d)" % k)
        G0 = ln2 / (4 * ((225 / 98) * (3 * ln2 + math.log(8 * k) + 0.5) + 1 / 8))
        ok(abs(G0 - g0) < 6e-6, "G0'(%d)" % k)
        ok(abs(cA * ln2 / (4 * (3 * ln2 + math.log(8 * k))) - qlc) < 6e-7, "Q_LC'(%d)" % k)
        ok(abs(cB * cA / (2 * (ln2 + math.log(8 * k) / 3)) - qb) < 6e-10, "Q_B'(%d)" % k)
        ok(abs(4 * (3 * ln2 + math.log(8 * k) + 0.001) / ln2 - rho) < 6e-3, "rho_LC'(%d)" % k)
    # the (R2)-to-Theorem R(1) substitution: g0^2 < L/Lambda and quotients > sqrt(Lambda L)
    rnd = random.Random(5061)
    for _ in range(3000):
        Lam = rnd.uniform(10, 1e4)
        L = rnd.randint(2, 10 ** 4)
        g0 = rnd.randint(1, 50)
        b = rnd.randint(max(1, -(-L // g0)), max(1, -(-L // g0)) + 10 ** 4)
        a = rnd.randint(b, b + 10 ** 4)
        if math.gcd(a, b) != 1:
            continue
        S, g = a * g0, b * g0
        lcm = a * b * g0
        if L * lcm * lcm / S ** 4 > Lam:
            ok(g0 * g0 < L / Lam and min(a, b) > math.sqrt(Lam * L) - 1e-9, "Theorem R(1) substitution")
    return "R(39) = %.4f, budget(39) = %.4f, C_LO(39) = %.3e, Lambda(C_LO(39)) = %.3e" % (
        R(39), float(budget(39)), CLO(39), (49 / 225) * cB / ((math.log(312) + 0.5) / 3 + ln2 + 0.004) * CLO(39))


# ------------------------------------------------------------------ [C] RET-A
def tau_W(L):
    m1 = 7 * bitlen(384 * L * L)
    M = 2 * L * m1
    ell = -((-7 * bitlen(192 * M * M)) // 10)
    # least D >= 1 with D^2 >= 2 ell (7859 L/90000 + D/3)  <=>  270000 D^2 >= 2 ell (23577 L + 90000 D)
    lo, hi = 1, 1
    while 270000 * hi * hi < 2 * ell * (23577 * L + 90000 * hi):
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if 270000 * mid * mid >= 2 * ell * (23577 * L + 90000 * mid):
            hi = mid
        else:
            lo = mid + 1
    return -((-450 * lo) // 196)


def a_of(x, A=16):
    b = (x - 1).bit_length()
    return ceil_isqrt(A * x * b)


def tau0(L):
    # ceil(sqrt(L ln(4L+4)/0.4355)) + ceil(ln(8L)/1.255); floats with a guard band
    return math.ceil(math.sqrt(L * math.log(4 * L + 4) / 0.4355)) + math.ceil(math.log(8 * L) / 1.255)


def block_C():
    for L, v in ((400, 131), (1000, 200), (4000, 389), (10 ** 4, 623), (10 ** 6, 6615)):
        ok(tau_W(L) == v, "tau_W(%d) = %d (map §3.1 table)" % (L, v))
    worst = 0.0
    for L in range(400, 200001):
        t = tau_W(L)
        a = a_of(L)
        ok(5 * a >= t, "5a >= tau_W at %d" % L)
        worst = max(worst, t / (5 * a))
    L = 200003
    while L < 10 ** 60:
        ok(5 * a_of(L) >= tau_W(L), "grid 5a >= tau_W at %d" % L)
        L = L * 7 // 3 + 11
    if MUT:
        ok(tau_W(400) == 130, "mutated: tau_W(400) = 130")
    # the sandwich dmin >= D - (h - L), brute force on random small words
    rnd = random.Random(50625)
    for _ in range(400):
        L = rnd.randint(2, 9)
        h = rnd.randint(L, 2 * L + 3)
        S = "".join(rnd.choice("AC") for _ in range(h))
        D = min(Dshift(S, s) for s in range(1, h)) if h > 1 else 0
        W = [cyc(S, x, L) for x in range(h)]
        dm = min(sum(p != q for p, q in zip(W[x], W[y])) for x in range(h) for y in range(h) if x != y)
        ok(dm >= D - (h - L), "dmin >= D - (h - L)")
        ok(h > L or dm == D, "dmin = D at h = L")
    # (ii) 5a >= tau_0; tau_0 <= 8.7 sqrt(L ln L) holds, 5.6 does not (R-V2-7)
    for L in range(2, 200001):
        ok(5 * a_of(L) >= tau0(L) + 2, "5a >= tau_0 at %d" % L)
        ok(tau0(L) <= 8.7 * math.sqrt(L * math.log(L)), "tau_0 <= 8.7 sqrt(L ln L) at %d" % L)
    ok(tau0(2) == 7 and tau0(2) > 5.6 * math.sqrt(2 * math.log(2)), "the stated 5.6 bound fails at L = 2")
    ok(3.031 + 3.188 + 2 / 0.83 < 8.7, "constant 8.63 < 8.7")
    # (iii) BALC_1 (A_1 = 47) inside class (A)
    ok("A_Q(near-full) = 47" in read("bounded-ambiguity-length-certificate-506.md"), "A_1 = 47 in source")
    for h in range(2, 100001):
        b = (h - 1).bit_length()
        ok(24 * ceil_isqrt(47 * h * b) >= 5 * ceil_isqrt(16 * h * b), "BALC_1 in (A) at h = %d" % h)
    ok("a_h = ceil(sqrt(16 h b_h))" in read("separated-length-certificate-506.md"), "a_h of class (A)")
    # R-V2-1: class (A) at h = L is nonempty where every BRA_Q class is empty (2000 < L < 22666):
    # a random word of length 20000 has D(S) >= 5a, while 5 a_2 (A_2 = 34) exceeds the averaging bound
    import operator
    Lx = 20000
    rr = random.Random(20000)
    S = "".join(rr.choice("ACGT") for _ in range(Lx))
    SS = S + S
    Dmin = min(sum(map(operator.ne, S, SS[s:s + Lx])) for s in range(1, Lx))
    ok(Dmin >= 5 * a_of(Lx) + (10 ** 6 if MUT else 0), "random length-20000 word in class (A) at h = L (D = %d)" % Dmin)
    ok(5 * a_of(Lx, 34) * (Lx - 6) > 3 * Lx * Lx // 4 + 1, "BRA_2..6 classes empty at L = 20000 (averaging)")
    ok("(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)" in TEXT, "RET-A(ii) repaired bound (R-V2-7)")
    ok("5.6 sqrt(L ln L)" not in TEXT, "false 5.6 sqrt bound present (R-V2-7)")
    return "5a >= tau_W on [400, 2e5] (max tau_W/5a = %.4f) and grid to 1e60; sandwich, (ii), (iii) hold; (A) at h = L = 20000 nonempty (D = %d >= 5a = %d)" % (worst, Dmin, 5 * a_of(Lx))


# ------------------------------------------------------------------ [D] RET-D
def rm_clauses(S, L):
    """XREP-RM clauses from medium-and-dominant-runs §0, §1.4, §3.1 (definitions only)."""
    h = len(S)
    lam = L - 1
    tau = (L - 1 - L // 2) // 2
    kS = min(klog(h), L // 2)
    T = S * (L // h + 3)
    F = [T[x:x + lam] for x in range(h)]
    cF = Counter(F)
    sub = Counter(T[x:x + j] for j in range(1, kS + 1) for x in range(h))
    runcls = {}
    for w in cF:
        p = smallest_period(w)
        if p <= tau:
            runcls[w] = least_rot(w[:p])
    classes = sorted(set(runcls.values()))
    J = len(classes)
    R1 = all(any(sub[w[i:i + j]] == c for j in range(1, kS + 1) for i in range(lam - j + 1))
             for w, c in cF.items() if w not in runcls)
    R2 = all(c <= 4 for w, c in cF.items() if w not in runcls)
    R3M = True
    for P in classes:
        p = len(P)
        for s in range(h):
            for phi in range(p):
                if S[s] != P[phi] or S[(s - 1) % h] == P[(phi - 1) % p]:
                    continue
                r = 0
                while r < h and S[(s + r) % h] == P[(phi + r) % p]:
                    r += 1
                if kS <= r <= lam - 1:
                    e, psi = s + r, (phi + r) % p
                    if all(S[(e - lam + i) % h] == P[(psi - lam + i) % p] for i in range(kS)):
                        R3M = False
    Wc = Counter(T[x:x + L] for x in range(h))

    def periodic(w, P):
        return any(all(w[i] == P[(f + i) % len(P)] for i in range(len(w))) for f in range(len(P)))

    g = 0
    for w, c in Wc.items():
        if not any(periodic(w, P) for P in classes):
            g = math.gcd(g, c)
    R5 = J == 0 or g == 1
    Lstar = any(x in S and all(x not in P for P in classes) for x in "ACGT")
    return dict(J=J, R1=R1, R2=R2, R3M=R3M, R5=R5, Lstar=Lstar)


def block_D():
    n = 0
    cases = [(L, h) for L in range(10, 33) for h in (L + 1, L + 2, 2 * L - 1, 2 * L, 2 * L + 1, 3 * L, 5 * L + 3)]
    cases += [(400, 401), (400, 402), (400, 800), (400, 1201), (400, 4000)]
    for L, h in cases:
        for a, c in (("A", "C"), ("G", "T")):
            S = a * (h - 1) + c
            r = rm_clauses(S, L)
            ok(r["J"] == 1, "J = 1 at L=%d h=%d" % (L, h))
            ok(r["R1"] and r["R2"] and r["R3M"] and r["R5"] and r["Lstar"], "RET-D clauses at L=%d h=%d: %s" % (L, h, r))
            n += 1
    # teeth: a shadowed medium run (own construction, own seed) fails (R3M)
    rnd = random.Random(70707)
    L = 80
    tail = "".join(rnd.choice("CGT") for _ in range(120))
    S = "A" * 81 + "C" + "A" * 40 + "T" + tail
    r = rm_clauses(S, L)
    ok(r["J"] >= 1 and not r["R3M"], "shadow analogue fails (R3M): %s" % r)
    # a non-shadowed medium run passes (R3M): medium A-run far from the long run
    S2 = "A" * 81 + "C" + tail[:60] + "A" * 40 + "T" + tail[60:]
    r2 = rm_clauses(S2, L)
    ok(r2["R3M"], "unshadowed medium run passes (R3M)")
    if MUT:
        ok(rm_clauses("A" * 50 + "C", 20)["J"] == 0, "mutated: J = 0 for a one-defect word")
    return "%d one-defect words meet (R1),(R2),(R3M),(R5),(L*) with J = 1; shadow analogue fails (R3M)" % n


# ------------------------------------------------------------------ [E] GP-LM
def kr(S, L, k):
    h = len(S)
    T = S * 3
    cnt = Counter(T[x:x + j] for j in range(1, k + 1) for x in range(h))
    first_unique = []
    for y in range(h):
        jj = next((j for j in range(1, k + 1) if cnt[T[y:y + j]] == 1), None)
        first_unique.append(jj)
    for x in range(h):
        if not any(first_unique[(x + t) % h] is not None and t + first_unique[(x + t) % h] <= L for t in range(1, L)):
            return False
    return True


def block_E():
    for L in list(range(4, 45)) + [400, 401]:
        S = "A" * (L - 2) + "C" + "A" * (L - 2) + ("C" if MUT and L == 4 else "G")
        k = min(klog(len(S)), L // 2)
        ok(kr(S, L, max(1, k)), "(KR) for S_GP at L = %d" % L)
        ok(len(S) == 2 * L - 2 and len(S) > L, "h = 2L - 2 > L")
    # teeth: A^{L-1} C A^{L-1} G fails (KR) (an arc of L - 1 letters A)
    for L in (10, 40):
        S = "A" * (L - 1) + "C" + "A" * (L - 1) + "G"
        ok(not kr(S, L, min(klog(len(S)), L // 2)), "longer runs fail (KR)")
    return "S_GP has (KR) at L = 4..44, 400, 401; A^{L-1}CA^{L-1}G fails"


# ------------------------------------------------------------------ [F] TR
def D1_windows(S, k):
    L = len(S)
    T = S + S[:k]
    w = [T[y:y + k] for y in range(L)]
    c = Counter(w)
    out = []
    for x0 in range(L):
        if c[w[x0]] == 1:
            d = sum(sum(p != q for p, q in zip(w[x0], w[y])) * Fr(1, 57) ** sum(p != q for p, q in zip(w[x0], w[y]))
                    for y in range(L) if y != x0)
            out.append(d)
    return out


def block_F():
    n = 0
    for L in range(18, 41):
        for x in range(9, L - 8):
            S = "A" * x + "C" * (L - x)
            ok(phi_k(S, 9) == 1, "Phi_9 = 1 for A^%d C^%d" % (x, L - x))
            ok(Dshift(S, 1) == 2, "D(S,1) = 2")
            n += 1
    for L in range(18, 27):
        for x in range(9, L - 8):
            S = "A" * x + "C" * (L - x)
            ok(euler_classes(S, 9) == {least_rot(S)}, "enumeration agrees at L = %d" % L)
    for L, x in ((400, 9), (400, 200), (400, 391), (1000, 500), (262147, 131000)):
        S = "A" * x + "C" * (L - x)
        ok(phi_k(S, 9) == 1, "Phi_9 = 1 at L = %d" % L)
    # BEST cross-check on non-rigid words: two-defect spread word has Phi_9 >= 2
    S = "C" + "A" * 11 + "C" + "A" * 17
    ok(phi_k(S, 9) >= 2 and len(euler_classes(S, 9)) >= 2, "spread two-defect word not rigid")
    if MUT:
        ok(phi_k("A" * 12 + "C" * 12, 9) >= 2, "mutated: two-run word not rigid")
    # FMARK: every once-occurring klog-window of a two-run word has D1 >= 2/57 > 1/32
    L = 400
    k = klog(L)
    for x in (k + 1, 100, 200, L - k - 1):
        S = "A" * x + "C" * (L - x)
        ds = D1_windows(S, k)
        ok(ds and min(ds) >= Fr(2, 57) > Fr(1, 32), "two-run word outside H_FM at x = %d" % x)
    return "%d two-run words with Phi_9 = 1 (BEST; enumeration agrees for L <= 26); outside H_FM at L = 400" % n


# ------------------------------------------------------------------ [G] SPREAD
def spread_word(L, gaps, a="A", c="C"):
    assert sum(gaps) == L
    return "".join(c + a * (g - 1) for g in gaps)


def check_spread(S, L, f, k):
    ok(len(S) == L and S.count("C") == f and set(S) <= {"A", "C"}, "shape")
    # primitive at prime L
    ok(all(L % p for p in range(2, math.isqrt(L) + 1)), "L prime")
    # no once-occurring k-window, and a^k occurs L - fk >= 2 times
    T = S + S[:k]
    cnt = Counter(T[x:x + k] for x in range(L))
    ok(min(cnt.values()) >= 2, "no once-occurring %d-window" % k)
    ok(cnt["A" * k] == L - f * k >= 2, "a^k count L - fk")
    # D(S,1) = 2f < tau_0
    ok(Dshift(S, 1) == 2 * f < tau0(L), "D(S,1) = 2f < tau_0")
    # R1mult fails: vertex A^8 has non-loop out multiplicity f >= 2
    T9 = S + S[:9]
    ok(sum(1 for x in range(L) if T9[x:x + 9] == "A" * 8 + "C") == f >= 2, "R1mult fails")
    # (H) fails: W_1 >= #{x : H_{k_a}(x,1) = 0} > L/10, k_a = ceil(ln L)
    ka = max(1, math.ceil(math.log(L)))
    Tk = S + S[:ka + 1]
    zero = sum(1 for x in range(L) if "C" not in Tk[x:x + ka + 1])
    ok(zero > L / 10, "(H) fails")
    # a^15 repeats (k* > 15)
    ok(T9.count("A") and (S + S[:15]).count("A" * 15) >= 2, "a^15 repeats")
    # not 16-mer Euler-unique: BEST count of G_16 is at least 2
    ok(phi_k(S, 16) >= 2, "Phi_16 >= 2")
    # two letters only: every H_ACAG^bal word has C and G blocks of length >= ceil(L/8)
    ok(len(set(S)) == 2, "two letters, so outside H_ACAG^bal")


def block_G():
    L = 262147
    k = klog(L)
    ok(k == 55 and tau0(L) == 2901 and L > 4 ** 9, "L = 262147 constants")
    x1 = 131000
    S = spread_word(L, [x1, L - x1])
    if MUT:
        S = "C" + S[1:2000] + "C" + S[2001:]
    check_spread(S, L, 2, k)
    rnd = random.Random(26214)
    for f in (3, 5, 17, 300, 1450):
        base = [k] * f
        extra = L - k * f
        cuts = sorted(rnd.randint(0, extra) for _ in range(f - 1))
        parts = [b - a for a, b in zip([0] + cuts, cuts + [extra])]
        gaps = [g + p for g, p in zip(base, parts)]
        check_spread(spread_word(L, gaps), L, f, k)
    ok(2 * 1450 < 2901 and 1450 * 15 < 0.9 * L and 2 * 1451 >= 2901, "f <= 1450 is the exact limit")
    # small-L analogue of the 16-spectrum swap (gaps >= 16): equal spectra, different gap multisets
    for gaps in ([20, 37], [16, 16, 19], [18, 25, 30, 40]):
        Lx = sum(gaps)
        g2 = list(gaps)
        g2[0] += 1
        g2[-1] -= 1
        if sorted(g2) == sorted(gaps):
            g2 = list(gaps)
            g2[0] -= 1
            g2[-1] += 1
        A, B = spread_word(Lx, gaps), spread_word(Lx, g2)
        ok(Counter((A + A[:16])[x:x + 16] for x in range(Lx)) == Counter((B + B[:16])[x:x + 16] for x in range(Lx))
           and least_rot(A) != least_rot(B), "16-spectrum swap at L = %d" % Lx)
    ok("A^s C^{m2} A^t G^{m4}" in read("x10-decoder-506.md"), "H_ACAG^bal shape in source")
    return "SPREAD2 and members f = 3, 5, 17, 300, 1450 at L = 262147 outside every h = L row (H_ACAG^bal proved)"


# ------------------------------------------------------------------ [H] HIGH-P
def tau_LW(L, h):
    j = 1
    while 2 ** j * L < h:
        j += 1
    H = 2 ** j * L
    X = 2 ** 11 * j * (j + 1) * H * L
    m = 6 * bitlen(X)
    M = H * m
    Z = 2 ** 9 * j * (j + 1) * M * M
    ell = -((-7 * bitlen(Z)) // 10)
    D = 1
    while 270000 * D * D < 2 * ell * (23577 * L + 90000 * D):
        D += 1
    return -((-450 * D) // 196)


def block_H():
    rng = random.Random(50642)
    base = "".join(rng.choice("ACGT") for _ in range(4000))
    while True:
        P = "".join(rng.choice("ACGT") for _ in range(300))
        if (P + P).find(P, 1) == len(P):
            break
    S = base[:2000] + "".join(P[i % 300] for i in range(1100)) + base[2000:]
    L, h = 1000, len(S)
    ok(h == 5100, "HIGH-P length")
    d = dmin_windows(S, L)
    t = tau_LW(L, h)
    ok(t == 223, "tau_LW(1000, 5100) = 223")
    ok(d == (81 if MUT else 149), "HIGH-P dmin = %d" % d)
    ok(d > 81 and d < t and d < 29 * L // 100 - 1, "dmin above 81, below tau_LW and tier")
    ok("all have `dmin <= 149` (`0` for the five with a run of at least `L` letters, `81` for `O2`, `149` for `HIGH-P`)"
       in TEXT, "the note's sentence (R-V2-9)")
    ok("all have `dmin <= 81`" not in TEXT, "stale dmin <= 81 sentence")
    return "HIGH-P dmin = %d (> 81), tau_LW = %d, tier = %d" % (d, t, 29 * L // 100 - 1)


# ------------------------------------------------------------------ [I] constants of rows 29-34
def block_I():
    ml = read("monotone-lap-certificate-506.md")
    ok("For a sufficiently large fixed integer C=C_Q" in ml, "monotone lap: unquantified constant (R-V2-5)")
    ok("the read constants of rows 17–24 and 29 are [judgement]" in TEXT,
       "note includes row 29 in the judgement constants (R-V2-5)")
    ok("the read constants of rows 17–24 are [judgement]" not in TEXT, "stale rows 17-24-only caveat")
    ok("| 29 | monotone lap | `(D)+(A)-(E)` | `R3` | `L >= 400` | absolute |" in TEXT, "row 29 'absolute'")
    ok("judgement-level constants of rows 17–24 and 29 exceeds `2^4140`, or `K_M > 2^4123`" in TEXT,
       "§1.3 equality caveat (R-V2-5)")
    ok("equality unless a judgement-level constant of rows 19–24 and 29 is larger, or `K_M > 2^4123`" in TEXT,
       "§5 equality caveat (R-V2-5)")
    ok('and the monotone lap (row 29, "a sufficiently large fixed integer `C = C_Q`")' in TEXT,
       "§5 row 29 judgement bullet (R-V2-5)")
    # C_Q(19) is explicit and tiny against 2^4140
    KQ = 8 * 19 * 19 * 16 ** 19 + 2
    CQ = -((-(7 + 56 * 2 ** 14 * KQ)) // 12)
    ok(12 * CQ - 56 * 2 ** 14 * KQ >= 7 > 12 * (CQ - 1) - 56 * 2 ** 14 * KQ, "C_Q(19) least")
    c7 = 105000 * CQ
    ok(c7 < 2 ** 140 if not MUT else c7 > 2 ** 4140, "c_7(19) far below 2^4140")
    ok("C_eff = max(C_Q(Q), C')" in read("x7-residual-506.md"), "arms: C_eff = C_Q(Q) for Q >= 3")
    ok("105000 C_Q(19)" in TEXT, "x7 row constant in note")
    return "row 29's constant unquantified and in the judgement list; c_7(19) = 105000 C_Q(19) < 2^140"


# ------------------------------------------------------------------ [J] gap map
def gap_blocks(text):
    out = {}
    for kind, gid, body in re.findall(r"^~~~gapmap-(old|new) (G\d+)\n(.*?)\n~~~$", text, re.S | re.M):
        out.setdefault(gid, {})[kind] = body
    return out


def make_copy(blocks, drop=(), override=None):
    tmp = tempfile.mkdtemp(prefix="v2audit_")
    for e in os.listdir(RES):
        if e in ("m2-gap-map-506.md",):
            continue
        os.symlink(os.path.join(RES, e), os.path.join(tmp, e))
    if not os.path.exists(os.path.join(tmp, "list-completeness-map-v2-506.md")):
        shutil.copy(NOTE, os.path.join(tmp, "list-completeness-map-v2-506.md"))
    g = read("m2-gap-map-506.md")
    for gid in sorted(blocks, key=lambda s: int(s[1:])):
        if gid in drop:
            continue
        new = blocks[gid]["new"] if not (override and gid in override) else override[gid]
        ok(g.count(blocks[gid]["old"]) == 1, "%s old text once" % gid)
        g = g.replace(blocks[gid]["old"], new)
    open(os.path.join(tmp, "m2-gap-map-506.md"), "w", encoding="utf-8").write(g)
    # the gap-map verifier reads files next to itself: copy it in (not a symlink)
    os.unlink(os.path.join(tmp, "verify_506_m2_gap_map.py"))
    shutil.copy(os.path.join(RES, "verify_506_m2_gap_map.py"), os.path.join(tmp, "verify_506_m2_gap_map.py"))
    return tmp


G14_REPAIR = """**Update (2026-12-24, head-to-head route).** The packet above targets the
certificate route, which is superseded for M2. The highest-leverage open
piece is list completeness at `h = L` for near-periodic words with spread
defects: an `O(nL)` placement-free proposer. Next, two-block certificates
and length meters for the run proposers at `h >= 2L` (`SHADOW`, `SAMECTX`,
`BAL`, `TWO`). The ranked list is in
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §6."""


def run(args):
    r = subprocess.run([sys.executable, "-I"] + args, capture_output=True, text=True, timeout=1200)
    return r.returncode, r.stdout


OLD_G3_OLD = "      - `X10'` slice `{k* = 15}` closed by `out_inv16` (I16) [PROVED-UNAUDITED] (E30)"
OLD_G3_NEW = "      - `X10'` slice `{k* = 15}` closed by `out_inv16` (I16) [PROVED-AUDITED] (E30)"
OLD_G4_OLD = "LABEL: PROVED-UNAUDITED"
OLD_G4_NEW = "LABEL: PROVED-AUDITED"
OLD_G14_BROKEN = """**Recommended next packet.** (2026-12-24, head-to-head route; supersedes
the certificate-route packet of 2026-12-13, which targeted O7.) The
highest-leverage open piece is list completeness at `h = L` for
near-periodic words with spread defects: an `O(nL)` placement-free
proposer. Next, two-block certificates and length meters for the run
proposers at `h >= 2L` (`SHADOW`, `SAMECTX`, `BAL`, `TWO`). The ranked
list is in [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §6."""


def block_J():
    blocks = gap_blocks(TEXT)
    expected = ["G1", "G2"] + ["G%d" % i for i in range(5, 15)]
    ok(sorted(blocks, key=lambda s: int(s[1:])) == expected, "G1, G2, G5..G14 (G3/G4 dropped)")
    ok("G3" not in blocks and "G4" not in blocks, "G3 and G4 absent")
    orig = read("m2-gap-map-506.md")
    for gid, b in blocks.items():
        ok("old" in b and "new" in b, "%s complete" % gid)
        ok(orig.count(b["old"]) == 1, "%s occurs once" % gid)
    if MUT:
        blocks["G14"]["new"] = blocks["G14"]["new"].replace("head-to-head", "wrong")
    ok(blocks["G14"]["new"] == blocks["G14"]["old"] + "\n\n" + G14_REPAIR,
       "G14 keeps old sentence plus update (R-V2-2)")
    audit = os.path.join(RES, "verify_506_list_completeness_map_audit.py")
    # baseline: merged audit checker passes on the merged tree
    rc0, out0 = run([audit, "--repo", RES])
    ok(rc0 == 0 and out0.strip().splitlines()[-1].startswith("OK:"),
       "merged map audit checker passes on the merged tree: %s" % out0[-200:])
    # the note's patch passes both merged checkers
    tmp = make_copy(blocks)
    try:
        rc, out = run([os.path.join(tmp, "verify_506_m2_gap_map.py")])
        last = out.strip().splitlines()[-1]
        ok(rc == 0 and last == "OK: 1909 gap-map checks passed", "patched gap map: %s" % last)
        rc2, out2 = run([audit, "--repo", tmp])
        ok(rc2 == 0 and out2.strip().splitlines()[-1].startswith("OK:"),
           "patched tree passes map audit checker: %s" % out2[-200:])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    # old broken patch (G3/G4 plus update-only G14) fails the map audit checker at [P], [Q]
    broken = dict(blocks)
    broken["G3"] = {"old": OLD_G3_OLD, "new": OLD_G3_NEW}
    broken["G4"] = {"old": OLD_G4_OLD, "new": OLD_G4_NEW}
    tmp = make_copy(broken, override={"G14": OLD_G14_BROKEN})
    try:
        rc2, out2 = run([audit, "--repo", tmp])
        fails = [ln for ln in out2.splitlines() if ln.startswith("FAIL")]
        expect = ["FAIL [P] 1: ['E30 label vs audit']",
                  "FAIL [Q] 1: ['m2-gap-map-506.md: Attack the shared `(P-sound)` self-check (O7)']"]
        ok(rc2 != 0 and fails == expect, "old broken patch breaks map audit checker at [P], [Q]: %s" % fails)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    # E30's label is unchanged and the new tree entries are present
    new = orig
    for gid in sorted(blocks, key=lambda s: int(s[1:])):
        new = new.replace(blocks[gid]["old"], blocks[gid]["new"])
    tree = re.findall(r"^\s*- .*\[([^\]]*)\] \((E\d+)\)\s*$", new, re.M)
    ok(len(tree) == 48 and ("PROVED-UNAUDITED", "E30") in tree and ("CONDITIONAL", "E44") in tree,
       "patched tree: 48 entries, E30 unchanged, E44 conditional")
    # G10, G13 and the status line wording (R-V2-6)
    ok("No existing leaf label is changed; five new entries (E44–E48) are proposed; milestone 2 not claimed."
       in blocks["G13"]["new"], "G13 wording")
    ok("not minimal since `NPOW0` is numerical beyond `L = 2000`" in blocks["G13"]["new"], "G13 non-minimal caveat")
    ok("audited with repairs" in blocks["G13"]["new"], "G13 audited wording")
    g10 = blocks["G10"]["new"]
    ok("46 fast branches (46 merged)" in g10, "G10 merged branch count")
    ok("39" in g10, "G10 reduced count")
    ok("after removing branches whose classes are contained in others" in g10, "G10 removal basis")
    ok("three of the" in g10 and "seven removals rest on this note's unaudited "
       "Propositions RET-A and RET-D" in g10, "G10 unaudited-basis caveat")
    status = next(ln for ln in TEXT.splitlines()[:8] if ln.startswith("Status:"))
    ok("No existing leaf label is changed; five new entries (E44–E48) are proposed" in status,
       "status line says no existing leaf label is changed")
    return "G1, G2, G5..G14 apply once; patched gap map OK 1909; map audit checker passes; old patch fails [P], [Q]"


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D), ("E", block_E),
          ("F", block_F), ("G", block_G), ("H", block_H), ("I", block_I), ("J", block_J)]


def main():
    global MUT
    if MUT:
        caught = 0
        for name, fn in BLOCKS:
            try:
                fn()
                print("MISSED [%s]" % name)
            except AssertionError as e:
                caught += 1
                print("caught [%s]: %s" % (name, str(e)[:110]))
        print("MUTATION: %d/%d blocks caught" % (caught, len(BLOCKS)))
        return 1 if caught == len(BLOCKS) else 2
    lines = []
    for name, fn in BLOCKS:
        try:
            lines.append("[%s] %s" % (name, fn()))
        except AssertionError as e:
            print("FAIL [%s]: %s" % (name, e))
            return 1
    for ln in lines:
        print(ln)
    print("OK: %d checks passed" % N[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
