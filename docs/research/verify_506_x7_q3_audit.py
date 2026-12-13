#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x7-q3-506.md.

Standard library only; integers and Fractions only; no floating point in any
decision.  Written independently of verify_506_x7_q3.py (own packing, own
strict ring-hypotheses check, own census).  Blocks:

[A] Constants: K_Q, least absorption constants C_Q(Q), training guard,
    C_{0,7}(Q), c_7(Q), monotonicity to Q=1022, exact Qmax for 2^4148/2^4149,
    and the correct value of 125*c_7(3).
[B] Algebra: guard-absorption derivation at the endpoint M=8, W-inequality,
    variance assembly on grids, Chernoff-free failure budgets (128/16, 1/64,
    majority), all exact.
[C] Abstract period-set minima: least L for a single intermediate period
    (with the full list at that L), J=2 and J=3 outside (A)+(B)+(E) with
    (C_J) (full hit lists at the least L, none below), {1,p} at L=2.
[D] Exhaustive census at the note's Sec. 7.1 rows, recomputed from scratch:
    spectrum fibres over all canonical words (imprimitive included), rows
    primitive singleton truths with (D) in R3; totals, residual counts and
    residual period sets asserted; the (C_Q)==(A) collapse at L<=5 asserted
    word by word; heavy-out functionality asserted on every row.
[E] The note's constructions under a strict reading of Lemma 7.1 (internal
    light-path vertices outside the heavy cycles, exactly one light in/out
    per cycle, single ring order), plus rooted Euler counts on the scaled
    analogues; the L=49 minimal parameters by closed-form minimality.
[F] Composition bookkeeping: dispatch terms, the 125 stability factor cap,
    ceil factor, and K>L (the Psi^sharp length gate on home outputs).
[G] Repair instance: a single-intermediate-period residual truth at
    L=400 (p=201, in the home slice), by the same formula/neighbourhood
    method as Sec. 7.5, with exact K, K4 and minimal-m checks.
[H] Ring-lemma stress test: every primitive word at L=2 (h<=10), L=3
    (h<=9), L=4 (h<=8) whose spectrum satisfies the strict Lemma 7.1
    hypotheses is singleton-fibre (rooted Euler count 1).

Finite checks are evidence for the listed instances and constants only.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import gcd, isqrt
import sys

FAILURES = []
NCHECKS = [0]


def check(cond, msg):
    NCHECKS[0] += 1
    if cond:
        print(f"[ok] {msg}")
    else:
        print(f"[FAIL] {msg}")
        FAILURES.append(msg)


def lcm_all(P):
    return reduce(lambda a, b: a // gcd(a, b) * b, P, 1)


VFRAC = Fraction(3307, 3136)


def ceil_root4(n):
    k = isqrt(isqrt(n))
    while k ** 4 < n:
        k += 1
    while (k - 1) ** 4 >= n:
        k -= 1
    return k


def ceil_K(L):
    # least k with k^2 * 3136^L >= L^2 * 3307^L
    num, den = L * L * (3307 ** L), 3136 ** L
    k = isqrt(num // den)
    while k * k * den < num:
        k += 1
    while (k - 1) * (k - 1) * den >= num:
        k -= 1
    return k


def ceil_K4(L):
    K = ceil_K(L)
    return max(64 * K, ceil_root4((4 ** L) * K * L))


def D_holds(h, L):
    return h ** 4 >= L * (4 ** L) and h * h * (3136 ** L) >= (L * L) * (3307 ** L)


def E_holds(P, L):
    return all(p * p * (3136 ** L) >= L * (3307 ** L) for p in P)


# ---------------------------------------------------------------------------
# [A] Constants, recomputed
# ---------------------------------------------------------------------------
print("== [A] constants ==")


def KQ(Q):
    return 8 * Q * Q * (1 << (4 * Q)) + 2


def Cmin(Q):
    return -(-(56 * (1 << 14) * KQ(Q) + 7) // 12)


check(KQ(1) == 130 and KQ(2) == 8194 and KQ(3) == 294914, "[A] K_1,K_2,K_3 values")
for Q in range(1, 8):
    c = Cmin(Q)
    check(12 * c - 56 * (1 << 14) * KQ(Q) >= 7
          and 12 * (c - 1) - 56 * (1 << 14) * KQ(Q) < 7,
          f"[A] Q={Q}: C_Q(Q)={c} is least for the absorption inequality")
    check(Fraction(c, 9) >= 16384, f"[A] Q={Q}: training guard C_Q/9 >= 16384")
check(Cmin(1) == 9939628 and Cmin(2) == 626502316 and Cmin(3) == 22548731222,
      "[A] C_Q(1)=9939628, C_Q(2)=626502316, C_Q(3)=22548731222")
check(52500 * Cmin(2) == 32891371590000 and 105000 * Cmin(2) == 65782743180000,
      "[A] C_{0,7}(2), c_7(2) audited values")
check(Cmin(1) < 10 ** 9 and Cmin(2) < 10 ** 9 < Cmin(3), "[A] G=10^9 comparison")
check(125 * 105000 * Cmin(3) == 295952097288750000,
      "[A] 125*c_7(3) = 295952097288750000 (repair R1 numeral)")
check(125 * 105000 * Cmin(3) < 2 ** 4148, "[A] 125*c_7(3) < 2^4148")
# monotonicity on the whole range needed for Qmax, computed directly
prevK, prevC = None, None
mono = True
for Q in range(1, 1023):
    k, c = KQ(Q), Cmin(Q)
    if prevK is not None and not (prevK < k and prevC < c):
        mono = False
        break
    prevK, prevC = k, c
check(mono, "[A] K_Q and C_Q(Q) strictly increasing for Q=1..1022 (direct)")
check(all(Cmin(Q) >= (1 << 14) * KQ(Q) for Q in range(1, 60)),
      "[A] C_Q(Q) >= 2^14 K_Q (exponential-growth lower bound, sampled range)")
for exp in (4148, 4149):
    Bnd = 1 << exp
    check(125 * 105000 * Cmin(1021) <= Bnd and 125 * 105000 * Cmin(1022) > Bnd,
          f"[A] Qmax(2^{exp}) = 1021 exactly (boundary values, with monotonicity above)")
    check(125 * 52500 * Cmin(1021) <= Bnd, f"[A] 125*C_{{0,7}}(1021) <= 2^{exp}")

# ---------------------------------------------------------------------------
# [B] Algebra grids
# ---------------------------------------------------------------------------
print("== [B] algebra ==")

# absorption: (3C/14 - 2^14 K_Q) * M >= 1 for all M >= 8, from 12C-56*2^14*K_Q>=7
ok = True
for Q in range(1, 15):
    coeff = Fraction(3 * Cmin(Q), 14) - (1 << 14) * KQ(Q)
    if not (coeff > 0 and coeff * 8 >= 1):
        ok = False
    if 12 * Cmin(Q) - 56 * (1 << 14) * KQ(Q) < 7:
        ok = False
check(ok, "[B] absorption endpoint: coefficient>0 and coefficient*8>=1 for Q=1..14")

ok = True
for L in range(2, 5001):
    pmax = (L - 2) // 4
    if pmax >= 1 and 2 * pmax > (L // 2) - 1:
        ok = False
        print("W fails at", L)
        break
check(ok, "[B] W-inequality 2*floor((L-2)/4) <= floor(L/2)-1 whenever a period exists (L=2..5000)")

ok = True
for Q in range(1, 21):
    R = 1 << (2 * Q)
    for L in (2, 3, 5, 400, 401, 999):
        for qq in range(-(-L // 2), L + 1):
            for r in (0, 1, 2 * Q):
                for d in (1, 2, 7):
                    lhs = Fraction(r * r * R * R, qq) + Fraction(d * d, qq * qq)
                    rhs = Fraction(KQ(Q) * d * d, L)
                    if lhs > rhs:
                        ok = False
check(ok, "[B] variance assembly r^2R^2/q + d^2/q^2 <= K_Q d^2/L on grids (Q<=20)")

check(Fraction(1, 128) + Fraction(1, 16) < 1, "[B] failure budget 1/128+1/16 < 1")
check(Fraction(256, 1 << 14) == Fraction(1, 64), "[B] 256/2^14 = 1/64")
check(all(Fraction(16, (1 << 14) * KQ(Q)) <= Fraction(1, 64) for Q in range(1, 40)),
      "[B] large-gap per-group bound <= 1/64")
ok = True
for u in range(3, 300):
    g = u + 4
    if Fraction(1, 1 << (2 * g)) > Fraction(1, 1 << (u + 4)):
        ok = False
check(ok, "[B] majority 2^{-2g} <= 2^{-u-4} for g=u+4 (u=3..299)")
check(Fraction(59, 56) ** 2 < 2, "[B] (59/56)^2 < 2")

# ---------------------------------------------------------------------------
# [C] Abstract period-set minima
# ---------------------------------------------------------------------------
print("== [C] abstract minima ==")


def notB(P, L):
    return lcm_all(P) > L // 2


def notE_any(P, L):
    return any(p * p * (3136 ** L) < L * (3307 ** L) for p in P)


first_single = None
for L in range(2, 201):
    ps = [p for p in range(L // 2 + 1, 3 * L)
          if p * p * (3136 ** L) < L * (3307 ** L)]
    if ps:
        first_single = (L, ps)
        break
check(first_single == (49, [25]), "[C] least single intermediate period is (L,p)=(49,25), unique there")

for J, expect_L, expect_sets in (
        (2, 18, [(3, 4)]),
        (3, 18, [(1, 3, 4), (2, 3, 4)])):
    found = None
    for L in range(2, 80):
        pmax = (L - 2) // 4
        if pmax < J:
            continue
        hits = [P for P in combinations(range(1, pmax + 1), J)
                if notB(P, L) and notE_any(P, L)]
        if hits:
            found = (L, hits)
            break
    check(found is not None and found[0] == expect_L and found[1] == expect_sets,
          f"[C] J={J}: least L={expect_L} with hit list {expect_sets} (complete list)")

check(all(notB((1, p), 2) and notE_any((1, p), 2) and 4 * p + 2 > 2
          for p in range(2, 2000)),
      "[C] {1,p} residual at L=2 for all p=2..1999 (abstract)")

# ---------------------------------------------------------------------------
# [D] Exhaustive census, recomputed (own 2-bit packing)
# ---------------------------------------------------------------------------
print("== [D] census ==")
sys.setrecursionlimit(100000)


def rotations_packed(v, h):
    mask = (1 << (2 * h)) - 1
    out = []
    for s in range(h):
        if s == 0:
            out.append(v)
        else:
            out.append(((v << (2 * s)) & mask) | (v >> (2 * (h - s))))
    return out


def spectrum_packed(v, h, L):
    maskL = (1 << (2 * L)) - 1
    ext = (v << (2 * h)) | v
    return tuple(sorted((ext >> (2 * (2 * h - L - i))) & maskL for i in range(h)))


def periods_packed(key, L):
    cnt = Counter(key)
    succ = {}
    lowmask = (1 << (2 * (L - 1))) - 1
    for w, c in cnt.items():
        if c >= 2:
            tail = w & lowmask       # suffix (L-1)-mer
            head = w >> 2            # prefix (L-1)-mer
            assert tail not in succ or succ[tail] == head, "heavy functionality violated"
            succ[tail] = head
    P = set()
    done = set()
    for st in list(succ):
        if st in done:
            continue
        pos, path, x = {}, [], st
        while x in succ and x not in pos:
            pos[x] = len(path)
            path.append(x)
            x = succ[x]
        if x in pos:
            P.add(len(path) - pos[x])
        done.update(path)
    return P


EXPECTED = {
    (2, 3): (20, 0), (2, 4): (60, 0), (2, 5): (180, 0), (2, 6): (374, 0),
    (2, 7): (744, 0), (2, 8): (1164, 24), (2, 9): (1700, 96),
    (2, 10): (2334, 264), (2, 11): (3072, 456),
    (3, 4): (60, 0), (3, 5): (204, 0), (3, 6): (658, 0), (3, 7): (2244, 0),
    (3, 8): (7242, 0), (3, 9): (23212, 12),
    (4, 6): (670, 0), (4, 7): (2340, 0), (4, 8): (8136, 0), (4, 9): (28880, 0),
    (5, 9): (29096, 0), (5, 10): (104682, 0),
}
EXPECTED_RES_P = {
    (2, 8): {(1, 2)}, (2, 9): {(1, 2)}, (2, 10): {(1, 2), (1, 3)},
    (2, 11): {(1, 2), (1, 3)}, (3, 9): {(1, 2)},
}
for (L, h), (exp_total, exp_res) in sorted(EXPECTED.items()):
    groups = defaultdict(list)
    for v in range(4 ** h):
        rots = rotations_packed(v, h)
        if rots[0] != min(rots):
            continue
        groups[spectrum_packed(v, h, L)].append(len(set(rots)) == h)
    K, K4 = ceil_K(L), ceil_K4(L)
    total = residual = 0
    resP = set()
    collapse_ok = True
    for key, prims in groups.items():
        if len(prims) != 1 or not prims[0]:
            continue
        if not D_holds(h, L):
            continue
        assert K <= h < K4
        total += 1
        P = periods_packed(key, L)
        armA = (len(P) == 0)
        armB = (lcm_all(P) <= L // 2)
        armE = E_holds(P, L)
        armCinf = all(4 * p + 2 <= L for p in P)
        if armCinf != armA:      # for L<=5 no p>=1 has 4p+2<=L
            collapse_ok = False
        if not (armA or armB or armE or armCinf):
            residual += 1
            resP.add(tuple(sorted(P)))
    wantP = EXPECTED_RES_P.get((L, h), set())
    check(total == exp_total and residual == exp_res and resP == wantP,
          f"[D] L={L} h={h}: total={total} (expect {exp_total}), residual={residual} "
          f"(expect {exp_res}), period sets {sorted(resP)}")
    check(collapse_ok, f"[D] L={L} h={h}: (Cinf) == (A) word by word (no C_Q gain at L<=5)")

# ---------------------------------------------------------------------------
# Word utilities (bytes a=65,c=67,g=71,t=84 spellings for constructions)
# ---------------------------------------------------------------------------
AC, CC, GC, TC = 65, 67, 71, 84


def win_counter(S, L):
    h = len(S)
    SS = S + S
    return Counter(SS[i:i + L] for i in range(h))


def word_arms(S, L):
    h = len(S)
    cnt = win_counter(S, L)
    succ = {}
    for w, c in cnt.items():
        if c >= 2:
            u, v = w[:-1], w[1:]
            assert u not in succ or succ[u] == v, "heavy functionality violated"
            succ[u] = v
    Pset = set()
    done = set()
    for st in list(succ):
        if st in done:
            continue
        pos, path, x = {}, [], st
        while x in succ and x not in pos:
            pos[x] = len(path)
            path.append(x)
            x = succ[x]
        if x in pos:
            Pset.add(len(path) - pos[x])
        done.update(path)
    P = sorted(Pset)
    return {
        "h": h, "P": P, "D": D_holds(h, L), "A": len(P) == 0,
        "B": lcm_all(P) <= L // 2, "E": E_holds(P, L),
        "Cinf": all(4 * p + 2 <= L for p in P),
    }


def is_primitive(S):
    h = len(S)
    return len(set(S[i:] + S[:i] for i in range(h))) == h


def strict_ring(S, L):
    """Lemma 7.1 hypotheses, strict reading: heavy vertices form disjoint
    directed cycles (unique heavy in/out type each), light edges form
    vertex-disjoint directed paths whose internal vertices avoid the heavy
    cycles, each heavy cycle has exactly one light exit and one light entry,
    and the path map is a single ring cycle."""
    cnt = win_counter(S, L)
    heavy = [w for w, c in cnt.items() if c >= 2]
    light = [w for w, c in cnt.items() if c == 1]
    if not heavy:
        return False
    hsucc, hpred = {}, {}
    for w in heavy:
        u, v = w[:-1], w[1:]
        if u in hsucc or v in hpred:
            return False
        hsucc[u] = v
        hpred[v] = u
    hv = set(hsucc)
    if hv != set(hpred):
        return False
    seen, cycles = set(), []
    for st in hv:
        if st in seen:
            continue
        cyc, x = [], st
        while x not in seen:
            seen.add(x)
            cyc.append(x)
            x = hsucc[x]
        if x != st:
            return False
        cycles.append(cyc)
    cyc_of = {v: i for i, c in enumerate(cycles) for v in c}
    lsucc, lpred = {}, {}
    for w in light:
        u, v = w[:-1], w[1:]
        if u in lsucc or v in lpred:
            return False
        lsucc[u] = v
        lpred[v] = u
    covered, exits, mapping = 0, [], []
    for s in [u for u in lsucc if u not in lpred]:
        if s not in cyc_of:
            return False
        path, x = [s], s
        while x in lsucc:
            x = lsucc[x]
            path.append(x)
        if path[-1] not in cyc_of:
            return False
        if any(v in cyc_of for v in path[1:-1]):
            return False
        covered += len(path) - 1
        exits.append(cyc_of[s])
        mapping.append(cyc_of[path[-1]])
    if covered != len(light) or len(exits) != len(cycles):
        return False
    if Counter(exits) != Counter(range(len(cycles))):
        return False
    if Counter(mapping) != Counter(range(len(cycles))):
        return False
    nxt = dict(zip(exits, mapping))
    seen2, x = set(), 0
    for _ in range(len(cycles)):
        if x in seen2:
            return False
        seen2.add(x)
        x = nxt[x]
    return x == 0 and len(seen2) == len(cycles)


def rooted_count(S, L):
    cnt = win_counter(S, L)
    adj = defaultdict(list)
    for w in cnt:
        adj[w[:-1]].append((w, w[1:]))
    e0 = next(w for w, c in cnt.items() if c == 1)
    u0, v0 = e0[:-1], e0[1:]
    rem = dict(cnt)
    rem[e0] -= 1
    calls = [0]

    def dfs(pos, total):
        calls[0] += 1
        assert calls[0] < 5000000, "DFS budget exceeded"
        if total == 0:
            return 1 if pos == u0 else 0
        s = 0
        for (w, v) in adj[pos]:
            if rem[w] > 0:
                rem[w] -= 1
                s += dfs(v, total - 1)
                rem[w] += 1
        return s

    return dfs(v0, sum(rem.values()))


# ---------------------------------------------------------------------------
# [E] Constructions (strict ring reading + DFS analogues + L=49)
# ---------------------------------------------------------------------------
print("== [E] constructions ==")

S1 = bytes([CC, GC, CC, GC, CC, AC, AC, AC])   # CGCGCAAA
i1 = word_arms(S1, 2)
check(i1["P"] == [1, 2] and i1["D"] and is_primitive(S1) and not i1["A"]
      and not i1["B"] and not i1["E"] and not i1["Cinf"],
      "[E] CGCGCAAA at L=2,h=8: P={1,2}, (D), primitive, fails all arms")
check(rooted_count(S1, 2) == 1, "[E] CGCGCAAA: rooted Euler count 1")

for (a, m) in [(3, 3), (4, 3), (3, 4), (5, 5)]:
    S = bytes([GC] * a + [TC] + [AC, CC] * m + [TC])
    info = word_arms(S, 2)
    check(info["P"] == [1, 2] and info["D"] and is_primitive(S)
          and rooted_count(S, 2) == 1
          and not (info["A"] or info["B"] or info["E"] or info["Cinf"]),
          f"[E] L=2 family a={a},m={m}: residual singleton")


def seg(block, m):
    return block * m


def mk(blocks, seps):
    S = b""
    for b, sp in zip(blocks, seps):
        S += b + sp
    return S


S34 = mk([seg(bytes([AC, AC, GC]), 151), seg(bytes([AC, AC, AC, TC]), 151)],
         [bytes([GC, TC, CC]), bytes([CC, GC, TC])])
i34 = word_arms(S34, 18)
check(i34["P"] == [3, 4] and i34["D"] and is_primitive(S34),
      "[E] {3,4} full L=18: P, (D), primitive")
check(not i34["B"] and not i34["E"] and i34["Cinf"], "[E] {3,4}: fails (B),(E); satisfies (C2)")
check(strict_ring(S34, 18), "[E] {3,4} full: strict ring hypotheses")

S34a = mk([seg(bytes([AC, AC, GC]), 9), seg(bytes([AC, AC, AC, TC]), 7)],
          [bytes([GC, TC, CC]), bytes([CC, GC, TC])])
check(word_arms(S34a, 18)["P"] == [3, 4] and rooted_count(S34a, 18) == 1
      and strict_ring(S34a, 18), "[E] {3,4} analogue: rooted count 1, strict ring")

seps234 = [bytes([CC, GC, TC]), bytes([GC, TC, CC]), bytes([TC, CC, GC])]
S234 = mk([seg(bytes([AC, CC]), 118), seg(bytes([AC, AC, GC]), 118),
           seg(bytes([AC, AC, AC, TC]), 118)], seps234)
i234 = word_arms(S234, 18)
check(i234["P"] == [2, 3, 4] and i234["D"] and is_primitive(S234),
      "[E] {2,3,4} full L=18: P, (D), primitive")
check(not i234["B"] and not i234["E"] and i234["Cinf"] and len(i234["P"]) == 3,
      "[E] {2,3,4}: fails (B),(E); satisfies (C3) not (C2)")
check(strict_ring(S234, 18), "[E] {2,3,4} full: strict ring hypotheses")

S234a = mk([seg(bytes([AC, CC]), 11), seg(bytes([AC, AC, GC]), 8),
            seg(bytes([AC, AC, AC, TC]), 7)], seps234)
check(word_arms(S234a, 18)["P"] == [2, 3, 4] and rooted_count(S234a, 18) == 1
      and strict_ring(S234a, 18), "[E] {2,3,4} analogue: rooted count 1, strict ring")

B12 = bytes([AC] * 11 + [CC])
SJ = B12 * 4 + bytes([GC] * 17)
iJ = word_arms(SJ, 18)
check(iJ["P"] == [12] and is_primitive(SJ) and strict_ring(SJ, 18)
      and rooted_count(SJ, 18) == 1, "[E] J=1 analogue L=18 p=12: ring + rooted count 1")

# L=49 minimal parameters by closed form (no search loop)
L49, p49, g49 = 49, 25, 48
H1_49 = ceil_root4(L49 * (4 ** L49))
K49, K4_49 = ceil_K(L49), ceil_K4(L49)
m49 = max(-(-(H1_49 - g49) // p49), -(-(L49 + 2 * p49 - 1) // p49))
h49 = m49 * p49 + g49
check(m49 == 2510982 and h49 == 62774598, "[E] L=49: m=2510982, h=62774598 (closed form)")
check(h49 >= H1_49 and (m49 - 1) * p49 + g49 < H1_49 and D_holds(h49, L49)
      and K49 <= h49 < K4_49,
      "[E] L=49: minimal in family for (D) first clause; (D) holds; h in R3 band [K,K4)")
check(p49 * p49 * (3136 ** L49) < L49 * (3307 ** L49) and 4 * p49 + 2 > L49
      and p49 > L49 // 2, "[E] L=49 p=25: fails (E),(Cinf),(B) for P={25}")


def junction_check(L, p, g, m):
    """Single-period family B^m G^g: periodic windows inside block have
    residue counts >=2; crossing windows (on the finite junction
    neighbourhood) are exactly g+L-1 distinct light windows forming one
    path between two cycle vertices."""
    def pletter(i):
        return CC if (i % p) == p - 1 else AC
    mp = m * p
    mincnt = min(((mp - L - r) // p) + 1 for r in range(p))
    margin = 3 * L
    nb = bytes([pletter(i) for i in range(mp - margin, mp)] + [GC] * g
               + [pletter(i) for i in range(margin)])
    periodic = {bytes([pletter(j + t) for t in range(L)]) for j in range(p)}
    gw = [nb[i:i + L] for i in range(len(nb) - L + 1) if GC in nb[i:i + L]]
    if not (mincnt >= 2 and len(gw) == g + L - 1 and len(set(gw)) == len(gw)
            and all(w not in periodic for w in gw)):
        return False
    lsucc = {}
    for w in gw:
        u, v = w[:-1], w[1:]
        if u in lsucc:
            return False
        lsucc[u] = v
    pverts = {bytes([pletter(j + t) for t in range(L - 1)]) for j in range(p)}
    ends = [v for v in lsucc.values() if v not in lsucc]
    starts = [u for u in lsucc if u not in set(lsucc.values())]
    if not (len(ends) == 1 and len(starts) == 1 and ends[0] in pverts
            and starts[0] in pverts):
        return False
    x, steps = starts[0], 0
    seen = set()
    while x in lsucc:
        if x in seen:
            return False
        seen.add(x)
        x = lsucc[x]
        steps += 1
    return steps == g + L - 1 and x == ends[0]


check(junction_check(L49, p49, g49, m49), "[E] L=49: junction neighbourhood = one light path of 96 windows")

# ---------------------------------------------------------------------------
# [F] Composition bookkeeping
# ---------------------------------------------------------------------------
print("== [F] composition ==")
check(Fraction(4, 3) * 10 ** 9 * 52500 == 7 * 10 ** 13 and 7 * 10 ** 13 < 2 ** 4148,
      "[F] (4/3)G/c_B = 7*10^13 < 2^4148")
check(6 * Fraction(1, 16) <= 1, "[F] (k+1)2^-u <= 2^-ti for k=5, s=4")
check(5 ** 3 == 125, "[F] stability factor cap 125 (k<=16 design)")
check(2 * (1 << 4148) == (1 << 4149), "[F] ceil step to C=2^4149")
check(all(ceil_K(L) > L for L in range(400, 501)), "[F] K>L for L=400..500 (Psi^sharp length gate)")

# ---------------------------------------------------------------------------
# [G] Repair: residual instance at L=400, p=201 (home slice)
# ---------------------------------------------------------------------------
print("== [G] L=400 residual instance ==")
L4, p4, g4 = 400, 201, 399
H1_4 = ceil_root4(L4 * (4 ** L4))
K400, K4_400 = ceil_K(L4), ceil_K4(L4)
m400 = max(-(-(H1_4 - g4) // p4), -(-(L4 + 2 * p4 - 1) // p4))
h400 = m400 * p4 + g4
check(H1_4 > K400 and h400 >= H1_4 and (m400 - 1) * p4 + g4 < H1_4,
      "[G] L=400: m minimal in family meeting (D) first clause; H1>K")
check(D_holds(h400, L4) and K400 <= h400 < K4_400,
      "[G] L=400: (D) holds and h in R3 band [K,K4)")
check(p4 > L4 // 2 and p4 * p4 * (3136 ** L4) < L4 * (3307 ** L4) and 4 * p4 + 2 > L4,
      "[G] p=201 at L=400: fails (B),(E),(Cinf) for P={201}")
check(junction_check(L4, p4, g4, m400),
      "[G] L=400: 798 distinct light windows, one path; block alphabet {A,C} (unique G-run length 399)")

# ---------------------------------------------------------------------------
# [H] Ring-lemma stress test (small exhaustive)
# ---------------------------------------------------------------------------
print("== [H] ring stress ==")
tested = 0
bad = []
for L, hmax in ((2, 10), (3, 9), (4, 8)):
    for h in range(L, hmax + 1):
        for tup in product([65, 67, 71, 84], repeat=h):
            w = bytes(tup)
            if not is_primitive(w):
                continue
            if not strict_ring(w, L):
                continue
            tested += 1
            if rooted_count(w, L) != 1:
                bad.append((L, h, w))
check(not bad, f"[H] strict-ring primitive words (L=2 h<=10, L=3 h<=9, L=4 h<=8): "
               f"{tested} tested, all rooted counts 1")

print()
print(f"checks run: {NCHECKS[0]}")
if FAILURES:
    print(f"FAIL: {len(FAILURES)} check(s) failed")
    for f in FAILURES:
        print(" -", f)
    raise SystemExit(1)
print("OK: all x7-q3 audit checks passed")
