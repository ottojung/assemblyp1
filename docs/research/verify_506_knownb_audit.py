#!/usr/bin/env python3
"""Independent audit verifier for knownb-506.md (the B-known M2 variant).

Written from the definitions only; it imports no repository module and
shares no code with verify_506_knownb.py.  Standard library only, exact
integers and Fractions, no floating point in any decision.

What it checks
--------------
[A] the thresholds
        K  = min{k >= L : k^2 3136^L >= L^2 3307^L}
        K4 = max(64K, ceil((4^L K L)^(1/4)))
    (K by binary search, K4 by an integer fourth-root search -- both
    different algorithms from the packet's), the ordering
    5K >= 6L, K4 >= 64K, K < K4, the five-regime partition
    R0 = {L}, R1 = (L, 6L/5), R2 = [6L/5, K), R3 = [K, K4), R4 = [K4, inf)
    with its boundary conventions (in particular K in R3, K4 in R4,
    K4 - 1 in R3, R1 empty for L <= 5, R2 empty at L = 5), and the exact
    B-nonemptiness set of every home class for every B in [L, K4 + 1],
    for L = 2..300, compared with the closed-form table of knownb-506.md
    Sec. 2.3.
[B] the selector arithmetic: 2^s >= k+1 and s <= 5 for k = 1..16;
    t <= ti <= t+1 and 3 ti <= 4 t on a dense rational grid; the exact
    union bound on integer t; the factor tables 5^ceil(s'/2).
[C] the constants: 25 c_env = 3.5 x 10^14, 125 c_env = 1.75 x 10^15
    <= 2 x 10^15, the B = L selector 5 c_V = 10^13, the branch-constant
    obstructions to C = 3 (5 c_min and 25 * 2^42), the 3/125 threshold,
    the k <= 16 cap, and the 2^4149 short-read upper bound (including
    that it dominates the 25- and 125-fold short-read branch terms).  It
    also records that the 1.4 x 10^13 envelope is not universal (the
    merged ADM branch has c_q = 10^18, C_0 = 2^205).
[D] the guard thresholds: C c_B = (2/3) 10^10 and C c_= = 3.5 x 10^6,
    the X5(2)/X5(3) reductions n >= max(L,t) at the extreme points
    (they are monotone), and the exact C = 3 failure.
[E] the exactly eps = 1/20 substitution channel: probability rows,
    entries in [0,1], K = (14/15) I + (1/60) J, eigenvalue 14/15 with
    multiplicity three, determinant (14/15)^3.
[F] the monotone B_hat reduction: on integer yardsticks with the
    B^4-scale shape, B0 is admissible at n = C N*(B0) and the largest
    admissible index is exact, for several C.

--mutate perturbs one parameter of each block and requires the block to
detect it; every mutation must be caught.

Prints "OK: <n> exact audit checks passed (knownb)" on success.
"""

from fractions import Fraction as Fr
import sys

PINNED = 30544


class Harness:
    def __init__(self):
        self.checks = 0
        self.fails = []

    def check(self, cond, msg, *args):
        self.checks += 1
        if not cond:
            self.fails.append(msg % args if args else msg)


def ceil_div(a, b):
    return -(-a // b)


def ceil_fr(x):
    return -(-x.numerator // x.denominator)


def s_of(k, P):
    m = k + 1
    s = 0
    while (1 << s) < m:
        s += 1
    if P["s_rule"] == "one_less":
        s = max(0, s - 1)
    return s


def K_exact(L, P):
    """min k >= L with k^2 kbase^L >= L^2 kfac^L, by binary search."""
    target = L * L * P["kfac"] ** L
    lo, hi = L, L
    while hi * hi * P["kbase"] ** L < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * P["kbase"] ** L >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def fourth_root_ceil(x):
    """ceil(x^(1/4)) by doubling and binary search (exact integers)."""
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


def K4_exact(L, K, P):
    return max(P["k4mul"] * K, fourth_root_ceil(4 ** L * K * L))


def table_regime(h, L, K, K4):
    """The five-way table of X4, written as the note writes it."""
    if h == L:
        return 0
    if 5 * h < 6 * L:
        return 1
    if h < K:
        return 2
    if h < K4:
        return 3
    return 4


def hits(h, L, K, K4):
    """Defining predicate of each regime, independent of the table."""
    out = []
    if h == L:
        out.append(0)
    if L < h and 5 * h < 6 * L:
        out.append(1)
    if 5 * h >= 6 * L and h < K:
        out.append(2)
    if K <= h < K4:
        out.append(3)
    if h >= K4:
        out.append(4)
    return out


def closed_mask(L, B, K, K4, P):
    """The bit set of regimes claimed nonempty in [L, B] by Sec. 2.3."""
    m = 1
    if L >= P["r1_min_L"] and B >= L + 1:
        m |= 2
    six = ceil_div(6 * L, 5)
    if six < K and B >= six + P["r2_gate_shift"]:
        m |= 4
    if B >= K + P["r3_gate_shift"]:
        m |= 8
    if B >= K4 + P["r4_gate_shift"]:
        m |= 16
    return m


def block_regimes(H, P):
    for L in (40, 100, 300):
        H.check(K_exact(L, P) == {40: 116, 100: 1423, 300: 862666}[L],
                "K pin at L=%d", L)
    for L in range(2, P["Lmax"] + 1):
        K = K_exact(L, P)
        K4 = K4_exact(L, K, P)
        H.check(5 * K >= 6 * L, "K >= 6L/5 at L=%d", L)
        H.check(K4 >= 64 * K, "K4 >= 64K at L=%d", L)
        H.check(K4 > K, "K4 > K at L=%d", L)
        H.check(K4 >= L, "K4 >= L at L=%d", L)
        H.check(table_regime(K, L, K, K4) == 3, "K in R3 at L=%d", L)
        H.check(table_regime(K4, L, K, K4) == 4, "K4 in R4 at L=%d", L)
        H.check(table_regime(K4 - 1, L, K, K4) == 3, "K4-1 in R3 at L=%d", L)
        # every h < K is scanned (it is the only range where R1/R2/R3 can
        # first appear); R3 then fills [K, K4) and only R4 can appear at K4.
        seen = 1
        bad = None
        for h in range(L, K + 1):
            hs = hits(h, L, K, K4)
            if len(hs) != 1:
                bad = h
                break
            seen |= 1 << hs[0]
            if seen != closed_mask(L, h, K, K4, P):
                bad = h
                break
        H.check(bad is None, "nonemptiness set mismatch at (L,h)=(%d,%s)", L, bad)
        if bad is None:
            H.check(seen == closed_mask(L, K4 - 1, K, K4, P),
                    "nonemptiness set at B=K4-1, L=%d", L)
            H.check(seen | 16 == closed_mask(L, K4, K, K4, P),
                    "nonemptiness set at B=K4, L=%d", L)
            H.check(seen | 16 == closed_mask(L, K4 + 1, K, K4, P),
                    "nonemptiness set at B=K4+1, L=%d", L)
            H.check(hits(K4 - 1, L, K, K4) == [3] if K4 - 1 >= K else True,
                    "R3 only at K4-1, L=%d", L)
            H.check(hits(K4, L, K, K4) == [4], "R4 at K4, L=%d", L)
        if L <= 20:
            # complete h scan for small L, including every boundary
            for h in range(L, K4 + 2):
                H.check(hits(h, L, K, K4) == [table_regime(h, L, K, K4)],
                        "table matches predicate at (L,h)=(%d,%d)", L, h)
        if L <= 5:
            H.check(all(1 not in hits(h, L, K, K4)
                        for h in range(L, K4 + 1)),
                    "R1 empty for L<=5, L=%d", L)
        if L == 5:
            H.check(all(2 not in hits(h, L, K, K4)
                        for h in range(L, K4 + 1)),
                    "R2 empty at L=5")


def block_selector(H, P):
    for k in range(1, P["kmax"] + 1):
        s = s_of(k, P)
        H.check((1 << s) >= k + 1, "2^s >= k+1 at k=%d", k)
        H.check(s <= P["smax"], "s <= 5 at k=%d", k)
    grid = [Fr(p, 7) for p in range(21, 141)]
    for t in grid:
        ti = max(3, ceil_fr(t))
        H.check(t <= ti, "t <= ti at t=%s", t)
        H.check(ti <= t + 1, "ti <= t+1 at t=%s", t)
        H.check(3 * ti <= 4 * t, "3ti <= 4t at t=%s", t)
    for t_int in range(3, 31):
        ti = max(3, t_int)
        for k in range(1, P["kmax"] + 1):
            s = s_of(k, P)
            H.check((k + 1) * Fr(1, 2 ** (ti + s)) <= Fr(1, 2 ** t_int),
                    "union bound at (k,t)=(%d,%d)", k, t_int)
    sp_table = [1, 5, 5, 25, 25, 125, 125, 625, 625]
    for sp in range(0, 9):
        H.check(5 ** ((sp + 1) // 2) == sp_table[sp], "factor s'=%d", sp)
    for s in range(1, 6):
        want = 5 ** ((s + 2) // 2)
        H.check(want == P["factor"][s - 1], "factor table at s=%d", s)


def block_constants(H, P):
    c_env = P["c_env"]
    H.check(25 * c_env == P["C_k5"], "25 c_env pin")
    H.check(125 * c_env == P["C_k9"], "125 c_env pin")
    H.check(P["C_k5"] <= P["C_merged"], "C_k5 <= merged")
    H.check(P["C_k9"] <= P["C_merged"], "C_k9 <= merged")
    H.check(5 * P["c_V"] == P["C_BL"], "B=L selector constant")
    H.check(P["C_BL"] <= P["C_k5"], "C_BL <= C_k5")
    H.check(3 < 5 * P["c_min"], "C=3 below 5 c_min")
    H.check(3 < 25 * 2 ** 42, "C=3 below dense branch")
    H.check(2 ** 42 > Fr(3, 125), "dense branch above 3/125")
    H.check(P["c_min"] > Fr(3, 125), "smallest branch above 3/125")
    H.check(P["C_short"] == 2 * 2 ** 4148, "2^4149 = 2 * 2^4148")
    H.check(25 * 2 ** 4140 < P["C_short"], "short branch k<=7 below 2^4149")
    H.check(125 * 2 ** 4140 < P["C_short"], "short branch k<=15 below 2^4149")
    H.check(P["C_short"] > P["C_merged"], "2^4149 above 2e15")
    H.check(P["C_short"] > P["C_k5"], "2^4149 above 3.5e14")
    H.check(c_env == max(2 ** 42, 215040000, 860160000, 4200000000,
                         14 * 10 ** 12, 2 * 10 ** 12, 24 * 10 ** 11,
                         315 * 10 ** 9, 10 ** 13),
            "envelope is the maximum of the fitting branches")
    H.check(10 ** 18 > c_env and 2 ** 205 > c_env,
            "envelope is not universal (ADM 10^18, Psi_U 2^205)")
    H.check(s_of(16, P) <= 5, "k=16 fits s<=5")
    H.check(s_of(5, P) == 3, "k=5 has s=3")
    H.check(s_of(9, P) == 4, "k=9 has s=4")
    H.check(P["kmax"] == 16, "design cap is 16")


def block_guards(H, P):
    C, cB, cE = P["C_k5"], P["cB"], P["cE"]
    H.check(C * cB == Fr(2, 3) * 10 ** 10, "C c_B pin")
    H.check(C * cE == Fr(7, 2) * 10 ** 6, "C c_= pin")
    # X5(2): C c_B L^3 t >= max(L, t) for L >= 2, t >= 3 (monotone).
    H.check(C * cB * 8 * 3 >= 3, "X5(2) gives n >= t at the minimum")
    H.check(C * cB * 8 >= 1, "X5(2) gives n >= t for every L")
    H.check(C * cB * 4 * 3 >= 1, "X5(2) gives n >= L")
    # X5(3): C c_= L t >= max(L, t).
    H.check(C * cE * 3 >= 1, "X5(3) gives n >= L")
    H.check(C * cE * 2 >= 1, "X5(3) gives n >= t")
    # C = 3 cannot force n >= L via X5(3), even with ln L <= L.
    H.check(P["C_three"] * cE * Fr(10 ** 8, 3) == 1, "3 c_= (1e8/3) = 1")
    H.check(P["C_three"] * cE * (3 + 399) < 1, "C=3 fails at L=400, t=3")


def det(m):
    m = [row[:] for row in m]
    n = len(m)
    out = Fr(1)
    for c in range(n):
        p = next(r for r in range(c, n) if m[r][c] != 0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = -out
        out *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [a - f * b for a, b in zip(m[r], m[c])]
    return out


def block_channel(H, P):
    eps = P["eps"]
    K = [[(1 - eps) if i == j else eps / 3 for j in range(4)] for i in range(4)]
    for row in K:
        H.check(sum(row) == 1, "channel row sum")
        H.check(all(0 <= x <= 1 for x in row), "channel entries")
    for i in range(4):
        for j in range(4):
            want = (Fr(14, 15) if i == j else Fr(0)) + Fr(1, 60)
            H.check(K[i][j] == want, "K = (14/15) I + (1/60) J at (%d,%d)", i, j)
    H.check(1 - 4 * eps / 3 == Fr(14, 15), "nontrivial eigenvalue 14/15")
    H.check(det(K) == Fr(14, 15) ** 3, "det = (14/15)^3")


def block_bhat(H, P):
    lo, hi = 2, 80
    vals = [B ** P["exp"] + B for B in range(lo, hi + 1)]
    H.check(vals[-1] >= hi ** 4, "yardstick model has the B^4 scale")
    for C in (1, 3, 10 ** 8, 35 * 10 ** 13):
        for B0 in range(lo, hi):
            n = C * vals[B0 - lo]
            best = max(B for B in range(lo, hi + 1) if vals[B - lo] <= n)
            H.check(best >= B0, "B is admissible at C=%d, B0=%d", C, B0)
            H.check(best == hi or vals[best + 1 - lo] > n,
                    "B_hat is the largest admissible at C=%d, B0=%d", C, B0)


BLOCKS = [block_regimes, block_selector, block_constants, block_guards,
          block_channel, block_bhat]

MUTATIONS = [
    (block_regimes, {"k4mul": 32}, "K4 gate below 64K"),
    (block_regimes, {"r1_min_L": 5}, "R1 existence ignores the integer boundary"),
    (block_regimes, {"r2_gate_shift": -1}, "R2 gate one below ceil(6L/5)"),
    (block_regimes, {"r3_gate_shift": 1}, "R3 gate one above K"),
    (block_regimes, {"r4_gate_shift": -1}, "R4 gate one below K4"),
    (block_regimes, {"kbase": 3135}, "wrong second-moment base"),
    (block_selector, {"s_rule": "one_less"}, "s one below ceil(log2(k+1))"),
    (block_selector, {"factor": [5, 25, 25, 125, 124]}, "factor table off by one"),
    (block_constants, {"c_env": 15 * 10 ** 12}, "branch envelope inflated"),
    (block_constants, {"c_min": Fr(1, 10)}, "a branch small enough for C=3"),
    (block_constants, {"C_short": 2 ** 4148}, "short-read constant one low"),
    (block_guards, {"C_three": 10 ** 8}, "C=3 replaced by 1e8"),
    (block_guards, {"cE": Fr(1, 10 ** 7)}, "wrong lower-bound constant"),
    (block_channel, {"eps": Fr(1, 10)}, "wrong substitution rate"),
    (block_bhat, {"exp": 3}, "yardstick without the B^4 scale"),
]


def defaults():
    return {
        "Lmax": 300,
        "kbase": 3136,
        "kfac": 3307,
        "k4mul": 64,
        "r1_min_L": 6,
        "r2_gate_shift": 0,
        "r3_gate_shift": 0,
        "r4_gate_shift": 0,
        "kmax": 16,
        "smax": 5,
        "s_rule": "ceil",
        "factor": [5, 25, 25, 125, 125],
        "c_env": 14 * 10 ** 12,
        "C_k5": 35 * 10 ** 13,
        "C_k9": 175 * 10 ** 13,
        "C_merged": 2 * 10 ** 15,
        "c_min": 215040000,
        "c_V": 2 * 10 ** 12,
        "C_BL": 10 ** 13,
        "C_short": 2 ** 4149,
        "cB": Fr(1, 52500),
        "cE": Fr(1, 10 ** 8),
        "C_three": 3,
        "eps": Fr(1, 20),
        "exp": 4,
    }


def run_default():
    H = Harness()
    P = defaults()
    per_block = []
    for block in BLOCKS:
        before = H.checks
        block(H, P)
        per_block.append((block.__name__, H.checks - before))
    if PINNED is not None and H.checks != PINNED:
        H.fails.append("check count %d != pinned %d" % (H.checks, PINNED))
    if H.fails:
        for f in H.fails[:20]:
            print("FAIL:", f)
        print("FAILED: %d of %d checks" % (len(H.fails), H.checks))
        return 1
    print("counts:", ", ".join("%s %d" % (name, c) for name, c in per_block))
    print("OK: %d exact audit checks passed (knownb)" % H.checks)
    return 0


def run_mutations():
    caught = 0
    for block, override, desc in MUTATIONS:
        H = Harness()
        P = defaults()
        P.update(override)
        block(H, P)
        if H.fails:
            caught += 1
        else:
            print("SURVIVED:", desc)
    if caught != len(MUTATIONS):
        print("FAILED: %d/%d mutations caught" % (caught, len(MUTATIONS)))
        return 1
    print("OK: %d/%d audit mutations caught" % (caught, len(MUTATIONS)))
    return 0


def main(argv):
    if "--mutate" in argv:
        return run_mutations()
    return run_default()


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
