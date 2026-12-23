#!/usr/bin/env python3
"""Exact checks for knownb-506.md (the B-known M2 variant).

Standard library only; exact integers and Fractions; no floating point in any
decision.  The default run checks

  [A] the regime partition and the exact B-nonemptiness conditions of the five
      home classes (brute force over h, compared with the closed form);
  [B] the selector arithmetic: 2^s >= k+1, the ti/t inequalities, the factor
      5^ceil(s'/2) table;
  [C] the constant bookkeeping for C = 25 c_max and C = 125 c_max, and the
      C = 3 comparison;
  [D] guard inactivity at the displayed constant, and its failure at C = 3;
  [E] the epsilon = 1/20 substitution channel;
  [F] the B_hat step of the known-bound reduction on a monotone model.

--mutate applies each semantic mutation to a block's parameters and requires
the block to detect it; all mutations must be caught.

Prints "OK: <n> exact checks passed (knownb)" on success, exits 1 on failure.
"""
from fractions import Fraction as Fr
from math import isqrt
import sys

PINNED_DEFAULT = 16708


class Harness:
    def __init__(self):
        self.checks = 0
        self.fails = []

    def check(self, cond, msg):
        self.checks += 1
        if not cond:
            self.fails.append(msg)


def ceil_log2(m):
    s = 0
    while (1 << s) < m:
        s += 1
    return s


def ceil_div(a, b):
    return -(-a // b)


def ceil_frac(x):
    return -(-x.numerator // x.denominator)


def K_of(L):
    target = L * L * 3307 ** L
    k = L
    while k * k * 3136 ** L < target:
        k += 1
    return k


def K4_of(L, K):
    x = 4 ** L * K * L
    r = isqrt(isqrt(x))  # floor of the fourth root
    root = r if r ** 4 == x else r + 1
    return max(64 * K, root)


def in_regime(r, h, L, K, K4):
    """The defining predicate of regime r, written independently of the table."""
    if r == 0:
        return h == L
    if r == 1:
        return L < h and 5 * h < 6 * L
    if r == 2:
        return 5 * h >= 6 * L and h < K
    if r == 3:
        return K <= h < K4
    if r == 4:
        return h >= K4
    return False


def regime(h, L, K, K4):
    """The five-way table of X4 with its boundary conventions."""
    if h == L:
        return 0
    if 5 * h < 6 * L:
        return 1
    if h < K:
        return 2
    if h < K4:
        return 3
    return 4


def closed_form_regimes(L, B, K, K4, P):
    out = {0}
    if L >= P["r1_min_L"] and B >= L + 1:
        out.add(1)
    six = ceil_div(6 * L, 5)
    if B >= six + P["r2_gate_shift"] and six < K:
        out.add(2)
    if B >= K + P["r3_gate_shift"]:
        out.add(3)
    if B >= K4 + P["r4_gate_shift"]:
        out.add(4)
    return out


def block_regime(H, P):
    for L in range(2, P["Lmax"] + 1):
        K = K_of(L)
        K4 = K4_of(L, K)
        H.check(5 * K >= 6 * L, "K >= 6L/5 at L=%d" % L)
        H.check(K4 >= 64 * K, "K4 >= 64K at L=%d" % L)
        H.check(K < K4, "K < K4 at L=%d" % L)
        Hcap = min(K4 - 1, K + 30, P["hcap_cap"])
        H.check(Hcap >= K, "sweep reaches K at L=%d" % L)
        for h in range(L, Hcap + 1):
            r = regime(h, L, K, K4)
            hits = [r2 for r2 in range(5) if in_regime(r2, h, L, K, K4)]
            H.check(hits == [r], "exactly one regime at (L,h)=(%d,%d)" % (L, h))
            H.check(in_regime(r, h, L, K, K4), "table matches definition at (%d,%d)" % (L, h))
        for B in range(L, Hcap + 1):
            seen = sorted({regime(h, L, K, K4) for h in range(L, B + 1)})
            H.check(seen == sorted(closed_form_regimes(L, B, K, K4, P)),
                    "nonempty-regime set at (L,B)=(%d,%d)" % (L, B))
        if K - 1 >= ceil_div(6 * L, 5):
            H.check(regime(K - 1, L, K, K4) == 2, "K-1 is R2 at L=%d" % L)
        H.check(regime(K, L, K, K4) == 3, "K is R3 at L=%d" % L)
        H.check(regime(K4 - 1, L, K, K4) == 3, "K4-1 is R3 at L=%d" % L)
        H.check(regime(K4, L, K, K4) == 4, "K4 is R4 at L=%d" % L)
        H.check(4 not in closed_form_regimes(L, K4 - 1, K, K4, P),
                "R4 absent at B=K4-1, L=%d" % L)
        H.check(4 in closed_form_regimes(L, K4, K, K4, P), "R4 present at B=K4, L=%d" % L)
        if L <= 5:
            H.check(all(1 not in closed_form_regimes(L, B, K, K4, P)
                        for B in range(L, Hcap + 1)), "R1 empty for L<=5 at L=%d" % L)
        if L == 5:
            H.check(all(2 not in closed_form_regimes(L, B, K, K4, P)
                        for B in range(L, Hcap + 1)), "R2 empty at L=5")


def selector_s(k, P):
    s = ceil_log2(k + 1)
    if P["s_rule"] == "one_less":
        s = max(0, s - 1)
    return s


def block_selector(H, P):
    for k in range(1, P["kmax"] + 1):
        s = selector_s(k, P)
        H.check((1 << s) >= k + 1, "2^s >= k+1 at k=%d" % k)
        H.check(s <= 5, "s <= 5 at k=%d" % k)
        for t_int in range(3, 11):
            t = Fr(t_int)
            ti = max(3, ceil_frac(t))
            H.check(ti >= t, "ti >= t at t=%d" % t_int)
            H.check(ti <= t + 1, "ti <= t+1 at t=%d" % t_int)
            H.check(3 * ti <= 4 * t, "ti <= 4t/3 at t=%d" % t_int)
            H.check((k + 1) * Fr(1, 2 ** (ti + s)) <= Fr(1, 2 ** t_int),
                    "union bound at (k,t)=(%d,%d)" % (k, t_int))
        for p in range(21, 71):
            t = Fr(p, 7)
            ti = max(3, ceil_frac(t))
            H.check(ti >= t, "ti >= t at t=%s" % t)
            H.check(ti <= t + 1, "ti <= t+1 at t=%s" % t)
            H.check(3 * ti <= 4 * t, "ti <= 4t/3 at t=%s" % t)
        for sp in range(0, 7):
            H.check(5 ** ((sp + 1) // 2) == P["factor_sprime"][sp],
                    "factor table at s'=%d" % sp)
        for s_ in range(1, 6):
            H.check(5 ** ((s_ + 2) // 2) == P["factor_table"][s_ - 1],
                    "factor at s=%d" % s_)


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
    K4 = [[(1 - eps) if i == j else eps / 3 for j in range(4)] for i in range(4)]
    for row in K4:
        H.check(sum(row) == 1, "channel row sum")
        H.check(all(0 <= x <= 1 for x in row), "channel entries in [0,1]")
    H.check(1 - 4 * eps / 3 == Fr(14, 15), "nontrivial eigenvalue 14/15")
    H.check(det(K4) == Fr(14, 15) ** 3, "det = (14/15)^3")


def block_constants(H, P):
    c_env, C0_env = P["c_env"], P["C0_env"]
    H.check(25 * c_env == P["C_k5"], "25 c_env pin")
    H.check(125 * c_env == P["C_k9"], "125 c_env pin")
    H.check(P["C_k5"] <= P["C_merged"], "C_k5 <= merged display")
    H.check(P["C_k9"] <= P["C_merged"], "C_k9 <= merged display")
    H.check(25 * C0_env <= P["C_k5"], "25 C0_env <= C_k5")
    H.check(125 * C0_env <= P["C_k9"], "125 C0_env <= C_k9")
    H.check(5 * P["c_V"] == P["C_BL"], "B=L selector constant")
    H.check(P["C_BL"] <= P["C_k5"], "C_BL <= C_k5")
    H.check(P["c_min"] == P["c_R1R2"], "minimum audited branch constant")
    H.check(P["C_short"] == 2 ** 4149, "short-read merged constant")
    H.check(P["C_k5"] < P["C_short"], "C_k5 below the short-read constant")
    H.check(3 < P["C_k5"], "C=3 below the route constant")
    H.check(3 < 5 * P["c_min"], "C=3 below 5 c_min")
    H.check(3 < 25 * 2 ** 42, "C=3 below the dense branch term")
    H.check(P["c_for_C3"] == Fr(3, 125), "per-branch constant needed at C=3")
    H.check(2 ** 42 > P["c_for_C3"], "dense branch exceeds 3/125")
    H.check(P["c_min"] > P["c_for_C3"], "smallest branch exceeds 3/125")


def block_guards(H, P):
    cB, cE, C = P["cB"], P["cE"], P["C_k5"]
    H.check(C * cB == Fr(2, 3) * 10 ** 10, "C c_B pin")
    H.check(C * cE == Fr(7, 2) * 10 ** 6, "C c_= pin")
    for L in range(2, P["Lmax_guard"] + 1):
        for t in P["tgrid_int"]:
            H.check(C * cB * L ** 3 * t >= L, "n >= L via X5(2) at (L,t)=(%d,%d)" % (L, t))
            H.check(C * cB * L ** 3 * t >= t, "n >= t via X5(2) at (L,t)=(%d,%d)" % (L, t))
            H.check(C * cE * L * t >= t, "n >= t via X5(3) at (L,t)=(%d,%d)" % (L, t))
            H.check(C * cE * L * t >= L, "n >= L via X5(3) at (L,t)=(%d,%d)" % (L, t))
    H.check(P["C_three"] * cE * P["Lmax_guard"] * 3 < P["Lmax_guard"],
            "C=3 cannot prove n >= L at the X5(3) lower bound")
    H.check(P["C_three"] * cE * P["Lmax_guard"] < 1,
            "C=3 cannot prove n >= t at L=%d" % P["Lmax_guard"])


def block_bhat(H, P):
    L = P["L_model"]
    vals = {B: B ** P["exp"] + B for B in range(L, P["Bmax"] + 1)}
    H.check(vals[P["Bmax"]] == P["Bmax"] ** 4 + P["Bmax"], "yardstick shape pin")
    for C in (1, 3, 10 ** 8):
        for B0 in range(L, P["Bmax"]):
            n = C * vals[B0]
            best = max(B for B in vals if vals[B] <= n)
            H.check(best >= B0, "B is admissible at C=%d, B0=%d" % (C, B0))
            H.check(best == P["Bmax"] or vals[best + 1] > n,
                    "B_hat is the largest admissible at C=%d, B0=%d" % (C, B0))


BLOCKS = [block_regime, block_selector, block_constants, block_guards,
          block_channel, block_bhat]

MUTATIONS = [
    (block_regime, {"r1_min_L": 5}, "R1 existence ignores the integer boundary"),
    (block_regime, {"r2_gate_shift": -1}, "R2 gate one below ceil(6L/5)"),
    (block_regime, {"r3_gate_shift": 1}, "R3 gate one above K"),
    (block_regime, {"r4_gate_shift": -1}, "R4 gate one below K4"),
    (block_selector, {"s_rule": "one_less"}, "s one below ceil(log2(k+1))"),
    (block_selector, {"factor_table": [5, 25, 25, 125, 124]}, "factor table off by one"),
    (block_channel, {"eps": Fr(1, 10)}, "wrong substitution rate"),
    (block_constants, {"c_env": 15 * 10 ** 12}, "branch envelope inflated"),
    (block_constants, {"c_env": 2 * 10 ** 13}, "branch envelope breaks 2e15"),
    (block_constants, {"c_min": Fr(1, 10)}, "a branch small enough for C=3"),
    (block_guards, {"C_three": 10 ** 8}, "C=3 replaced by 1e8 in the guard probe"),
    (block_bhat, {"exp": 3}, "yardstick exponent"),
]


def defaults():
    return {
        "Lmax": 40,
        "hcap_cap": 3000,
        "r1_min_L": 6,
        "r2_gate_shift": 0,
        "r3_gate_shift": 0,
        "r4_gate_shift": 0,
        "kmax": 16,
        "s_rule": "ceil",
        "factor_sprime": [1, 5, 5, 25, 25, 125, 125],
        "factor_table": [5, 25, 25, 125, 125],
        "c_env": 14 * 10 ** 12,
        "C0_env": 10 ** 13,
        "C_k5": 35 * 10 ** 13,
        "C_k9": 175 * 10 ** 13,
        "C_merged": 2 * 10 ** 15,
        "c_V": 2 * 10 ** 12,
        "C_BL": 10 ** 13,
        "c_min": 215040000,
        "c_R1R2": 215040000,
        "C_short": 2 ** 4149,
        "c_for_C3": Fr(3, 125),
        "cB": Fr(1, 52500),
        "cE": Fr(1, 10 ** 8),
        "Lmax_guard": 400,
        "tgrid_int": [3, 4, 8, 100],
        "C_three": 3,
        "eps": Fr(1, 20),
        "L_model": 2,
        "Bmax": 60,
        "exp": 4,
    }


def run_default():
    H = Harness()
    P = defaults()
    for block in BLOCKS:
        block(H, P)
    if PINNED_DEFAULT is not None and H.checks != PINNED_DEFAULT:
        H.fails.append("check count %d != pinned %d" % (H.checks, PINNED_DEFAULT))
    if H.fails:
        for f in H.fails[:20]:
            print("FAIL:", f)
        print("FAILED: %d of %d checks" % (len(H.fails), H.checks))
        return 1
    print("OK: %d exact checks passed (knownb)" % H.checks)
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
        print("FAILED: %d/%d semantic mutations caught" % (caught, len(MUTATIONS)))
        return 1
    print("OK: %d/%d semantic mutations caught" % (caught, len(MUTATIONS)))
    return 0


def main(argv):
    if "--mutate" in argv:
        return run_mutations()
    return run_default()


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
