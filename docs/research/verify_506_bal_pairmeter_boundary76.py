#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary76-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import itertools
import math

NOTE = "bal-pairmeter-boundary76-506.md"

K = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs: list[str]) -> tuple[float, tuple[str, str]]:
    worst = -1.0
    worst_r = ("", "")
    for r1 in ALPH:
        for r2 in ALPH:
            val = 0.0
            for y1 in ALPH:
                py1 = chan(y1, r1)
                for y2 in ALPH:
                    py2 = chan(y2, r2)
                    g = 0.0
                    for q in Qpairs:
                        g += M(q[0], y1) * M(q[1], y2)
                    val += py1 * py2 * g * g
            if val > worst:
                worst = val
                worst_r = (r1, r2)
    return worst, worst_r


def constants() -> dict:
    L, p = 1000, 2
    m = p * ((L - 1) // p)
    v2_comb, wr_comb = v2_for_set(["AC", "CA"])
    v2_aacc, wr_aacc = v2_for_set(["AA", "CC"])
    return {
        "rho": 3307 / 3136,
        "R": 59 / 56,
        "c_B": 1 / 52500,
        "ln8192": math.log(8192),
        "L": L,
        "p": p,
        "m": m,
        "v2_comb": v2_comb,
        "wr_comb": wr_comb,
        "v2_aacc": v2_aacc,
        "wr_aacc": wr_aacc,
    }


def f_overlap(h: int, m: int, d: int) -> int:
    d0 = min(d % h, (-d) % h)
    return max(0, m - d0) + max(0, m - (h - d0))


def S_union(h: int, m: int, r: int) -> int:
    n = 2 * r
    return sum((n - k) * f_overlap(h, m, k) for k in range(1, n))


def V_from_S(h: int, m: int, r: int, S: int) -> float:
    n = 2 * r
    return n / (h * m) + 2 * S / (h * m * m) - n * n / (h * h)


def V_union(h: int, m: int, r: int) -> float:
    return V_from_S(h, m, r, S_union(h, m, r))


def S_from_gaps(gaps: tuple[int, ...], m: int) -> int:
    n = len(gaps)
    g = gaps * 2
    pref = [0] * (len(g) + 1)
    for i, x in enumerate(g):
        pref[i + 1] = pref[i] + x
    total = 0
    for k in range(1, n):
        for i in range(n):
            arc = pref[i + k] - pref[i]
            if arc < m:
                total += m - arc
    return total


def balanced_extreme_gaps(h: int, r: int, d: int) -> tuple[int, ...]:
    """Balanced extreme vector with long gaps T at indices 0 and d (d odd)."""
    assert h % 2 == 0
    w = h // 2
    t = w - r
    assert t >= 1 and 1 <= r <= w - 1
    T = t + 1
    assert d % 2 == 1 and 1 <= d <= 2 * r - 1
    gaps = [1] * (2 * r)
    gaps[0] = T
    gaps[d] = T
    assert sum(gaps) == h
    assert sum(gaps[0::2]) == w and sum(gaps[1::2]) == w
    return tuple(gaps)


def S_bal_star(h: int, m: int, r: int) -> int:
    """Exact balanced maximum: max over all odd relative offsets."""
    return max(S_from_gaps(balanced_extreme_gaps(h, r, d), m)
               for d in range(1, 2 * r, 2))


def V_bal_star(h: int, m: int, r: int) -> float:
    return V_from_S(h, m, r, S_bal_star(h, m, r))


def S_adj_formula(h: int, m: int, r: int) -> int:
    w = h // 2
    T = w - r + 1
    L = 2 * r - 2
    assert T >= 2 and 1 <= r <= w - 1 and 1 <= m < h
    H = sum((L - k + 1) * max(m - k, 0) for k in range(1, L + 1))
    W = sum(2 * max(m - T - j, 0) for j in range(L + 1))
    D = sum((j + 1) * max(m - 2 * T - j, 0) for j in range(L))
    return H + W + D


def V_balmax(h: int, m: int, r: int) -> float:
    return V_from_S(h, m, r, S_adj_formula(h, m, r))


def balanced_extreme_gaps_sep(h: int, r: int, a: int) -> tuple[int, ...]:
    w = h // 2
    T = w - r + 1
    L = 2 * r - 2
    assert 0 <= a <= L
    gaps = [T] + [1] * a + [T] + [1] * (L - a)
    assert len(gaps) == 2 * r
    assert sum(gaps) == h
    return tuple(gaps)


def S_sep(h: int, m: int, r: int, a: int) -> int:
    return S_from_gaps(balanced_extreme_gaps_sep(h, r, a), m)


def compositions(total: int, parts: int):
    """All positive compositions of total into parts parts."""
    if parts == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - (parts - 1) + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def word_from_cyclic_gaps(gaps: tuple[int, ...], start: str = "A") -> str:
    assert all(g >= 1 for g in gaps), gaps
    h = sum(gaps)
    trans = [0]
    for g in gaps[:-1]:
        trans.append(trans[-1] + g)
    tset = set(trans)
    assert all(0 <= p < h for p in tset) and len(tset) == len(gaps)
    s = [start]
    for i in range(h - 1):
        if i in tset:
            s.append("C" if s[-1] == "A" else "A")
        else:
            s.append(s[-1])
    return "".join(s)


def balanced_adjacent_word(w: int, r: int) -> str:
    t = w - r
    assert t >= 1
    T = t + 1
    gaps = (T, T) + tuple([1] * (2 * r - 2))
    assert len(gaps) == 2 * r and sum(gaps) == 2 * w
    return word_from_cyclic_gaps(gaps)


def pair_counts_word(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def window_counts_for_word(s: str, m: int) -> tuple[list[int], list[int], list[int]]:
    h = len(s)
    assert 1 <= m < h
    ss = s + s
    pref_ac = [0] * (2 * h)
    pref_ca = [0] * (2 * h)
    pref_aacc = [0] * (2 * h)
    for i in range(2 * h - 1):
        q = ss[i] + ss[i + 1]
        pref_ac[i + 1] = pref_ac[i] + (1 if q == "AC" else 0)
        pref_ca[i + 1] = pref_ca[i] + (1 if q == "CA" else 0)
        pref_aacc[i + 1] = pref_aacc[i] + (1 if q in {"AA", "CC"} else 0)
    ac = [pref_ac[st + m] - pref_ac[st] for st in range(h)]
    ca = [pref_ca[st + m] - pref_ca[st] for st in range(h)]
    aacc = [pref_aacc[st + m] - pref_aacc[st] for st in range(h)]
    return ac, ca, aacc


def variance_from_counts(counts: list[int], m: int, r: int | None = None) -> float:
    h = len(counts)
    mean = sum(counts) / (h * m)
    if r is not None:
        assert abs(mean - r / h) < 1e-12, (mean, r / h)
    return sum((c / m - mean) ** 2 for c in counts) / h


def direct_joint_from_counts(ac: list[int], ca: list[int], r: int, m: int) -> dict:
    h = len(ac)
    n = float(h)
    ac2 = sum(x * x for x in ac) / n
    ca2 = sum(y * y for y in ca) / n
    cross = sum(x * y for x, y in zip(ac, ca)) / n
    d2 = sum((x - y) ** 2 for x, y in zip(ac, ca)) / n
    dd = sum((r / h - (x + y) / m) * (x - y) for x, y in zip(ac, ca)) / n
    return {"E_ac2": ac2, "E_ca2": ca2, "E_cross": cross, "ed2": d2, "edd": dd}


def n_comb_bal(const: dict, h: int, r: int, V_pair: float) -> float:
    w = h // 2
    t = w - r
    assert t >= 1 and 1 <= r <= w - 1, (h, r, t)
    eps = 4 * t / (3 * h * h)
    Rconst = const["R"]
    m = const["m"]
    ln8192 = const["ln8192"]
    return ln8192 * (
        2 * (3 * const["v2_comb"] / m + V_pair) / (eps * eps)
        + 2 * (2 * Rconst * Rconst + 1) / (3 * eps)
    )


def budget(const: dict, h: int) -> float:
    return const["c_B"] * (h**4) / const["L"]


def combined_ratio(const: dict, h: int, r: int, V_pair: float) -> float:
    return n_comb_bal(const, h, r, V_pair) / budget(const, h)


def ok(name: str) -> None:
    print(f"[ok] {name}")


def rel_close(a: float, b: float, rel: float = 1e-12) -> bool:
    return abs(a - b) <= rel * max(1.0, abs(a), abs(b))


def check_A(const: dict) -> None:
    assert abs(const["rho"] - 3307 / 3136) < 1e-15
    assert abs(const["R"] - 59 / 56) < 1e-15
    assert abs(const["c_B"] - 1 / 52500) < 1e-15
    assert const["L"] == 1000 and const["p"] == 2 and const["m"] == 998
    assert abs(const["v2_comb"] - 1.1130441254945858) < 1e-12
    assert abs(const["v2_aacc"] - const["v2_comb"]) < 1e-14
    print(f"V2(AC,CA)={const['v2_comb']:.16f} worst={const['wr_comb']}")
    print(f"V2(AA,CC)={const['v2_aacc']:.16f} worst={const['wr_aacc']}")
    ok("A constants/channel V2")


def check_B(const: dict) -> None:
    # [B1] Exhaustive balanced gap vectors against max-over-offsets.
    vec_checked = 0
    star_checked = 0
    for h in range(4, 17, 2):
        w = h // 2
        ms = sorted({m for m in (1, 2, h // 2, h - 1) if 1 <= m < h})
        for r in range(1, w):
            for odd in compositions(w, r):
                for even in compositions(w, r):
                    g = [0] * (2 * r)
                    g[0::2] = odd
                    g[1::2] = even
                    tg = tuple(g)
                    for m in ms:
                        s_star = S_bal_star(h, m, r)
                        sg = S_from_gaps(tg, m)
                        assert sg <= s_star, (h, r, m, tg, sg, s_star)
                        vec_checked += 1
                    star_checked += 1
    print(
        f"  B1 exhaustive balanced gap compression: {star_checked} vectors, "
        f"{vec_checked} (vector,m) checks"
    )

    # [B2] Exhaustive balanced small A/C circular words with direct window counts.
    word_checked = 0
    for h in range(4, 13, 2):
        w = h // 2
        for apos in itertools.combinations(range(h), w):
            s = ["C"] * h
            for i in apos:
                s[i] = "A"
            word = "".join(s)
            cnt = pair_counts_word(word)
            assert cnt["AC"] == cnt["CA"] and cnt["AA"] == cnt["CC"]
            r = cnt["AC"]
            if not (1 <= r <= w - 1):
                continue
            for m in range(1, h):
                ac, ca, aacc = window_counts_for_word(word, m)
                trans = [x + y for x, y in zip(ac, ca)]
                assert all(x + y == m for x, y in zip(aacc, trans))
                V_trans = variance_from_counts(trans, m, 2 * r)
                V_aacc = variance_from_counts(aacc, m, h - 2 * r)
                V_star = V_bal_star(h, m, r)
                assert abs(V_trans - V_aacc) < 1e-12
                assert V_trans <= V_star + 1e-12, (h, word, m, V_trans, V_star)
                word_checked += 1
    print(f"  B2 exhaustive balanced small-word checks: {word_checked} (word,m) pairs")

    # [B3] Adjacent formula and convexity on small parameters.
    adj_checked = 0
    conv_checked = 0
    for h in range(4, 17, 2):
        w = h // 2
        ms = sorted({m for m in (1, 2, h // 2, h - 1) if 1 <= m < h})
        for r in range(1, w):
            L = 2 * r - 2
            for m in ms:
                s_adj = S_adj_formula(h, m, r)
                s0 = S_sep(h, m, r, 0)
                assert s_adj == s0, (h, r, m, s_adj, s0)
                vals = [S_sep(h, m, r, a) for a in range(0, L + 1)]
                assert max(vals) == s_adj, (h, r, m, max(vals), s_adj)
                T = w - r + 1
                d = T - 1
                for a in range(1, L):
                    actual = vals[a + 1] - 2 * vals[a] + vals[a - 1]
                    assert actual >= 0, (h, r, m, a)
                    x1 = m - a - 1
                    x2 = m - (L - a) - 1
                    expected = (max(x1, 0) - 2 * max(x1 - d, 0) + max(x1 - 2 * d, 0)
                                 + max(x2, 0) - 2 * max(x2 - d, 0) + max(x2 - 2 * d, 0))
                    assert actual == expected, (h, r, m, a, actual, expected)
                adj_checked += 1
                conv_checked += max(0, L - 1)
    print(f"  B3 adjacent formula + convexity: {adj_checked} (h,r,m) cases, {conv_checked} convex steps")

    # [B4] Large h=5558 direct formula checks and all-offset comparisons for selected r.
    h = 5558
    m = const["m"]
    for r in (1, 2, 3, 10, 50, 136, 137, 138, 139, 140, 250, 499, 500, 501, 1000, 1782, 1783, 2778):
        s_adj = S_adj_formula(h, m, r)
        assert s_adj == S_sep(h, m, r, 0), (r, s_adj, S_sep(h, m, r, 0))
        if r <= 140:
            for d in range(1, 2 * r, 2):
                sd = S_from_gaps(balanced_extreme_gaps(h, r, d), m)
                assert sd <= s_adj, (r, d, sd, s_adj)
    print("  B4 large-h adjacent formula and all-offset checks (selected r)")
    ok("B adjacent-offset balanced two-simplex maximum")


def check_C(const: dict) -> None:
    m = const["m"]
    h = 5558
    w = h // 2
    assert w == 2779

    # Exact scan r=1..w-1 (full range now covered by the general adjacent maximum).
    max_pass_ratio = -1.0
    max_pass_r = None
    first_fail = None
    for r in range(1, w):
        v = V_balmax(h, m, r)
        rr = combined_ratio(const, h, r, v)
        if r <= 136:
            assert rr <= 1.0, (r, rr)
            if rr > max_pass_ratio:
                max_pass_ratio = rr
                max_pass_r = r
        else:
            assert rr > 1.0, (r, rr)
            if first_fail is None:
                first_fail = r
    assert max_pass_r == 136 and first_fail == 137
    assert rel_close(max_pass_ratio, 0.9992143681090208)
    assert rel_close(V_balmax(h, m, 136), 0.00964685483459344)
    print(
        f"  h=5558 scan r=1..{w - 1}: pass r<=136 (max r={max_pass_r} "
        f"ratio={max_pass_ratio:.16f}); first fail r={first_fail}"
    )

    # Explicit fail-closed balanced witness W_{2779,137}.
    r = 137
    assert S_adj_formula(h, m, r) == 33662720
    word = balanced_adjacent_word(w, r)
    assert len(word) == h
    cnt = pair_counts_word(word)
    assert cnt == {"AA": 2642, "AC": 137, "CA": 137, "CC": 2642}, cnt
    ac, ca, aacc = window_counts_for_word(word, m)
    trans = [x + y for x, y in zip(ac, ca)]
    V_act = variance_from_counts(trans, m, 2 * r)
    assert rel_close(V_act, 0.009780921973262264)
    assert rel_close(V_act, V_balmax(h, m, r))
    ratio_act = combined_ratio(const, h, r, V_act)
    assert rel_close(ratio_act, 1.0101894212827789)
    assert ratio_act > 1.0
    print(
        f"  W_2779,137: f_AA=f_CC=2642 f_AC=f_CA=137 V={V_act:.16e} "
        f"ratio={ratio_act:.16f}>1"
    )

    # Next checked ratios r=138,139,140.
    for r, v_exp, ratio_exp in [
        (138, 0.009915777867437997, 1.021240998377166),
        (139, 0.010051419626837713, 1.0323690431894081),
        (140, 0.01018784436117848, 1.0435734992144676),
    ]:
        v = V_balmax(h, m, r)
        rr = combined_ratio(const, h, r, v)
        assert rel_close(v, v_exp)
        assert rel_close(rr, ratio_exp)
        assert rr > 1.0
    print("  r=138,139,140 balanced ratios >1")

    # Boundary74 V_union comparison at r=136.
    v_union_136 = V_union(h, m, 136)
    assert rel_close(v_union_136, 0.009731251818658929)
    ratio_union_136 = combined_ratio(const, h, 136, v_union_136)
    assert rel_close(ratio_union_136, 1.005644401678853)
    assert ratio_union_136 > 1.0
    assert V_balmax(h, m, 136) < v_union_136
    print(
        f"  r=136: V_balmax={V_balmax(h,m,136):.16f} ratio_bal="
        f"{combined_ratio(const,h,136,V_balmax(h,m,136)):.16f}; "
        f"V_union={v_union_136:.16f} ratio_union={ratio_union_136:.16f}>1"
    )
    ok("C certified subclass / fail-closed witnesses")


def check_D(const: dict) -> None:
    samples = [
        "A" * 6 + "C" * 6,
        "AC" * 6,
        balanced_adjacent_word(6, 2),
        word_from_cyclic_gaps((1, 1, 1, 9)),
        "AACACCCACA",
    ]
    for s in samples:
        h = len(s)
        assert h >= 4 and all(ch in "AC" for ch in s)
        m = min(5, h - 1)
        ac, ca, aacc = window_counts_for_word(s, m)
        V_ac = variance_from_counts(ac, m)
        V_aacc = variance_from_counts(aacc, m)
        r = pair_counts_word(s)["AC"]
        dj = direct_joint_from_counts(ac, ca, r, m)
        decomp = V_aacc / 4 - dj["edd"] / (2 * m) + dj["ed2"] / (4 * m * m)
        assert abs(decomp - V_ac) < 1e-10, (h, decomp, V_ac)
        trans = [x + y for x, y in zip(ac, ca)]
        assert all(x + y == m for x, y in zip(trans, aacc))
        assert abs(variance_from_counts(trans, m) - V_aacc) < 1e-12
    ok("D exact decomposition identity")


def check_L() -> None:
    required = [
        "BAL pair-meter boundary 76",
        "boundary75-506.md",
        "boundary74-506.md",
        "boundary73-506.md",
        "boundary72-506.md",
        "boundary71-506.md",
        "boundary30-506.md",
        "boundary31-506.md",
        "boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary76.py",
        "No closure claim for milestone 2.",
        "ADJACENT-MAX",
        "S_adj_formula",
        "0.9992143681090208",
        "1.0101894212827789",
        "0.00964685483459344",
    ]
    text = open(
        __file__.replace("verify_506_bal_pairmeter_boundary76.py", NOTE),
        encoding="utf-8",
    ).read()
    for tok in required:
        assert tok in text, tok
    ok("L links / no-closure marker")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    const = constants()
    if args.mutate:
        # Deliberate wrong channel constant: must fail.
        assert abs(const["v2_comb"] - 0.0) < 1e-9
        return
    check_A(const)
    check_B(const)
    check_C(const)
    check_D(const)
    check_L()
    print("PASS verify_506_bal_pairmeter_boundary76")


if __name__ == "__main__":
    main()
