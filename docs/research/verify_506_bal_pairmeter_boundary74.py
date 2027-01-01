#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary74-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import itertools
import math

NOTE = "bal-pairmeter-boundary74-506.md"
R_TEST = 135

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
    v2_ac, wr_ac = v2_for_set(["AC"])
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
        "v2_ac": v2_ac,
        "wr_ac": wr_ac,
    }


def f_overlap(h: int, m: int, d: int) -> int:
    d0 = min(d % h, (-d) % h)
    return max(0, m - d0) + max(0, m - (h - d0))


def S_union(h: int, m: int, r: int) -> int:
    n = 2 * r
    return sum((n - k) * f_overlap(h, m, k) for k in range(1, n))


def V_union(h: int, m: int, r: int) -> float:
    n = 2 * r
    S = S_union(h, m, r)
    return n / (h * m) + 2 * S / (h * m * m) - n * n / (h * h)


def S_from_gaps(gaps: tuple[int, ...], m: int) -> int:
    n = len(gaps)
    total = 0
    for k in range(1, n):
        for i in range(n):
            arc = sum(gaps[(i + t) % n] for t in range(k))
            if arc < m:
                total += m - arc
    return total


def gap_vectors(h: int, n: int):
    if n == 1:
        if h >= 1:
            yield (h,)
        return
    max_first = h - (n - 1)
    for g in range(1, max_first + 1):
        for rest in gap_vectors(h - g, n - 1):
            yield (g,) + rest


def word_from_cyclic_gaps(gaps: tuple[int, ...], start: str = "A") -> str:
    """Binary circular word whose transition edges are at cumulative gaps."""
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


def counts_variance(counts: list[int]) -> float:
    h = len(counts)
    mu = sum(counts) / h
    return sum((x - mu) ** 2 for x in counts) / h / (h * h)


def direct_joint_from_counts(ac: list[int], ca: list[int], r: int, m: int) -> dict:
    h = len(ac)
    n = float(h)
    ac2 = sum(x * x for x in ac) / n
    ca2 = sum(y * y for y in ca) / n
    cross = sum(x * y for x, y in zip(ac, ca)) / n
    d2 = sum((x - y) ** 2 for x, y in zip(ac, ca)) / n
    dd = sum((r / h - (x + y) / m) * (x - y) for x, y in zip(ac, ca)) / n
    return {"E_ac2": ac2, "E_ca2": ca2, "E_cross": cross, "ed2": d2, "edd": dd}


def n_comb_uniform(const: dict, h: int, r: int, V_pair: float | None = None) -> float:
    w = h // 2
    t = w - r
    assert t >= 1 and 1 <= r <= w - 1, (h, r, t)
    if V_pair is None:
        V_pair = V_union(h, const["m"], r)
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


def combined_ratio(const: dict, h: int, r: int, V_pair: float | None = None) -> float:
    return n_comb_uniform(const, h, r, V_pair) / budget(const, h)


def balanced_adjacent_word(w: int, r: int) -> str:
    """Balanced BAL P=AC word with transition gaps (T,T,1,...,1), T=w-r+1."""
    t = w - r
    assert t >= 1
    T = t + 1
    gaps = (T, T) + tuple([1] * (2 * r - 2))
    assert len(gaps) == 2 * r and sum(gaps) == 2 * w
    return word_from_cyclic_gaps(gaps)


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
    assert abs(const["v2_ac"] - 1.1120294319098811) < 1e-10
    print(f"V2(AC,CA)={const['v2_comb']:.16f} worst={const['wr_comb']}")
    print(f"V2(AA,CC)={const['v2_aacc']:.16f} worst={const['wr_aacc']}")
    ok("A constants/channel V2")


def check_B(const: dict) -> None:
    # [B1] Exhaustive cyclic gap compression for unrestricted transition-point sets.
    gap_checked = 0
    equality_checked = 0
    for h in range(4, 17):
        for n in range(2, min(h, 7) + 1):
            if n % 2 != 0:
                continue  # transition count is even (2r)
            ms = sorted({m for m in (1, 2, 3, h // 2, h - 1) if 1 <= m < h})
            gstar = (1,) * (n - 1) + (h - (n - 1),)
            assert sum(gstar) == h and all(g >= 1 for g in gstar)
            for m in ms:
                s_union = S_union(h, m, n // 2)
                assert S_from_gaps(gstar, m) == s_union, (h, n, m)
                equality_checked += 1
                for gaps in gap_vectors(h, n):
                    sg = S_from_gaps(gaps, m)
                    assert sg <= s_union, (h, n, m, gaps, sg, s_union)
                    gap_checked += 1
    print(
        f"  B1 exhaustive general gap compression: {gap_checked} vectors, "
        f"{equality_checked} cluster equalities"
    )

    # [B2] Balanced small words: direct V_trans=V_AA+CC <= V_union.
    word_checked = 0
    for h in range(4, 13, 2):
        w = h // 2
        for apos in itertools.combinations(range(h), w):
            s = ["C"] * h
            for i in apos:
                s[i] = "A"
            word = "".join(s)
            cnt = pair_counts_word(word)
            r = cnt["AC"]
            assert cnt["CA"] == r and cnt["AA"] == cnt["CC"]
            assert 1 <= r <= w
            for m in range(1, h):
                ac, ca, aacc = window_counts_for_word(word, m)
                trans = [x + y for x, y in zip(ac, ca)]
                assert all(x + y == m for x, y in zip(aacc, trans))
                V_trans = variance_from_counts(trans, m, 2 * r)
                V_aacc = variance_from_counts(aacc, m, h - 2 * r)
                Vu = V_union(h, m, r)
                assert abs(V_trans - V_aacc) < 1e-12
                assert V_trans <= Vu + 1e-12, (h, word, m, V_trans, Vu)
                word_checked += 1
    print(f"  B2 exhaustive balanced small-word checks: {word_checked} (word,m) pairs")

    # [B3] Unrestricted cluster word attains V_union.
    cluster_checked = 0
    for h in [8, 10, 12, 14, 16, 20, 24]:
        for r in range(1, min(h // 2, 5) + 1):
            n = 2 * r
            gstar = (1,) * (n - 1) + (h - (n - 1),)
            s = word_from_cyclic_gaps(gstar)
            cnt = pair_counts_word(s)
            assert cnt["AC"] + cnt["CA"] == n
            for m in sorted({1, 2, max(1, h // 2), h - 1}):
                if not (1 <= m < h):
                    continue
                ac, ca, _ = window_counts_for_word(s, m)
                trans = [x + y for x, y in zip(ac, ca)]
                V_trans = variance_from_counts(trans, m)
                assert abs(V_trans - V_union(h, m, r)) < 1e-12, (h, r, m, V_trans)
                cluster_checked += 1
    print(f"  B3 unrestricted cluster attainment checks: {cluster_checked}")

    # [B4] Sampled direct-vs-formula checks at L=1000, m=998 and moderate h.
    direct_checked = 0
    for w, r in [(600, 2), (600, 33), (900, 100), (1000, 50)]:
        h = 2 * w
        # unrestricted cluster and balanced adjacent word; both same h and m
        for s in [word_from_cyclic_gaps((1,) * (2 * r - 1) + (h - (2 * r - 1),)),
                  balanced_adjacent_word(w, r)]:
            assert len(s) == h
            ac, ca, aacc = window_counts_for_word(s, const["m"])
            trans = [x + y for x, y in zip(ac, ca)]
            V_trans = variance_from_counts(trans, const["m"], 2 * r)
            assert V_trans <= V_union(h, const["m"], r) + 1e-12
            direct_checked += 1
    print(f"  B4 sampled direct-vs-bound checks: {direct_checked}")
    ok("B transition-count compression bound / sharpness")


def check_C(const: dict) -> None:
    m = const["m"]
    h = 5558
    w = h // 2
    assert w == 2779

    # h=5558: r=1..135 all certified by the uniform combined bound.
    max_ratio = -1.0
    max_r = None
    for r in range(1, 136):
        rr = combined_ratio(const, h, r)
        assert rr <= 1.0, (r, rr)
        if rr > max_ratio:
            max_ratio = rr
            max_r = r
    assert max_r == 135, max_r
    assert rel_close(max_ratio, 0.9947010459302557)
    assert rel_close(V_union(h, m, 135), 0.00959745065557243)
    assert rel_close(combined_ratio(const, h, 136), 1.005644401678853)
    assert rel_close(V_union(h, m, 136), 0.009731251818658929)
    assert combined_ratio(const, h, 136) > 1.0
    print(
        f"  h=5558 r=1..135 certified; max r={max_r} ratio={max_ratio:.16f}; "
        f"r=136 bound ratio={combined_ratio(const,h,136):.16f}"
    )

    # Explicit balanced adjacent-gap witness r=140 fails the exact combined certificate.
    r = 140
    word = balanced_adjacent_word(w, r)
    assert len(word) == h
    cnt = pair_counts_word(word)
    assert cnt == {"AA": 2639, "AC": 140, "CA": 140, "CC": 2639}, cnt
    ac, ca, aacc = window_counts_for_word(word, m)
    trans = [x + y for x, y in zip(ac, ca)]
    V_act = variance_from_counts(trans, m, 2 * r)
    assert rel_close(V_act, 0.010187844361178673)
    ratio_act = combined_ratio(const, h, r, V_act)
    assert rel_close(ratio_act, 1.0435734992144823)
    assert ratio_act > 1.0
    # r=136 balanced adjacent word shows strictness of V_union over BAL.
    r136 = 136
    word136 = balanced_adjacent_word(w, r136)
    cnt136 = pair_counts_word(word136)
    assert cnt136 == {"AA": 2643, "AC": 136, "CA": 136, "CC": 2643}, cnt136
    ac, ca, aacc = window_counts_for_word(word136, m)
    trans = [x + y for x, y in zip(ac, ca)]
    V_act136 = variance_from_counts(trans, m, 2 * r136)
    assert rel_close(V_act136, 0.009646854834593118)
    ratio_act136 = combined_ratio(const, h, r136, V_act136)
    assert rel_close(ratio_act136, 0.9992143681089963)
    assert ratio_act136 <= 1.0
    print(
        f"  witness W_2779,140: V={V_act:.16e} ratio={ratio_act:.16f}>1; "
        f"r=136 balanced V={V_act136:.16e} ratio={ratio_act136:.16f}"
    )

    # Boundary31/32 comparison point h=2,133,096, r=33.
    hb = 2_133_096
    wb = hb // 2
    rb = 33
    tb = wb - rb
    assert (wb, tb) == (1_066_548, 1_066_515)
    Vb = V_union(hb, m, rb)
    assert rel_close(Vb, 2.0001410925435916e-06)
    rb_new = combined_ratio(const, hb, rb)
    assert rel_close(rb_new, 1.5665810057759453e-06)
    assert rb_new <= 1.0
    V_coarse = 4 * tb * tb / (hb * m)
    rb_coarse = combined_ratio(const, hb, rb, V_coarse)
    assert rel_close(rb_coarse, 1.0000008470788961)
    assert rb_coarse > 1.0
    print(
        f"  h={hb} r=33: V_union={Vb:.16e} ratio_new={rb_new:.16e} "
        f"coarse_ratio={rb_coarse:.16f}>1"
    )
    ok("C whole-placement certified subclass / fail-closed witness")


def check_D(const: dict) -> None:
    # Exact AC decomposition identity on sampled A/C-only words.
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
        "BAL pair-meter boundary 74",
        "boundary73-506.md",
        "boundary72-506.md",
        "boundary71-506.md",
        "boundary30-506.md",
        "boundary31-506.md",
        "boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary74.py",
        "No closure claim for milestone 2.",
        "UNION-TRANS-BOUND",
        "COMBINED-TRANS-CERT",
        "0.9947010459302557",
        "1.0435734992144823",
        "1.5665810057759453e-06",
        "0.9992143681089963",
    ]
    text = open(
        __file__.replace("verify_506_bal_pairmeter_boundary74.py", NOTE),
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
    print("PASS verify_506_bal_pairmeter_boundary74")


if __name__ == "__main__":
    main()
