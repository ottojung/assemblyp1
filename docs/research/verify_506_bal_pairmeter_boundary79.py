#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary79-506.md (stdlib only)."""

from __future__ import annotations

import argparse
import math

NOTE = "bal-pairmeter-boundary79-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K_CH if out == x else Q0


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
    v2_ac, _ = v2_for_set(["AC"])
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
    }


def f_overlap(h: int, m: int, d: int) -> int:
    d0 = min(d % h, (-d) % h)
    return max(0, m - d0) + max(0, m - (h - d0))


def V_from_S(h: int, m: int, r: int, S: int) -> float:
    n = 2 * r
    return n / (h * m) + 2 * S / (h * m * m) - n * n / (h * h)


def S_from_gaps(gaps: tuple[int, ...] | list[int], m: int) -> int:
    n = len(gaps)
    g = list(gaps) * 2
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


def adjacent_gaps(h: int, r: int) -> tuple[int, ...]:
    return balanced_extreme_gaps(h, r, 1)


def S_adj_formula(h: int, m: int, r: int) -> int:
    """Boundary76 ADJACENT-MAX formula for S(g^(0)) = S(g^(1)) in adjacent form.

    g^(0) in boundary76 notation has the two long gaps adjacent: (T,1,...,1,T) or
    equivalently (T,T,1,...,1) up to rotation. Here we use the formula:
      Lr = 2r-2
      S_adj = H(Lr) + 2*sum_{j=0}^{Lr}(m-T-j)_+ + sum_{j=0}^{Lr-1}(j+1)*(m-2*T-j)_+
      H(x) = sum_{k=1}^{x}(x-k+1)*(m-k)_+.
    """
    w = h // 2
    t = w - r
    T = t + 1
    Lr = 2 * r - 2
    # H(Lr)
    H = 0
    kmax = min(Lr, m - 1)
    for k in range(1, kmax + 1):
        H += (Lr - k + 1) * (m - k)
    # one-long-gap term
    term1 = 0
    jmax = min(Lr, m - T)
    for j in range(0, jmax + 1):
        term1 += (m - T - j)
    term1 *= 2
    # two-long-gap term
    term2 = 0
    jmax2 = min(Lr - 1, m - 2 * T)
    for j in range(0, jmax2 + 1):
        term2 += (j + 1) * (m - 2 * T - j)
    return H + term1 + term2


def S_bal_star(h: int, m: int, r: int) -> int:
    return max(S_from_gaps(balanced_extreme_gaps(h, r, d), m) for d in range(1, 2 * r, 2))


def S_union(h: int, m: int, r: int) -> int:
    # O(m) exact formula. For k in 1..n-1, d0=min(k,h-k) (since n-1 < h).
    # f_overlap(h,m,k)=(m-k)_+ when k<=h/2 side small, plus (m-(h-k))_+ when k near h.
    n = 2 * r
    total = 0
    K1 = min(n - 1, m - 1)
    for k in range(1, K1 + 1):
        total += (n - k) * (m - k)
    # wrap-around side: k > h-m
    k_start = max(1, h - m + 1)
    if k_start <= n - 1:
        for k in range(k_start, n):
            total += (n - k) * (m - (h - k))
    return total


def V_union(h: int, m: int, r: int) -> float:
    return V_from_S(h, m, r, S_union(h, m, r))


def word_from_gaps(gaps: list[int] | tuple[int, ...], start_letter: str = "A") -> str:
    """Build a circular A/C word from transition gaps.

    gap i follows transition at p_i and precedes p_{i+1}. Odd-indexed gaps (1-based)
    follow AC transitions and contain CC non-transition edges; even-indexed follow CA
    and contain AA edges.
    """
    assert start_letter == "A"
    n = len(gaps)
    assert n % 2 == 0
    s: list[str] = []
    cur = "A"  # letter at current transition position (AC transition: A)
    for i, g in enumerate(gaps):
        if i % 2 == 0:
            # AC transition at current position: S[p]=A, S[p+1]=C
            # gap g gives g-1 CC edges then CA transition
            assert cur == "A"
            s.append("A")
            s.extend(["C"] * (g - 1))
            cur = "C"  # next is CA transition
        else:
            # CA transition
            assert cur == "C"
            s.append("C")
            s.extend(["A"] * (g - 1))
            cur = "A"
    assert len(s) == sum(gaps)
    # sanity: first char is A, second is C
    assert s[0] == "A" and s[1] == "C"
    return "".join(s)


def pair_counts_word(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def window_counts_for_word(s: str, m: int) -> tuple[list[int], list[int], list[int]]:
    h = len(s)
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


def variance_from_counts(counts: list[int], m: int) -> float:
    h = len(counts)
    mean = sum(counts) / (h * m)
    return sum((c / m - mean) ** 2 for c in counts) / h


def budget(h: int, L: int, c_B: float) -> float:
    return c_B * h**4 / L


def N_comb(h: int, L: int, m: int, r: int, V: float, c: dict) -> float:
    t = h // 2 - r
    eps = 4 * t / (3 * h * h)
    return c["ln8192"] * (2 * (3 * c["v2_comb"] / m + V) / (eps * eps) + 2 * (2 * c["R"] ** 2 + 1) / (3 * eps))


def H_sum(Lr: int, m: int) -> int:
    kmax = min(Lr, m - 1)
    s = 0
    for k in range(1, kmax + 1):
        s += (Lr - k + 1) * (m - k)
    return s


def check_A(c: dict) -> None:
    rho = c["rho"]
    assert abs(c["v2_comb"] - c["v2_aacc"]) < 1e-12
    assert abs(c["v2_comb"] - 1.1130441254945858) < 1e-10
    assert abs(c["v2_ac"] - rho * rho) < 1e-12
    assert c["L"] == 1000 and c["p"] == 2 and c["m"] == 998
    print("A OK")


def check_B(c: dict) -> None:
    # S_adj formula matches direct gap-sum for adjacent extreme, and is max over offsets.
    for h in [20, 24, 28, 32, 40]:
        w = h // 2
        for m in [6, 8, 10, h - 2]:
            if m <= 0 or m >= h:
                continue
            for r in range(1, min(w, 8) + 1):
                t = w - r
                if t < 1:
                    continue
                g1 = adjacent_gaps(h, r)
                Sg = S_from_gaps(g1, m)
                Sa = S_adj_formula(h, m, r)
                assert Sg == Sa, (h, m, r, Sg, Sa)
                # max over balanced extreme offsets
                Sstar = S_bal_star(h, m, r)
                assert Sg == Sstar, (h, m, r, Sg, Sstar)
                # direct word/window-count V_trans
                wword = word_from_gaps(g1)
                assert len(wword) == h
                pc = pair_counts_word(wword)
                assert pc["AA"] == t and pc["CC"] == t and pc["AC"] == r and pc["CA"] == r
                ac, ca, aacc = window_counts_for_word(wword, m)
                Vtrans = variance_from_counts(aacc, m)
                Vbal = V_from_S(h, m, r, Sa)
                assert abs(Vtrans - Vbal) < 1e-10, (h, m, r, Vtrans, Vbal)
                # also V_trans = V_ac+ca
                hcount = len(aacc)
                mean_trans = sum(ac[i] + ca[i] for i in range(hcount)) / (hcount * m)
                Vtrans2 = sum(((ac[i] + ca[i]) / m - mean_trans) ** 2 for i in range(hcount)) / hcount
                assert abs(Vtrans2 - Vbal) < 1e-10
    print("B OK")


def check_C(c: dict) -> None:
    L = c["L"]
    m = c["m"]
    h = 2_133_096
    w = h // 2
    B = budget(h, L, c["c_B"])

    # cross-check formula against direct gap sum at sampled small r (S_from_gaps is O(r^2))
    for r in [1, 2, 3, 10, 33, 136, 137, 499, 500, 1000]:
        g1 = adjacent_gaps(h, r)
        Sg = S_from_gaps(g1, m)
        Sa = S_adj_formula(h, m, r)
        assert Sg == Sa, (r, Sg, Sa)
        # S_union comparison
        Su = S_union(h, m, r)
        assert Sa <= Su
    # for large r, check formula consistency via O(m) identity and S_union bound
    for r in [500000, 1063635, 1063636, 1064972, 1064973, w - 2, w - 1]:
        Sa = S_adj_formula(h, m, r)
        Su = S_union(h, m, r)
        assert Sa <= Su
        # H term dominates when T>=m; verify T condition
        t = w - r
        T = t + 1
        if T >= m:
            # tail terms vanish
            Lr = 2 * r - 2
            assert Sa == H_sum(Lr, m), (r, Sa, H_sum(Lr, m))
        # sanity: nonnegative and monotone in the expected loose sense
        assert Sa >= 0

    # full scan
    last_pass = None
    first_fail = None
    max_ratio_pass = -1.0
    max_r = None
    for r in range(1, w):
        S = S_adj_formula(h, m, r)
        V = V_from_S(h, m, r, S)
        ratio = N_comb(h, L, m, r, V, c) / B
        if ratio <= 1.0:
            last_pass = r
            if ratio > max_ratio_pass:
                max_ratio_pass = ratio
                max_r = r
        else:
            if first_fail is None:
                first_fail = r

    assert last_pass == 1_064_972
    assert first_fail == 1_064_973
    assert max_r == 1_064_972
    assert abs(max_ratio_pass - 0.9995601004414018) < 1e-12

    # explicit boundary numbers
    r = 1_064_972
    S = S_adj_formula(h, m, r)
    V = V_from_S(h, m, r, S)
    ratio = N_comb(h, L, m, r, V, c) / B
    assert S == 1_059_487_363_830
    assert abs(V - 0.0013190578723042412) < 1e-15
    assert abs(ratio - 0.9995601004414018) < 1e-12

    r = 1_064_973
    S = S_adj_formula(h, m, r)
    V = V_from_S(h, m, r, S)
    ratio = N_comb(h, L, m, r, V, c) / B
    assert S == 1_059_488_358_836
    assert abs(V - 0.001318123038045682) < 1e-15
    assert abs(ratio - 1.0006292214523622) < 1e-12

    # context points
    # boundary78 V_union numbers
    Su_pass = S_union(h, m, 1_064_972)
    Vu_pass = V_from_S(h, m, 1_064_972, Su_pass)
    ratio_u_pass = N_comb(h, L, m, 1_064_972, Vu_pass, c) / B
    assert abs(Vu_pass - 0.0013195262047168699) < 1e-15
    assert abs(ratio_u_pass - 0.9996604516087018) < 1e-12
    Su_fail = S_union(h, m, 1_064_973)
    Vu_fail = V_from_S(h, m, 1_064_973, Su_fail)
    ratio_u_fail = N_comb(h, L, m, 1_064_973, Vu_fail, c) / B
    assert abs(Vu_fail - 0.0013185913704583108) < 1e-15
    assert abs(ratio_u_fail - 1.0007297000901698) < 1e-12

    # exact gives same threshold but tighter/explicit
    assert N_comb(h, L, m, 1_064_972, V_from_S(h, m, 1_064_972, S_adj_formula(h, m, 1_064_972)), c) / B <= 1.0
    assert N_comb(h, L, m, 1_064_973, V_from_S(h, m, 1_064_973, S_adj_formula(h, m, 1_064_973)), c) / B > 1.0

    # boundary78 singleton context (ratios from note)
    # singleton at r=1063635 passes, r=1063636 fails (boundary78)
    # we don't recompute singleton here, just keep context in note.
    print("C OK")


def direct_window_variance_trans(s: str, m: int) -> float:
    h = len(s)
    ss = s + s
    # prefix sums for AC+CA (transitions)
    pref = [0] * (2 * h + 1)
    for i in range(2 * h):
        q = ss[i] + ss[(i + 1) % (2 * h)]
        pref[i + 1] = pref[i] + (1 if q in ("AC", "CA") else 0)
    # compute variance
    mean = None
    # mean of counts
    total = 0
    for st in range(h):
        total += pref[st + m] - pref[st]
    mean = total / (h * m)
    var = 0.0
    for st in range(h):
        c = pref[st + m] - pref[st]
        d = c / m - mean
        var += d * d
    return var / h


def check_D(c: dict) -> None:
    L = c["L"]
    m = c["m"]
    h = 2_133_096
    w = h // 2
    B = budget(h, L, c["c_B"])
    r = 1_064_973
    t = w - r
    T = t + 1
    assert t == 1575
    assert T == 1576

    gaps = adjacent_gaps(h, r)
    assert len(gaps) == 2 * r
    assert gaps[0] == T and gaps[1] == T
    assert all(g == 1 for g in gaps[2:])
    assert sum(gaps) == h
    assert sum(gaps[0::2]) == w and sum(gaps[1::2]) == w

    # build witness word
    s = word_from_gaps(gaps)
    assert len(s) == h
    pc = pair_counts_word(s)
    assert pc == {"AA": t, "CC": t, "AC": r, "CA": r}

    # exact S/V from formula
    S = S_adj_formula(h, m, r)
    V = V_from_S(h, m, r, S)
    assert S == 1_059_488_358_836
    assert abs(V - 0.001318123038045682) < 1e-15

    # direct window-count variance on the actual witness string
    Vdirect = direct_window_variance_trans(s, m)
    assert abs(Vdirect - V) < 1e-9, (Vdirect, V)

    ratio = N_comb(h, L, m, r, V, c) / B
    assert abs(ratio - 1.0006292214523622) < 1e-12
    assert ratio > 1.0
    print("D OK")


def check_L() -> None:
    import os

    base = os.path.dirname(__file__)
    for name in [
        NOTE,
        "bal-pairmeter-boundary78-506.md",
        "bal-pairmeter-boundary76-506.md",
        "bal-pairmeter-boundary75-506.md",
        "bal-pairmeter-boundary74-506.md",
        "bal-pairmeter-boundary30-506.md",
        "bal-pairmeter-boundary31-506.md",
        "bal-pairmeter-boundary32-506.md",
        "bal-combined-pair-budget-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "verify_506_bal_pairmeter_boundary78.py",
        "verify_506_bal_pairmeter_boundary76.py",
    ]:
        assert os.path.exists(os.path.join(base, name)), name
    text = open(os.path.join(base, NOTE), encoding="utf-8").read()
    for marker in [
        "No closure claim",
        "BOUNDARY-79",
        "W_{1,066,548,1,064,973}",
        "1.0006292214523622",
        "0.9995601004414018",
    ]:
        assert marker in text, marker
    print("L OK")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    c = constants()
    if args.mutate:
        c["v2_comb"] = 1.2
    check_A(c)
    check_B(c)
    check_C(c)
    check_D(c)
    check_L()
    print("verify_506_bal_pairmeter_boundary79: OK")


if __name__ == "__main__":
    main()
