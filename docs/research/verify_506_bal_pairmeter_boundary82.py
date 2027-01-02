#!/usr/bin/env python3
"""Verifier for bal-pairmeter-boundary82-506.md (stdlib only)."""

from __future__ import annotations

import math
from pathlib import Path

NOTE = "bal-pairmeter-boundary82-506.md"

K_CH = 59 / 56
Q0 = -1 / 56
PMATCH = 19 / 20
PERR = 1 / 60
ALPH = "ACGT"


def M(out: str, x: str) -> float:
    return K_CH if out == x else Q0


def chan(y: str, x: str) -> float:
    return PMATCH if y == x else PERR


def v2_for_set(Qpairs: list[str]) -> float:
    worst = -1.0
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
    return worst


def word_W(h: int, r: int) -> str:
    w = h // 2
    t = w - r
    T = t + 1
    gaps = [1] * (2 * r)
    gaps[0] = T
    gaps[1] = T
    s: list[str] = []
    for i, g in enumerate(gaps):
        if i % 2 == 0:
            s.append("A")
            s.extend(["C"] * (g - 1))
        else:
            s.append("C")
            s.extend(["A"] * (g - 1))
    out = "".join(s)
    assert len(out) == h
    return out


def word_uniform(h: int, r: int) -> str:
    # balanced A/C word with r AC/CA transitions placed uniformly by block lengths
    # build from gap vector with all gaps as equal as possible
    w = h // 2
    t = w - r
    # 2r gaps summing to 2w, t gaps get +1
    gaps = [1] * (2 * r)
    for i in range(t):
        gaps[i] += 1
    # interleave as A-run, C-run alternating
    s: list[str] = []
    for i, g in enumerate(gaps):
        if i % 2 == 0:
            s.append("A")
            s.extend(["C"] * (g - 1))
        else:
            s.append("C")
            s.extend(["A"] * (g - 1))
    out = "".join(s)
    assert len(out) == h
    return out


def word_from_gaps(gaps: list[int]) -> str:
    # gaps alternate A-run, C-run starting with A
    s: list[str] = []
    for i, g in enumerate(gaps):
        assert g >= 1
        if i % 2 == 0:
            s.append("A")
            s.extend(["C"] * (g - 1))
        else:
            s.append("C")
            s.extend(["A"] * (g - 1))
    return "".join(s)


def pair_counts(s: str) -> dict[str, int]:
    h = len(s)
    cnt = {"AA": 0, "AC": 0, "CA": 0, "CC": 0}
    for i in range(h):
        cnt[s[i] + s[(i + 1) % h]] += 1
    return cnt


def letter_counts(s: str) -> dict[str, int]:
    return {"A": s.count("A"), "C": s.count("C"), "G": s.count("G"), "T": s.count("T")}


def window_pair_count(s: str, m: int, Q: set[str]) -> list[int]:
    h = len(s)
    ss = s + s + s[:1]
    pref = [0] * (2 * h + 1)
    for i in range(2 * h):
        q = ss[i] + ss[i + 1]
        pref[i + 1] = pref[i] + (1 if q in Q else 0)
    return [pref[start + m] - pref[start] for start in range(h)]


def window_letter_count(s: str, m: int, letter: str, shift: int = 0) -> list[int]:
    # count positions j in [start+shift, start+shift+m-1] where s_j == letter
    h = len(s)
    ss = s + s
    pref = [0] * (3 * h + 2)
    for i in range(3 * h + 1):
        pref[i + 1] = pref[i] + (1 if ss[i % h] == letter else 0)
    # use ss index directly
    out = []
    for start in range(h):
        a = start + shift
        out.append(pref[a + m] - pref[a])
    return out


def delta_of(Q: set[str], pc: dict[str, int], p: int, h: int) -> int:
    # delta_q = p*f_q - n_q*h, n_q = number of phase occurrences in P=AC
    # P=AC has phase pairs: AC at phase 0, CA at phase 1
    n = 0
    for q in Q:
        if q == "AC":
            n += 1
        elif q == "CA":
            n += 1
        # AA,CC not in AC^inf
    fQ = sum(pc[q] for q in Q)
    return p * fQ - n * h


def check_A() -> dict:
    c = {
        "rho": 3307 / 3136,
        "R": 59 / 56,
        "c_B": 1 / 52500,
        "ln8192": math.log(8192),
        "L": 1000,
        "p": 2,
        "m": 998,
        "h": 2_133_096,
        "w": 1_066_548,
        "r": 1_064_973,
        "t": 1575,
    }
    assert c["h"] == 2 * c["w"]
    assert c["t"] == c["w"] - c["r"]
    assert c["m"] == c["p"] * ((c["L"] - 1) // c["p"])
    print("A OK")
    return c


def check_B(c: dict) -> None:
    # algebraic/whole-word identities on representative BAL words
    for h, r in [(c["h"], c["r"]), (c["h"], 1_064_972), (c["h"], 33), (100, 40), (100, 1)]:
        w = h // 2
        t = w - r
        W = word_W(h, r) if r > 0 else ("AC" * (h // 2))
        pc = pair_counts(W)
        lc = letter_counts(W)
        assert lc["A"] == w and lc["C"] == w
        assert pc["AA"] == t
        assert pc["CC"] == t
        assert pc["AC"] == r
        assert pc["CA"] == r
        # mixed start/end identities
        assert pc["AA"] + pc["AC"] == lc["A"]
        assert pc["CA"] + pc["CC"] == lc["C"]
        assert pc["AA"] + pc["CA"] == lc["A"]  # end-A (each A except boundary counted as end)
        assert pc["AC"] + pc["CC"] == lc["C"]
        # deltas
        p = 2
        assert delta_of({"AA", "AC"}, pc, p, h) == p * w - 1 * h
        assert delta_of({"CA", "CC"}, pc, p, h) == p * w - 1 * h
        assert delta_of({"AA", "CA"}, pc, p, h) == p * w - 1 * h
        assert delta_of({"AC", "CC"}, pc, p, h) == p * w - 1 * h
        assert p * w - 1 * h == 0
    print("B OK")


def window_letter_count_prefix(s: str, m: int, letter: str, shift: int = 0) -> list[int]:
    h = len(s)
    ss = s + s + s[: max(1, shift)]
    # need indices up to h-1 + shift + m
    need = h + shift + m
    if len(ss) < need:
        ss = s * ((need // h) + 2)
    pref = [0] * (need + 1)
    for i in range(need):
        pref[i + 1] = pref[i] + (1 if ss[i] == letter else 0)
    return [pref[start + shift + m] - pref[start + shift] for start in range(h)]


def check_C(c: dict) -> None:
    # window-count identity on explicit witness and another word
    for h, r, m in [(c["h"], c["r"], c["m"]), (c["h"], 1_064_972, c["m"]), (200, 80, 98)]:
        W = word_W(h, r)
        a_windows = window_letter_count_prefix(W, m, "A", shift=0)
        c_windows = window_letter_count_prefix(W, m, "C", shift=0)
        a_shift = window_letter_count_prefix(W, m, "A", shift=1)
        c_shift = window_letter_count_prefix(W, m, "C", shift=1)

        startA = window_pair_count(W, m, {"AA", "AC"})
        startC = window_pair_count(W, m, {"CA", "CC"})
        endA = window_pair_count(W, m, {"AA", "CA"})
        endC = window_pair_count(W, m, {"AC", "CC"})

        assert startA == a_windows
        assert startC == c_windows
        assert endA == a_shift
        assert endC == c_shift
    print("C OK")


def check_D() -> None:
    # small exhaustive balanced A/C gap-vector family
    # enumerate all compositions of w into r positive integers for small cases
    # (as gap vectors, alternating A/C runs) - this gives all balanced A/C words up to rotation/label.
    def compositions(total: int, parts: int):
        if parts == 1:
            yield [total]
            return
        for first in range(1, total - (parts - 1) + 1):
            for rest in compositions(total - first, parts - 1):
                yield [first] + rest

    cases = [(6, 2), (6, 3), (7, 2), (8, 3)]
    for w, r in cases:
        h = 2 * w
        p = 2
        m = 4 if h >= 6 else 2
        m = min(m, h - 1)
        # use m even-ish; just need a valid window
        m = 2 * ((m) // 2)
        if m < 2:
            m = 2
        for gapsA in compositions(w, r):
            for gapsC in compositions(w, r):
                gaps = []
                for i in range(r):
                    gaps.append(gapsA[i])
                    gaps.append(gapsC[i])
                s = word_from_gaps(gaps)
                assert len(s) == h
                pc = pair_counts(s)
                lc = letter_counts(s)
                assert lc["A"] == w and lc["C"] == w
                assert pc["AA"] + pc["AC"] == w
                assert pc["CA"] + pc["CC"] == w
                assert pc["AA"] + pc["CA"] == w
                assert pc["AC"] + pc["CC"] == w
                for Q in [{"AA", "AC"}, {"CA", "CC"}, {"AA", "CA"}, {"AC", "CC"}]:
                    assert delta_of(Q, pc, p, h) == 0
                # window identity
                a_windows = [sum(1 for j in range(start, start + m) if (s + s)[j] == "A") for start in range(h)]
                assert window_pair_count(s, m, {"AA", "AC"}) == a_windows
    print("D OK")


def check_E(c: dict) -> None:
    # fail-closed as r-meter: f_Q constant across different r (same h), mean constant
    h, p = c["h"], c["p"]
    for r in [1, 33, 1000, 1_064_972, 1_064_973, c["w"] - 1]:
        t = c["w"] - r
        W = word_W(h, r)
        pc = pair_counts(W)
        for Q in [{"AA", "AC"}, {"CA", "CC"}, {"AA", "CA"}, {"AC", "CC"}]:
            fQ = sum(pc[q] for q in Q)
            assert fQ == c["w"]  # constant = h/2
            assert delta_of(Q, pc, p, h) == 0
            # mean of window statistic is fQ/h = 1/2 regardless of r
            mean = fQ / h
            assert abs(mean - 0.5) < 1e-15
    # delta-precision is undefined (eps=0)
    for Q in [{"AA", "AC"}, {"CA", "CC"}, {"AA", "CA"}, {"AC", "CC"}]:
        # delta is 0 so eps_D = |delta|/(3*h^2) == 0
        delta = 0
        eps_D = abs(delta) / (3 * c["h"] * c["h"])
        assert eps_D == 0.0
    # route-A precision is nonzero but targets the r-independent constant 1/2
    eps_A = c["w"] / (3 * c["h"] * c["h"])  # f_Q=h/2
    assert eps_A > 0
    # but it gives no information about r: two different r values same fQ
    W1 = word_W(h, 1_064_973)
    W2 = word_W(h, 33)
    assert sum(pair_counts(W1)[q] for q in {"AA", "AC"}) == sum(pair_counts(W2)[q] for q in {"AA", "AC"})
    print("E OK")


def check_L() -> None:
    base = Path(__file__).resolve().parent
    text = (base / NOTE).read_text(encoding="utf-8")
    for needle in [
        "bal-pairmeter-boundary81-506.md",
        "bal-pairmeter-boundary80-506.md",
        "bal-meter-506.md",
        "joint-input-linear-goal-506.md",
        "No closure claim",
        "verify_506_bal_pairmeter_boundary82.py",
    ]:
        assert needle in text, needle
    print("L OK")


def main() -> None:
    c = check_A()
    check_B(c)
    check_C(c)
    check_D()
    check_E(c)
    check_L()
    print("boundary82 verifier: OK")


if __name__ == "__main__":
    main()
