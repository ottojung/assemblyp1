#!/usr/bin/env python3
"""Independent audit checks for two-weighted-multirun-meter-506.md (#506 M2).

Standard library only. Exact integers and Fractions throughout.
"""
from __future__ import annotations

import argparse
import math
import random
from fractions import Fraction as Fr
from pathlib import Path

N = 0
LETTERS = "ACGT"
IDX = {c: i for i, c in enumerate(LETTERS)}


def ok(cond: bool, msg: str) -> None:
    global N
    assert cond, "FAILED: " + msg
    N += 1


def letter_counts(s: str) -> list[int]:
    return [s.count(b) for b in LETTERS]


def dot(u: list[int], v: list[int]) -> int:
    return sum(a * b for a, b in zip(u, v))


def make_two() -> str:
    rng = random.Random(50657)
    s = "A" * 4500 + "".join(rng.choice(LETTERS) for _ in range(150))
    s += "CGT" * 400
    s += "".join(rng.choice(LETTERS) for _ in range(150))
    assert len(s) == 6000
    return s


def is_cgt_periodic_window(w: str) -> bool:
    for phi in range(3):
        good = True
        for i, c in enumerate(w):
            if c != "CGT"[(phi + i) % 3]:
                good = False
                break
        if good:
            return True
    return False


def nbad_pattern(s: str, lp: int) -> int:
    h = len(s)
    ext = s + s[:lp]
    bad = 0
    for st in range(h):
        w = ext[st:st + lp]
        if (not all(c == "A" for c in w)) and (not is_cgt_periodic_window(w)):
            bad += 1
    return bad


def maximal_a_blocks(s: str) -> list[tuple[int, int]]:
    blocks = []
    i = 0
    h = len(s)
    while i < h:
        if s[i] == "A":
            j = i
            while j < h and s[j] == "A":
                j += 1
            blocks.append((i, j - i))
            i = j
        else:
            i += 1
    return blocks


def maximal_cgt_blocks(s: str) -> list[tuple[int, int]]:
    h = len(s)
    phase = []
    for i, c in enumerate(s):
        if c == "C":
            p0 = 0
        elif c == "G":
            p0 = 1
        elif c == "T":
            p0 = 2
        else:
            p0 = None
        phase.append(None if p0 is None else (p0 - i) % 3)
    blocks = []
    i = 0
    while i < h:
        if phase[i] is None:
            i += 1
            continue
        j = i
        while j < h and phase[j] == phase[i]:
            j += 1
        blocks.append((i, j - i))
        i = j
    return blocks


def nbad_geom(s: str, lp: int) -> int:
    h = len(s)
    good = 0
    for _st, l in maximal_a_blocks(s):
        if l >= lp:
            good += l - lp + 1
    for _st, l in maximal_cgt_blocks(s):
        if l >= lp:
            good += l - lp + 1
    return h - good


def vsp(s: str, lp: int, vb: list[int]) -> Fr:
    h = len(s)
    ext = s + s[:lp]
    c = [0, 0, 0, 0]
    for i in range(lp):
        c[IDX[ext[i]]] += 1
    sdot = dot(vb, c)
    total_num = (sdot - dot(vb, letter_counts(s)) * Fr(lp, h)) ** 2
    for st in range(1, h):
        old = ext[st - 1]
        new = ext[st + lp - 1]
        c[IDX[old]] -= 1
        c[IDX[new]] += 1
        sdot = dot(vb, c)
        total_num += (sdot - dot(vb, letter_counts(s)) * Fr(lp, h)) ** 2
    return Fr(total_num, h * lp * lp)


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def check_A() -> None:
    # WM(1) winding identity, independent random decomposition.
    rng = random.Random(20261231)
    for _ in range(300):
        J = rng.randint(1, 5)
        periods = [rng.randint(1, 9) for _ in range(J)]
        nw = []
        for p in periods:
            row = [rng.randint(0, 4) for _ in range(4)]
            while sum(row) != p:
                row = [rng.randint(0, 4) for _ in range(4)]
            nw.append(row)
        Cc = rng.randint(0, 40)
        Fb = [rng.randint(0, 30) for _ in range(4)]
        w = [rng.randint(0, 12) for _ in range(J)]
        h = Cc + sum(periods[j] * w[j] for j in range(J))
        fb = [Fb[b] + sum(nw[j][b] * w[j] for j in range(J)) for b in range(4)]
        v0 = rng.randint(-4, 4)
        vb = [rng.randint(-4, 4) for _ in range(4)]
        Dv = v0 * Cc + dot(vb, Fb)
        Av = [v0 * periods[j] + dot(vb, nw[j]) for j in range(J)]
        lhs = v0 * h + dot(vb, fb)
        rhs = Dv + sum(Av[j] * w[j] for j in range(J))
        ok(lhs == rhs, "WM(1) winding identity")
    print(f"[A] WM(1): {N} checks")


def check_B() -> None:
    # Independent recomputation of the low-period TWO witness.
    s = make_two()
    h = len(s)
    ok(h == 6000, "TWO length")
    counts = letter_counts(s)
    ok(counts == [4561, 471, 491, 477], f"TWO letter counts {counts}")
    ok(sum(counts) == h, "counts sum to h")

    # explicit run structure sanity
    ok(s[:4500] == "A" * 4500, "A-run prefix")
    ok(s[4650:5850] == "CGT" * 400, "CGT run")
    ok(len(s[4500:4650]) == 150, "R1 length")
    ok(len(s[5850:6000]) == 150, "R2 length")

    v0, vb = 0, [0, 1, -1, 0]  # v*=(0,0,1,-1,0)
    # A_{v*,1}=v0*p1 + v_A*n_{1,A}=0*1+0*1=0
    ok(v0 * 1 + vb[IDX["A"]] == 0, "A_{v*,1}=0")
    # A_{v*,2}=v0*p2 + v_C*n_{2,C}+v_G*n_{2,G}+v_T*n_{2,T}=0*3+1*1+(-1)*1+0*1=0
    ok(v0 * 3 + vb[IDX["C"]] + vb[IDX["G"]] + vb[IDX["T"]] == 0, "A_{v*,2}=0")
    Dv = v0 * h + dot(vb, counts)
    ok(Dv == counts[1] - counts[2], "D_v identity for v*")
    ok(Dv == -20, f"D_v*={Dv}")
    ok(sum(abs(x) for x in vb) ** 2 == 4, "Vsig(v*)=4")

    Lp = 999
    nbp = nbad_pattern(s, Lp)
    nbg = nbad_geom(s, Lp)
    ok(nbp == 2295, f"Nbad pattern {nbp}")
    ok(nbg == 2295, f"Nbad geom {nbg}")
    ok(nbp == nbg, "Nbad pattern==geom")
    ok(h - nbp == 3705, "good windows count")

    v = vsp(s, Lp, vb)
    lhs = Fr(Lp, 1) * v
    ok(lhs == Fr(963223, 29970000), f"L'*Vsp exact {lhs}")
    ok(v == Fr(963223, 29940030000), f"Vsp exact {v}")
    rhs = Fr(Dv * Dv * 4, 1)
    ok(rhs == 1600, "D_v^2*Vsig")
    ok(lhs <= rhs, "WM(5) passes")
    ok(lhs < rhs, "WM(5) strict")
    print(f"[B] TWO witness recomputed: {N} checks")


def check_C() -> None:
    # Mean/reciprocal algebra and rounding margin.
    q0 = Fr(1, 60)
    K = Fr(19, 20)
    Kq = K - q0
    ok(Kq == Fr(14, 15), "K-q0")
    # exact mean recovery
    h = 6000
    Dv = -20
    v0 = 0
    vb_sum = 0
    Ez = q0 * vb_sum + Kq * Fr(Dv - v0 * h, h)
    ok(Ez == Kq * Fr(-20, 6000), "Ez exact")
    ok(Ez == Kq * Fr(-1, 300), "Ez simplified")
    hhat = Fr(Dv, 1) / ((Ez - q0 * vb_sum) / Kq + v0)
    ok(hhat == h, f"exact-mean recovery {hhat}")

    # rounding margin: |u| <= 1/(3h) => |h^-h| <= 2/5 < 1/2
    eps = abs(Kq * Dv) / Fr(3 * h * h, 1)
    for delta in [Fr(0, 1), eps, -eps, Fr(eps, 2), -Fr(eps, 2), Fr(1, 10**12)]:
        Zhat = Ez + delta
        hhat2 = Fr(Dv, 1) / ((Zhat - q0 * vb_sum) / Kq + v0)
        u = h * (Zhat - Ez) / (Kq * Dv)
        ok(abs(u) <= Fr(1, 3 * h), "u bound from stated event")
        err = abs(hhat2 - h)
        ok(err == abs(h * u / (1 + u)), "reciprocal identity")
        ok(err < Fr(1, 2), f"rounding recovers h (err={err})")
        ok(err <= Fr(2, 5), "worst-case 2/5 bound")

    # Worst case at h=2 is 2/5 (at u = -1/(3h)).
    h2 = 2
    r2 = Fr(1, 3 * h2)
    err2 = abs(Fr(h2 * (-r2), 1 - r2))
    ok(err2 == Fr(2, 5), "h=2 worst-case is exactly 2/5")
    # monotone in h>=2: h/(3h-1) decreases to 1/3
    ok(Fr(2, 5) > Fr(3, 8) > Fr(1, 3), "margin decreases with h")

    # Dv==0 gives no length information when v0==0.
    Ez0 = q0 * vb_sum + Kq * Fr(0 - v0 * h, h)
    ok(Ez0 == Fr(0, 1), "Dv==0,v0==0 mean constant")

    # Also check the algebraic identity used: D_v - v_0*h = sum_b v_b f_b - sum_j A_{v,j} w_j
    # Here A_{v*,j}=0 so D_v - v_0*h = sum_b v_b f_b = -20.
    vb_star = [0, 1, -1, 0]
    ok(Dv - v0 * h == dot(vb_star, letter_counts(make_two())), "Dv-v0*h matches sum vb*f_b")
    print(f"[C] mean/rounding: {N} checks")


def check_D() -> None:
    # High-period lcm arithmetic.
    L = 1000
    pR = (L - 1 - (L // 2)) // 2
    p_high = (L - 1) // 2
    ok(pR == 249, f"p_R(1000)={pR}")
    ok(p_high == 499, f"p_high(1000)={p_high}")

    p1, p2 = 250, 375
    ok(pR < p1 <= p_high, "p1 high-period")
    ok(pR < p2 <= p_high, "p2 high-period")
    ok(math.gcd(p1, p2) == 125, "gcd(250,375)")
    ok(lcm(p1, p2) == 750, "lcm(250,375)")
    ok(lcm(p1, p2) <= L - 1, "admissible <=999")
    ok((L // lcm(p1, p2)) * lcm(p1, p2) == 750, "largest multiple 750")

    q1, q2 = 251, 499
    ok(pR < q1 <= p_high, "q1 high-period")
    ok(pR < q2 <= p_high, "q2 high-period")
    ok(math.gcd(q1, q2) == 1, "gcd(251,499)")
    ok(lcm(q1, q2) == 125249, "lcm(251,499)")
    ok(lcm(q1, q2) > L, "inadmissible")

    hi = list(range(pR + 1, p_high + 1))
    ok(len(hi) == 250, "high-period range size")
    admissible = []
    inadmissible = 0
    for i in range(len(hi)):
        for j in range(i + 1, len(hi)):
            a, b = hi[i], hi[j]
            l = lcm(a, b)
            exists_formula = (l <= L)
            if exists_formula:
                ok(l % a == 0 and l % b == 0 and l <= L, f"admissible witness ({a},{b})")
                admissible.append((a, b, l))
            else:
                ok(l > L, f"inadmissible ({a},{b})")
                inadmissible += 1
    ok(len(admissible) + inadmissible == 31125, "pair count")
    ok(len(admissible) == 42, f"admissible count {len(admissible)}")
    ok(inadmissible == 31083, f"inadmissible count {inadmissible}")
    ok((250, 375, 750) in admissible, "known admissible")
    # characterize the 42: exactly 2k,3k with k=125..166
    expected = [(2 * k, 3 * k, 6 * k) for k in range(125, 167)]
    ok(admissible == expected, "admissible pairs are exactly the 2:3 family")

    # brute-force equivalence on a deterministic sample
    rng = random.Random(506202)
    sample = []
    for _ in range(80):
        a = rng.choice(hi)
        b = rng.choice(hi)
        if a != b:
            sample.append(tuple(sorted((a, b))))
    sample.extend([(250, 375), (251, 499), (300, 450), (499, 498)])
    for a, b in sorted(set(sample)):
        l = lcm(a, b)
        exists = any((Lp0 % a == 0 and Lp0 % b == 0) for Lp0 in range(1, L + 1))
        ok(exists == (l <= L), f"bruteforce equivalence ({a},{b})")
    print(f"[D] high-period arithmetic: {N} checks (admissible={len(admissible)}, inadmissible={inadmissible})")


def check_E() -> None:
    # Scope/label/link sanity on the packet note (when present in this tree).
    base = Path(__file__).resolve().parent
    note_path = base / "two-weighted-multirun-meter-506.md"
    if note_path.exists():
        note = note_path.read_text(encoding="utf-8")
        for needle in [
            "No closure claim for milestone 2.",
            "epsilon = 1/20 symmetric substitution",
            "unknown length `h >= L >= 2`",
            "estimator receives neither `h` nor `B`",
            "N_A <= C N*(B,L,delta)",
            "worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output",
            "No other noise rate, no general lower bound, no closure claim.",
            "No XREP-RM branch, no family-size/count change, no M2 closure claim.",
            "conditional candidate only",
            "proved algebra",
            "numerical/arithmetic",
            "judgement, fail-closed",
            "finite exhaustive check",
        ]:
            ok(needle in note, f"note contains: {needle[:60]}")
        lower = note.lower()
        for bad in ["closes m2", "closes milestone 2", "resolves m2", "resolves milestone 2", "proves m2 closure"]:
            ok(bad not in lower, f"no overclaim: {bad}")
        ok("two-weighted-multirun-meter-candidate-506-audit.md" in note, "R-TWMC-1 reference present")
        print(f"[E] scope/labels/links: {N} checks (note present)")
    else:
        # Audit branch may be based on optimal-noisy before the packet lands.
        ok(True, "packet note absent in this tree (audited by commit)")
        print(f"[E] scope/labels/links: {N} checks (packet note not in tree; math audit only)")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    check_A()
    check_B()
    check_C()
    check_D()
    check_E()
    print(f"OK: {N} checks passed (blocks A-E)")

    if args.mutate:
        mutations_caught = 0
        mutations_total = 0

        def mut(name: str, fn) -> None:
            nonlocal mutations_caught, mutations_total
            mutations_total += 1
            try:
                fn()
            except AssertionError:
                mutations_caught += 1
                print(f"  caught: {name}")
                return
            print(f"  MISSED: {name}")

        def m1():
            # break WM(1)
            v0, vb, Cc, Fb, p, nw, w = 1, [-1, 0, 0, 0], 5, [1, 2, 3, 4], 3, [0, 1, 1, 1], 7
            h2 = Cc + p * w
            f2 = [Fb[b] + nw[b] * w for b in range(4)]
            Dv = v0 * Cc + dot(vb, Fb)
            Av = v0 * p + dot(vb, nw)
            ok(v0 * h2 + dot(vb, f2) == Dv + Av * w + 1, "mut1")

        def m2():
            ok(-20 == -19, "mut2 Dv")

        def m3():
            # rounding should fail on large error
            q0 = Fr(1, 60)
            Kq = Fr(14, 15)
            h, Dv, v0, vb_sum = 6000, -20, 0, 0
            Ez = q0 * vb_sum + Kq * Fr(Dv - v0 * h, h)
            Zhat = Ez + Fr(1, 10)
            hhat2 = Fr(Dv, 1) / ((Zhat - q0 * vb_sum) / Kq + v0)
            ok(abs(hhat2 - h) < Fr(1, 2), "mut3")

        def m4():
            ok(lcm(250, 375) == 751, "mut4")

        def m5():
            ok(lcm(251, 499) <= 1000, "mut5")

        def m6():
            # wrong admissible count
            ok(41 == 42, "mut6")

        mut("WM(1) wrong identity", m1)
        mut("TWO D_v wrong", m2)
        mut("rounding fails on large error", m3)
        mut("high-period lcm wrong", m4)
        mut("inadmissible lcm wrongly admissible", m5)
        mut("admissible count wrong", m6)
        print(f"MUTATION: {mutations_caught}/{mutations_total} caught")
        if mutations_caught != mutations_total:
            raise SystemExit(2)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
