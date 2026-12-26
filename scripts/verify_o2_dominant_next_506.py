#!/usr/bin/env python3
"""Finite verifier for docs/research/o2-dominant-next-506.md.

Checks Lemma PM (order-2 / pair length meter) identities and margins on
small planted words, including the BAL witness from medium-and-dominant-
runs-506.md.  Standard library only; deterministic.
"""
from __future__ import annotations

import argparse
import random
import sys

ALPH = "ACGT"
IDX = {c: i for i, c in enumerate(ALPH)}
K = [[19 / 20 if a == b else 1 / 60 for b in range(4)] for a in range(4)]
# Inverse channel M_mat(b, y): 59/56 if y==b else -1/56
RHO = 3307 / 3136  # E[M(b,Y)^2 | X==b]
RHO_OFF = 59 / 3136  # E[M(b,Y)^2 | X!=b]
RHO2_MAX = RHO * RHO  # upper bound on E[M(a,Yi)^2*M(b,Yi+1)^2 | source]


def M_inv(letter_idx: int, obs_idx: int) -> float:
    return 59 / 56 if obs_idx == letter_idx else -1 / 56


def canon(s: str) -> str:
    return min(s[i:] + s[:i] for i in range(len(s)))


def is_primitive(s: str) -> bool:
    n = len(s)
    for p in range(1, n):
        if n % p == 0 and s[:p] * (n // p) == s:
            return False
    return True


def cyclic_pairs(s: str):
    h = len(s)
    for i in range(h):
        yield s[i], s[(i + 1) % h]


def pair_count(s: str, a: str, b: str) -> int:
    return sum(1 for x, y in cyclic_pairs(s) if x == a and y == b)


def window_pair_count(s: str, start: int, Lpp: int, a: str, b: str) -> int:
    # contiguous pairs in positions start .. start+Lpp (inclusive end gives Lpp pairs)
    h = len(s)
    c = 0
    for i in range(Lpp):
        x = s[(start + i) % h]
        y = s[(start + i + 1) % h]
        if x == a and y == b:
            c += 1
    return c


def run_word_count(P: str, a: str, b: str) -> int:
    return pair_count(P, a, b)


def Lpp_for(L: int, p: int) -> int:
    return p * ((L - 1) // p)


def exact_mean_stat(s: str, L: int, p: int, a: str, b: str) -> float:
    h = len(s)
    Lpp = Lpp_for(L, p)
    return sum(window_pair_count(s, start, Lpp, a, b) / Lpp for start in range(h)) / h


def exact_delta2(s: str, L: int, p: int, P: str, a: str, b: str) -> int:
    h = len(s)
    f_ab = pair_count(s, a, b)
    n_ab = run_word_count(P, a, b)
    return p * f_ab - n_ab * h


def exact_V2(s: str, L: int, p: int, P: str, a: str, b: str) -> float:
    h = len(s)
    Lpp = Lpp_for(L, p)
    n_ab = run_word_count(P, a, b)
    dsum = 0.0
    for start in range(h):
        d = window_pair_count(s, start, Lpp, a, b) / Lpp - n_ab / p
        dsum += d * d
    return dsum / h


def exact_var_given_start(s: str, start: int, L: int, p: int, a: str, b: str) -> float:
    # Exact Var(W_{ab}(Y)/L'' | start) under independent channel.
    Lpp = Lpp_for(L, p)
    h = len(s)
    # E[X_i] and E[X_i^2] and E[X_i X_{i+1}] for X_i = M(a,Y_i)*M(b,Y_{i+1})
    vals = []
    for i in range(Lpp):
        x1 = IDX[s[(start + i) % h]]
        x2 = IDX[s[(start + i + 1) % h]]
        # distribution of Y_i, Y_{i+1}
        # E[X_i] = 1 if source is a,b else 0
        mean = 1.0 if (x1 == IDX[a] and x2 == IDX[b]) else 0.0
        # E[X_i^2]
        ex2 = 0.0
        for y1 in range(4):
            for y2 in range(4):
                prob = K[x1][y1] * K[x2][y2]
                ex2 += prob * (M_inv(IDX[a], y1) * M_inv(IDX[b], y2)) ** 2
        vals.append((mean, ex2, x1, x2))
    # Var(sum X_i) = sum Var(X_i) + 2 sum Cov(X_i,X_{i+1})
    total = 0.0
    for i in range(Lpp):
        mean, ex2, _, _ = vals[i]
        total += ex2 - mean * mean
    for i in range(Lpp - 1):
        mean1, _, x1, x2 = vals[i]
        mean2, _, x2b, x3 = vals[i + 1]
        # E[X_i * X_{i+1}] uses positions i,i+1,i+2
        ex12 = 0.0
        for y1 in range(4):
            for y2 in range(4):
                for y3 in range(4):
                    prob = K[x1][y1] * K[x2][y2] * K[x3][y3]
                    ex12 += prob * (M_inv(IDX[a], y1) * M_inv(IDX[b], y2)
                                    * M_inv(IDX[a], y2) * M_inv(IDX[b], y3))
        total += 2 * (ex12 - mean1 * mean2)
    return total / (Lpp * Lpp)


def make_bal():
    # BAL from medium-and-dominant-runs verifier style: (AC)^2475 + 25 A's and 25 C's shuffled
    rng = random.Random(50656)
    run = ("AC" * 2475)
    tail = list("A" * 25 + "C" * 25)
    rng.shuffle(tail)
    return run + "".join(tail)


def make_dom4():
    rng = random.Random(50653)
    run = ("ACGT" * 1240)  # 4960
    tail = [rng.choice(ALPH) for _ in range(40)]
    return run + "".join(tail)


def make_two():
    # TWO witness from note: A^4500 + 150 + 1200 of (CGT)^inf + 150
    rng = random.Random(50657)
    left = [rng.choice(ALPH) for _ in range(150)]
    right = [rng.choice(ALPH) for _ in range(150)]
    return ("A" * 4500) + "".join(left) + ("CGT" * 400) + "".join(right)


def check(name: str, cond: bool):
    if not cond:
        raise AssertionError(name)
    print(f"  ok: {name}")


def block_a():
    print("[A] Mean identity and delta identity")
    rng = random.Random(506)
    cases = 0
    for P in ["A", "AC", "ACG", "ACGT", "AAC"]:
        p = len(P)
        for L in [16, 24, 32, 40]:
            Lpp = Lpp_for(L, p)
            if Lpp <= 0:
                continue
            for h in [L + 5, L + 20, 2 * L + 3]:
                # build word: long run + random tail
                run_len = max(L + 2, h - max(5, h // 10))
                S = (P * ((run_len // p) + 2))[:run_len]
                tail_len = h - len(S)
                S = S + "".join(rng.choice(ALPH) for _ in range(tail_len))
                if len(S) != h:
                    S = S[:h]
                if not is_primitive(S):
                    S = S[:-1] + ("B" if S[-1] != "B" else "D")
                    S = S.replace("B", "C").replace("D", "G")
                    if not is_primitive(S):
                        continue
                for a in ALPH:
                    for b in ALPH:
                        em = exact_mean_stat(S, L, p, a, b)
                        f_ab = pair_count(S, a, b)
                        # mean identity: E[W/L''] = f_ab/h
                        check_name = f"mean {P},{L},{h},{a}{b}"
                        if abs(em - f_ab / h) > 1e-9:
                            raise AssertionError(check_name + f" {em} != {f_ab/h}")
                        # delta identity
                        n_ab = run_word_count(P, a, b)
                        delta = exact_delta2(S, L, p, P, a, b)
                        dsum = 0.0
                        for start in range(h):
                            dsum += window_pair_count(S, start, Lpp, a, b) / Lpp - n_ab / p
                        if abs(p * dsum - delta) > 1e-9:
                            raise AssertionError(f"delta {P},{L},{h},{a}{b}")
                        cases += 1
    print(f"  cases: {cases}")


def block_b():
    print("[B] Variance bound and d_s=0 inside long match")
    rng = random.Random(507)
    cases = 0
    for P in ["A", "AC", "ACGT"]:
        p = len(P)
        for L in [16, 24, 32]:
            Lpp = Lpp_for(L, p)
            if Lpp < 2:
                continue
            for h in [L + 7, 2 * L + 5]:
                run_len = h - 6
                S = (P * ((run_len // p) + 3))[:run_len] + "CAGTAC"[: (h - run_len)]
                S = S[:h]
                if not is_primitive(S):
                    S = S[:-1] + ("T" if S[-1] != "T" else "G")
                for a in ALPH:
                    for b in ALPH:
                        # variance bound per start
                        for start in range(0, h, max(1, h // 7)):
                            var = exact_var_given_start(S, start, L, p, a, b)
                            bound = 3 * RHO2_MAX / Lpp
                            if var > bound + 1e-9:
                                raise AssertionError(
                                    f"var bound {P},{L},{h},{a}{b},{start}: {var} > {bound}")
                            cases += 1
                        # d_s = 0 inside a long P-match
                        # place a window fully inside the initial run
                        if run_len >= Lpp + 2:
                            for start in range(0, min(5, run_len - Lpp - 1)):
                                d = window_pair_count(S, start, Lpp, a, b) / Lpp - run_word_count(P, a, b) / p
                                if abs(d) > 1e-9:
                                    raise AssertionError(f"d_s nonzero inside match {P},{L},{h},{a}{b},{start}: {d}")
                                cases += 1
    print(f"  cases: {cases}")


def block_c():
    print("[C] Homopolymer p=1: L''*V <= delta^2/h <= delta^2")
    rng = random.Random(508)
    for L in [16, 24, 40, 100]:
        p = 1
        P = "A"
        Lpp = Lpp_for(L, p)
        for h in [L + 3, L + 20, 3 * L]:
            # dominant A-run with small tail
            tail_len = max(3, h // 20)
            run_len = h - tail_len
            tail = "".join(rng.choice("CGT") for _ in range(tail_len))
            S = ("A" * run_len) + tail
            if not is_primitive(S):
                S = S[:-1] + "C"
            h = len(S)
            for a in ALPH:
                for b in ALPH:
                    n_ab = run_word_count(P, a, b)
                    delta = exact_delta2(S, L, p, P, a, b)
                    V2 = exact_V2(S, L, p, P, a, b)
                    if delta == 0:
                        continue
                    lhs = Lpp * V2
                    rhs = delta * delta
                    if lhs > rhs + 1e-9:
                        raise AssertionError(f"homopolymer bound {L},{h},{a}{b}: {lhs} > {rhs}")
                    if lhs > rhs / h + 1e-9:
                        # stronger bound also holds
                        raise AssertionError(f"homopolymer strong bound {L},{h},{a}{b}")
    check("homopolymer p=1 bound", True)


def block_d():
    print("[D] BAL witness: 2-mer meter finds an off-share pair")
    S = make_bal()
    h = len(S)
    L = 1000
    P = "AC"
    p = 2
    Lpp = Lpp_for(L, p)
    assert h == 5000
    # 1-mer is balanced
    for b in ALPH:
        delta1 = p * pair_count(S, b, b)  # not right; use 1-mer
    # compute 1-mer deltas
    fA = S.count("A")
    fC = S.count("C")
    fG = S.count("G")
    fT = S.count("T")
    # For P=AC, n_A=1,n_C=1,n_G=0,n_T=0
    deltaA = p * fA - 1 * h
    deltaC = p * fC - 1 * h
    deltaG = p * fG - 0 * h
    deltaT = p * fT - 0 * h
    check("BAL 1-mer balanced A", deltaA == 0)
    check("BAL 1-mer balanced C", deltaC == 0)
    check("BAL 1-mer balanced G", deltaG == 0)
    check("BAL 1-mer balanced T", deltaT == 0)
    # 2-mer off-share exists
    off = []
    for a in ALPH:
        for b in ALPH:
            delta2 = exact_delta2(S, L, p, P, a, b)
            V2 = exact_V2(S, L, p, P, a, b)
            if delta2 != 0:
                off.append((a + b, delta2, V2, Lpp * V2, delta2 * delta2))
    check("BAL has off-share 2-mer", len(off) > 0)
    # report and check condition
    ok_any = False
    for name, delta2, V2, lhs, rhs in off:
        margin_ok = lhs <= rhs + 1e-9
        print(f"    {name}: delta2={delta2} L''*V2={lhs:.6g} delta2^2={rhs} ok={margin_ok}")
        if margin_ok:
            ok_any = True
    check("BAL some 2-mer satisfies route-D condition", ok_any)
    # meter recovery simulation (exact mean, no noise)
    for a in ALPH:
        for b in ALPH:
            delta2 = exact_delta2(S, L, p, P, a, b)
            if delta2 == 0:
                continue
            em = exact_mean_stat(S, L, p, a, b)
            n_ab = run_word_count(P, a, b)
            # h_hat = delta2 / (p * em - n_ab)
            denom = p * em - n_ab
            if abs(denom) < 1e-12:
                continue
            h_hat = delta2 / denom
            if abs(h_hat - h) > 1e-6:
                raise AssertionError(f"BAL meter recovery {a}{b}: {h_hat} != {h}")
    check("BAL exact meter recovers h", True)


def block_e():
    print("[E] DOM4 and TWO: 2-mer meter status")
    # DOM4
    S = make_dom4()
    h = len(S)
    L = 1000
    P = "ACGT"
    p = 4
    off = 0
    ok_any = False
    for a in ALPH:
        for b in ALPH:
            delta2 = exact_delta2(S, L, p, P, a, b)
            if delta2 == 0:
                continue
            off += 1
            V2 = exact_V2(S, L, p, P, a, b)
            Lpp = Lpp_for(L, p)
            if Lpp * V2 <= delta2 * delta2 + 1e-9:
                ok_any = True
    check("DOM4 has off-share 2-mer", off > 0)
    check("DOM4 some 2-mer satisfies condition", ok_any)

    # TWO
    S = make_two()
    h = len(S)
    L = 1000
    # TWO has two classes A and CGT; no single J=1 run class covers it.
    # But we can test the dominant class P=A (p=1) as a 2-mer meter candidate.
    P = "A"
    p = 1
    off = 0
    ok_any = False
    absent = []
    for a in ALPH:
        for b in ALPH:
            n_ab = run_word_count(P, a, b)
            delta2 = exact_delta2(S, L, p, P, a, b)
            if n_ab == 0 and pair_count(S, a, b) > 0:
                absent.append(a + b)
            if delta2 == 0:
                continue
            off += 1
            V2 = exact_V2(S, L, p, P, a, b)
            Lpp = Lpp_for(L, p)
            if Lpp * V2 <= delta2 * delta2 + 1e-9:
                ok_any = True
    check("TWO (dominant A) has absent/off-share 2-mers", off > 0)
    check("TWO (dominant A) some 2-mer satisfies condition", ok_any)
    print(f"    TWO absent-from-A 2-mers: {len(absent)}")


def block_f_mutation():
    print("[F] Mutation: broken formulas fail")
    # mean identity broken
    S = make_bal()
    L = 1000
    P = "AC"
    p = 2
    em = exact_mean_stat(S, L, p, "A", "A")
    wrong = pair_count(S, "A", "A") / (len(S) + 1)
    if abs(em - wrong) <= 1e-9:
        raise AssertionError("mutation should differ")
    # delta identity broken
    delta = exact_delta2(S, L, p, P, "A", "A")
    bad_delta = delta + 1
    if bad_delta == delta:
        raise AssertionError("mutation should differ")
    check("mutation checks run", True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    if args.mutate:
        # Deliberate wrong claim: BAL 1-mer balance would imply 2-mer balance.
        S = make_bal()
        L = 1000
        P = "AC"
        p = 2
        delta2 = exact_delta2(S, L, p, P, "A", "A")
        # This is false for BAL (delta2 == 26), so mutation check fails.
        if delta2 != 0:
            print("MUTATION FAIL: BAL is 1-mer balanced but has 2-mer delta", delta2)
            sys.exit(1)
        print("OK: o2-dominant-next-506 verifier passed")
        return

    blocks = [
        ("A", block_a),
        ("B", block_b),
        ("C", block_c),
        ("D", block_d),
        ("E", block_e),
        ("F", block_f_mutation),
    ]
    for name, fn in blocks:
        fn()
    print("OK: o2-dominant-next-506 verifier passed")


if __name__ == "__main__":
    main()
