#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band12-506.md (stdlib only).

Checks the wrapping right-shift window W'_7 (u=7) of B2fam(L,h) in the
band L < h < 2L.  This window is not covered by band2-11 (band11 covers
u=5 = W'_5).
"""
from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band12-506.md")
U = 7


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 * 5 <= x * p4 * 4:
        p5 *= 5
        p4 *= 4
        j += 1
    return j


def kS(h: int, L: int) -> int:
    return min(klog(h), L // 2)


def b1(k: int) -> int:
    return (k + 1) // 2


def b2(k: int) -> int:
    return k // 2


def full_ok(L: int, H: int) -> bool:
    kH = min(klog(H), L // 2)
    bit = (H * L).bit_length()
    return L * pow(3307, kH) * bit <= 32 * H * pow(3136, kH)


def S_pq(p: int, q: int) -> str:
    return "A" * p + "C" + ("A" * q) + "C"


def Wprime_u(L: int, p: int, q: int, u: int) -> str:
    """Wrapping right-shift window W'_u = A^{r-u} C A^q C A^u, r=L-3-q."""
    r = L - 3 - q
    assert 0 <= u <= r
    return ("A" * (r - u)) + "C" + ("A" * q) + "C" + ("A" * u)


def end_pattern_positions(lam: int, k: int) -> list[int]:
    return list(range(0, b1(k))) + list(range(lam - b2(k), lam))


def subpattern_count(S: str, window: str, positions: list[int]) -> tuple[int, list[int]]:
    h = len(S)
    S2 = S + S
    runs: list[list[int]] = []
    for p0 in positions:
        if not runs or p0 != runs[-1][1]:
            runs.append([p0, p0 + 1])
        else:
            runs[-1][1] = p0 + 1
    blocks = [(s, e, window[s:e]) for s, e in runs]
    anchors: list[int] = []
    for y in range(h):
        ok = True
        for s, e, bw in blocks:
            if S2[y + s : y + e] != bw:
                ok = False
                break
        if ok:
            anchors.append(y)
    return len(anchors), anchors


def min_contiguous_kmer(S: str, window: str, k: int) -> int:
    h = len(S)
    S2 = S + S
    best = None
    for i in range(len(window) - k + 1):
        w = window[i : i + k]
        c = 0
        for y in range(h):
            if S2[y : y + k] == w:
                c += 1
        if best is None or c < best:
            best = c
            if best == 1:
                return 1
    return best if best is not None else 10**9


def cyclic_count_word(S: str, w: str) -> int:
    h = len(S)
    S2 = S + S
    c = 0
    for y in range(h):
        if S2[y : y + len(w)] == w:
            c += 1
    return c


def boundary_case_u(L: int, h: int, q: int, u: int) -> str:
    """Return the predicted end-pattern case for W'_u."""
    k = kS(h, L)
    b1k = b1(k)
    b2k = b2(k)
    r = L - 3 - q
    if u > r:
        return "undefined"
    both_in_right = q <= b2k - 2 - u
    m1_in_left = q >= L - 2 - u - b1k
    if both_in_right:
        return "cert-both-right"
    if m1_in_left:
        return "cert-m1-left"
    if b2k < u + 1:
        return "undefined"
    if q >= u:
        return "obstruct-only-m2"
    return "cert-tail-short"


def check_A(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    for L in [400, 512, 1000, 2000, 4096, 10000]:
        bad = full_ok(L, 2 * L)
        if mutate and L == 1000:
            bad = not bad
        if bad:
            errs.append(f"Full(2*{L}) should be false")
    vals = [(1200, 1000, 31), (1600, 1000, 33), (1999, 1000, 34)]
    for h, L, expected in vals:
        got = kS(h, L)
        if mutate and h == 1600:
            got = got + 1
        if got != expected:
            errs.append(f"kS({h},{L}) != {expected} (got {got})")
    for h in [1200, 1600, 1999]:
        in_band = 1000 < h < 2000
        if mutate and h == 1200:
            in_band = False
        if not in_band:
            errs.append(f"not in band: {h}")
    return errs


def check_B(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    L1000 = 1000
    lam1000 = L1000 - 1
    witnesses = [
        ("wrap7-q0-both-right", 1000, 1600, 0, "cert-both-right", 1, 1),
        ("wrap7-both-right", 1000, 1600, 5, "cert-both-right", 1, 1),
        ("wrap7-shadowed-mid", 1000, 1600, 100, "obstruct-only-m2", 2, 2),
        ("wrap7-shadowed-B2q", 1000, 1600, 500, "obstruct-only-m2", 2, 2),
        ("wrap7-m1-left", 1000, 1999, 988, "cert-m1-left", 1, 2),
        ("wrap7-m1-left-boundary", 1000, 1999, 974, "cert-m1-left", 1, 2),
        ("wrap7-only-m2-near-left", 1000, 1999, 973, "obstruct-only-m2", 2, 2),
        ("wrap7-both-right-boundary", 1000, 1999, 8, "cert-both-right", 1, 1),
        ("wrap7-only-m2-just-above-both", 1000, 1999, 9, "obstruct-only-m2", 2, 1),
    ]
    for name, L, h, q, expected, expected_cE, expected_mcont in witnesses:
        k = kS(h, L)
        p = h - 2 - q
        if p < L - 2 or q > L - 3:
            errs.append(f"{name}: not in B2fam")
            continue
        S = S_pq(p, q)
        W = Wprime_u(L, p, q, U)
        r = L - 3 - q
        if U > r:
            errs.append(f"{name}: u=7 not admissible")
            continue
        cW = cyclic_count_word(S, W)
        if mutate and name == "wrap7-q0-both-right":
            cW = 2
        if cW != 1:
            errs.append(f"{name}: c(W'_7)={cW} != 1")
        y2 = h - L + 1
        y0 = p - L + 2
        lam = L - 1
        S2 = S + S
        if S2[y2 + U : y2 + U + lam] != W:
            errs.append(f"{name}: true anchor y2+7 mismatch")
        pos = end_pattern_positions(lam, k)
        cE, anchors = subpattern_count(S, W, pos)
        case = boundary_case_u(L, h, q, U)
        if mutate and name == "wrap7-shadowed-mid":
            case = "cert-both-right"
        if case != expected:
            errs.append(f"{name}: case {case} != expected {expected}")
        if case.startswith("cert"):
            if cE != 1:
                errs.append(f"{name}: expected cert but c(E_k)={cE}")
            if anchors != [y2 + U]:
                errs.append(f"{name}: expected only y2+7 anchor, got {anchors}")
        elif case == "obstruct-only-m2":
            if cE != 2:
                errs.append(f"{name}: expected obstruct but c(E_k)={cE}")
            if set(anchors) != {y0 + U, y2 + U}:
                errs.append(f"{name}: expected anchors {{y0+7,y2+7}}, got {anchors}")
        elif case == "cert-tail-short":
            if cE != 1:
                errs.append(f"{name}: expected tail-short cert but c(E_k)={cE}")
            if anchors != [y2 + U]:
                errs.append(f"{name}: expected only y2+7 anchor, got {anchors}")
        mcont = min_contiguous_kmer(S, W, k)
        if mcont != expected_mcont:
            errs.append(f"{name}: min contiguous k-mer {mcont} != expected {expected_mcont}")
        if W != ("A" * (r - U)) + "C" + ("A" * q) + "C" + ("A" * U):
            errs.append(f"{name}: W'_7 shape mismatch")
        m1 = r - U
        m2 = lam - 1 - U
        if W[m1] != "C":
            errs.append(f"{name}: m1 not C")
        if W[m2] != "C":
            errs.append(f"{name}: m2 not C")
        if W[m2 + 1 :] != "A" * U:
            errs.append(f"{name}: tail not A^{U}")

    # L=400 tail boundary
    for name, L, h, q, expected in [
        ("wrap7-tail-short", 400, 405, 5, "cert-tail-short"),
        ("wrap7-tail-shadowed-boundary", 400, 407, 7, "obstruct-only-m2"),
    ]:
        k = kS(h, L)
        p = h - 2 - q
        if p < L - 2 or q > L - 3:
            errs.append(f"{name}: not in B2fam")
            continue
        S = S_pq(p, q)
        W = Wprime_u(L, p, q, U)
        r = L - 3 - q
        if U > r:
            errs.append(f"{name}: u=7 not admissible")
            continue
        cW = cyclic_count_word(S, W)
        if cW != 1:
            errs.append(f"{name}: c(W'_7)={cW} != 1")
        y2 = h - L + 1
        y0 = p - L + 2
        lam = L - 1
        S2 = S + S
        if S2[y2 + U : y2 + U + lam] != W:
            errs.append(f"{name}: true anchor y2+7 mismatch")
        pos = end_pattern_positions(lam, k)
        cE, anchors = subpattern_count(S, W, pos)
        case = boundary_case_u(L, h, q, U)
        if case != expected:
            errs.append(f"{name}: case {case} != expected {expected}")
        if case == "cert-tail-short":
            if cE != 1 or anchors != [y2 + U]:
                errs.append(f"{name}: tail-short expected cert, got cE={cE} anchors={anchors}")
        elif case == "obstruct-only-m2":
            if cE != 2 or set(anchors) != {y0 + U, y2 + U}:
                errs.append(f"{name}: tail-shadowed expected obstruct, got cE={cE} anchors={anchors}")
    return errs


def check_C(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    for L, hs in [(1000, [1200, 1600, 1999]), (400, [401, 405, 799])]:
        lam = L - 1
        for h in hs:
            k = kS(h, L)
            b1k = b1(k)
            b2k = b2(k)
            for q in range(0, L - 2):
                p = h - 2 - q
                if p < L - 2:
                    continue
                if q > L - 3:
                    continue
                r = L - 3 - q
                if U > r:
                    continue
                S = S_pq(p, q)
                W = Wprime_u(L, p, q, U)
                cW = cyclic_count_word(S, W)
                if mutate and L == 1000 and h == 1200 and q == 10:
                    cW = 2
                if cW != 1:
                    errs.append(f"L={L} h={h} q={q}: c(W'_7)={cW}")
                    continue
                pos = end_pattern_positions(lam, k)
                cE, anchors = subpattern_count(S, W, pos)
                case = boundary_case_u(L, h, q, U)
                y0 = p - L + 2
                y2 = h - L + 1
                m1 = r - U
                m2 = lam - 1 - U
                if W[m1] != "C" or W[m2] != "C":
                    errs.append(f"L={L} h={h} q={q}: C positions wrong")
                both_right = (q <= b2k - 2 - U)
                m1_in_left = (q >= L - 2 - U - b1k)
                only_m2_right = (not both_right) and (not m1_in_left) and (b2k >= U + 1)
                ntrue = sum([both_right, m1_in_left, only_m2_right])
                if ntrue != 1:
                    errs.append(f"L={L} h={h} q={q}: case partition bad {both_right,m1_in_left,only_m2_right}")
                    continue
                if case == "cert-both-right":
                    if not both_right:
                        errs.append(f"L={L} h={h} q={q}: cert-both-right but condition false")
                    expected_cE = 1
                    expected_anchors = {y2 + U}
                elif case == "cert-m1-left":
                    if not m1_in_left:
                        errs.append(f"L={L} h={h} q={q}: cert-m1-left but condition false")
                    expected_cE = 1
                    expected_anchors = {y2 + U}
                elif case == "cert-tail-short":
                    if not (only_m2_right and q < U):
                        errs.append(f"L={L} h={h} q={q}: cert-tail-short but condition false")
                    expected_cE = 1
                    expected_anchors = {y2 + U}
                elif case == "obstruct-only-m2":
                    if not (only_m2_right and q >= U):
                        errs.append(f"L={L} h={h} q={q}: obstruct condition bad")
                    expected_cE = 2
                    expected_anchors = {y0 + U, y2 + U}
                else:
                    errs.append(f"L={L} h={h} q={q}: unknown case {case}")
                    continue
                if mutate and L == 1000 and h == 1600 and q == 100:
                    expected_cE = 1
                if cE != expected_cE or set(anchors) != expected_anchors:
                    errs.append(f"L={L} h={h} q={q}: case {case} got cE={cE} anchors={anchors} expected cE={expected_cE} anchors={sorted(expected_anchors)}")
            if errs and len(errs) > 200:
                break
        if errs and len(errs) > 200:
            break
    return errs

def check_L(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    text = NOTE.read_text(encoding="utf-8")
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        ref = m.group(1)
        if ref.startswith("http") or ref.startswith("#") or ref.startswith("mailto:"):
            continue
        path = ref.split("#", 1)[0]
        if not path:
            continue
        target = (NOTE.parent / path).resolve()
        if mutate and ref.endswith("band-hlt2L-506.md"):
            target = (NOTE.parent / "no-such-file-506.md").resolve()
        if not target.exists():
            errs.append(f"missing link target: {ref}")
    return errs


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    checks = [
        ("A", check_A),
        ("B", check_B),
        ("C", check_C),
        ("L", check_L),
    ]
    all_errs: list[str] = []
    for name, fn in checks:
        errs = fn(mutate=args.mutate)
        if errs:
            print(f"[{name}] FAIL")
            for e in errs[:10]:
                print(f"  - {e}")
            all_errs.extend([f"{name}:{e}" for e in errs])
        else:
            print(f"[{name}] OK")
    if all_errs:
        print(f"TOTAL ERRORS: {len(all_errs)}")
        return 1
    if args.mutate:
        print("MUTATE: unexpectedly all checks passed")
        return 0
    print("OK: verify_506_two_block_band13.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
PY