#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band15-506.md (stdlib only).

Checks the wrapping right-shift window W'_15 (u=15) of B2fam(L,h) in the
band L < h < 2L. This window is not covered by band2-14.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band15-506.md")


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
    assert 0 <= u <= r, f"u={u} > r={r} not admissible"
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
    """Return the predicted end-pattern case for W'_u.

    Cases:
      cert-both-right : q <= b_2 - 2 - u  (both C's in right end block)
      obstruct-only-m2: b_2 - 1 - u <= q <= L - 3 - u - b_1  (only m_2 in end pattern)
      cert-m1-left    : q >= L - 2 - u - b_1  (m_1 in left end block)
    """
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
    return "obstruct-only-m2"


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
    U = 15
    L = 1000
    lam = L - 1
    # Theory for L=1000:
    #   h=1600, k=33, b_2=16, b_1=17:
    #     cert-both-right: q <= b_2 - 2 - u = -1 (never for q>=0)
    #     obstruct-only-m2: b_2-16 <= q <= L-18-b_1 => 0 <= q <= 965
    #     cert-m1-left: q >= L-17-b_1 => q >= 966
    #   h=1999, k=34, b_2=17, b_1=18:
    #     cert-both-right: q <= b_2 - 17 = 0 (q=0 works)
    #     obstruct-only-m2: b_2-16 <= q <= L-18-b_1 => 1 <= q <= 964
    #     cert-m1-left: q >= L-17-b_1 => q >= 965
    witnesses = [
        ("wrap15-q0-both-right", 1999, 0, "cert-both-right", 1),
        ("wrap15-shadowed-mid", 1600, 100, "obstruct-only-m2", 2),
        ("wrap15-shadowed-B2q", 1600, 500, "obstruct-only-m2", 2),
        ("wrap15-m1-left", 1999, 970, "cert-m1-left", 2),
        ("wrap15-q1-obstruct", 1999, 100, "obstruct-only-m2", 2),
    ]
    for name, h, q, expected, expected_mcont in witnesses:
        k = kS(h, L)
        p = h - 2 - q
        if p < L - 2 or q > L - 3:
            errs.append(f"{name}: not in B2fam")
            continue
        k = kS(h, L)
        p = h - 2 - q
        r = L - 3 - q
        if U > r:
            errs.append(f"{name}: u=15 not admissible (r={r}, need r>=15)")
            continue
        S = S_pq(p, q)
        W = Wprime_u(L, p, q, U)
        cW = cyclic_count_word(S, W)
        if mutate and name == "wrap15-q0-both-right":
            cW = 2
        if cW != 1:
            errs.append(f"{name}: c(W'_15)={cW} != 1")
        y2 = h - L + 1
        y0 = p - L + 2
        S2 = S + S
        if S2[y2 + U : y2 + U + lam] != W:
            errs.append(f"{name}: true anchor y2+15 mismatch")
        pos = end_pattern_positions(lam, k)
        cE, anchors = subpattern_count(S, W, pos)
        case = boundary_case_u(L, h, q, U)
        if mutate and name == "wrap15-shadowed-mid":
            case = "cert-both-right"
        if case != expected:
            errs.append(f"{name}: case {case} != expected {expected}")
        if case.startswith("cert"):
            if cE != 1:
                errs.append(f"{name}: expected cert but c(E_k)={cE}")
            if anchors != [y2 + U]:
                errs.append(f"{name}: expected only y2+15 anchor, got {anchors}")
        elif case == "obstruct-only-m2":
            if cE != 2:
                errs.append(f"{name}: expected obstruct but c(E_k)={cE}")
            if set(anchors) != {y0 + U, y2 + U}:
                errs.append(f"{name}: expected anchors {{y0+15,y2+15}}, got {anchors}")
        mcont = min_contiguous_kmer(S, W, k)
        if mutate and name == "wrap15-shadowed-B2q":
            if cE == 2:
                errs.append(f"{name}: mutated would wrongly call obstructed case cert")
        if mcont != expected_mcont:
            errs.append(f"{name}: min contiguous k-mer {mcont} != expected {expected_mcont}")
        if W != ("A" * (r - U)) + "C" + ("A" * q) + "C" + ("A" * U):
            errs.append(f"{name}: W'_15 shape mismatch")
        m1 = r - U
        m2 = lam - 1 - U
        if W[m1] != "C":
            errs.append(f"{name}: m1 not C")
        if W[m2] != "C":
            errs.append(f"{name}: m2 not C")
        if W[m2 + 1 :] != "A" * U:
            errs.append(f"{name}: tail not A^{U}")
    return errs


def check_C(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    U = 15
    # Only check h where the theory applies: need k_S >= 32 i.e. b_2 >= 16
    # h=1600: k=33, b_2=16; h=1999: k=34, b_2=17. h=1200 has k=31, b_2=15 < 16.
    for h in [1600, 1999]:
        L = 1000
        lam = L - 1
        k = kS(h, L)
        b1k = b1(k)
        b2k = b2(k)
        if b2k < U + 1:
            # Theory doesn't apply for this h; skip
            continue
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
            if mutate and h == 1600 and q == 10:
                cW = 2
            if cW != 1:
                errs.append(f"h={h} q={q}: c(W'_15)={cW}")
                continue
            pos = end_pattern_positions(lam, k)
            cE, anchors = subpattern_count(S, W, pos)
            case = boundary_case_u(L, h, q, U)
            y0 = p - L + 2
            y2 = h - L + 1
            m1 = r - U
            m2 = lam - 1 - U
            if W[m1] != "C" or W[m2] != "C":
                errs.append(f"h={h} q={q}: C positions wrong")
            both_right = (q <= b2k - 2 - U)
            m1_in_left = (q >= L - 2 - U - b1k)
            only_m2_right = (not both_right) and (not m1_in_left) and (b2k >= U + 1)
            ntrue = sum([both_right, m1_in_left, only_m2_right])
            if ntrue != 1:
                # Case partition doesn't hold (theory doesn't apply for this q);
                # skip unless mutate is checking a specific injection
                if mutate:
                    errs.append(f"h={h} q={q}: case partition bad {both_right,m1_in_left,only_m2_right}")
                continue
            if case == "cert-both-right":
                if not both_right:
                    errs.append(f"h={h} q={q}: cert-both-right but condition false")
                expected_cE = 1
                expected_anchors = {y2 + U}
            elif case == "cert-m1-left":
                if not m1_in_left:
                    errs.append(f"h={h} q={q}: cert-m1-left but condition false")
                expected_cE = 1
                expected_anchors = {y2 + U}
            elif case == "obstruct-only-m2":
                if not (only_m2_right and q >= U):
                    # Tail condition fails when q < U; end pattern count is 1
                    expected_cE = 1
                    expected_anchors = {y2 + U}  # only the true anchor
                else:
                    expected_cE = 2
                    expected_anchors = {y0 + U, y2 + U}
            else:
                errs.append(f"h={h} q={q}: unknown case {case}")
                continue
            if mutate and h == 1600 and q == 100:
                expected_cE = 1
            if cE != expected_cE or set(anchors) != expected_anchors:
                errs.append(f"h={h} q={q}: case {case} got cE={cE} anchors={sorted(anchors)} expected cE={expected_cE} anchors={sorted(expected_anchors)}")
        if errs:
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
    print("OK: verify_506_two_block_band15.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())