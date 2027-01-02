#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band20-506.md (stdlib only).

Checks the wrapping right-shift window W'_10 (u=10) of B2fam(L,h) in the
band L < h < 2L. This window is not covered by band2-13,15,17-19.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band20-506.md")
U = 10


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
    if u > r:
        raise ValueError(f"u={u} > r={r} not admissible")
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
    """Return the predicted end-pattern case for W'_u under b2>=u+1."""
    k = kS(h, L)
    b1k = b1(k)
    b2k = b2(k)
    r = L - 3 - q
    if u > r:
        return "undefined"
    if b2k < u + 1:
        return "undefined"
    if q <= b2k - 2 - u:
        return "cert-both-right"
    if q >= L - 2 - u - b1k:
        return "cert-m1-left"
    # middle: b2k-1-u <= q <= L-3-u-b1k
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
    vals = [
        (1200, 1000, 31),
        (1600, 1000, 33),
        (1999, 1000, 34),
        (799, 400, 29),
        (405, 400, 26),
    ]
    for h, L, expected in vals:
        got = kS(h, L)
        if mutate and h == 1999:
            got = got + 1
        if got != expected:
            errs.append(f"kS({h},{L}) != {expected} (got {got})")
    for h, L in [(1999, 1000), (1600, 1000), (799, 400), (405, 400)]:
        in_band = L < h < 2 * L
        if mutate and (h, L) == (1999, 1000):
            in_band = False
        if not in_band:
            errs.append(f"not in band: L={L} h={h}")
    return errs


def check_B(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    witnesses = [
        # (name, L, h, q, expected_case, exp_cW, exp_cE, exp_anchors, exp_mcont)
        ("w10-q0-both-right", 1000, 1999, 0, "cert-both-right", 1, 1, [1010], 1),
        ("w10-q5-both-right-boundary", 1000, 1999, 5, "cert-both-right", 1, 1, [1010], 1),
        ("w10-q6-tail-short", 1000, 1999, 6, "cert-tail-short", 1, 1, [1010], 1),
        ("w10-q9-tail-short-boundary", 1000, 1999, 9, "cert-tail-short", 1, 1, [1010], 1),
        ("w10-q10-shadow-boundary", 1000, 1999, 10, "obstruct-only-m2", 1, 2, [999, 1010], 1),
        ("w10-shadowed-mid", 1000, 1999, 100, "obstruct-only-m2", 1, 2, [909, 1010], 2),
        ("w10-shadowed-B2q", 1000, 1999, 500, "obstruct-only-m2", 1, 2, [509, 1010], 2),
        ("w10-only-m2-upper", 1000, 1999, 970, "obstruct-only-m2", 1, 2, [39, 1010], 2),
        ("w10-m1-left-boundary", 1000, 1999, 971, "cert-m1-left", 1, 1, [1010], 2),
        ("w10-m1-left-upper", 1000, 1999, 987, "cert-m1-left", 1, 1, [1010], 2),
        ("w10-both-right-k33", 1000, 1600, 4, "cert-both-right", 1, 1, [611], 1),
        ("w10-tail-short-k33", 1000, 1600, 5, "cert-tail-short", 1, 1, [611], 1),
        ("w10-tail-short-k33-boundary", 1000, 1600, 9, "cert-tail-short", 1, 1, [611], 1),
        ("w10-shadow-k33-boundary", 1000, 1600, 10, "obstruct-only-m2", 1, 2, [600, 611], 1),
        ("w10-both-right-L400", 400, 799, 2, "cert-both-right", 1, 1, [410], 1),
        ("w10-tail-short-L400", 400, 799, 9, "cert-tail-short", 1, 1, [410], 1),
        ("w10-shadow-L400", 400, 799, 10, "obstruct-only-m2", 1, 2, [399, 410], 1),
        ("w10-m1-left-L400", 400, 799, 373, "cert-m1-left", 1, 1, [410], 2),
        ("w10-both-right-small", 400, 405, 1, "cert-both-right", 1, 1, [16], 1),
        ("w10-tail-short-small", 400, 405, 5, "cert-tail-short", 1, 1, [16], 1),
    ]
    for name, L, h, q, expected_case, exp_cW, exp_cE, exp_anchors, exp_mcont in witnesses:
        k = kS(h, L)
        p = h - 2 - q
        r = L - 3 - q
        lam = L - 1
        if p < L - 2 or q > L - 3:
            errs.append(f"{name}: not in B2fam")
            continue
        if U > r:
            errs.append(f"{name}: u={U} not admissible (r={r})")
            continue
        S = S_pq(p, q)
        W = Wprime_u(L, p, q, U)
        cW = cyclic_count_word(S, W)
        if mutate and name == "w10-q0-both-right":
            cW = 2
        if cW != exp_cW:
            errs.append(f"{name}: c(W'_10)={cW} != {exp_cW}")
        y2 = h - L + 1
        S2 = S + S
        if S2[y2 + U : y2 + U + lam] != W:
            errs.append(f"{name}: true anchor y2+10 mismatch")
        case = boundary_case_u(L, h, q, U)
        if mutate and name == "w10-shadowed-mid":
            case = "cert-both-right"
        if case != expected_case:
            errs.append(f"{name}: case {case} != {expected_case}")
        pos = end_pattern_positions(lam, k)
        cE, anchors = subpattern_count(S, W, pos)
        if mutate and name == "w10-m1-left-boundary":
            cE = 2
        if cE != exp_cE or sorted(anchors) != sorted(exp_anchors):
            errs.append(f"{name}: cE/anchors got {cE}/{sorted(anchors)} expected {exp_cE}/{sorted(exp_anchors)}")
        mcont = min_contiguous_kmer(S, W, k)
        if mutate and name == "w10-shadowed-B2q":
            mcont = 99
        if mcont != exp_mcont:
            errs.append(f"{name}: min contiguous k-mer {mcont} != {exp_mcont}")
        # shape
        if W != ("A" * (r - U)) + "C" + ("A" * q) + "C" + ("A" * U):
            errs.append(f"{name}: shape mismatch")
        m1 = r - U
        m2 = lam - 1 - U
        if W[m1] != "C" or W[m2] != "C":
            errs.append(f"{name}: C positions wrong")
        if W[m2 + 1 :] != "A" * U:
            errs.append(f"{name}: tail not A^{U}")
    return errs


def check_C(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    for L, h in [(1000, 1999), (1000, 1600), (400, 799)]:
        lam = L - 1
        k = kS(h, L)
        b1k = b1(k)
        b2k = b2(k)
        if b2k < U + 1:
            errs.append(f"L={L} h={h}: b2={b2k} < {U+1}, theory not applicable")
            continue
        for q in range(0, L - 2):
            p = h - 2 - q
            if p < L - 2 or q > L - 3:
                continue
            r = L - 3 - q
            if U > r:
                continue
            S = S_pq(p, q)
            W = Wprime_u(L, p, q, U)
            cW = cyclic_count_word(S, W)
            if mutate and L == 1000 and h == 1999 and q == 10:
                cW = 2
            if cW != 1:
                errs.append(f"L={L} h={h} q={q}: c(W'_10)={cW}")
                break
            pos = end_pattern_positions(lam, k)
            cE, anchors = subpattern_count(S, W, pos)
            case = boundary_case_u(L, h, q, U)
            y0 = p - L + 2
            y2 = h - L + 1
            expect_y2 = y2 + U
            expect_y0 = y0 + U
            if mutate and L == 1000 and h == 1999 and q == 11:
                case = "cert-both-right"
            if case == "obstruct-only-m2":
                exp_cE = 2
                exp_anchors = sorted([expect_y0, expect_y2])
            else:
                exp_cE = 1
                exp_anchors = [expect_y2]
            if cE != exp_cE or sorted(anchors) != exp_anchors:
                errs.append(
                    f"L={L} h={h} q={q} case={case}: got cE={cE} anchors={sorted(anchors)} "
                    f"expected cE={exp_cE} anchors={exp_anchors}"
                )
                break
            # also verify case partition is total on admissible range
            in_middle = (b2k - 1 - U <= q <= L - 3 - U - b1k)
            if case == "cert-both-right":
                ok = q <= b2k - 2 - U
            elif case == "cert-m1-left":
                ok = q >= L - 2 - U - b1k
            elif case == "obstruct-only-m2":
                ok = in_middle and q >= U
            elif case == "cert-tail-short":
                ok = in_middle and q <= U - 1
            else:
                ok = False
            if mutate and L == 1000 and h == 1600 and q == 10:
                ok = False
            if not ok:
                errs.append(f"L={L} h={h} q={q}: case partition wrong ({case})")
                break
    return errs


def check_L(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    text = NOTE.read_text()
    # simple relative-link resolution check
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        target = m.group(1)
        if target.startswith("http") or target.startswith("#") or target.startswith("mailto:"):
            continue
        if mutate and "two-block-certificates-506.md" in target:
            target = target + ".missing"
        path = (NOTE.parent / target).resolve()
        if not path.exists():
            errs.append(f"broken link: {m.group(1)}")
    return errs


def run_all(mutate_block: str | None = None) -> dict[str, list[str]]:
    blocks = {
        "A": check_A,
        "B": check_B,
        "C": check_C,
        "L": check_L,
    }
    out: dict[str, list[str]] = {}
    for name, fn in blocks.items():
        out[name] = fn(mutate=(mutate_block == name))
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    if args.mutate:
        # run each mutation-sensitive block and expect failure
        mutated = ["A", "B", "C", "L"]
        all_caught = True
        for b in mutated:
            res = run_all(mutate_block=b)
            errs = res[b]
            if not errs:
                print(f"MUTATE: block {b} NOT caught")
                all_caught = False
            else:
                print(f"MUTATE: block {b} caught ({len(errs)} errs)")
        if all_caught:
            print("OK: mutate checks caught all injected errors")
            return 1  # mutate mode exits 1 when all caught, per convention
        return 2

    res = run_all()
    bad = {k: v for k, v in res.items() if v}
    if bad:
        for k, v in bad.items():
            for e in v:
                print(f"FAIL[{k}]: {e}")
        return 1
    print("OK: verify_506_two_block_band20.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
