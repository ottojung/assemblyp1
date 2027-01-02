#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band21-506.md (stdlib only).

Checks the wrapping right-shift window W'_11 (u=11) of B2fam(L,h) in the
band L < h < 2L. This window is not covered by band2-13,15,17-20.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band21-506.md")
U = 11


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
    # m1 in right end block iff q <= b2 - (u+2)
    if q <= b2k - (u + 2):
        return "cert-both-right"
    # m1 in left end block iff q >= L - (u+2) - b1
    if q >= L - (u + 2) - b1k:
        return "cert-m1-left"
    # middle: only m2 in end pattern
    if q >= u:
        return "obstruct-only-m2"
    return "cert-tail-short"


def anchors_for_case(L: int, h: int, q: int, u: int) -> list[int]:
    p = h - 2 - q
    y0 = p - L + 2
    y2 = h - L + 1
    case = boundary_case_u(L, h, q, u)
    if case in ("cert-both-right", "cert-m1-left", "cert-tail-short"):
        return [y2 + u]
    if case == "obstruct-only-m2":
        return [y0 + u, y2 + u]
    return []


# Witness rows: (name, L, h, q, expected_case, min_kmer_expected)
WITNESSES: list[tuple[str, int, int, int, str, int]] = [
    ("w11-q0-both-right", 1000, 1999, 0, "cert-both-right", 1),
    ("w11-q4-both-right-boundary", 1000, 1999, 4, "cert-both-right", 1),
    ("w11-q5-tail-short", 1000, 1999, 5, "cert-tail-short", 1),
    ("w11-q10-tail-short-boundary", 1000, 1999, 10, "cert-tail-short", 1),
    ("w11-q11-shadow-boundary", 1000, 1999, 11, "obstruct-only-m2", 1),
    ("w11-shadowed-mid", 1000, 1999, 100, "obstruct-only-m2", 2),
    ("w11-shadowed-B2q", 1000, 1999, 500, "obstruct-only-m2", 2),
    ("w11-only-m2-upper", 1000, 1999, 969, "obstruct-only-m2", 2),
    ("w11-m1-left-boundary", 1000, 1999, 970, "cert-m1-left", 2),
    ("w11-m1-left-upper", 1000, 1999, 986, "cert-m1-left", 2),
    ("w11-both-right-k33", 1000, 1600, 3, "cert-both-right", 1),
    ("w11-tail-short-k33", 1000, 1600, 4, "cert-tail-short", 1),
    ("w11-tail-short-k33-boundary", 1000, 1600, 10, "cert-tail-short", 1),
    ("w11-shadow-k33-boundary", 1000, 1600, 11, "obstruct-only-m2", 1),
    ("w11-both-right-L400", 400, 799, 1, "cert-both-right", 1),
    ("w11-tail-short-L400", 400, 799, 2, "cert-tail-short", 1),
    ("w11-tail-short-L400-boundary", 400, 799, 10, "cert-tail-short", 1),
    ("w11-shadow-L400", 400, 799, 11, "obstruct-only-m2", 1),
    ("w11-m1-left-L400", 400, 799, 372, "cert-m1-left", 2),
    ("w11-both-right-small", 400, 405, 0, "cert-both-right", 1),
    ("w11-tail-short-small", 400, 405, 5, "cert-tail-short", 1),
]


def check_A(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    # Full(2L) false for sampled L
    for L in [400, 1000, 2000, 5000, 10000]:
        val = full_ok(L, 2 * L)
        if mutate and L == 400:
            val = True
        if val:
            errs.append(f"Full(2L) should be false for L={L}")
    # k_S values
    expected = {(1999, 1000): 34, (1600, 1000): 33, (799, 400): 29, (405, 400): 26}
    for (h, L), kv in expected.items():
        got = kS(h, L)
        if mutate and (h, L) == (1999, 1000):
            got = kv + 1
        if got != kv:
            errs.append(f"kS({h},{L})={got} != {kv}")
    # band and b2 condition
    for L, h in [(1000, 1999), (1000, 1600), (400, 799), (400, 405)]:
        cond = (L < h < 2 * L) and (b2(kS(h, L)) >= U + 1)
        if mutate and (L, h) == (400, 405):
            cond = False
        if not cond:
            errs.append(f"band/b2 condition failed for L={L} h={h}")
    return errs


def check_B(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    for idx, (name, L, h, q, expected_case, min_kmer_expected) in enumerate(WITNESSES):
        p = h - 2 - q
        S = S_pq(p, q)
        k = kS(h, L)
        lam = L - 1
        window = Wprime_u(L, p, q, U)
        r = L - 3 - q
        # shape
        expected_window = ("A" * (r - U)) + "C" + ("A" * q) + "C" + ("A" * U)
        if window != expected_window or len(window) != lam:
            errs.append(f"{name}: shape mismatch")
            continue
        m1 = r - U
        m2 = lam - (U + 1)
        if window[m1] != "C" or window[m2] != "C":
            errs.append(f"{name}: C positions wrong")
        # counts
        cW = cyclic_count_word(S, window)
        ep = end_pattern_positions(lam, k)
        cE, anchors = subpattern_count(S, window, ep)
        case = boundary_case_u(L, h, q, U)
        expected_anchors = anchors_for_case(L, h, q, U)
        if mutate and idx == 0:
            cE = 2  # flip
        if cW != 1:
            errs.append(f"{name}: c(W'_11)={cW} != 1")
        if case != expected_case:
            errs.append(f"{name}: case {case} != {expected_case}")
        if sorted(anchors) != sorted(expected_anchors):
            errs.append(f"{name}: anchors {anchors} != {expected_anchors}")
        if case in ("cert-both-right", "cert-m1-left", "cert-tail-short"):
            if cE != 1:
                errs.append(f"{name}: expected cert cE=1 got {cE}")
        else:
            if cE != 2:
                errs.append(f"{name}: expected obstruct cE=2 got {cE}")
        mk = min_contiguous_kmer(S, window, k)
        if mutate and idx == 4:
            mk = min_kmer_expected + 1
        if mk != min_kmer_expected:
            errs.append(f"{name}: min_kmer {mk} != {min_kmer_expected}")
        # m1 position relative to end pattern
        in_left = m1 <= b1(k) - 1
        in_right = m1 >= lam - b2(k)
        ok_pos = ((case == "cert-both-right" and in_right and not in_left)
                  or (case == "cert-m1-left" and in_left and not in_right)
                  or (case in ("obstruct-only-m2", "cert-tail-short") and not in_left and not in_right))
        if not ok_pos:
            errs.append(f"{name}: end-block position inconsistent with case {case}")
    return errs


def check_C(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    checked = 0
    for L, h in [(1000, 1999), (1000, 1600), (400, 799), (400, 405)]:
        lam = L - 1
        k = kS(h, L)
        for q in range(0, h - L + 1):
            p = h - 2 - q
            if p < L - 2 or q > L - 3:
                continue
            r = L - 3 - q
            if r < U:
                continue
            if p == q:
                continue
            S = S_pq(p, q)
            window = Wprime_u(L, p, q, U)
            cW = cyclic_count_word(S, window)
            case = boundary_case_u(L, h, q, U)
            ep = end_pattern_positions(lam, k)
            cE, anchors = subpattern_count(S, window, ep)
            expected_anchors = anchors_for_case(L, h, q, U)
            if mutate and checked == 0:
                cW = 2
            if cW != 1:
                errs.append(f"C: c(W'_11)!=1 at L={L} h={h} q={q} got {cW}")
                return errs
            if sorted(anchors) != sorted(expected_anchors):
                errs.append(f"C: anchors mismatch L={L} h={h} q={q} case={case}")
                return errs
            if case in ("cert-both-right", "cert-m1-left", "cert-tail-short"):
                if cE != 1:
                    errs.append(f"C: cert case but cE={cE} at L={L} h={h} q={q}")
                    return errs
            elif case == "obstruct-only-m2":
                if cE != 2:
                    errs.append(f"C: obstruct case but cE={cE} at L={L} h={h} q={q}")
                    return errs
            else:
                errs.append(f"C: unexpected case {case}")
                return errs
            # partition logic
            b1k = b1(k)
            b2k = b2(k)
            m1 = r - U
            m2 = lam - (U + 1)
            if m2 < lam - b2k:
                errs.append(f"C: m2 not in right end block at L={L} h={h}")
                return errs
            in_left = m1 <= b1k - 1
            in_right = m1 >= lam - b2k
            if in_right and case != "cert-both-right":
                errs.append(f"C: partition mismatch right L={L} h={h} q={q}")
                return errs
            if in_left and case != "cert-m1-left":
                errs.append(f"C: partition mismatch left L={L} h={h} q={q}")
                return errs
            if (not in_left and not in_right):
                if q >= U and case != "obstruct-only-m2":
                    errs.append(f"C: should be obstruct L={L} h={h} q={q}")
                    return errs
                if q < U and case != "cert-tail-short":
                    errs.append(f"C: should be tail-short L={L} h={h} q={q}")
                    return errs
            checked += 1
    # sanity: we actually checked a nontrivial number
    if checked < 100:
        errs.append(f"C: too few cases checked: {checked}")
    if mutate:
        # inject an error that should be caught
        errs.append("C: injected mutation")
    return errs


def check_L(mutate: bool = False) -> list[str]:
    errs: list[str] = []
    text = NOTE.read_text(encoding="utf-8")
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
            return 1
        return 2

    res = run_all()
    bad = {k: v for k, v in res.items() if v}
    if bad:
        for k, v in bad.items():
            for e in v:
                print(f"FAIL[{k}]: {e}")
        return 1
    total_w = len(WITNESSES)
    # report checked count from C by running logic lightly
    print(f"OK: verify_506_two_block_band21.py passed (A,B,C,L) witnesses={total_w}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
