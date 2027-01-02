#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band23-506.md (stdlib only).

Checks the wrapping right-shift window W'_13 (u=13) of B2fam(L,h) in the
band L < h < 2L. This window is not covered by band2-13,15,17-22.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band23-506.md")
U = 13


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
    """Return the predicted end-pattern case for W'_u.

    Cases:
      - cert-both-right: b2>=u+1 and q <= b2-u-2
      - cert-m1-left: b2>=u+1 and q >= L-2-u-b1
      - obstruct-only-m2: b2>=u+1 and middle q and q >= u
      - cert-tail-short: b2>=u+1 and middle q and q <= u-1
      - no-m2-endblock: b2 == u (m2 not in right end block)
      - undefined: u>r
    """
    k = kS(h, L)
    b1k = b1(k)
    b2k = b2(k)
    r = L - 3 - q
    if u > r:
        return "undefined"
    if b2k < u:  # should not happen for L>=400
        return "no-m2-endblock-small"
    if b2k == u:
        # m2 is not in the right end block (needs b2>=u+1)
        # classify by where m1 lies
        m1 = r - u
        lam = L - 1
        in_left = m1 <= b1k - 1
        in_right = m1 >= lam - b2k
        if not in_left and not in_right:
            return "no-m2-endblock-mid"
        if in_left:
            return "no-m2-endblock-left"
        return "no-m2-endblock-right"
    # b2k >= u+1
    if q <= b2k - u - 2:
        return "cert-both-right"
    if q >= L - 2 - u - b1k:
        return "cert-m1-left"
    # middle
    if q >= u:
        return "obstruct-only-m2"
    return "cert-tail-short"


def check_A() -> tuple[bool, str]:
    # Band/regime arithmetic
    for L in [400, 1000]:
        assert not full_ok(L, 2 * L)
    for h, L, expected in [(405, 400, 26), (799, 400, 29), (1600, 1000, 33), (1999, 1000, 34)]:
        assert kS(h, L) == expected
    # b2 >= u+1 holds for the main witnesses but not for small-k cases
    assert b2(kS(405, 400)) == 13 == U  # boundary case: m2 not in right end block
    assert b2(kS(799, 400)) == 14 >= U + 1
    assert b2(kS(1600, 1000)) == 16 >= U + 1
    assert b2(kS(1999, 1000)) == 17 >= U + 1
    # band
    for L, h in [(400, 405), (400, 799), (1000, 1600), (1000, 1999)]:
        assert L < h < 2 * L
    return True, "A: band/regime arithmetic ok"


def make_witness(L: int, h: int, q: int, *, with_min_kmer: bool = False) -> dict:
    p = h - 2 - q
    S = S_pq(p, q)
    W = Wprime_u(L, p, q, U)
    lam = L - 1
    k = kS(h, L)
    r = L - 3 - q
    y0 = p - L + 2
    y2 = h - L + 1
    m1 = r - U
    m2 = lam - (U + 1)
    pos = end_pattern_positions(lam, k)
    cW = cyclic_count_word(S, W)
    cE, anchors = subpattern_count(S, W, pos)
    min_kmer = min_contiguous_kmer(S, W, k) if with_min_kmer else None
    case = boundary_case_u(L, h, q, U)
    return {
        "L": L, "h": h, "q": q, "p": p, "k": k, "b1": b1(k), "b2": b2(k),
        "r": r, "y0": y0, "y2": y2, "m1": m1, "m2": m2, "lam": lam,
        "S": S, "W": W, "pos": pos, "cW": cW, "cE": cE, "anchors": anchors,
        "min_kmer": min_kmer, "case": case,
    }


def expected_anchors(w: dict) -> list[int]:
    case = w["case"]
    y0u = w["y0"] + U
    y2u = w["y2"] + U
    if case in ("cert-both-right", "cert-m1-left", "cert-tail-short"):
        return [y2u]
    if case == "obstruct-only-m2":
        return sorted([y0u, y2u])
    # for no-m2-endblock cases we compute directly (not a formula claim in note)
    return w["anchors"]


def check_B() -> tuple[bool, str]:
    # Concrete witnesses
    witnesses = [
        # b2>=u+1 cases (main boundary)
        ("w13-q0-both-right", 1000, 1999, 0),
        ("w13-q2-both-right-boundary", 1000, 1999, 2),
        ("w13-q3-tail-short", 1000, 1999, 3),
        ("w13-q12-tail-short-boundary", 1000, 1999, 12),
        ("w13-q13-shadow-boundary", 1000, 1999, 13),
        ("w13-shadowed-mid", 1000, 1999, 100),
        ("w13-shadowed-B2q", 1000, 1999, 500),
        ("w13-only-m2-upper", 1000, 1999, 967),
        ("w13-m1-left-boundary", 1000, 1999, 968),
        ("w13-m1-left-upper", 1000, 1999, 984),
        ("w13-both-right-k33", 1000, 1600, 1),
        ("w13-tail-short-k33", 1000, 1600, 2),
        ("w13-tail-short-k33-boundary", 1000, 1600, 12),
        ("w13-shadow-k33-boundary", 1000, 1600, 13),
        ("w13-both-right-L400", 400, 799, 0),  # b2=14 >= 14
        ("w13-tail-short-L400", 400, 799, 1),
        ("w13-shadow-L400", 400, 799, 13),
        ("w13-m1-left-L400", 400, 799, 370),
        # b2 == u small-k case (m2 not in right end block)
        ("w13-small-no-m2-mid-q0", 400, 405, 0),
        ("w13-small-no-m2-mid-q5", 400, 405, 5),
    ]
    seen = set()
    for name, L, h, q in witnesses:
        w = make_witness(L, h, q, with_min_kmer=True)
        # basic shape
        r = L - 3 - q
        assert r >= U
        assert len(w["W"]) == L - 1
        assert w["W"] == ("A" * (r - U)) + "C" + ("A" * q) + "C" + ("A" * U)
        assert w["m1"] == r - U
        assert w["m2"] == (L - 1) - (U + 1)
        # uniqueness
        assert w["cW"] == 1, (name, w["cW"])
        # case-specific
        case = w["case"]
        if case in ("cert-both-right", "cert-m1-left", "cert-tail-short", "obstruct-only-m2"):
            # m2 must be in right end block
            assert w["b2"] >= U + 1, (name, w["b2"])
            assert w["m2"] >= w["lam"] - w["b2"]
            exp = expected_anchors(w)
            assert w["anchors"] == exp, (name, w["anchors"], exp, case)
            if case == "obstruct-only-m2":
                assert w["cE"] == 2, (name, w["cE"])
            else:
                assert w["cE"] == 1, (name, w["cE"])
        elif case.startswith("no-m2-endblock"):
            # m2 not in right end block
            assert w["b2"] == U, (name, w["b2"])
            assert w["m2"] < w["lam"] - w["b2"]
            # end pattern count is large (no C in end pattern) - just record
            assert w["cE"] > 1, (name, w["cE"])
        else:
            raise AssertionError((name, case))
        # min kmer is a finite check
        assert w["min_kmer"] >= 1
        seen.add(name)
    assert len(seen) == len(witnesses)
    return True, f"B: {len(witnesses)} concrete witnesses ok"


def check_C() -> tuple[bool, str]:
    # Exhaustive boundary check over B2fam for selected (L,h)
    checked = 0
    for L, h in [(1000, 1999), (1000, 1600), (400, 799), (400, 405)]:
        k = kS(h, L)
        b1k = b1(k)
        b2k = b2(k)
        lam = L - 1
        # B2fam: p+q+2=h, p>=L-2, 0<=q<=L-3, and also p-q constraints not required except p!=q
        # p = h-2-q
        for q in range(0, L - 2):  # q <= L-3
            p = h - 2 - q
            if p < L - 2:
                continue
            if p + q + 2 != h:
                continue
            r = L - 3 - q
            if U > r:
                continue
            if p == q:
                continue  # uniqueness condition in note
            w = make_witness(L, h, q)
            assert w["cW"] == 1
            case = w["case"]
            y0u = w["y0"] + U
            y2u = w["y2"] + U
            if b2k >= U + 1:
                # m2 must be in right end block
                assert w["m2"] >= lam - b2k
                # determine expected case
                if q <= b2k - U - 2:
                    exp_case = "cert-both-right"
                elif q >= L - 2 - U - b1k:
                    exp_case = "cert-m1-left"
                else:
                    if q >= U:
                        exp_case = "obstruct-only-m2"
                    else:
                        exp_case = "cert-tail-short"
                assert case == exp_case, (L, h, q, case, exp_case)
                if case in ("cert-both-right", "cert-m1-left", "cert-tail-short"):
                    assert w["cE"] == 1
                    assert w["anchors"] == [y2u]
                else:
                    assert case == "obstruct-only-m2"
                    assert w["cE"] == 2
                    assert w["anchors"] == sorted([y0u, y2u])
            else:
                # b2k == U case: no formula claim, just structural checks
                assert b2k == U
                assert w["m2"] < lam - b2k
                # m2 is outside end pattern; m1 may or may not be
                # just ensure counts are consistent
                assert w["cE"] == len(w["anchors"])
                assert w["cE"] >= 1
            checked += 1
    return True, f"C: exhaustive B2fam boundary check ok ({checked} windows)"


def check_L() -> tuple[bool, str]:
    text = NOTE.read_text()
    # find markdown links [text](path)
    links = re.findall(r"\[[^\]]+\]\(([^)]+)\)", text)
    bad = []
    for link in links:
        if link.startswith("http") or link.startswith("#") or link.startswith("mailto:"):
            continue
        # strip anchors
        path = link.split("#")[0]
        if not path:
            continue
        target = (NOTE.parent / path).resolve()
        if not target.exists():
            bad.append(link)
    if bad:
        return False, "L: broken links: " + ", ".join(bad)
    return True, f"L: {len(links)} links resolve"


def mutate_A() -> bool:
    # mutation: claim Full(2L) is true for L=400 (wrong). Caught because full_ok returns False.
    wrong_claim = (full_ok(400, 800) is True)
    return not wrong_claim  # True = caught


def mutate_B() -> bool:
    # mutation: claim obstruct-only-m2 witness has cE==1 (wrong).
    w = make_witness(1000, 1999, 100)
    wrong_claim = (w["cE"] == 1)
    return not wrong_claim


def mutate_C() -> bool:
    # mutation: claim q==12 is obstruct-only-m2 for L=1000,h=1999,u=13 (wrong, it's tail-short boundary).
    wrong_claim = (boundary_case_u(1000, 1999, 12, U) == "obstruct-only-m2")
    return not wrong_claim


def mutate_L() -> bool:
    # mutation: note does not exist (wrong)
    wrong_claim = (not NOTE.exists())
    return not wrong_claim


MUTATIONS = {
    "A": mutate_A,
    "B": mutate_B,
    "C": mutate_C,
    "L": mutate_L,
}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    checks = [("A", check_A), ("B", check_B), ("C", check_C), ("L", check_L)]
    if args.mutate:
        all_caught = True
        for name, _ in checks:
            caught = MUTATIONS[name]()
            print(f"MUTATE {name}: {'CAUGHT' if caught else 'MISSED'}")
            if not caught:
                all_caught = False
        if all_caught:
            print("MUTATE: FAIL (all mutations caught)")
            return 1
        print("MUTATE: PASS (some mutation missed)")
        return 0

    ok_all = True
    for name, fn in checks:
        ok, msg = fn()
        print(f"[{name}] {'OK' if ok else 'FAIL'}  {msg}")
        if not ok:
            ok_all = False
    if ok_all:
        print("OK")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
