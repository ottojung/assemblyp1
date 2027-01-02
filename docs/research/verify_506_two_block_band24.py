#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band24-506.md (stdlib only).

Checks the wrapping right-shift window W'_14 (u=14) of B2fam(L,h) in the
band L < h < 2L. This window is not covered by band2-13,15,17-23.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band24-506.md")
U = 14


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
      - no-m2-endblock-mid/left/right: b2 == u (m2 not in right end block)
      - no-m2-endblock-small: b2 < u
      - undefined: u>r
    """
    k = kS(h, L)
    b1k = b1(k)
    b2k = b2(k)
    r = L - 3 - q
    if u > r:
        return "undefined"
    if b2k < u:
        # m2 is not in right end block; classify by m1 position
        m1 = r - u
        lam = L - 1
        in_left = m1 <= b1k - 1
        in_right = m1 >= lam - b2k
        if not in_left and not in_right:
            return "no-m2-endblock-small-mid"
        if in_left:
            return "no-m2-endblock-small-left"
        return "no-m2-endblock-small-right"
    if b2k == u:
        # m2 is not in the right end block (needs b2>=u+1)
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
    for h, L, expected in [(405, 400, 26), (520, 400, 28), (799, 400, 29), (1200, 1000, 31), (1600, 1000, 33), (1999, 1000, 34)]:
        assert kS(h, L) == expected, (h, L, kS(h, L), expected)
    # small-k boundaries
    assert b2(kS(405, 400)) == 13 and 13 < U
    assert b2(kS(520, 400)) == 14 == U
    assert b2(kS(799, 400)) == 14 == U
    # main-case witnesses
    assert b2(kS(1200, 1000)) == 15 >= U + 1
    assert b2(kS(1600, 1000)) == 16 >= U + 1
    assert b2(kS(1999, 1000)) == 17 >= U + 1
    # band
    for L, h in [(400, 405), (400, 520), (400, 799), (1000, 1200), (1000, 1600), (1000, 1999)]:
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
    # Concrete witnesses (table in note)
    witnesses = [
        ("w14-q0-both-right-k34", 1000, 1999, 0),
        ("w14-q1-both-right-boundary-k34", 1000, 1999, 1),
        ("w14-q2-tail-short-k34", 1000, 1999, 2),
        ("w14-q13-tail-short-boundary-k34", 1000, 1999, 13),
        ("w14-q14-shadow-boundary-k34", 1000, 1999, 14),
        ("w14-shadowed-mid-k34", 1000, 1999, 100),
        ("w14-shadowed-B2q-k34", 1000, 1999, 500),
        ("w14-only-m2-upper-k34", 1000, 1999, 966),
        ("w14-m1-left-boundary-k34", 1000, 1999, 967),
        ("w14-m1-left-upper-k34", 1000, 1999, 983),
        ("w14-both-right-k33", 1000, 1600, 0),
        ("w14-tail-short-k33", 1000, 1600, 1),
        ("w14-tail-short-boundary-k33", 1000, 1600, 13),
        ("w14-shadow-k33-boundary", 1000, 1600, 14),
        ("w14-shadow-k33-mid", 1000, 1600, 100),
        ("w14-only-m2-upper-k33", 1000, 1600, 584),
        ("w14-k31-b2eq15-tail-short", 1000, 1200, 0),
        ("w14-k31-tail-short", 1000, 1200, 1),
        ("w14-k31-shadow-boundary", 1000, 1200, 14),
        ("w14-k31-only-m2-upper", 1000, 1200, 184),
        ("w14-small-no-m2-b2eq14-L400h799-q0", 400, 799, 0),
        ("w14-small-no-m2-b2eq14-L400h799-q13", 400, 799, 13),
        ("w14-small-no-m2-b2eq14-q0", 400, 520, 0),
        ("w14-small-no-m2-b2eq14-q5", 400, 520, 5),
        ("w14-small-no-m2-b2eq13-q0", 400, 405, 0),
        ("w14-small-no-m2-b2eq13-q5", 400, 405, 5),
    ]
    seen = set()
    for name, L, h, q in witnesses:
        assert (name, L, h, q) not in seen
        seen.add((name, L, h, q))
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
            assert w["b2"] <= U, (name, w["b2"])
            assert w["m2"] < w["lam"] - w["b2"]
            # structural check only: anchors/cE computed, no formula claim
            assert w["cE"] >= 2, (name, w["cE"])  # end pattern is not a certificate here
            assert w["min_kmer"] == 1, (name, w["min_kmer"])
        else:
            raise AssertionError((name, case))
        # min kmer must be computed
        assert w["min_kmer"] is not None and w["min_kmer"] >= 1
    return True, f"B: {len(witnesses)} concrete witnesses ok"


def check_C() -> tuple[bool, str]:
    # Exhaustive boundary check over named B2fam ranges.
    ranges = [
        (1000, 1999),
        (1000, 1600),
        (1000, 1200),
        (400, 799),
        (400, 520),
        (400, 405),
    ]
    total = 0
    for L, h in ranges:
        k = kS(h, L)
        b1k = b1(k)
        b2k = b2(k)
        lam = L - 1
        y0 = (h - 2 - 0) - L + 2  # placeholder, recomputed per q
        for q in range(0, L - 2):  # q <= L-3
            p = h - 2 - q
            r = L - 3 - q
            if r < U:
                continue
            if p < L - 2:
                continue
            # B2fam condition: p>=L-2 and 0<=q<=L-3
            if not (p >= L - 2 and 0 <= q <= L - 3):
                continue
            if p == q:
                continue  # uniqueness condition in note
            w = make_witness(L, h, q, with_min_kmer=False)
            assert w["cW"] == 1
            total += 1
            case = w["case"]
            y0 = w["y0"]
            y2 = w["y2"]
            y0u = y0 + U
            y2u = y2 + U
            if b2k >= U + 1:
                # main case: Proposition W14-EP
                # check case partition
                m1_in_right = (q <= b2k - U - 2)
                m1_in_left = (q >= L - 2 - U - b1k)
                m1_middle = (not m1_in_right) and (not m1_in_left)
                if m1_in_right:
                    assert case == "cert-both-right", (L, h, q, case)
                    assert w["anchors"] == [y2u]
                    assert w["cE"] == 1
                elif m1_in_left:
                    assert case == "cert-m1-left", (L, h, q, case)
                    assert w["anchors"] == [y2u]
                    assert w["cE"] == 1
                else:
                    assert m1_middle
                    if q >= U:
                        assert case == "obstruct-only-m2", (L, h, q, case)
                        assert sorted(w["anchors"]) == sorted([y0u, y2u])
                        assert w["cE"] == 2
                    else:
                        assert case == "cert-tail-short", (L, h, q, case)
                        assert w["anchors"] == [y2u]
                        assert w["cE"] == 1
                # structural anchor facts
                assert w["m2"] >= w["lam"] - w["b2"]
            else:
                # small-k: b2 <= U, m2 not in end block
                assert b2k <= U
                assert w["m2"] < w["lam"] - w["b2"]
                assert case.startswith("no-m2-endblock")
                # no formula claim; just sanity
                assert w["cE"] >= 1
    return True, f"C: exhaustive B2fam boundary ok ({total} windows)"


def check_L() -> tuple[bool, str]:
    text = NOTE.read_text()
    # find markdown links [text](path)
    links = re.findall(r'\[[^\]]+\]\(([^)]+)\)', text)
    bad = []
    for link in links:
        if link.startswith('http') or link.startswith('#') or link.startswith('mailto:'):
            continue
        # strip anchors
        path = link.split('#')[0]
        if not path:
            continue
        target = (NOTE.parent / path).resolve()
        if not target.exists():
            bad.append(link)
    if bad:
        return False, f"L: broken links: {bad}"
    return True, f"L: {len(links)} links ok"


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

    if args.mutate:
        # Flip one claim per mutation-sensitive block and expect failure.
        # A: Full(2*400) should be false but we assert true
        def mut_A():
            assert full_ok(400, 800)
            return True, "mut"
        # B: wrong anchor for a cert case
        def mut_B():
            w = make_witness(1000, 1999, 0)
            assert w["anchors"] == [w["y0"] + U]  # wrong
            return True, "mut"
        # C: wrong case
        def mut_C():
            assert boundary_case_u(1000, 1999, 14, U) == "cert-tail-short"  # wrong
            return True, "mut"
        muts = [("A", mut_A), ("B", mut_B), ("C", mut_C)]
        caught = 0
        for name, fn in muts:
            try:
                ok, _ = fn()
                if ok:
                    print(f"MUTATE {name}: NOT CAUGHT")
                else:
                    print(f"MUTATE {name}: caught (returned false)")
                    caught += 1
            except Exception as e:
                print(f"MUTATE {name}: caught ({type(e).__name__})")
                caught += 1
        if caught == len(muts):
            print(f"OK: {caught}/{len(muts)} mutations caught")
            return 1  # --mutate exits 1 when all caught (per convention in these verifiers)
        print(f"FAIL: only {caught}/{len(muts)} mutations caught")
        return 0

    all_ok = True
    for name, fn in checks:
        try:
            ok, msg = fn()
        except Exception as e:
            ok, msg = False, f"{name}: exception {type(e).__name__}: {e}"
        print(msg)
        if not ok:
            all_ok = False
    if all_ok:
        print("OK: verify_506_two_block_band24.py passed (A,B,C,L)")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
