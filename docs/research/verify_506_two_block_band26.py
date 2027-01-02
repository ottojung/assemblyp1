#!/usr/bin/env python3
"""Verifier for docs/research/two-block-band26-506.md (stdlib only).

Checks the wrapping right-shift window W'_18 (u=18) of B2fam(L,h) in the
band L < h < 2L. This window is not covered by band2-13,15,17-25.
"""

from __future__ import annotations

import argparse
import re
from pathlib import Path

NOTE = Path(__file__).with_name("two-block-band26-506.md")
U = 18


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
    """Return the predicted end-pattern case for W'_u."""
    k = kS(h, L)
    b1k = b1(k)
    b2k = b2(k)
    r = L - 3 - q
    if u > r:
        return "undefined"
    if b2k < u:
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
    if q >= u:
        return "obstruct-only-m2"
    return "cert-tail-short"


def check_A() -> tuple[bool, str]:
    for L in [400, 1000, 2000, 3000, 4000]:
        assert not full_ok(L, 2 * L)
    for h, L, expected in [(1600, 1000, 33), (1999, 1000, 34), (3082, 2000, 36), (3999, 2000, 37), (5999, 3000, 38), (7999, 4000, 40)]:
        assert kS(h, L) == expected, (h, L, kS(h, L), expected)
    # small-k boundaries
    assert b2(kS(1600, 1000)) == 16 and 16 < U
    assert b2(kS(1999, 1000)) == 17 and 17 < U
    assert b2(kS(3082, 2000)) == 18 == U
    assert b2(kS(3999, 2000)) == 18 == U
    # main-case witnesses
    assert b2(kS(5999, 3000)) == 19 == U + 1
    assert b2(kS(7999, 4000)) == 20 == U + 2
    for L, h in [(1000, 1600), (1000, 1999), (2000, 3082), (2000, 3999), (3000, 5999), (4000, 7999)]:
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
    return w["anchors"]


def check_B() -> tuple[bool, str]:
    witnesses = [
        ("w18-q0-tail-short-k38-b2eq19", 3000, 5999, 0),
        ("w18-q17-tail-short-boundary-k38", 3000, 5999, 17),
        ("w18-q18-shadow-boundary-k38", 3000, 5999, 18),
        ("w18-shadow-mid-k38", 3000, 5999, 500),
        ("w18-shadow-upper-k38", 3000, 5999, 2960),
        ("w18-m1-left-boundary-k38", 3000, 5999, 2961),
        ("w18-m1-left-upper-k38", 3000, 5999, 2979),
        ("w18-q0-both-right-k40", 4000, 7999, 0),
        ("w18-q1-tail-short-lower-k40", 4000, 7999, 1),
        ("w18-q17-tail-short-boundary-k40", 4000, 7999, 17),
        ("w18-q18-shadow-boundary-k40", 4000, 7999, 18),
        ("w18-shadow-mid-k40", 4000, 7999, 500),
        ("w18-shadow-upper-k40", 4000, 7999, 3959),
        ("w18-m1-left-boundary-k40", 4000, 7999, 3960),
        ("w18-m1-left-upper-k40", 4000, 7999, 3977),
        ("w18-small-no-m2-b2eq18-L2000h3999-q0", 2000, 3999, 0),
        ("w18-small-no-m2-b2eq18-L2000h3999-q18", 2000, 3999, 18),
        ("w18-small-no-m2-b2eq18-L2000h3999-q100", 2000, 3999, 100),
        ("w18-small-no-m2-b2eq18-L2000h3082-q0", 2000, 3082, 0),
        ("w18-small-no-m2-b2eq18-L2000h3082-q18", 2000, 3082, 18),
        ("w18-small-no-m2-b2eq17-L1000h1999-q0", 1000, 1999, 0),
        ("w18-small-no-m2-b2eq17-L1000h1999-q18", 1000, 1999, 18),
        ("w18-small-no-m2-b2eq16-L1000h1600-q0", 1000, 1600, 0),
        ("w18-small-no-m2-b2eq16-L1000h1600-q18", 1000, 1600, 18),
    ]
    expected_smallk = {
        ("w18-small-no-m2-b2eq18-L2000h3999-q0", 2000, 3999, 0): (3960, 1),
        ("w18-small-no-m2-b2eq18-L2000h3999-q18", 2000, 3999, 18): (3925, 1),
        ("w18-small-no-m2-b2eq18-L2000h3999-q100", 2000, 3999, 100): (3925, 2),
        ("w18-small-no-m2-b2eq18-L2000h3082-q0", 2000, 3082, 0): (3044, 1),
        ("w18-small-no-m2-b2eq18-L2000h3082-q18", 2000, 3082, 18): (3010, 1),
        ("w18-small-no-m2-b2eq17-L1000h1999-q0", 1000, 1999, 0): (1963, 1),
        ("w18-small-no-m2-b2eq17-L1000h1999-q18", 1000, 1999, 18): (1931, 1),
        ("w18-small-no-m2-b2eq16-L1000h1600-q0", 1000, 1600, 0): (1565, 1),
        ("w18-small-no-m2-b2eq16-L1000h1600-q18", 1000, 1600, 18): (1534, 1),
    }
    seen = set()
    for name, L, h, q in witnesses:
        assert (name, L, h, q) not in seen
        seen.add((name, L, h, q))
        w = make_witness(L, h, q, with_min_kmer=True)
        r = L - 3 - q
        assert r >= U
        assert w["p"] >= L - 2 and 0 <= w["q"] <= L - 3
        assert w["p"] != w["q"]
        assert len(w["W"]) == L - 1
        assert w["W"] == ("A" * (r - U)) + "C" + ("A" * q) + "C" + ("A" * U)
        assert w["m1"] == r - U
        assert w["m2"] == (L - 1) - (U + 1)
        assert w["cW"] == 1, (name, w["cW"])
        case = w["case"]
        if case in ("cert-both-right", "cert-m1-left", "cert-tail-short", "obstruct-only-m2"):
            assert w["b2"] >= U + 1, (name, w["b2"])
            assert w["m2"] >= w["lam"] - w["b2"]
            exp = expected_anchors(w)
            assert w["anchors"] == exp, (name, w["anchors"], exp, case)
            if case == "obstruct-only-m2":
                assert w["cE"] == 2, (name, w["cE"])
            else:
                assert w["cE"] == 1, (name, w["cE"])
        else:
            # small-k structural cases
            assert w["b2"] <= U
            assert w["m2"] < w["lam"] - w["b2"] or w["b2"] == U
            if w["b2"] == U:
                assert w["m2"] == w["lam"] - w["b2"] - 1
            else:
                assert w["m2"] < w["lam"] - w["b2"]
            key = (name, L, h, q)
            assert key in expected_smallk, (name, "missing expected_smallk")
            exp_cE, exp_mk = expected_smallk[key]
            assert w["cE"] == exp_cE, (name, w["cE"], exp_cE)
            assert w["min_kmer"] == exp_mk, (name, w["min_kmer"], exp_mk)
        # min-kmer is always checked when provided
        assert w["min_kmer"] is not None and w["min_kmer"] >= 1
    return True, f"B: {len(witnesses)} witnesses checked"


def check_C() -> tuple[bool, str]:
    # Exhaustive checks over named B2fam ranges.
    ranges = [
        (3000, 5999),
        (4000, 7999),
        (2000, 3999),
        (2000, 3082),
        (1000, 1999),
        (1000, 1600),
    ]
    total = 0
    for L, h in ranges:
        for q in range(0, L - 2):  # q <= L-3
            p = h - 2 - q
            r = L - 3 - q
            if r < U:
                continue
            if p == q:
                continue
            if p < L - 2:
                continue
            w = make_witness(L, h, q, with_min_kmer=False)
            assert w["cW"] == 1, (L, h, q, w["cW"])
            case = boundary_case_u(L, h, q, U)
            assert w["case"] == case
            k = w["k"]
            b2k = w["b2"]
            b1k = w["b1"]
            lam = w["lam"]
            m1 = w["m1"]
            m2 = w["m2"]
            if b2k >= U + 1:
                # main case: Proposition W18-EP
                assert m2 >= lam - b2k
                # anchor restriction
                y0u = w["y0"] + U
                y2u = w["y2"] + U
                # only anchors possible are y0u,y2u
                for a in w["anchors"]:
                    assert a in (y0u, y2u), (L, h, q, a, y0u, y2u)
                if case == "cert-both-right":
                    assert q <= b2k - U - 2
                    assert w["cE"] == 1
                    assert w["anchors"] == [y2u]
                elif case == "cert-m1-left":
                    assert q >= L - 2 - U - b1k
                    assert w["cE"] == 1
                    assert w["anchors"] == [y2u]
                elif case == "obstruct-only-m2":
                    assert b2k - (U + 1) <= q <= L - 3 - U - b1k
                    assert q >= U
                    assert w["cE"] == 2
                    assert sorted(w["anchors"]) == sorted([y0u, y2u])
                elif case == "cert-tail-short":
                    assert b2k - (U + 1) <= q <= L - 3 - U - b1k
                    assert q <= U - 1
                    assert w["cE"] == 1
                    assert w["anchors"] == [y2u]
                else:
                    raise AssertionError((L, h, q, case))
            else:
                # small-k structural: m2 not in right end block
                assert b2k <= U
                if b2k == U:
                    assert m2 == lam - b2k - 1
                else:
                    assert m2 < lam - b2k
                # no formula claimed; just structural sanity
                assert w["cE"] >= 1
            total += 1
    return True, f"C: exhaustive B2fam boundary checks ok ({total} cases)"


def check_L() -> tuple[bool, str]:
    text = NOTE.read_text(encoding="utf-8")
    # markdown links
    bad = []
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        target = m.group(1)
        if target.startswith("http") or target.startswith("#") or target.startswith("mailto:"):
            continue
        path = target.split("#", 1)[0]
        if not path:
            continue
        p = (NOTE.parent / path).resolve()
        if not p.exists():
            bad.append(target)
    assert not bad, bad
    return True, "L: local markdown links resolve"


def mutate_flip() -> list[tuple[str, str, str]]:
    # return (block, original, mutated) mutations that should be caught
    return [
        ("A", "assert b2(kS(5999, 3000)) == 19 == U + 1", "assert b2(kS(5999, 3000)) == 18 == U + 1"),
        ("B", "assert w[\"cW\"] == 1, (name, w[\"cW\"])", "assert w[\"cW\"] == 2, (name, w[\"cW\"])",),
        ("C", "assert sorted(w[\"anchors\"]) == sorted([y0u, y2u])", "assert sorted(w[\"anchors\"]) == [y2u]"),
    ]


def run_all() -> list[tuple[str, bool, str]]:
    results = []
    for name, fn in [("A", check_A), ("B", check_B), ("C", check_C), ("L", check_L)]:
        ok, msg = fn()
        results.append((name, ok, msg))
    return results


def run_mutation_check() -> int:
    # Simple mutation check: apply each mutation to source, run relevant block, expect failure.
    src = Path(__file__).read_text(encoding="utf-8")
    muts = mutate_flip()
    caught = 0
    for block, old, new in muts:
        if old not in src:
            print(f"MUTATION SKIP {block}: pattern not found")
            continue
        mutated = src.replace(old, new, 1)
        ns: dict = {"__file__": __file__, "__name__": "__mutated__"}
        try:
            exec(compile(mutated, str(Path(__file__)), "exec"), ns)
            fn = ns[f"check_{block}"]
            try:
                fn()
                print(f"MUTATION MISS {block}")
            except Exception:
                caught += 1
                print(f"MUTATION CAUGHT {block}")
        except Exception:
            caught += 1
            print(f"MUTATION CAUGHT {block} (compile/load)")
    print(f"mutation summary: caught {caught}/{len(muts)}")
    return 0 if caught == len(muts) else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    if args.mutate:
        return run_mutation_check()

    results = run_all()
    all_ok = True
    for name, ok, msg in results:
        print(f"[{name}] {'PASS' if ok else 'FAIL'} {msg}")
        if not ok:
            all_ok = False
    if all_ok:
        print("OK: verify_506_two_block_band26.py passed (A,B,C,L)")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
