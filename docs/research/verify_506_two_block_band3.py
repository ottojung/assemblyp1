#!/usr/bin/env python3
"""Verifier for two-block-band3-506.md (issue #506 M2, epsilon=1/20).

Checks the symmetric other-C window G_q of B2fam in band L<h<2L.
Stdlib only. Exits 0 on pass.
"""
from __future__ import annotations

import argparse
import os
import re


NOTE = "two-block-band3-506.md"
ROOT = os.path.dirname(os.path.abspath(__file__))


def klog(x: int) -> int:
    j = 0
    p5 = 1
    p4 = 1
    while p5 * 5 <= p4 * 4 * x:
        j += 1
        p5 *= 5
        p4 *= 4
    return j


def kS(h: int, L: int) -> int:
    return min(klog(h), L // 2)


def b1(k: int) -> int:
    return (k + 1) // 2


def b2(k: int) -> int:
    return k // 2


def full(H: int, L: int) -> bool:
    k = min(klog(H), L // 2)
    bitlen = (H * L).bit_length()
    lhs = L * pow(3307, k) * bitlen
    rhs = 32 * H * pow(3136, k)
    return lhs <= rhs


def S_pq(p: int, q: int) -> str:
    return ("A" * p) + "C" + ("A" * q) + "C"


def cyclic_window(S: str, start: int, length: int) -> str:
    n = len(S)
    return "".join(S[(start + i) % n] for i in range(length))


def count_contig(S: str, pat: str) -> int:
    # Fast path for the two-C S_pq words used by this verifier.
    n = len(S)
    m = len(pat)
    # locate C positions in S (at most 2 in our family, but handle generally)
    cpos_S = [i for i, ch in enumerate(S) if ch == 'C']
    cpos_p = [i for i, ch in enumerate(pat) if ch == 'C']
    if len(cpos_S) == 2 and len(cpos_p) <= 2:
        ppos = cpos_S[0]
        h = n
        qrun = cpos_S[1] - cpos_S[0] - 1
        prun = h - 2 - qrun
        # sanity
        assert cpos_S[1] == h - 1
        if len(cpos_p) == 0:
            # all A's
            return (prun - m + 1) + max(qrun - m + 1, 0)
        if len(cpos_p) == 1:
            j = cpos_p[0]
            # match C to ppos
            c = 0
            # anchor y = ppos-j mod h
            def match_at(y):
                for i in range(m):
                    if S[(y + i) % n] != pat[i]:
                        return False
                return True
            if match_at((ppos - j) % n):
                c += 1
            y2 = (h - 1 - j) % n
            if y2 != (ppos - j) % n and match_at(y2):
                c += 1
            return c
        if len(cpos_p) == 2:
            j1, j2 = cpos_p
            gap = j2 - j1 - 1
            c = 0
            # align j1 to ppos
            y = (ppos - j1) % n
            ok = True
            for i in range(m):
                if S[(y + i) % n] != pat[i]:
                    ok = False
                    break
            if ok:
                c += 1
            # align j1 to h-1
            y = (h - 1 - j1) % n
            ok = True
            for i in range(m):
                if S[(y + i) % n] != pat[i]:
                    ok = False
                    break
            if ok and y != (ppos - j1) % n:
                c += 1
            return c
    # generic fallback
    c = 0
    for y in range(n):
        ok = True
        for i in range(m):
            if S[(y + i) % n] != pat[i]:
                ok = False
                break
        if ok:
            c += 1
    return c


def end_pattern_points(F: str, k: int):
    lam = len(F)
    bb1 = b1(k)
    bb2 = b2(k)
    pts = []
    for i in range(bb1):
        pts.append((i, F[i]))
    for i in range(lam - bb2, lam):
        pts.append((i, F[i]))
    seen = {}
    for pos, val in pts:
        if pos in seen:
            assert seen[pos] == val
        seen[pos] = val
    return sorted(seen.items())


def count_subpattern(S: str, points) -> int:
    n = len(S)
    c = 0
    for y in range(n):
        ok = True
        for off, val in points:
            if S[(y + off) % n] != val:
                ok = False
                break
        if ok:
            c += 1
    return c


def anchors_of_subpattern(S: str, points):
    n = len(S)
    out = []
    for y in range(n):
        ok = True
        for off, val in points:
            if S[(y + off) % n] != val:
                ok = False
                break
        if ok:
            out.append(y)
    return out


def min_contig_count(S: str, F: str, k: int) -> tuple[int, int, str]:
    lam = len(F)
    best_c = 10 ** 9
    best_s = -1
    best_pat = ""
    for s in range(0, lam - k + 1):
        pat = F[s:s + k]
        cc = count_contig(S, pat)
        if cc < best_c:
            best_c = cc
            best_s = s
            best_pat = pat
    return best_c, best_s, best_pat


def witness_row(L: int, h: int, p: int, q: int):
    S = S_pq(p, q)
    assert len(S) == h
    assert p + q + 2 == h
    k = kS(h, L)
    lam = L - 1
    y0 = p - L + 2
    y2 = h - L + 1
    G = cyclic_window(S, y2, lam)
    r = L - 3 - q
    assert G == ("A" * r) + "C" + ("A" * q) + "C"
    cG = count_contig(S, G)
    Epts = end_pattern_points(G, k)
    cE = count_subpattern(S, Epts)
    eanchors = anchors_of_subpattern(S, Epts)
    cAk_1C = count_contig(S, ("A" * (k - 1)) + "C")
    cAk = count_contig(S, "A" * k)
    minc, mins, minpat = min_contig_count(S, G, k)
    return {
        "L": L, "h": h, "p": p, "q": q, "k": k, "r": r,
        "b1": b1(k), "b2": b2(k), "cG": cG, "cE": cE,
        "cAk_1C": cAk_1C, "cAk": cAk, "y0": y0, "y2": y2,
        "Eanchors": eanchors, "minContig": minc, "minContigOffset": mins,
        "minContigPat": minpat, "S": S, "G": G,
    }


def check_A(mut: str | None) -> list[str]:
    errs = []
    for L in [400, 500, 1000, 2000, 5000, 10000, 100000, 1000000]:
        v = full(2 * L, L)
        if mut == "A":
            v = True
        if v:
            errs.append(f"A: Full(2*{L}) should be false")
    ks1600 = kS(1600, 1000)
    if mut == "A":
        ks1600 += 1
    if ks1600 != 33:
        errs.append(f"A: k_S(1600,1000)={ks1600} != 33")
    return errs


def check_B(mut: str | None) -> list[str]:
    errs = []
    rows = [
        ("B2-G", 1000, 1600, 1098, 500, dict(cG=1, cE=2, cAk_1C=2, cAk=1534, k=33, case="3b")),
        ("D1-G", 1000, 1600, 1578, 20,  dict(cG=1, cE=2, cAk_1C=1, cAk=1546, k=33, case="3a")),
        ("C1-G", 1000, 1600, 1588, 10,  dict(cG=1, cE=1, cAk_1C=1, cAk=1556, k=33, case="4")),
    ]
    for name, L, h, p, q, expect in rows:
        r = witness_row(L, h, p, q)
        for key, val in expect.items():
            got = r[key] if key in r else None
            if key == "case":
                bb1, bb2 = r["b1"], r["b2"]
                qq = r["q"]
                kk = r["k"]
                if bb2 - 1 <= qq <= L - 3 - bb1:
                    got = "3a" if qq <= kk - 2 else "3b"
                elif qq <= bb2 - 2 or qq >= L - 2 - bb1:
                    got = "4"
                else:
                    got = "other"
            if mut == "B" and name == "D1-G" and key == "cAk_1C":
                got = got + 1
            if got != val:
                errs.append(f"B:{name}:{key} got {got} expected {val}")
        kk = r["k"]
        qq = r["q"]
        pp = r["p"]
        formula_Ak_1C = 1 + (1 if qq >= kk - 1 else 0)
        formula_Ak = (pp - kk + 1) + max(qq - kk + 1, 0)
        if mut == "B" and name == "B2-G":
            formula_Ak_1C = 99
        if r["cAk_1C"] != formula_Ak_1C:
            errs.append(f"B:{name}: cAk_1C formula {r['cAk_1C']} != {formula_Ak_1C}")
        if r["cAk"] != formula_Ak:
            errs.append(f"B:{name}: cAk formula {r['cAk']} != {formula_Ak}")
        # anchor set for end pattern
        if r["Eanchors"] != sorted(set(r["Eanchors"])):
            errs.append(f"B:{name}: anchors not sorted unique")
        if r["y2"] not in r["Eanchors"]:
            errs.append(f"B:{name}: y2 not in end-pattern anchors")
        for a in r["Eanchors"]:
            if a not in (r["y0"], r["y2"]):
                errs.append(f"B:{name}: unexpected anchor {a}")
        # shape
        r_expected = L - 3 - qq
        if r["r"] != r_expected:
            errs.append(f"B:{name}: r {r['r']} != {r_expected}")
        if r["G"] != ("A" * r_expected) + "C" + ("A" * qq) + "C":
            errs.append(f"B:{name}: G_q shape mismatch")
        # contiguous min matches case
        if r["q"] >= kk - 1:
            if r["minContig"] < 2:
                errs.append(f"B:{name}: case3b but minContig={r['minContig']}")
        else:
            if r["minContig"] != 1:
                errs.append(f"B:{name}: case3a/4 but minContig={r['minContig']}")
    return errs


def check_C(mut: str | None) -> list[str]:
    errs = []
    L = 1000
    for h in [1200, 1600, 1999]:
        k = kS(h, L)
        bb1, bb2 = b1(k), b2(k)
        q_lo = 0
        q_hi = min(L - 3, h - L)
        for q in range(q_lo, q_hi + 1):
            p = h - 2 - q
            if p < L - 2:
                continue
            S = S_pq(p, q)
            lam = L - 1
            y0 = p - L + 2
            y2 = h - L + 1
            G = cyclic_window(S, y2, lam)
            r = L - 3 - q
            if G != ("A" * r) + "C" + ("A" * q) + "C":
                errs.append(f"C:h={h},q={q}: G_q shape mismatch")
                return errs
            cG = count_contig(S, G)
            cE = count_subpattern(S, end_pattern_points(G, k))
            cAk_1C = count_contig(S, ("A" * (k - 1)) + "C")
            cAk = count_contig(S, "A" * k)

            exp_cG = 1 if p != q else cG  # p==q rare endpoint
            exp_cAk_1C = 1 + (1 if q >= k - 1 else 0)
            exp_cAk = (p - k + 1) + max(q - k + 1, 0)
            in_case3 = (bb2 - 1 <= q <= L - 3 - bb1)
            in_case4 = (q <= bb2 - 2) or (q >= L - 2 - bb1)
            exp_cE = 2 if in_case3 else 1
            if mut == "C" and h == 1600 and q == 20:
                exp_cAk_1C = 2

            if p != q and cG != exp_cG:
                errs.append(f"C:h={h},q={q}: cG {cG} != {exp_cG}")
                return errs
            if cAk_1C != exp_cAk_1C:
                errs.append(f"C:h={h},q={q}: cAk_1C {cAk_1C} != {exp_cAk_1C}")
                return errs
            if cAk != exp_cAk:
                errs.append(f"C:h={h},q={q}: cAk {cAk} != {exp_cAk}")
                return errs
            if cE != exp_cE:
                errs.append(f"C:h={h},q={q}: cE {cE} != {exp_cE}")
                return errs
            # end-pattern anchors subset of {y0,y2}
            eanchors = anchors_of_subpattern(S, end_pattern_points(G, k))
            for a in eanchors:
                if a not in (y0 % h, y2 % h):
                    errs.append(f"C:h={h},q={q}: bad anchor {a}")
                    return errs
            if (y2 % h) not in eanchors:
                errs.append(f"C:h={h},q={q}: y2 missing")
                return errs
            # case split: 3b means end pattern and A^{k-1}C both shadowed, A^k never certifies
            if in_case3 and q >= k - 1:
                if not (cE >= 2 and cAk_1C >= 2 and cAk >= 2):
                    errs.append(f"C:h={h},q={q}: case3b but some count <2")
                    return errs
            if in_case3 and q <= k - 2:
                if cAk_1C != 1:
                    errs.append(f"C:h={h},q={q}: case3a but cAk_1C!=1")
                    return errs
            if in_case4:
                if cE != 1:
                    errs.append(f"C:h={h},q={q}: case4 but cE!=1")
                    return errs
    return errs


def check_L(mut: str | None) -> list[str]:
    errs = []
    path = os.path.join(ROOT, NOTE)
    text = open(path, encoding="utf-8").read()
    if mut == "L":
        text += "\n[broken](./no-such-file-506.md)\n"
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", text):
        link = m.group(1)
        if link.startswith("http") or link.startswith("#") or link.startswith("mailto:"):
            continue
        link = link.split("#")[0]
        if not link:
            continue
        target = os.path.join(ROOT, link)
        if not os.path.exists(target):
            errs.append(f"L: broken link {link}")
    return errs


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", choices=["A", "B", "C", "L"])
    args = ap.parse_args()
    blocks = [("A", check_A), ("B", check_B), ("C", check_C), ("L", check_L)]
    all_errs = []
    for name, fn in blocks:
        errs = fn(args.mutate if args.mutate == name else None)
        all_errs.extend(errs)
        if errs:
            for e in errs:
                print(f"FAIL: {e}")
        else:
            print(f"OK: block {name}")
    if args.mutate:
        if all_errs:
            print(f"OK: --mutate {args.mutate} caught {len(all_errs)} issue(s)")
            return 0
        print(f"FAIL: --mutate {args.mutate} was not caught")
        return 1
    if all_errs:
        print(f"FAIL: {len(all_errs)} issue(s)")
        return 1
    print("OK: verify_506_two_block_band3.py passed (A,B,C,L)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
