#!/usr/bin/env python3
"""Independent audit verifier for x10-o1-sharelen-506.md.

Checks only the concrete finite/boundary claims named in the note.
No analytical proof is checked. Stdlib only, no imports from the packet.
No floating point in decisions.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
import resource

CHECKS = 0


def ok(name: str, cond: bool) -> None:
    global CHECKS
    if not cond:
        raise AssertionError(f"FAILED: {name}")
    CHECKS += 1


def window_at(word: str, x: int, L: int) -> tuple[str, ...]:
    n = len(word)
    return tuple(word[(x + i) % n] for i in range(L))


def pattern_counts(word: str, A: tuple[int, ...]) -> dict[tuple[str, ...], int]:
    n = len(word)
    out: dict[tuple[str, ...], int] = {}
    for x in range(n):
        p = tuple(word[(x + a) % n] for a in A)
        out[p] = out.get(p, 0) + 1
    return out


def norm_counts(word: str, A: tuple[int, ...]) -> dict[tuple[str, ...], Fraction]:
    n = len(word)
    raw = pattern_counts(word, A)
    return {k: Fraction(v, n) for k, v in raw.items()}


def equal_norm_deg(C: str, Y: str, r: int, L: int) -> bool:
    for A in combinations(range(L), r):
        if norm_counts(C, tuple(A)) != norm_counts(Y, tuple(A)):
            return False
    return True


def simple_cycle(word: str, L: int) -> bool:
    # simple at window length L means all (L-1)-mers are distinct
    m = L - 1
    n = len(word)
    seen = []
    for x in range(n):
        v = tuple(word[(x + i) % n] for i in range(m))
        if v in seen:
            return False
        seen.append(v)
    return True


def shared_vertices(C: str, Y: str, L: int) -> list[tuple[str, ...]]:
    m = L - 1
    vC = {tuple(C[(x + i) % len(C)] for i in range(m)) for x in range(len(C))}
    vY = {tuple(Y[(x + i) % len(Y)] for i in range(m)) for x in range(len(Y))}
    return sorted(vC & vY)


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)


def block_lemma_2_2_boundary() -> None:
    # Imported rig Thm 2.1 sharpness: simple C, non-simple Y, equal normalized degree-2, different lengths.
    L = 5
    C = "0011"
    Y = C * 3
    ok("C is simple at L=5", simple_cycle(C, L))
    ok("Y is not simple at L=5", not simple_cycle(Y, L))
    ok("C,Y equal normalized degree 2", equal_norm_deg(C, Y, 2, L))
    ok("lengths differ 4!=12", len(C) != len(Y))
    ok("min(p,q)=4 <= L-1 but p!=q shows simplicity needed", min(len(C), len(Y)) <= L - 1)

    # Lemma 2.2 arithmetic contrapositive: p>=L and q<=L-1 impossible if p==q.
    for L0 in range(2, 15):
        for p in range(L0, L0 + 30):
            for q in range(1, L0):
                ok(f"no equality p>=L>q L={L0} p={p} q={q}", not (p == q))
                ok(f"min is q", min(p, q) == q <= L0 - 1)

    # Rig Prop 2.5 boundary examples (non-simple unequal-length degree-2 equal group).
    L5 = 5
    A = "001011"
    B = "001101"
    C12a = "001011001101"
    C12b = "001011010011"
    for name, w in [("A", A), ("B", B)]:
        ok(f"{name} simple L5", simple_cycle(w, L5))
    for name, w in [("C12a", C12a), ("C12b", C12b)]:
        ok(f"{name} not simple L5", not simple_cycle(w, L5))
    ok("A,C12a different lengths", len(A) == 6 and len(C12a) == 12)
    ok("A,C12a equal normalized degree 2", equal_norm_deg(A, C12a, 2, L5))
    ok("A,C12b equal normalized degree 2", equal_norm_deg(A, C12b, 2, L5))
    ok("B,C12a equal normalized degree 2", equal_norm_deg(B, C12a, 2, L5))
    ok("not simple-simple unequal pair", not (simple_cycle(A, L5) and simple_cycle(C12a, L5)))

    # A simple same-length nontrivial sanity (not equal degree-2, but simple).
    ok("0001 simple L4", simple_cycle("0001", 4))
    ok("0011 simple L4", simple_cycle("0011", 4))
    ok("0001 and 0011 not degree-2 equal at L4", not equal_norm_deg("0001", "0011", 2, 4))


def block_degree1_propagation() -> None:
    # Equal normalized degree-2 implies equal normalized degree-1 by marginalization.
    C = "001011"
    Y = "001011001101"
    L = 5
    ok("boundary pair degree-2 equal", equal_norm_deg(C, Y, 2, L))
    ok("boundary pair degree-1 equal", equal_norm_deg(C, Y, 1, L))
    # explicit marginalization identity
    for t in range(1, L):
        tc = pattern_counts(C, (0, t))
        ty = pattern_counts(Y, (0, t))
        mc: dict[tuple[str, ...], int] = {}
        my: dict[tuple[str, ...], int] = {}
        for (a, b), v in tc.items():
            mc[(a,)] = mc.get((a,), 0) + v
        for (a, b), v in ty.items():
            my[(a,)] = my.get((a,), 0) + v
        ok(f"marginalize C t={t}", mc == pattern_counts(C, (0,)))
        ok(f"marginalize Y t={t}", my == pattern_counts(Y, (0,)))
    # same-length simple pair sanity
    C2 = "00010111"
    Y2 = "00011101"
    ok("C2 simple L5", simple_cycle(C2, 5))
    ok("Y2 simple L5", simple_cycle(Y2, 5))
    if equal_norm_deg(C2, Y2, 2, 5):
        ok("degree2=>degree1 for C2,Y2", equal_norm_deg(C2, Y2, 1, 5))


def block_fine_wilf_automatic() -> None:
    # Lemma 2.2 remark: p,q >= L implies p+q-gcd(p,q) >= max(p,q) >= L.
    for L in range(2, 40):
        for p in range(L, L + 12):
            for q in range(L, L + 12):
                g = gcd(p, q)
                fw = p + q - g
                ok(f"FW >= max p={p} q={q}", fw >= max(p, q))
                ok(f"FW >= L p={p} q={q} L={L}", fw >= L)


def block_shared_one_boundary() -> None:
    # Lens note / share note boundary: degree-2-only shared-one equal-length pair.
    L = 6
    C = "0001011"
    Y = "0001101"
    ok("C simple L6", simple_cycle(C, L))
    ok("Y simple L6", simple_cycle(Y, L))
    ok("same length 7", len(C) == 7 and len(Y) == 7)
    ok("p,q >= L", len(C) >= L and len(Y) >= L)
    ok("degree-2 equal", equal_norm_deg(C, Y, 2, L))
    ok("degree-3 not equal", not equal_norm_deg(C, Y, 3, L))
    sv = shared_vertices(C, Y, L)
    ok("exactly one shared vertex", len(sv) == 1)
    ok("shared vertex value pinned", sv[0] == tuple("10001"))

    # not a length-rigidity counterexample (equal length)
    ok("equal length so not length-rigidity counterexample", len(C) == len(Y))

    # sanity: degree-1 equal too
    ok("degree-1 equal", equal_norm_deg(C, Y, 1, L))


def block_rotation_window() -> None:
    p = 401
    L = 400
    # prime check small
    ok("401 is odd prime candidate", p % 2 == 1)
    is_prime = True
    d = 3
    while d * d <= p:
        if p % d == 0:
            is_prime = False
            break
        d += 2
    ok("401 is prime", is_prime)
    ok("window condition L >= floor(2p/3)+1", L >= (2 * p) // 3 + 1)
    ok("floor(2*401/3)+1 == 268", (2 * p) // 3 + 1 == 268)

    # composite boundary: window can hold but rotation theorem not imported.
    p2 = 9
    L2 = 7
    ok("9 composite", any(p2 % k == 0 for k in range(2, p2)))
    ok("composite window can hold", L2 >= (2 * p2) // 3 + 1)


def block_gcd_remark() -> None:
    # Cor 2.4 remark: for simple cycles of lengths >=2, equal normalized degree-1 marginals
    # force gcd(p,q) > 1. Reason: gcd(p,q)==1 would force constant letter distribution.
    # We verify the finite consequence on small simple binary cycles.
    def letter_counts(w: str) -> dict[str, int]:
        out: dict[str, int] = {}
        for c in w:
            out[c] = out.get(c, 0) + 1
        return out

    # Exhaustive small check: simple binary cycles at L=4, lengths 4..8.
    L = 4
    # generate simple cycles as Lyndon-like representatives by brute force small n
    words = []
    for n in range(4, 9):
        for bits in product('01', repeat=n):
            w = ''.join(bits)
            # canonical rotation
            rots = [w[i:] + w[:i] for i in range(n)]
            if min(rots) != w:
                continue
            if simple_cycle(w, L):
                words.append(w)
    ok("found some simple cycles", len(words) > 5)
    for i, C in enumerate(words):
        for Y in words[i:]:
            p, q = len(C), len(Y)
            if gcd(p, q) != 1:
                continue
            # if gcd==1 and degree-1 equal, that would mean constant - impossible for simple nontrivial
            if equal_norm_deg(C, Y, 1, L):
                # then must be constant-like impossible; check directly
                # constant distribution means all one letter
                cc = letter_counts(C)
                cy = letter_counts(Y)
                ok(f"gcd1 equal-degree1 implies degenerate C={C} Y={Y}", len(cc) == 1 and len(cy) == 1)
    # direct algebraic sanity: gcd(3,5)=1, equal degree-1 rational distribution => integer => constant
    # p=3,q=5: alpha_0 = k/3 = j/5 => 5k=3j => 3|k => k in {0,3}
    ok("algebraic sanity gcd(3,5)", gcd(3, 5) == 1)


def main() -> None:
    blocks = [
        ("A", block_lemma_2_2_boundary),
        ("B", block_degree1_propagation),
        ("C", block_fine_wilf_automatic),
        ("D", block_shared_one_boundary),
        ("E", block_rotation_window),
        ("F", block_gcd_remark),
    ]
    for name, fn in blocks:
        before = CHECKS
        fn()
        print(f"block [{name}]: {CHECKS - before} checks passed")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"verify_506_x10_o1_sharelen_audit: OK ({CHECKS} checks, peak RSS {peak} kB)")


if __name__ == "__main__":
    main()
