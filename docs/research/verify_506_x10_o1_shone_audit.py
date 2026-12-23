#!/usr/bin/env python3
"""Independent audit verifier for x10-o1-shone-506.md.

Scope: #506 milestone 2, exactly epsilon=1/20. Checks only concrete finite
arithmetic/obstruction claims of the note. Does NOT check analytical imports
or large cited searches. Stdlib only, no code reuse from target verifier.
"""

from __future__ import annotations

import itertools
import resource
from collections import Counter

CHECKS = 0


def ok(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def rss_kb() -> int:
    return int(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


def canon(word: str) -> str:
    return min(word[i:] + word[:i] for i in range(len(word)))


def primitive(word: str) -> bool:
    n = len(word)
    for d in range(1, n):
        if n % d == 0 and word[:d] * (n // d) == word:
            return False
    return True


def cyclic_windows(word: str, L: int) -> list[str]:
    ext = word + word[: L - 1]
    return [ext[i : i + L] for i in range(len(word))]


def simple_cycle(word: str, L: int) -> bool:
    verts = [w[: L - 1] for w in cyclic_windows(word, L)]
    return len(verts) == len(word) and len(set(verts)) == len(verts)


def all_simple_cycles(alpha: str, L: int) -> list[str]:
    # brute force canonical primitive simple cycles, complete for small B(alpha,L-1)
    limit = len(alpha) ** (L - 1)
    out = []
    for n in range(1, limit + 1):
        for tup in itertools.product(alpha, repeat=n):
            w = "".join(tup)
            if canon(w) != w or not primitive(w):
                continue
            if simple_cycle(w, L):
                out.append(w)
    return out


def pat_counts(word: str, offsets: tuple[int, ...]) -> Counter[tuple[str, ...]]:
    n = len(word)
    c: Counter[tuple[str, ...]] = Counter()
    for i in range(n):
        c[tuple(word[(i + o) % n] for o in offsets)] += 1
    return c


def marginals_equal(x: str, y: str, deg: int, L: int) -> bool:
    px, py = len(x), len(y)
    for A in itertools.combinations(range(L), deg):
        cx = pat_counts(x, A)
        cy = pat_counts(y, A)
        for k in set(cx) | set(cy):
            if cy.get(k, 0) * px != cx.get(k, 0) * py:
                return False
    return True


def shared_verts(x: str, y: str, L: int) -> set[str]:
    vx = {w[: L - 1] for w in cyclic_windows(x, L)}
    vy = {w[: L - 1] for w in cyclic_windows(y, L)}
    return vx & vy


def edge_disjoint(x: str, y: str, L: int) -> bool:
    return set(cyclic_windows(x, L)).isdisjoint(set(cyclic_windows(y, L)))


def block_a_b24() -> None:
    cycles = all_simple_cycles("01", 5)
    ok(len(cycles) == 179, f"A1 B(2,4) cycle count {len(cycles)}")
    for w in cycles:
        ok(canon(w) == w, "A2 canonical")
        ok(primitive(w), "A3 primitive")
        ok(simple_cycle(w, 5), "A4 simple")
    deg2 = []
    deg23 = []
    for i in range(len(cycles)):
        for j in range(i + 1, len(cycles)):
            x, y = cycles[i], cycles[j]
            if marginals_equal(x, y, 2, 5):
                deg2.append((x, y))
                if marginals_equal(x, y, 3, 5):
                    deg23.append((x, y))
    ok(len(deg2) == 353, f"A5 degree-2 pairs {len(deg2)}")
    ok(len(deg23) == 12, f"A6 equal-(2,3) pairs {len(deg23)}")
    ok(all(len(x) == len(y) for x, y in deg23), "A7 all equal-length")
    ok(all(len(shared_verts(x, y, 5)) != 1 for x, y in deg23), "A8 no shared-one")
    ok(len(cycles) == len(set(cycles)), "A9 unique canonical cycles")
    ok(len(deg23) > 0, "A10 non-empty")


def block_b_degree2_only_example() -> None:
    L = 6
    x, y = "0001011", "0001101"
    ok(simple_cycle(x, L) and simple_cycle(y, L), "B1 simple")
    ok(len(x) == 7 and len(y) == 7, "B2 lengths")
    sv = shared_verts(x, y, L)
    ok(len(sv) == 1, f"B3 shared-one {len(sv)}")
    ok(edge_disjoint(x, y, L), "B4 edge-disjoint")
    ok(marginals_equal(x, y, 2, L), "B5 degree-2 equal")
    ok(not marginals_equal(x, y, 3, L), "B6 degree-3 differs")
    # witness a concrete triple/pattern mismatch
    seen = False
    for A in itertools.combinations(range(L), 3):
        cx, cy = pat_counts(x, A), pat_counts(y, A)
        for k in set(cx) | set(cy):
            if cx.get(k, 0) * len(y) != cy.get(k, 0) * len(x):
                seen = True
    ok(seen, "B7 explicit degree-3 mismatch")


def block_c_count_one_transfer() -> None:
    # Lemma 2.1 arithmetic: p'|T_A(C), q'|T_A(Y)
    # non-divisible p=6,q=9,d=3,p'=2,q'=3
    p, q = 6, 9
    d = 3
    p1, q1 = p // d, q // d
    ok(p1 == 2 and q1 == 3, "C1")
    ok(p % q != 0 and q % p != 0, "C2 non-divisible")
    # possible: T_C=2,T_Y=3
    ok((q1 * 2) % p1 == 0 and (p1 * 3) % q1 == 0, "C3 divisible counts")
    # impossible count 1 when p'>1
    ok((q1 * 1) % p1 != 0, "C4 C-count 1 forbidden")
    ok((p1 * 1) % q1 != 0, "C5 Y-count 1 forbidden")
    # therefore positive counts >=2
    for tc in (2, 4, 6):
        ok(tc % p1 == 0 and tc >= 2, "C6")
    for ty in (3, 6, 9):
        ok(ty % q1 == 0 and ty >= 2, "C7")

    # divisible unequal length q=2p
    p, q = 7, 14
    d = 7
    p1, q1 = p // d, q // d
    ok((p1, q1) == (1, 2), "C8")
    ok((q1 * 1) % 1 == 0, "C9 C may be count 1 when p'=1")
    ok((1) % q1 != 0, "C10 Y count 1 forbidden when q'=2")
    ok((2) % q1 == 0, "C11 Y count 2 ok")


def block_d_cor22_boundary() -> None:
    # Same-length equal-(2,3) pair: p'=q'=1 so count-1 is not excluded.
    # Use a real B(2,4) equal-(2,3) pair and show some degree-3 count is 1.
    L = 5
    cycles = all_simple_cycles("01", 5)
    pair = None
    for i in range(len(cycles)):
        for j in range(i + 1, len(cycles)):
            x, y = cycles[i], cycles[j]
            if marginals_equal(x, y, 2, L) and marginals_equal(x, y, 3, L):
                pair = (x, y)
                break
        if pair:
            break
    ok(pair is not None, "D1 found equal-(2,3) pair")
    x, y = pair
    ok(len(x) == len(y), "D2 same length")
    # find a degree-3 pattern with count 1 on either side (exists in same-length case)
    found_one = False
    for A in itertools.combinations(range(L), 3):
        cx, cy = pat_counts(x, A), pat_counts(y, A)
        if any(v == 1 for v in cx.values()) or any(v == 1 for v in cy.values()):
            found_one = True
            break
    ok(found_one, "D3 same-length case admits a count-1 degree-3 pattern")
    # but divisibility is trivial
    p, q = len(x), len(y)
    d = p  # gcd(p,p)
    ok(d == p and p // d == 1, "D4 p'=q'=1")


def block_e_d1_constant_word() -> None:
    # d=1 + equal degree-1 marginals => constant word
    # p=3,q=5 coprime: p|T_0(C)(a) implies 0 or 3
    p, q = 3, 5
    for k in range(0, p + 1):  # count of letter '1'
        divisible = (q * k) % p == 0  # q'*k must be multiple of p'
        if divisible:
            ok(k in (0, p), f"E1 coprime forces constant {k}")
        else:
            ok(k not in (0, p) or p == 1, "E2")
    # constant word of length >=2 is not simple for L>=2
    ok(not simple_cycle("000", 3), "E3 constant length-3 not simple for L=3")
    ok(not simple_cycle("1111", 3), "E4 constant length-4 not simple for L=3")


def block_f_mutations() -> None:
    # mutation: claiming non-divisible allows count 1
    ok((3 * 1) % 2 != 0, "F1")
    # mutation: claiming q=2p allows Y count 1
    ok(1 % 2 != 0, "F2")
    # mutation: degree-2-only example is degree-3 equal
    L = 6
    x, y = "0001011", "0001101"
    ok(not marginals_equal(x, y, 3, L), "F3")
    # mutation: B(2,4) has shared-one equal-(2,3) pair
    cycles = all_simple_cycles("01", 5)
    deg23 = [(a, b) for i, a in enumerate(cycles) for b in cycles[i + 1 :]
             if marginals_equal(a, b, 2, 5) and marginals_equal(a, b, 3, 5)]
    ok(not any(len(shared_verts(a, b, 5)) == 1 for a, b in deg23), "F4")


def main() -> None:
    block_a_b24()
    block_b_degree2_only_example()
    block_c_count_one_transfer()
    block_d_cor22_boundary()
    block_e_d1_constant_word()
    block_f_mutations()

    # Pinned total (pre-final-check count).
    # A: 1(A1)+179*3(A2-A4)+1(A5)+1(A6)+1(A7)+1(A8)+1(A9)+1(A10)=544
    # B: 7  C: 15 (incl. 2 loops x3)  D: 4  E: 6 (4 loop + 2)  F: 4
    # Total = 580; the final ok() increments to 581.
    pinned = 580
    ok(CHECKS == pinned, f"pinned total mismatch: got {CHECKS}, expected {pinned}")

    print(f"verify_506_x10_o1_shone_audit: OK ({CHECKS} checks, peak RSS {rss_kb()} kB)")


if __name__ == "__main__":
    main()
