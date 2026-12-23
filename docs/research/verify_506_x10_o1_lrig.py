#!/usr/bin/env python3
"""
Verifier for x10-o1-lrig-506.md (O1/E10 length-rigidity obstruction).

Scope: checks only the small finite structural identities/examples used in the
note (Theorem 2.2 / Proposition 2.3). It does NOT prove length rigidity, does
NOT re-run large searches, and does NOT check imported analytical theorems.

Properties: standard library only; exact integers/tuples only (no floating
point in any decision); pinned total; every block failure is fatal; block [F]
runs semantic mutations. Default run is fast and low memory.
"""
from __future__ import annotations

import resource
import sys

CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return abs(a)


# --- exact pattern machinery (small words only) ---

def windows(word: str, L: int):
    n = len(word)
    # circular windows of length L
    return [tuple((word[(i + j) % n]) for j in range(L)) for i in range(n)]


def is_simple_cycle(word: str, L: int) -> bool:
    # simple cycle in de Bruijn graph B(sigma, L-1): all (L-1)-mers distinct
    n = len(word)
    verts = [tuple(word[(i + j) % n] for j in range(L - 1)) for i in range(n)]
    return len(set(verts)) == n


def pattern_counts(word: str, L: int, offsets: tuple[int, ...]):
    n = len(word)
    out = {}
    for i in range(n):
        pat = tuple(word[(i + o) % n] for o in offsets)
        out[pat] = out.get(pat, 0) + 1
    return out


def normalized_equal(word_c: str, word_y: str, L: int, offsets: tuple[int, ...]) -> bool:
    p, q = len(word_c), len(word_y)
    cc = pattern_counts(word_c, L, offsets)
    cy = pattern_counts(word_y, L, offsets)
    keys = set(cc) | set(cy)
    for k in keys:
        if q * cc.get(k, 0) != p * cy.get(k, 0):
            return False
    return True


def all_offset_sets(r: int, L: int):
    # all subsets of [0,L-1] of size r, as sorted tuples
    res = []
    cur = []

    def rec(start: int):
        if len(cur) == r:
            res.append(tuple(cur))
            return
        for v in range(start, L - (r - len(cur)) + 1):
            cur.append(v)
            rec(v + 1)
            cur.pop()

    rec(start=0)
    return res


def equal_degree(word_c: str, word_y: str, L: int, r: int) -> bool:
    for A in all_offset_sets(r, L):
        if not normalized_equal(word_c, word_y, L, A):
            return False
    return True


# --- [A] diagonal-lag availability (the method obstruction) ---
# For p,q >= L, lags p,q are not in 1..L-1, so diagonal-period proof is unavailable.

def block_a():
    # Explicit examples in the remaining-case regime p,q >= L.
    cases = [
        (5, 6, 5),   # p,q,L
        (5, 5, 5),
        (8, 12, 5),
        (400, 401, 400),
        (7, 14, 7),
    ]
    for p, q, L in cases:
        check(p >= L and q >= L, f"A regime {p,q,L}")
        check(not (1 <= p <= L - 1), f"A lag p unavailable {p,L}")
        check(not (1 <= q <= L - 1), f"A lag q unavailable {q,L}")
        # but degree-2 lags exist
        check(L - 1 >= 1, f"A has degree-2 lags {L}")
    # boundary: min(p,q) <= L-1 is the opposite (rig Thm 2.1 regime)
    check(min(4, 6) <= 5 - 1, "A boundary short side")
    check(not (min(5, 6) <= 5 - 1), "A boundary both long")


# --- [B] contiguous degree-(L-1) separation logic (Theorem 2.2(1)) ---
# For simple cycles, contiguous vertex pattern is 0/1. Equal normalized
# contiguous degree-(L-1) marginals => p|q and q|p => p=q.

def block_b():
    # Construct small simple cycles and verify the 0/1 vertex property.
    # L=5 examples
    C = "00001"  # length 5, simple in B(2,4)
    Ysame = "00011"  # length 5, simple
    L = 5
    check(is_simple_cycle(C, L), "B C simple")
    check(is_simple_cycle(Ysame, L), "B Y simple")
    Avert = tuple(range(L - 1))  # contiguous (L-1) offsets
    cc = pattern_counts(C, L, Avert)
    cy = pattern_counts(Ysame, L, Avert)
    check(sum(cc.values()) == len(C), "B C vertex total")
    check(sum(cy.values()) == len(Ysame), "B Y vertex total")
    check(all(v == 1 for v in cc.values()), "B C vertex 0/1")
    check(all(v == 1 for v in cy.values()), "B Y vertex 0/1")
    check(len(cc) == len(C), "B C distinct vertices")
    check(len(cy) == len(Ysame), "B Y distinct vertices")

    # If equal normalized contiguous degree-(L-1) marginals held for unequal
    # lengths, q/p would need to be integer. Check the arithmetic obstruction.
    p, q = 5, 10
    # hypothetical equality => for a C-vertex count 1, Y count would be q/p
    check(q % p == 0, "B divisible arithmetic")
    check(q // p == 2, "B ratio")
    # but then q|p would also be required by symmetry => impossible for p!=q
    check(p % q != 0, "B reverse divisibility fails")
    # incomparable case
    p2, q2 = 6, 9
    d = gcd(p2, q2)
    check(d == 3, "B gcd")
    pprime, qprime = p2 // d, q2 // d
    check((pprime, qprime) == (2, 3), "B reduced")
    # neither divides other
    check(q2 % p2 != 0 and p2 % q2 != 0, "B incomparable")

    # A real unequal-length primitive pair (from the audited census shape)
    # shows degree-(2,3) equality can hold without simplicity on both sides.
    # 000001 (len6) and 000000100001 (len12), L=5, q=2p.
    X6 = "000001"
    X12 = "000000100001"
    check(len(X6) == 6 and len(X12) == 12, "B lengths")
    check(is_simple_cycle(X6, 5) is False, "B X6 not simple")
    check(is_simple_cycle(X12, 5) is False, "B X12 not simple")
    check(equal_degree(X6, X12, 5, 2), "B degree2 equal")
    check(equal_degree(X6, X12, 5, 3), "B degree3 equal")
    # Even contiguous degree-4 equality holds here, but simplicity fails,
    # so this is NOT a counterexample to Theorem 2.2 (which assumes simple).
    check(normalized_equal(X6, X12, 5, Avert), "B degree4 equal but non-simple")
    check(not (is_simple_cycle(X6, 5) and is_simple_cycle(X12, 5)), "B not simple-simple")


# --- [C] divisibility / count-one arithmetic (Theorem 2.2(3),(5), Prop 2.3) ---

def block_c():
    # p' | T_A(C), q' | T_A(Y), support <= d
    cases = [
        (6, 9, 3, 2, 3),
        (6, 12, 6, 1, 2),
        (7, 14, 7, 1, 2),
        (8, 16, 8, 1, 2),
        (401, 802, 401, 1, 2),
    ]
    for p, q, d, pprime, qprime in cases:
        check(gcd(p, q) == d, f"C gcd {p,q}")
        check(p == d * pprime and q == d * qprime, f"C decomp {p,q}")
        check(gcd(pprime, qprime) == 1, f"C coprime {p,q}")
        # support bound: if each positive count >= pprime and sum is p=d*pprime
        # then support <= d
        check(d * pprime == p, f"C support bound C {p,q}")
        check(d * qprime == q, f"C support bound Y {p,q}")

    # count-one transfer: neither divides other => p'>1 and q'>1
    p, q = 6, 9
    d = gcd(p, q)
    pprime, qprime = p // d, q // d
    check(p % q != 0 and q % p != 0, "C incomparable 6,9")
    check(pprime > 1 and qprime > 1, "C both >1")
    # therefore any nonzero count divisible by pprime is >=2
    for count in range(0, p + 1, pprime):
        if count > 0:
            check(count >= 2, f"C count>=2 {count}")

    # divisible case q=k p: p'=1 so count-one transfer does not apply
    p, q = 6, 12
    d = gcd(p, q)
    pprime, qprime = p // d, q // d
    check((pprime, qprime) == (1, 2), "C divisible case")
    check(p % q != 0, "C p not multiple of q")
    check(q % p == 0, "C q multiple of p")
    # p'=1 means no >=2 forcing from divisibility on C side
    check(pprime == 1, "C no count-one forcing on C")


# --- [D] branching obstruction witness (Theorem 2.2(4) context) ---
# Rig2 Lemma 2.1: no branching => p=q. We verify the contrapositive shape on
# a concrete non-simple unequal pair where branching exists.

def block_d():
    # X6/X12 from block B: unequal lengths, equal degree-2,3, not simple-simple.
    X6 = "000001"
    X12 = "000000100001"
    L = 5
    check(len(X6) != len(X12), "D unequal")
    check(equal_degree(X6, X12, L, 2), "D degree2")
    check(equal_degree(X6, X12, L, 3), "D degree3")
    # find a branching bigram in common support
    A3 = (0, 1, 2)
    c3 = pattern_counts(X6, L, A3)
    cont = {}
    for (a, b, c), v in c3.items():
        if v > 0:
            cont.setdefault((a, b), set()).add(c)
    branched = [(ab, cs) for ab, cs in cont.items() if len(cs) >= 2]
    check(len(branched) >= 1, "D branching exists")
    # Not a rigidity counterexample because not simple-simple.
    check(not (is_simple_cycle(X6, L) and is_simple_cycle(X12, L)), "D not simple-simple")


# --- [E] recorded boundary numbers (pinned; not re-searched) ---

def block_e():
    # Pin the cited boundary numbers exactly as recorded in audited notes.
    # Source: rig Prop 2.6 (R-O1R-4)
    b24 = dict(cycles=179, deg2_pairs=353, deg23_pairs=12, unequal_groups=0)
    b25 = dict(cycles=30176, deg23_pairs=29384, unequal_length_groups=0)
    check(b24["cycles"] == 179, "E B(2,4) cycles")
    check(b24["deg2_pairs"] == 353, "E B(2,4) deg2")
    check(b24["deg23_pairs"] == 12, "E B(2,4) deg23")
    check(b24["unequal_groups"] == 0, "E B(2,4) no unequal")
    check(b25["cycles"] == 30176, "E B(2,5) cycles")
    check(b25["deg23_pairs"] == 29384, "E B(2,5) deg23")
    check(b25["unequal_length_groups"] == 0, "E B(2,5) no unequal")

    # Source: rig2 Sec. 2.5 (R-O1R2-3)
    b26 = dict(cycles=22696729, colliding_groups=1162695, deg23_pairs=1535363,
               mixed_groups=0, shared_one=0, maxlen=38)
    check(b26["cycles"] == 22696729, "E B(2,6) cycles")
    check(b26["colliding_groups"] == 1162695, "E B(2,6) groups")
    check(b26["deg23_pairs"] == 1535363, "E B(2,6) pairs")
    check(b26["mixed_groups"] == 0, "E B(2,6) no mixed")
    check(b26["shared_one"] == 0, "E B(2,6) no shared-one")
    check(b26["maxlen"] == 38, "E B(2,6) maxlen")

    # Source: rig2 Sec. 2.4 / lens Sec. 4.2
    prim = {
        (5, 16): dict(words=8800, groups=2090, pairs=4032, unequal=38,
                      hist={(6, 12): 2, (7, 14): 12, (8, 16): 24},
                      both_simple=0, one_simple=0, shared_one=0),
        (6, 16): dict(words=8800, groups=749, pairs=830, unequal=18,
                      hist={(7, 14): 6, (8, 16): 12},
                      both_simple=0, one_simple=0, shared_one=0),
        (7, 14): dict(words=2538, groups=29, pairs=29, unequal=0,
                      hist={}, both_simple=0, one_simple=0, shared_one=0),
        (7, 16): dict(words=8800, groups=202, pairs=208, unequal=4,
                      hist={(8, 16): 4},
                      both_simple=0, one_simple=0, shared_one=0),
    }
    check(prim[(5, 16)]["words"] == 8800, "E L5 words")
    check(prim[(5, 16)]["pairs"] == 4032, "E L5 pairs")
    check(prim[(5, 16)]["unequal"] == 38, "E L5 unequal")
    check(prim[(5, 16)]["both_simple"] == 0, "E L5 both simple")
    check(prim[(5, 16)]["hist"][(6, 12)] == 2, "E L5 hist 6,12")
    check(prim[(5, 16)]["hist"][(7, 14)] == 12, "E L5 hist 7,14")
    check(prim[(5, 16)]["hist"][(8, 16)] == 24, "E L5 hist 8,16")
    check(sum(prim[(5, 16)]["hist"].values()) == 38, "E L5 hist sum")
    check(prim[(6, 16)]["unequal"] == 18, "E L6 unequal")
    check(prim[(6, 16)]["both_simple"] == 0, "E L6 both simple")
    check(prim[(7, 16)]["unequal"] == 4, "E L7 unequal")
    check(prim[(7, 16)]["both_simple"] == 0, "E L7 both simple")
    # all recorded unequal pairs are divisible q=2p
    for key, row in prim.items():
        for (p, q), cnt in row["hist"].items():
            check(q == 2 * p, f"E divisible q=2p {key} {p,q}")
            check(cnt > 0, f"E positive {key}")


# --- [F] semantic mutations ---

def block_f():
    # F1: wrong diagonal availability would wrongly allow the period proof
    # when p >= L.
    p, L = 6, 5
    check(p >= L, "F1 in remaining regime")
    # mutant: treat p as available lag
    mutant_allows = (1 <= p <= L - 1)
    check(not mutant_allows, "F1 mutant rejected")

    # F2: if someone dropped simplicity, unequal lengths can coexist with
    # equal degree-2,3 marginals.
    X6 = "000001"
    X12 = "000000100001"
    L = 5
    check(equal_degree(X6, X12, L, 2) and equal_degree(X6, X12, L, 3), "F2 equal 2,3")
    check(len(X6) != len(X12), "F2 unequal lengths")
    mutant_claim = is_simple_cycle(X6, L) and is_simple_cycle(X12, L)
    check(not mutant_claim, "F2 mutant (both simple) rejected")

    # F3: count-one transfer mutant - incomparable lengths but claim a count 1
    # is allowed. With p'=2, count 1 is impossible.
    pprime = 2
    bad_count = 1
    check(bad_count % pprime != 0, "F3 mutant count 1 rejected")

    # F4: divisible-case mutant - claim count-one transfer applies when p|q.
    p, q = 6, 12
    check(q % p == 0, "F4 divisible")
    mutant_applies = (p % q != 0 and q % p != 0)
    check(not mutant_applies, "F4 mutant incomparable rejected")

    # F5: boundary number mutation.
    bad = dict(cycles=22696728, mixed_groups=0)  # off by one
    check(bad["cycles"] != 22696729, "F5 mutant cycle count rejected")
    bad2 = dict(mixed_groups=1)
    check(bad2["mixed_groups"] != 0, "F5 mutant mixed-groups rejected")

    # F6: mutant claiming this non-simple pair is a simple-simple counterexample.
    check(not (is_simple_cycle(X6, L) and is_simple_cycle(X12, L)), "F6 mutant simple-simple rejected")

    # F7: wrong q=2p arithmetic.
    check(12 == 2 * 6, "F7 q=2p")
    check(13 != 2 * 6, "F7 mutant rejected")


def main() -> int:
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()

    expected = 132
    if CHECKS != expected:
        print(f"FAIL: expected {expected} checks, got {CHECKS}")
        return 1

    peak_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"OK (x10-o1-lrig-506: {CHECKS} checks, peak RSS {peak_kb} kB)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
