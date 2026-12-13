#!/usr/bin/env python3
"""Independent exact checks for docs/research/lean-506-k14-inversion-audit-506.md.

Standard library only (itertools, collections, fractions).  No randomness,
no floating point in any decision.  This script was written from the merged
note's definitions (docs/research/x10-k14-506.md Sections 0 and 4.2), not
from the reviewed verifier.

[A] the 5% channel K(a,a)=19/20, K(a,b)=1/60 at exactly eps=1/20 is
    invertible with M(a,a)=59/56, M(a,b)=-1/56, both orders, and the tensor
    powers are inverse at m=1,2;
[B] exhaustive binary census of H_inv (D_15 forces the 14-mer successor
    map and that map is a single L-cycle) against "the 15-windows are
    pairwise distinct" (= H_10 cap {k* <= 15}) at L=15,16,17: the mismatch
    counts and the first mismatch 0^15 1 at L=16;
[C] the exact counterexample 0^15 1 at L=16: primitive, 15-windows
    distinct, k*=15 for both the note's k* (min k>=9) and the unrestricted
    one, yet A^14 has the two positive successors A and C;
[D] the off-by-one that made the merged note and its audit report agreement
    at L=16: their finite check tests the 15->16 successor map (k=15),
    while H_inv is the 14->15 map (k=14); at k=15 the census agrees, at
    k=14 it disagrees exactly on the words of [B];
[E] H_inv = (H_10 cap {k* <= 15}) cap {successor map forced} on the census
    (the extra condition is exactly forcedness, since for primitive S the
    forced map is automatically a single cycle);
[F] the merged length-54 witness is in H_inv at the correct order 14->15
    (restating the merged claim on the set where it is proved).
"""
from collections import Counter
from fractions import Fraction
from itertools import product

ALPHABET4 = (0, 1, 2, 3)
DNA = "ACGT"
N14 = 14
N15 = 15


def ok(cond, label):
    if not cond:
        raise SystemExit("[FAIL] " + label)


def windows(s, k):
    L = len(s)
    return [tuple(s[(i + j) % L] for j in range(k)) for i in range(L)]


def kmers(s, k):
    return Counter(windows(s, k))


def primitive(s):
    L = len(s)
    for p in range(1, L):
        if L % p == 0 and all(s[i] == s[i % p] for i in range(L)):
            return False
    return True


def kstar(s, start=1):
    """Least k >= start with pairwise distinct cyclic k-windows."""
    L = len(s)
    for k in range(start, L + 1):
        if len(set(windows(s, k))) == L:
            return k
    return L + 1


def level15(s):
    """H_10 cap {k* <= 15}; at h=L, H_10 is exactly primitivity."""
    return primitive(s) and kstar(s) <= 15


def successor_map(s, k):
    """(forced, succ) for the k -> k+1 map, exactly as the merged verifier's
    forced_successors did: Dk = cyclic k-mers, Dk1 = cyclic (k+1)-mers."""
    dk, dk1 = kmers(s, k), kmers(s, k + 1)
    succ = {}
    for e in dk:
        zs = [z for z in ALPHABET4 if dk1.get(e + (z,), 0) > 0]
        if len(zs) != 1:
            return False, None
        succ[e] = e[1:] + (zs[0],)
    return True, succ


def single_cycle(s, succ):
    L = len(s)
    start = next(iter(succ))
    seen, x = set(), start
    for _ in range(L):
        if x in seen:
            return False
        seen.add(x)
        x = succ.get(x)
        if x is None:
            return False
    return x == start and len(seen) == L


def H_inv(s):
    """The merged note's H_inv: H_10, D_15 forces the 14-mer successor map,
    and that map is a single L-cycle."""
    if not primitive(s):
        return False
    forced, succ = successor_map(s, N14)
    return forced and single_cycle(s, succ)


def check_channel():
    K = {(a, b): Fraction(19, 20) if a == b else Fraction(1, 60)
         for a in ALPHABET4 for b in ALPHABET4}
    M = {(a, b): Fraction(59, 56) if a == b else -Fraction(1, 56)
         for a in ALPHABET4 for b in ALPHABET4}
    # exactly eps = 1/20: K = (1-eps) I + (eps/3) (J-I)
    eps = Fraction(1, 20)
    for a in ALPHABET4:
        for b in ALPHABET4:
            ok(K[(a, b)] == (1 - eps if a == b else eps / 3),
               "K is the 1/20 symmetric channel")
    for X, Y, name in ((K, M, "K*M"), (M, K, "M*K")):
        for a in ALPHABET4:
            for b in ALPHABET4:
                got = sum(X[(a, y)] * Y[(y, b)] for y in ALPHABET4)
                ok(got == (1 if a == b else 0), name)
    # tensor powers inverse at m = 1, 2 (exact; the Lean proof is for all m)
    for m in (1, 2):
        base = (0,) * m
        for w in product(ALPHABET4, repeat=m):
            got = sum(
                Fraction(1) * _tensor(K, base, y) * _tensor(M, y, w)
                for y in product(ALPHABET4, repeat=m))
            ok(got == (1 if base == w else 0), f"tensor inverse m={m}")
    print("[ok] [A] 1/20 channel, explicit inverse, tensor powers m=1,2")


def _tensor(T, x, y):
    p = Fraction(1)
    for i in range(len(x)):
        p *= T[(x[i], y[i])]
    return p


def check_census():
    first = {}
    counts = {}
    for L in (15, 16, 17):
        total = mism = 0
        for s in product(range(2), repeat=L):
            if not primitive(s):
                continue
            total += 1
            distinct = len(set(windows(s, N15))) == L
            home = H_inv(s)
            if distinct != home:
                mism += 1
                ok(level15(s) and not home, "every mismatch is in the level-15 class")
                first.setdefault(L, s)
        counts[L] = (total, mism)
        print(f"    L={L}: primitive binary words {total}, mismatches {mism}, "
              f"first {''.join(map(str, first[L])) if L in first else 'none'}")
    ok(counts[15] == (32730, 0), "L=15 census")
    ok(counts[16] == (65280, 128), "L=16 census")
    ok(counts[17] == (131070, 238), "L=17 census")
    ok(first[16] == (0,) * 15 + (1,), "first L=16 mismatch is 0^15 1")
    print("[ok] [B] H_inv vs distinct 15-windows: 0 at L=15, 128 at L=16, 238 at L=17")


def check_S16():
    S16 = (0,) * 15 + (1,)
    ok(primitive(S16), "S16 primitive")
    ok(len(set(windows(S16, N15))) == 16, "S16 has distinct 15-windows")
    ok(kstar(S16) == 15, "S16 unrestricted k* = 15")
    ok(kstar(S16, start=9) == 15, "S16 note k* (min k>=9) = 15")
    ok(level15(S16), "S16 in H_10 cap {k* <= 15}")
    forced, succ = successor_map(S16, N14)
    ok(not forced, "S16 successor map not forced")
    d15 = kmers(S16, N15)
    zs = [z for z in ALPHABET4 if d15.get((0,) * 14 + (z,), 0) > 0]
    ok(zs == [0, 1], "A^14 has exactly the positive successors A and C")
    ok(not H_inv(S16), "S16 not in H_inv")
    print("[ok] [C] 0^15 1: level-15 class but not H_inv (A^14 -> A and C)")


def check_off_by_one():
    # The merged note's [G] and the audit's [B] called forced_successors(w, 15),
    # i.e. they tested the 15->16 map.  Reproduce both orders exactly.
    for L in (15, 16):
        agree15 = agree14 = 0
        total = 0
        for s in product(range(2), repeat=L):
            if not primitive(s):
                continue
            total += 1
            distinct = len(set(windows(s, N15))) == L
            forced15, _ = successor_map(s, N15)
            forced14, _ = successor_map(s, N14)
            agree15 += (forced15 == distinct)
            agree14 += (forced14 == distinct)
        if L == 15:
            ok(agree15 == total and agree14 == total, "L=15 agrees at both orders")
        else:
            ok(agree15 == total, "the merged check (k=15) agrees at L=16")
            ok(agree14 == total - 128, "the H_inv definition (k=14) disagrees on 128")
        print(f"    L={L}: k=15 agrees {agree15}/{total}; k=14 agrees {agree14}/{total}")
    print("[ok] [D] off-by-one: merged/audit checks used k=15, H_inv is k=14")


def check_relation():
    # Finite support for the prose proof H_inv = level15 cap {forced}:
    # for primitive S the forced map is automatically a single cycle.
    for L in (15, 16):
        for s in product(range(2), repeat=L):
            if not primitive(s):
                continue
            forced, succ = successor_map(s, N14)
            ok(H_inv(s) == (level15(s) and forced), "H_inv = level15 cap forced")
    print("[ok] [E] H_inv = (H_10 cap {k* <= 15}) cap {successor map forced}")


def check_witness():
    S = "AGCCCTCTAAGAGTTGGTGCGAAGAGTTGGTGTAAGAGTTGGTGCTGCCCGTTC"
    s = tuple(DNA.index(c) for c in S)
    ok(len(s) == 54 and primitive(s), "witness primitive")
    ok(kstar(s) == 14, "witness k* = 14")
    forced, succ = successor_map(s, N14)
    ok(forced and single_cycle(s, succ), "witness in H_inv at k=14->15")
    ok(level15(s), "witness in the level-15 class")
    print("[ok] [F] length-54 witness is in H_inv (checked at 14->15)")


def main():
    check_channel()
    check_census()
    check_S16()
    check_off_by_one()
    check_relation()
    check_witness()
    print("OK: independent k14 inversion audit checks passed")


if __name__ == "__main__":
    main()
