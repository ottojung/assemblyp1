#!/usr/bin/env python3
"""Independent audit verifier for docs/research/b-gt-l-lemmaw2-506.md (#506, milestone 2).

Standard library only.  Exact integer / Fraction arithmetic; no randomness; no
floating point in any decision; no shared code with the audited packet's
verify_506_b_gt_l_lemmaw2.py (written from the mathematical definitions).

[A] Theorem R (reflection identity), moment and profile forms, for every word
    over an alphabet of size 2 and 4, every shape J subset of [0,L-1] and every
    character u:  E_w[J,u] = E_{rev w}[J',rev u],  counts_J(rev w)[p] =
    counts_{J'}(w)[rev p],  J' = {max J - j : j in J}.  Also records a case
    where the two sides of the first identity are *different* quantities for
    the same word, so the identity is not vacuous.
[B] The two accepted blind pairs (merged note b-gt-l-lemmaw-506.md section
    5.2): g is a rotation of rev(S), S is chiral, both primitive, the
    own-length fibres at the quoted L are the rotations, all order-<=r
    marginals agree and the first difference is at order r+1 at the quoted J.
[C] The order-4 census of the note: h = 4..14, L = 4..min(h,8), over all
    primitive binary necklaces with pairwise distinct (L-1)-windows the full
    order-<=4 moment vector is injective; the largest distinct-window
    instance is (h,L) = (14,8) with 877 words; the first collision without
    the distinct-window restriction is at (h,L) = (8,4) with the two quoted
    pairs.
[D] Fibre facts: CAACAAACAAAA at L=7 has fibre exactly two classes {[S],[rev S]};
    AAC at L=2 has a singleton fibre although its 1-windows repeat (so
    distinct windows is sufficient, not necessary); the (8,4) moment collision
    pair is profile-blind at order 4 and lies in one non-singleton fibre, so
    it is not a Lemma W truth/candidate pair.
[E] Reversal is not a symmetry of the problem: K is symmetric and invertible,
    q_{rev w}(y) = q_w(rev y) under the literal 4-letter read law, q_w != q_{rev w}
    for the chiral pair word, q_w = q_{rev w} for an achiral word, and the
    window spectrum is recoverable from q (so different spectra - different
    read laws).
[F] Corollary R1: the literal statement fails for a check that is not
    reversal-invariant (the full-window profile check on AACACC), while the
    reflection-invariant aggregate version holds.
[G] Beyond the census: over *all* primitive binary necklaces (repeated windows
    allowed), h = 6..14, L = 5..min(h,8), no order-<=4 profile collision group
    contains a word with a singleton own-length fibre.

Run: python3 docs/research/verify_506_b_gt_l_lemmaw2_audit.py
"""

import itertools
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = 0

ALPHA = "ACGT"


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


# ---------------------------------------------------------------- words ----

def rev(w):
    return w[::-1]


def rots(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(rots(w))


def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w == w[:d] * (n // d):
            return False
    return True


def necklace_reps(h, q=2):
    out = []
    for tup in itertools.product(ALPHA[:q], repeat=h):
        w = "".join(tup)
        if canon(w) == w and primitive(w):
            out.append(w)
    return out


def distinct_windows(w, k):
    h = len(w)
    return len({tuple(w[(t + j) % h] for j in range(k)) for t in range(h)}) == h


def profile(w, J):
    """Multiset of |J|-patterns at offsets J of the circular word w."""
    h = len(w)
    return Counter(tuple(w[(t + j) % h] for j in J) for t in range(h))


def reflected(J):
    if not J:
        return ()
    M = max(J)
    return tuple(sorted(M - j for j in J))


def chi(u, a):
    return 1 if bin(u & a).count("1") % 2 == 0 else -1


def moment(w, J, u):
    h = len(w)
    tot = 0
    for t in range(h):
        term = 1
        for x, ux in zip(J, u):
            term *= chi(ux, ALPHA.index(w[(t + x) % h]))
        tot += term
    return tot


# ------------------------------------------------------------ block [A] ----

def block_a():
    print("[A] reflection identity (Theorem R), moment and profile forms")
    nonvacuous = None
    for q, hmax, Lmax in ((2, 9, 4), (4, 4, 3)):
        for h in range(2, hmax + 1):
            for w in ("".join(t) for t in itertools.product(ALPHA[:q], repeat=h)):
                rw = rev(w)
                for L in range(1, min(h, Lmax) + 1):
                    for sz in range(0, L + 1):
                        for J in itertools.combinations(range(L), sz):
                            Jp = reflected(J)
                            for u in itertools.product(range(1, q), repeat=sz):
                                lhs = moment(w, J, u)
                                rhs = moment(rw, Jp, u[::-1])
                                check(lhs == rhs, ("A-moment", q, h, w, J, u))
                                if nonvacuous is None and moment(w, Jp, u[::-1]) != lhs:
                                    nonvacuous = (w, J, u, lhs, moment(w, Jp, u[::-1]))
                                pw = profile(w, Jp)
                                for pat, cnt in profile(rw, J).items():
                                    check(pw[pat[::-1]] == cnt, ("A-profile", q, h, w, J, pat))
    check(nonvacuous is not None, "A-nonvacuous")
    print(f"  identity is non-vacuous: w={nonvacuous[0]} J={nonvacuous[1]} u={nonvacuous[2]}: "
          f"E_w[J,u]={nonvacuous[3]} but E_w[J',rev u]={nonvacuous[4]}")


# ------------------------------------------------------------ block [B] ----

ACCEPTED = [("AACACC", "AACCAC", 2, (4, 5), (0, 1, 3)),
            ("AAACAACCCACC", "AAACCACCCAAC", 3, (6, 7), (0, 1, 2, 4))]


def fibre_classes(s, L):
    """Classes (rotation canons) of all words with the same Parikh vector and
    the same own-length L spectrum as s."""
    h = len(s)
    target = Counter(tuple(s[(t + j) % h] for j in range(L)) for t in range(h))
    classes = set()
    letters = sorted(Counter(s).items())

    def gen(items, rem, cur):
        if not items:
            yield "".join(cur)
            return
        ch, cnt = items[0]
        for pos in itertools.combinations(rem, cnt):
            used = set(pos)
            cur2 = list(cur)
            for p in pos:
                cur2[p] = ch
            yield from gen(items[1:], [x for x in rem if x not in used], cur2)

    for w in gen(letters, list(range(h)), [None] * h):
        spec = Counter(tuple(w[(t + j) % h] for j in range(L)) for t in range(h))
        if spec == target:
            classes.add(canon(w))
    return classes


def block_b():
    print("[B] the two accepted blind pairs are reversal pairs")
    for S, g, r, Ls, first in ACCEPTED:
        check(g in rots(rev(S)), ("B-reversal", S, g))
        check(S not in rots(rev(S)), ("B-chiral", S))
        check(primitive(S) and primitive(g), ("B-primitive", S, g))
        check(canon(S) != canon(g), ("B-distinct", S, g))
        for L in Ls:
            check(fibre_classes(S, L) == {canon(S)}, ("B-fibre", S, L))
            check(fibre_classes(rev(S), L) == {canon(rev(S))}, ("B-fibre-rev", S, L))
            for sz in range(0, r + 1):
                for J in itertools.combinations(range(L), sz):
                    check(profile(S, J) == profile(g, J), ("B-order", S, g, L, J))
            found = None
            for sz in range(r + 1, L + 1):
                for J in itertools.combinations(range(L), sz):
                    if profile(S, J) != profile(g, J):
                        found = J
                        break
                if found is not None:
                    break
            check(found == first, ("B-firstdiff", S, g, L, found))
            ps, pg = profile(S, first), profile(g, first)
            check(any(ps[p] != pg[p] for p in set(ps) | set(pg)), ("B-diff", S, g, L))
            print(f"  L={L} r={r}: {S} vs {g}=rot(rev S), chiral, order<={r} blind, "
                  f"first difference at J={found}")


# ------------------------------------------------------------ block [C] ----

def moment_vector(w, L):
    h = len(w)
    x = [1 if c == "A" else -1 for c in w]
    vec = []
    for sz in range(1, 5):
        for rest in itertools.combinations(range(1, L), sz - 1):
            J = (0,) + rest
            tot = 0
            for t in range(h):
                p = 1
                for j in J:
                    p *= x[(t + j) % h]
                tot += p
            vec.append(tot)
    return tuple(vec)


def block_c():
    print("[C] order-4 moment census (h=4..14, L=4..min(h,8))")
    first_collision = None
    max_dw = (0, None)
    pairs = (14, 8)
    for h in range(4, 15):
        reps = necklace_reps(h)
        for L in range(4, min(h, 8) + 1):
            groups = defaultdict(list)
            groups_dw = defaultdict(list)
            for w in reps:
                key = moment_vector(w, L)
                groups[key].append(w)
                if distinct_windows(w, L - 1):
                    groups_dw[key].append(w)
            check(all(len(v) == 1 for v in groups_dw.values()), ("C-collision", h, L))
            dw = sum(len(v) for v in groups_dw.values())
            if dw > max_dw[0]:
                max_dw = (dw, (h, L))
            if first_collision is None:
                for v in groups.values():
                    if len(v) > 1:
                        first_collision = (h, L, sorted(v))
                        break
            if (h, L) == pairs:
                check(len(reps) == 1161, ("C-reps14", len(reps)))
                check(dw == 877, ("C-dw14", dw))
    check(first_collision is not None and first_collision[:2] == (8, 4), ("C-first", first_collision))
    check(max_dw == (877, (14, 8)), ("C-largest", max_dw))
    a, b = "AAACAACC", "AAACCAAC"
    check(a in necklace_reps(8) and b in necklace_reps(8), ("C-witness-reps", a, b))
    check(a != b and canon(a) != canon(b), ("C-witness-distinct", a, b))
    check(moment_vector(a, 4) == moment_vector(b, 4), ("C-witness-moment", a, b))
    check(not distinct_windows(a, 3) and not distinct_windows(b, 3), ("C-witness-repeat", a, b))
    c, d = "AACCACCC", "AACCCACC"
    check(moment_vector(c, 4) == moment_vector(d, 4), ("C-witness2", c, d))
    print(f"  first collision (unfiltered) at {first_collision[:2]}: {first_collision[2]}")
    print(f"  largest distinct-window instance {max_dw[1]} with {max_dw[0]} words, all moment classes singleton")


# ------------------------------------------------------------ block [D] ----

def block_d():
    print("[D] fibre facts")
    S, L = "CAACAAACAAAA", 7
    cl = fibre_classes(S, L)
    check(cl == {canon(S), canon(rev(S))}, ("D-fibre", sorted(cl)))
    check(canon(S) != canon(rev(S)), ("D-chiral",))
    print(f"  h=12 L={L}: fibre classes {sorted(cl)} (two, so not in C_506)")

    check(fibre_classes("AAC", 2) == {canon("AAC")}, "D-aac-fibre")
    check(not distinct_windows("AAC", 1), "D-aac-repeat")
    print("  AAC at L=2: singleton fibre although its 1-windows repeat (sufficient, not necessary)")

    a, b = "AAACAACC", "AAACCAAC"
    check(all(profile(a, J) == profile(b, J)
              for sz in range(0, 5) for J in itertools.combinations(range(4), sz)), "D-blind4")
    ca, cb = fibre_classes(a, 4), fibre_classes(b, 4)
    check(ca == cb and len(ca) > 1, ("D-nonsingleton", sorted(ca), sorted(cb)))
    print(f"  (8,4) collision pair: profile-blind at order 4 but both in the non-singleton fibre of {len(ca)} classes")


# ------------------------------------------------------------ block [E] ----

def K4(a, b):
    return Fraction(19, 20) if a == b else Fraction(1, 60)


def M4(a, b):
    return Fraction(59, 56) if a == b else Fraction(-1, 56)


def read_law(w, L):
    """Literal 4-letter read law q_W over all 4^L reads, exact Fractions."""
    h = len(w)
    q = {}
    for y in itertools.product(ALPHA, repeat=L):
        y = "".join(y)
        tot = Fraction(0)
        for r in range(h):
            p = Fraction(1)
            for i in range(L):
                p *= K4(w[(r + i) % h], y[i])
            tot += p
        q[y] = tot / h
    return q


def block_e():
    print("[E] reversal is not a symmetry of the problem")
    for a in ALPHA:
        for b in ALPHA:
            check(K4(a, b) == K4(b, a), ("E-sym", a, b))
            entry = sum(K4(a, c) * M4(c, b) for c in ALPHA)
            check(entry == (1 if a == b else 0), ("E-inverse", a, b))

    w, L = "AACACC", 4
    qw = read_law(w, L)
    qr = read_law(rev(w), L)
    check(all(qr[y] == qw[y[::-1]] for y in qw), "E-pushforward")
    diff = [y for y in qw if qw[y] != qr[y]]
    check(len(diff) > 0, "E-laws-differ")
    print(f"  {w} vs rev at L={L}: q_rev(y)=q_w(rev y) for all reads, laws differ on {len(diff)} reads")

    qa = read_law("AACC", 3)
    qar = read_law("CAAC", 3)  # rev(AACC) = CCAA = rotation of AACC
    check(qa == qar, "E-achiral")
    print("  achiral AACC at L=3: read law equals its reversal's")

    h = len(w)
    spec = Counter(tuple(w[(t + j) % h] for j in range(L)) for t in range(h))
    recovered = Counter()
    for y, qy in qw.items():
        for a in spec:
            coef = qy * h
            for i in range(L):
                coef *= M4(a[i], y[i])
            recovered[a] += coef
    check(all(recovered[a] == spec[a] for a in spec), ("E-recover", dict(recovered), dict(spec)))
    check(spec != Counter({tuple(rev(p)): c for p, c in spec.items()}), "E-spectrum-asym")
    print(f"  spectrum of {w} recovered exactly from q by the inverse channel; D_4(w) != D_4(rev w)")


# ------------------------------------------------------------ block [F] ----

def block_f():
    print("[F] Corollary R1 needs reversal invariance")
    w, L = "AACACC", 4
    J = tuple(range(L))
    pw = profile(w, J)
    prw = profile(rev(w), J)
    check(pw != prw, "F-counterexample")
    # the exact-profile check: accept iff the clean marginal equals the
    # candidate's predicted profile.  Under truth w it accepts candidate w and
    # rejects candidate rev w.
    check(pw == profile(w, J), "F-accepts-w")
    check(prw != profile(w, J), "F-rejects-rev")
    # repaired invariant form: F reflection-closed and the statistic only sees
    # each profile up to pattern reversal.
    F = [J for sz in range(0, L + 1) for J in itertools.combinations(range(L), sz)]
    check(all(reflected(J) in F for J in F), "F-closed")
    # under rev w at J the profile is w's profile at J' with every pattern reversed
    for J in F:
        check({(p[::-1], c) for p, c in profile(rev(w), J).items()} ==
              {(p, c) for p, c in profile(w, reflected(J)).items()}, ("F-invariant", J))
    # a concrete statistic invariant under that map is blind

    def agg(x):
        tot = 0
        for J in F:
            pr = profile(x, J)
            for p in pr:
                tot += (pr[p] - pr[p[::-1]]) ** 2
        return tot

    check(agg(w) == agg(rev(w)), "F-agg")
    print("  full-window profile check on AACACC separates w from rev w (D_4(w) != D_4(rev w));")
    print("  the reflection-closed family with patterns aggregated up to reversal is blind (Theorem R)")


# ------------------------------------------------------------ block [G] ----

def order4_signature(w, L):
    h = len(w)
    out = []
    for sz in range(1, 5):
        for rest in itertools.combinations(range(1, L), sz - 1):
            J = (0,) + rest
            out.append(tuple(sorted(Counter(tuple(w[(t + j) % h] for j in J) for t in range(h)).items())))
    return tuple(out)


def spectrum(w, L):
    h = len(w)
    return Counter(tuple(w[(t + j) % h] for j in range(L)) for t in range(h))


def block_g():
    print("[G] repeated-window order-4 profile collisions have no in-class truth (h=6..14, L=5..8)")
    groups_seen = 0
    for h in range(6, 15):
        reps = necklace_reps(h)
        for L in range(5, min(h, 8) + 1):
            groups = defaultdict(list)
            for w in reps:
                groups[order4_signature(w, L)].append(w)
            for members in groups.values():
                if len(members) < 2:
                    continue
                groups_seen += 1
                specs = [spectrum(w, L) for w in members]
                for i, w in enumerate(members):
                    if any(i != j and specs[j] == specs[i] for j in range(len(members))):
                        # same own-length fibre as another class -> not singleton
                        check(len({canon(x) for x in members}) > 1, ("G-classes", h, L, members))
                        continue
                    if distinct_windows(w, L - 1):
                        raise AssertionError(("G-hit-simple", h, L, members))
                    check(fibre_classes(w, L) != {canon(w)}, ("G-hit-fibre", h, L, members))
    check(groups_seen > 0, "G-nonvacuous")
    print(f"  {groups_seen} order-4 profile collision groups, none containing a singleton-fibre word")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print(f"ALL CHECKS PASSED: {CHECKS}")


if __name__ == "__main__":
    main()
