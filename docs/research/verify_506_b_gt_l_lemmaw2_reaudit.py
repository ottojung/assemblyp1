#!/usr/bin/env python3
"""Independent re-audit verifier for the R1-R3 repairs of
docs/research/b-gt-l-lemmaw2-506.md (#506, milestone 2, Lemma W order-4 packet).

Standard library only.  Exact integer / Fraction arithmetic; no randomness; no
floating point in any decision; written from the mathematical definitions, with
no shared code with verify_506_b_gt_l_lemmaw2.py or
verify_506_b_gt_l_lemmaw2_audit.py.

What is re-checked (the packet's items 1-4):

[A] Theorem R (reflection identity) on a small exhaustive range, in both the
    moment and the profile form, as the basis of every R1 statement.
[B] R1.  The repaired Corollary R1 is true: for a reflection-closed family F
    and a statistic invariant under (J,p) -> (J',rev p), the acceptance
    event of the corresponding check is the same under the truth w and under
    rev w, at every sample size (checked exactly at n = 1 and n = 2 with the
    literal read law; the general n is a reindexing).  The *unrepaired* form
    is refuted by my own exact example: an exhaustive search over binary
    necklaces h <= 6 records every (w, L, symmetric J) with an asymmetric
    profile; AACACC at L = 4 (the audit's) and AACCAC at L = 4 (mine) are in
    that set, and the full-window profile check separates each from its
    reversal, although the shape family is reflection-closed.
[C] R2.  For both accepted order-2/order-3 pairs: g is a rotation of rev(S),
    S is chiral, both are primitive, S has a singleton own-length fibre at
    each quoted L, all order-<=r marginals agree, the first difference is at
    order r+1 exactly at the stated J with the stated cell counts, and the
    extra self-symmetry counts_J(S)[p] = counts_{J'}(S)[rev p] holds for every
    J of size <= r (in particular every lag matrix is symmetric).
[D] R3.  Distinct (L-1)-windows is sufficient, not necessary: exhaustively on
    a small range every primitive necklace with distinct (L-1)-windows has a
    singleton fibre, and AAC at L = 2 has a singleton fibre with repeated
    1-windows.  The shipped verifier's block [D] instance is CAACAAACAAAA at
    L = 7 (h = 12), whose fibre is exactly the two classes [S] and [rev S].
[E] Reversal is not a symmetry of the read law for a chiral word: K is
    symmetric and invertible, q_{rev W}(y) = q_W(rev y) exactly, q_S and
    q_{rev S} differ on exactly 40 of the 256 reads at L = 4 for AACACC (and
    on 288/1024, 600/4096, 2760/16384 at the other quoted lengths), and the
    own-length spectrum is recovered exactly from q by the inverse channel.
[F] Point-in-time text checks of the note, the audit and the O7 gap-map entry:
    the repaired qualifiers are present, the unrepaired formulations are gone.

Run from the repository root (or anywhere):
    python3 docs/research/verify_506_b_gt_l_lemmaw2_reaudit.py
"""

import itertools
import os
from collections import Counter, defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ALPHA = "ACGT"
CHECKS = 0


def check(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(label)


# ----------------------------------------------------------------- words ----

def rev(w):
    return w[::-1]


def rots(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(rots(w))


def primitive(w):
    n = len(w)
    return all(w != w[:d] * (n // d) for d in range(1, n) if n % d == 0)


def reflected(J):
    if not J:
        return ()
    M = max(J)
    return tuple(sorted(M - j for j in J))


def profile(w, J):
    h = len(w)
    return Counter(tuple(w[(t + j) % h] for j in J) for t in range(h))


def rev_profile(p):
    return Counter({k[::-1]: v for k, v in p.items()})


def chi(u, a):
    return -1 if bin(u & a).count("1") % 2 else 1


def moment(w, J, u):
    h = len(w)
    tot = 0
    for t in range(h):
        term = 1
        for x, ux in zip(J, u):
            term *= chi(ux, ALPHA.index(w[(t + x) % h]))
        tot += term
    return tot


def distinct_windows(w, k):
    h = len(w)
    return len({tuple(w[(t + j) % h] for j in range(k)) for t in range(h)}) == h


def fibre_classes(s, L):
    """Rotation classes of all words with the same Parikh vector as s and the
    same own-length L spectrum (exhaustive over the Parikh vector)."""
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


# ------------------------------------------------------- block [A]: Thm R ---

def block_a():
    print("[A] Theorem R (reflection identity), moment and profile forms")
    for q, hmax, Lmax in ((2, 6, 4), (4, 4, 3)):
        for h in range(2, hmax + 1):
            for tup in itertools.product(ALPHA[:q], repeat=h):
                w = "".join(tup)
                rw = rev(w)
                for L in range(1, min(h, Lmax) + 1):
                    for sz in range(0, L + 1):
                        for J in itertools.combinations(range(L), sz):
                            Jp = reflected(J)
                            for u in itertools.product(range(1, q), repeat=sz):
                                check(moment(w, J, u) == moment(rw, Jp, u[::-1]),
                                      ("A-moment", q, h, w, J, u))
                            pw = profile(w, Jp)
                            pr = profile(rw, J)
                            for pat in set(pw) | set(pr):
                                check(pw[pat[::-1]] == pr[pat],
                                      ("A-profile", q, h, w, J, pat))
    print("  moment and profile forms hold for every word, shape and character checked")


# -------------------------------------------------------- block [B]: R1 -----

def block_b():
    print("[B] R1: repaired form true; unrepaired form refuted by my own example")
    # exhaustive counterexample set for the unrepaired corollary
    hits = set()
    for h in range(2, 7):
        reps = [w for w in ("".join(t) for t in itertools.product("AC", repeat=h))
                if canon(w) == w and primitive(w)]
        for w in reps:
            if canon(rev(w)) == canon(w):
                continue  # achiral: rev w is a rotation of w
            for L in range(2, h + 1):
                for sz in range(1, L + 1):
                    for J in itertools.combinations(range(L), sz):
                        if reflected(J) != J:
                            continue
                        if profile(w, J) != rev_profile(profile(w, J)):
                            hits.add((w, L, J))
    check(("AACACC", 4, (0, 1, 2, 3)) in hits, "B-audit-example")
    check(("AACCAC", 4, (0, 1, 2, 3)) in hits, "B-my-example")
    print(f"  {len(hits)} counterexamples among binary necklaces h <= 6 (symmetric shapes)")

    # my own example in detail: w = AACCAC, L = 4, F = {full window}
    w, L, J = "AACCAC", 4, (0, 1, 2, 3)
    F = {J}
    check(all(reflected(x) in F for x in F), "B-closed")
    check(profile(w, J) != profile(rev(w), J), "B-asymmetric")
    check(fibre_classes(w, L) == {canon(w)}, "B-in-class")
    # the check "accept g iff g's clean L-profile equals w's": under truth w it
    # accepts w and rejects rev w (both are primitive, w is in C_506(4)).
    check(profile(w, J) == profile(w, J), "B-accepts-w")
    check(profile(rev(w), J) != profile(w, J), "B-rejects-rev")
    check(w not in rots(rev(w)), "B-chiral")

    # repaired form, exactly with the read law
    def K(a, b):
        return Fraction(19, 20) if a == b else Fraction(1, 60)

    def read_law(x, Lx):
        h = len(x)
        q = {}
        for y in itertools.product(ALPHA, repeat=Lx):
            y = "".join(y)
            tot = Fraction(0)
            for r in range(h):
                p = Fraction(1)
                for i in range(Lx):
                    p *= K(x[(r + i) % h], y[i])
                tot += p
            q[y] = tot / h
        return q

    def stat(reads, Fx):
        total = 0
        for Jx in Fx:
            c = Counter()
            for y in reads:
                c.update(profile(y, Jx))
            for p in set(c) | {k[::-1] for k in c}:
                total += (c[p] - c[p[::-1]]) ** 2
        return total

    for Lx in (3, 4):
        ww = "AACACC"
        Fx = [Jx for sz in range(0, Lx + 1) for Jx in itertools.combinations(range(Lx), sz)]
        check(all(reflected(Jx) in Fx for Jx in Fx), "B-family-closed")
        qw, qr = read_law(ww, Lx), read_law(rev(ww), Lx)
        for y in qw:
            check(stat((y,), Fx) == stat((rev(y),), Fx), ("B-invariant", y))
            check(qr[y] == qw[rev(y)], ("B-pushforward", y))
        # n = 1: the exact distribution of the statistic agrees
        dw, dr = defaultdict(Fraction), defaultdict(Fraction)
        for y in qw:
            t = stat((y,), Fx)
            dw[t] += qw[y]
            dr[t] += qr[y]
        check(dict(dw) == dict(dr), ("B-n1", Lx))
        check(len(dw) > 1, ("B-nontrivial", Lx))
        # n = 2: same acceptance probability for every threshold
        dw2, dr2 = defaultdict(Fraction), defaultdict(Fraction)
        for y1 in qw:
            for y2 in qw:
                t = stat((y1, y2), Fx)
                dw2[t] += qw[y1] * qw[y2]
                dr2[t] += qr[y1] * qr[y2]
        check(dict(dw2) == dict(dr2), ("B-n2", Lx))
        print(f"  L={Lx}: statistic invariant under read reversal; exact distribution "
              f"equal under w and rev w for n=1 and n=2 ({len(dw)} values at n=1)")


# -------------------------------------------------------- block [C]: R2 -----

ACCEPTED = [
    ("AACACC", "AACCAC", 2, (4, 5), (0, 1, 3), ("A", "A", "A"), 1, 0),
    ("AAACAACCCACC", "AAACCACCCAAC", 3, (6, 7), (0, 1, 2, 4), ("A", "A", "A", "A"), 1, 0),
]


def block_c():
    print("[C] R2: reversal pairs, singleton fibres, self-symmetry, first difference")
    for S, g, r, Ls, firstJ, cell, cs, cg in ACCEPTED:
        check(g in rots(rev(S)), ("C-reversal", S))
        check(S not in rots(rev(S)), ("C-chiral", S))
        check(primitive(S) and primitive(g), ("C-primitive", S))
        check(canon(S) != canon(g), ("C-distinct", S))
        for L in Ls:
            check(fibre_classes(S, L) == {canon(S)}, ("C-fibre", S, L))
            for sz in range(0, r + 1):
                for J in itertools.combinations(range(L), sz):
                    check(profile(S, J) == profile(g, J), ("C-blind", S, L, J))
                    check(profile(S, J) == rev_profile(profile(S, reflected(J))),
                          ("C-selfsymmetry", S, L, J))
            for k in range(1, L):
                lag = profile(S, (0, k))
                for a in "AC":
                    for b in "AC":
                        check(lag[(a, b)] == lag[(b, a)], ("C-lag-symmetric", S, L, k, a, b))
            found = None
            for sz in range(r + 1, L + 1):
                for J in itertools.combinations(range(L), sz):
                    if profile(S, J) != profile(g, J):
                        found = J
                        break
                if found is not None:
                    break
            check(found == firstJ, ("C-firstdiff", S, L, found))
            pS, pg = profile(S, firstJ), profile(g, firstJ)
            check(pS[cell] == cs and pg[cell] == cg, ("C-cell", S, L, cell, pS[cell], pg[cell]))
            # the pairs are not "blind everywhere": some shape separates them
            check(any(profile(S, J) != profile(g, J)
                      for sz in range(L + 1) for J in itertools.combinations(range(L), sz)),
                  ("C-not-everywhere", S, L))
            print(f"  {S} vs {g} at L={L}: singleton fibres, blind at order<={r}, "
                  f"self-symmetry holds, first difference at {found} ({cell}: {cs} vs {cg})")


# -------------------------------------------------------- block [D]: R3 -----

def block_d():
    print("[D] R3: distinct windows sufficient, not necessary; [D] instance L=7")
    S = "CAACAAACAAAA"
    cl = fibre_classes(S, 7)
    check(cl == {canon(S), canon(rev(S))}, ("D-fibre", sorted(cl)))
    check(canon(S) != canon(rev(S)), "D-chiral")
    check(len(cl) == 2, "D-two-classes")

    check(fibre_classes("AAC", 2) == {canon("AAC")}, "D-aac-fibre")
    check(len({"AAC"[(t + 0) % 3] for t in range(3)}) < 3, "D-aac-repeated")

    for h in range(3, 9):
        for tup in itertools.product("AC", repeat=h):
            w = "".join(tup)
            if canon(w) != w or not primitive(w):
                continue
            for L in range(2, min(h, 5) + 1):
                if distinct_windows(w, L - 1):
                    check(fibre_classes(w, L) == {canon(w)}, ("D-sufficient", h, w, L))
    print("  CAACAAACAAAA at L=7: exactly the two classes [S],[rev S]; "
          "AAC at L=2: singleton with repeated 1-windows; "
          "distinct windows => singleton fibre checked exhaustively for h <= 8, L <= 5")


# -------------------------------------------------------- block [E]: item 4 -

def block_e():
    print("[E] reversal is not a symmetry of the read law for chiral S")
    def K(a, b):
        return Fraction(19, 20) if a == b else Fraction(1, 60)

    def M(a, b):
        return Fraction(59, 56) if a == b else Fraction(-1, 56)

    def read_law(x, L):
        h = len(x)
        q = {}
        for y in itertools.product(ALPHA, repeat=L):
            y = "".join(y)
            tot = Fraction(0)
            for r in range(h):
                p = Fraction(1)
                for i in range(L):
                    p *= K(x[(r + i) % h], y[i])
                tot += p
            q[y] = tot / h
        return q

    for a in ALPHA:
        for b in ALPHA:
            check(K(a, b) == K(b, a), ("E-symmetric", a, b))
            check(sum(K(a, c) * M(c, b) for c in ALPHA) == (1 if a == b else 0),
                  ("E-invertible", a, b))

    expected = {4: 40, 5: 288, 6: 600, 7: 2760}
    for S, L in (("AACACC", 4), ("AACACC", 5), ("AAACAACCCACC", 6), ("AAACAACCCACC", 7)):
        qw, qr = read_law(S, L), read_law(rev(S), L)
        check(all(qr[y] == qw[rev(y)] for y in qw), ("E-pushforward", S, L))
        diff = sum(1 for y in qw if qw[y] != qr[y])
        check(diff == expected[L], ("E-diffcount", S, L, diff, expected[L]))
        check(diff > 0, ("E-differ", S, L))
        print(f"  {S} at L={L}: q_rev(y)=q(rev y) for all {len(qw)} reads; "
              f"q_S != q_revS on {diff} reads")

    w, L = "AACACC", 4
    qw = read_law(w, L)
    h = len(w)
    spec = Counter(tuple(w[(t + j) % h] for j in range(L)) for t in range(h))
    recovered = Counter()
    for y, qy in qw.items():
        for a in spec:
            coef = qy * h
            for i in range(L):
                coef *= M(a[i], y[i])
            recovered[a] += coef
    check(recovered == spec, ("E-recover", dict(recovered), dict(spec)))
    check(spec != rev_profile(spec), "E-spectrum-asymmetric")
    check(read_law("AACC", 3) == read_law("CAAC", 3), "E-achiral")


# ---------------------------------------------------------------- block [F] -

def block_f():
    print("[F] text: repaired qualifiers present, unrepaired formulations gone")

    def norm(path):
        with open(os.path.join(HERE, path), encoding="utf-8") as fh:
            return " ".join(fh.read().split())

    note = norm("b-gt-l-lemmaw2-506.md")
    audit = norm("b-gt-l-lemmaw2-audit-506.md")
    gap = norm("m2-gap-map-506.md")
    ver = norm("verify_506_b_gt_l_lemmaw2.py")

    # R1
    check("invariant under the induced map" in note, "F-r1-note")
    check("reversal pairs are blind for statistics invariant under pattern reversal" in note,
          "F-r1-ledger")
    check("whose statistic is invariant under pattern reversal" in gap, "F-r1-gap")
    check("needs invariance under pattern reversal" in audit, "F-r1-audit")
    check("reversal-invariant statistics are blind" in audit, "F-r1-audit-ledger")
    # R2
    check("is a heuristic extrapolation" in note, "F-r2-note")
    check("is a heuristic" in gap, "F-r2-gap")
    check("neither support nor refute the order-must-grow conjecture" in note, "F-r2-pair")
    # R3
    check("a sufficient condition for a singleton own-length fibre" in note, "F-r3-note")
    check("sufficient condition for a singleton own-length fibre; not necessary, "
          "e.g. AAC at L=2" in ver, "F-r3-verifier")
    check("h=12, L=7" in ver and "CAACAAACAAAA" in ver, "F-r3-instance")
    check('S = "CAACAAACAAAA"' in ver and "L = 7" in ver, "F-r3-code")
    # the unrepaired formulations are gone from the note
    check("happen to be blind everywhere" not in note, "F-blind-everywhere")
    check("blind at all shapes" not in note, "F-blind-all-shapes")
    check("reversal pairs are blind at every reflection-closed family, at every fixed order"
          not in note, "F-unqualified-corollary")
    # Lemma W and O7 stay open
    check("O7 remains **OPEN**" in gap, "F-o7-open")
    check("Lemma W and O7 stay **OPEN**" in audit, "F-lemmaw-open")
    print("  note, audit and O7 entry carry the repaired forms; Lemma W and O7 stay OPEN")


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    print(f"ALL CHECKS PASSED: {CHECKS}")


if __name__ == "__main__":
    main()
