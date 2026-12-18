#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-span-506.md
(#506 milestone 2, exactly eps = 1/20), written from scratch with no code
shared with the packet verifier verify_506_x10_o3_span.py.

Setting (the c = 2 normal form at its audited scope): d = q D0, G = q T + rho,
m = G + d, w = p^infty[:m] for a binary q-periodic p, P = w[:G], v = w[G:m],
z = rot_k(P) = (P[(t+k) mod G] : t < G), S = w + v + z, T = w + w,
D_s = n_11(S, s) - n_11(T, s) on the 2m-circular words, E_s := D_{s+q} - D_s and
cut_A(p) := sum_c (p_c - p_{c+k})^2.

Representation: words are plain Python tuples of ints (never bitmasks); the
defect is the definitional circular n_11 difference; the C2-DEFECT formula is
evaluated directly with explicit modular indexing; span membership is decided
on evaluation vectors over every binary q-periodic p by exact Fraction
elimination.  Standard library only, exact integers and Fractions, no
randomness, no floating point in any decision.

Blocks (every count is asserted against PINS; every check failure is fatal):

  A  C2-DEFECT formula vs the definitional 2m-circular defect, every p,
     every (instance, k), every 0 <= s <= G (the note's Block A space).
  B  Interior window E_s = -cut_A: exact set equality per instance inside the
     scanned family (the note's Block B), the two pinned instances, and the
     out-of-family witness that the note's "outside the window it fails"
     sentence is false in general.
  C  Periodicity E_{s+q} = E_s: exact range inside the family (the note's
     Block C) and an out-of-family witness that the exactness sentence is
     family-bound.
  D  The span family: cut_A in the span for every instance (exact rank at
     q <= 5, proportional witness everywhere), q <= 6 default, q <= 7 --deep
     (the note's Block D).
  E  The span counterexamples with exact ranks, scope checks, membership
     outside the audited family, and the common-zero set on the binary cube.
  F  Lemma M-IND on the note's pinned families, a broader scan, and the
     witness that the Sec. 3.3 reduction step is not justified as written.
  G  Self-tests: corrupted variants of this verifier's own predicates, each
     asserted to be caught.
"""

import sys
from fractions import Fraction

Fr = Fraction


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# words and the definitional defect


def pword(mask, q):
    return tuple((mask >> c) & 1 for c in range(q))


def periodic_prefix(p, m):
    q = len(p)
    return tuple(p[t % q] for t in range(m))


def n11(X, s):
    N = len(X)
    return sum(1 for t in range(N) if X[t] and X[(t + s) % N])


def instance(q, d, G, k, p):
    """Return (m, w, P, v, z, S, T) for the normal-form instance."""
    m = G + d
    w = periodic_prefix(p, m)
    P = w[:G]
    v = w[G:]
    z = tuple(P[(t + k) % G] for t in range(G))
    return m, w, P, v, z, w + v + z, w + w


def defect_definitional(q, d, G, k, p, smax=None):
    m, w, P, v, z, S, T = instance(q, d, G, k, p)
    top = G if smax is None else smax
    return [n11(S, s) - n11(T, s) for s in range(top + 1)]


def gap_word(q, d, G, k, p):
    """b = Delta ++ e, the length-m gap word."""
    m, w, P, v, z, S, T = instance(q, d, G, k, p)
    rho = G % q
    Delta = tuple(p[(c + rho) % q] - p[c] for c in range(q))
    e = tuple(z[t] - P[t] for t in range(G))
    return m, w, tuple(Delta[j % q] for j in range(d)) + e


def defect_formula(q, d, G, k, p, smax=None):
    """D_s = sum_j b_j (w_{j-s} + w_{j+s}) + sum_{j<m-s} b_j b_{j+s}."""
    m, w, b = gap_word(q, d, G, k, p)
    top = G if smax is None else smax
    out = []
    for s in range(top + 1):
        lin = 0
        for j in range(m):
            lin += b[j] * (w[(j - s) % m] + w[(j + s) % m])
        quad = 0
        for j in range(m - s):
            quad += b[j] * b[j + s]
        out.append(lin + quad)
    return out


def Evecs(q, d, G, k, smax):
    """E_s evaluation vectors over every binary p, s = 1..smax."""
    Ds = [defect_formula(q, d, G, k, pword(mask, q), smax + q) for mask in range(1 << q)]
    return {s: tuple(Ds[i][s + q] - Ds[i][s] for i in range(1 << q))
            for s in range(1, smax + 1)}


def cutA(q, k, p):
    return sum((p[c] - p[(c + k) % q]) ** 2 for c in range(q))


def CAvec(q, k):
    return tuple(cutA(q, k, pword(mask, q)) for mask in range(1 << q))


def minperiod(u):
    n = len(u)
    for pp in range(1, n + 1):
        if n % pp == 0 and all(u[i] == u[i % pp] for i in range(n)):
            return pp
    return n


# ---------------------------------------------------------------------------
# exact rational linear algebra on evaluation vectors


def rank(rows):
    rows = [[Fr(x) for x in r] for r in rows]
    if not rows:
        return 0
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def ranks(target, mats):
    """(rank of the mats, rank with target appended); mats are column vectors."""
    n = len(target)
    rows = [[M[i] for M in mats] for i in range(n)]
    ra = rank(rows)
    aug = [rows[i] + [target[i]] for i in range(n)]
    return ra, rank(aug)


def proportional(E, C):
    c = None
    for a, b in zip(E, C):
        if b == 0:
            if a != 0:
                return None
        else:
            r = Fr(a, b)
            if c is None:
                c = r
            elif c != r:
                return None
    return c


# ---------------------------------------------------------------------------
# the note's instance families


def span_cases(qmax, D0max=2, Tsteps=2):
    out = []
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + Tsteps):
                for rho in range(q):
                    G = q * T + rho
                    m = G + d
                    for L in sorted({max(2, (5 * m) // 6 + 1, m - G), G}):
                        if 5 * m >= 6 * L or L > G or L - q - 1 < 1:
                            continue
                        for k in range(1, min(G, 2 * q + 1)):
                            if k % q == 0 or (G - k) % q == 0:
                                continue
                            out.append((q, D0, T, rho, L, k))
    return out


def window_cases(qmax, D0max=2, Tsteps=2):
    """(q, d, G, k, L) at the minimal admissible L, k <= 2q, non-orbit."""
    out = []
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + Tsteps):
                for rho in range(q):
                    G = q * T + rho
                    m = G + d
                    L = max(2, (5 * m) // 6 + 1, m - G)
                    if 5 * m >= 6 * L or L > G or L - q - 1 < 1:
                        continue
                    for k in range(1, min(G, 2 * q + 1)):
                        if k % q == 0 or (G - k) % q == 0:
                            continue
                        out.append((q, d, G, k, L))
    return out


def legal(q, d, G, L, k):
    """The normal-form scope of the span statement."""
    return (q >= 2 and 1 <= k < G and G >= L and L - q - 1 >= 1
            and 5 * (G + d) < 6 * L and k % q != 0 and (G - k) % q != 0)


# ---------------------------------------------------------------------------
# blocks


def block_A(qmax, D0max=2):
    total = 0
    pairs = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + 2):
                for rho in range(q):
                    G = q * T + rho
                    for k in range(1, G):
                        if k % q == 0 or (G - k) % q == 0:
                            continue
                        pairs += 1
                        for mask in range(1 << q):
                            p = pword(mask, q)
                            defn = defect_definitional(q, d, G, k, p)
                            form = defect_formula(q, d, G, k, p)
                            for s in range(G + 1):
                                check(defn[s] == form[s],
                                      "A: formula != definition at %r s=%d p=%s"
                                      % ((q, d, G, k), s, p))
                                total += 1
    check(total == PINS[("A", qmax)], "A count %d != pinned %d" % (total, PINS[("A", qmax)]))
    return "A: %d formula evaluations over %d (instance,k)" % (total, pairs)


def interior_instance(q, d, G, k):
    """Return (lo, hi, holds) with holds the sorted list of s in [1,G-q] with
    s = G (mod q) and E_s = -cut_A, and (lo,hi) the note's window."""
    Ev = Evecs(q, d, G, k, G - q)
    nC = tuple(-x for x in CAvec(q, k))
    rho = G % q
    lo, hi = (1, G - q) if rho == 0 else (k, G - k - q)
    holds = [s for s in range(1, G - q + 1) if s % q == G % q and Ev[s] == nC]
    return lo, hi, holds


def block_B(qmax, D0max=2):
    total = 0
    inst = 0
    for (q, d, G, k, L) in window_cases(qmax, D0max):
        lo, hi, holds = interior_instance(q, d, G, k)
        want = [s for s in range(1, G - q + 1) if s % q == G % q and lo <= s <= hi] if lo <= hi else []
        check(holds == want, "B: -cut_A set %r != window %r at %r" % (holds, want, (q, G, k)))
        total += len(want)
        if want:
            inst += 1
    check(total == PINS[("B", qmax)], "B count %d != pinned %d" % (total, PINS[("B", qmax)]))
    # pinned instances
    for (q, d, G, k, want) in [(3, 3, 16, 2, [4, 7, 10]), (6, 6, 31, 2, [7, 13, 19])]:
        lo, hi, holds = interior_instance(q, d, G, k)
        check(holds == want, "B: pin %r %r != %r" % ((q, G, k), holds, want))
    # out-of-family witness: the note's exactness sentence is family-bound
    lo, hi, holds = interior_instance(3, 3, 16, 11)
    check((lo, hi) == (11, 2) and holds == [7],
          "B: expected an out-of-window hold at (3,3,16,11), got window %r holds %r" % ((lo, hi), holds))
    return ("B: %d interior identities over %d instances with a window; pins exact; "
            "out-of-family hold at (q,G,k)=(3,16,11), s=7" % (total, inst))


def periodic_instance(q, d, G, k):
    if G - 2 * q < 1:
        return None
    Ev = Evecs(q, d, G, k, G - q)
    rho = G % q
    lo, hi = (1, G - 2 * q) if rho == 0 else (k, G - k - 2 * q)
    per = [s for s in range(1, G - 2 * q + 1) if Ev[s] == Ev[s + q]]
    want = list(range(lo, hi + 1)) if lo <= hi else []
    return lo, hi, per, want


def block_C(qmax, D0max=2):
    total = 0
    for (q, d, G, k, L) in window_cases(qmax, D0max):
        got = periodic_instance(q, d, G, k)
        if got is None:
            continue
        lo, hi, per, want = got
        check(per == want, "C: periodic set %r != window %r at %r" % (per, want, (q, G, k)))
        total += len(want)
    check(total == PINS[("C", qmax)], "C count %d != pinned %d" % (total, PINS[("C", qmax)]))
    got = periodic_instance(3, 3, 16, 8)
    check(got is not None and got[0:2] == (8, 2) and 1 in got[2],
          "C: expected an out-of-window periodic hold at (3,3,16,8), got %r" % (got,))
    return ("C: %d periodicity identities; out-of-family hold at (q,G,k)=(3,16,8), s=1"
            % (total,))


def block_D(qmax, D0max=2, rank_qmax=5):
    cases = span_cases(qmax, D0max)
    hits = 0
    prop = 0
    ranked = 0
    for (q, D0, T, rho, L, k) in cases:
        d = q * D0
        G = q * T + rho
        check(legal(q, d, G, L, k), "D: out of scope %r" % ((q, D0, T, rho, L, k),))
        Ev = Evecs(q, d, G, k, L - q - 1)
        Es = [Ev[s] for s in range(1, L - q)]
        C = CAvec(q, k)
        cs = [proportional(E, C) for E in Es]
        check(any(c not in (None, 0) for c in cs), "D: no proportional E_s at %r" % ((q, D0, T, rho, L, k),))
        prop += 1
        if q <= rank_qmax:
            ra, rb = ranks(C, Es)
            check(ra == rb, "D: cut_A not in span at %r" % ((q, D0, T, rho, L, k),))
            ranked += 1
        hits += 1
    check(hits == PINS[("D", qmax)], "D count %d != pinned %d" % (hits, PINS[("D", qmax)]))
    check(ranked == PINS[("DRANK", rank_qmax)], "D rank count %d != pinned %d"
          % (ranked, PINS[("DRANK", rank_qmax)]))
    return "D: %d span instances (%d with exact rank), all proportional" % (hits, ranked)


CEXAMPLES = [
    # q, d, G, k, rank{E_s}, rank{E_s, cut_A}
    (6, 6, 31, 28, 6, 7),
    (6, 6, 31, 29, 4, 5),
    (4, 4, 21, 19, 3, 4),
    (6, 6, 33, 31, 4, 5),
]


def block_E():
    out = []
    for (q, d, G, k, wa, wb) in CEXAMPLES:
        L = G
        check(legal(q, d, G, L, k), "E: out of scope %r" % ((q, G, k),))
        # outside the audited family: k > 2q (and D0 = 1, T = 5 here)
        check(k > 2 * q, "E: not outside the audited family %r" % ((q, G, k),))
        Ev = Evecs(q, d, G, k, L - q - 1)
        Es = [Ev[s] for s in range(1, L - q)]
        C = CAvec(q, k)
        ra, rb = ranks(C, Es)
        check((ra, rb) == (wa, wb), "E: ranks %r != %r at %r" % ((ra, rb), (wa, wb), (q, G, k)))
        check(ra != rb, "E: span unexpectedly holds at %r" % ((q, G, k),))
        # definitional confirmation of every E_s value
        for mask in range(1 << q):
            p = pword(mask, q)
            D = defect_definitional(q, d, G, k, p)
            for s in range(1, L - q):
                check(D[s + q] - D[s] == Es[s - 1][mask],
                      "E: definitional E_s mismatch at %r s=%d" % ((q, G, k), s))
        # common zeros of the E_s on the binary cube: exactly the constants
        zeros = [pword(mask, q) for mask in range(1 << q)
                 if all(E[mask] == 0 for E in Es)]
        consts = [(0,) * q, (1,) * q]
        check(sorted(zeros) == sorted(consts),
              "E: common zeros %r != constants at %r" % (zeros, (q, G, k)))
        check(all(minperiod(z) == 1 and cutA(q, k, z) == 0 for z in zeros),
              "E: a zero word is not a constant with cut_A = 0 at %r" % ((q, G, k),))
        out.append((q, G, k, (ra, rb)))
    check(len(out) == PINS[("E", 0)], "E count %d != pinned %d" % (len(out), PINS[("E", 0)]))
    return "E: %d counterexamples %r, zero sets exactly the constants" % (
        len(out), [o[3] for o in out])


MIND_FAMILIES = [
    # q, d, k, rho, s
    (3, 3, 2, 1, 4),
    (3, 3, 2, 1, 7),
    (3, 3, 1, 0, 3),
    (4, 4, 3, 2, 6),
    (5, 5, 2, 1, 6),
    (6, 6, 2, 1, 13),
]


def mind_compare(q, d, k, rho, s, Gs):
    """True iff E_s is the same form at every admissible G in Gs."""
    vals = [Evecs(q, d, G, k, s)[s] for G in Gs if G >= s + q + k]
    return len(vals) >= 2 and all(v == vals[0] for v in vals)


def block_F():
    comparisons = 0
    for (q, d, k, rho, s) in MIND_FAMILIES:
        vals = []
        seen = 0
        j = 5
        while seen < 4:
            G = rho + j * q if rho else j * q
            j += 1
            if G < s + q + k:
                continue
            vals.append(Evecs(q, d, G, k, s)[s])
            seen += 1
        check(seen == 4, "F: pinned family %r has fewer than four G" % ((q, d, k, rho, s),))
        for v in vals[1:]:
            check(v == vals[0], "F: M-IND fails at %r" % ((q, d, k, rho, s),))
            comparisons += 1
    check(comparisons == PINS[("F", 0)], "F count %d != pinned %d" % (comparisons, PINS[("F", 0)]))
    # broader scan: every (q,D0,k,s) at q <= 4, three consecutive G
    broad = 0
    for q in range(2, 5):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                for k in range(1, 2 * q + 1):
                    if k % q == 0:
                        continue
                    for s in range(1, 10):
                        Gs = [rho + t * q if rho else t * q for t in range(12, 16)]
                        vals = [Evecs(q, d, G, k, s)[s] for G in Gs if G >= s + q + k]
                        if len(vals) < 2:
                            continue
                        check(all(v == vals[0] for v in vals),
                              "F: broad M-IND fails at %r" % ((q, d, k, rho, s),))
                        broad += len(vals) - 1
    # the reduction-gap witness: G' = s + d is not admissible when k > d - q,
    # and E_s at G' differs from E_s at admissible G, while E_{G'} = -cut_A.
    q, d, k, rho, s = 3, 3, 2, 1, 13
    Gp = s + d
    check(Gp < s + q + k, "F: expected G' outside the M-IND range")
    at_Gp = Evecs(q, d, Gp, k, max(s, Gp))[s]
    at_G = Evecs(q, d, Gp + q, k, max(s, Gp))[s]
    check(at_Gp != at_G, "F: expected E_s(G') != E_s(G) for the reduction gap")
    nC = tuple(-x for x in CAvec(q, k))
    check(Evecs(q, d, Gp, k, Gp)[Gp] == nC, "F: expected E_{G'} = -cut_A at G'")
    check(at_Gp != nC, "F: expected E_s(G') != -cut_A at G'")
    return ("F: %d pinned + %d broad M-IND comparisons; reduction-gap witness at "
            "(q,d,k,rho,s)=(3,3,2,1,13)" % (comparisons, broad))


def block_G():
    """Self-tests: corrupted predicates must be caught."""
    caught = 0
    total = 0

    def expect_fail(label, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except AssertionError:
            caught += 1
            return
        raise AssertionError("G: self-test not caught: %s" % label)

    def bad_window():
        lo, hi, holds = interior_instance(3, 3, 16, 2)
        check(holds == [4, 7, 10], "pin")
        check(holds == [4, 7, 13], "wrong window")

    expect_fail("window pin", bad_window)

    def bad_rank():
        q, d, G, k = 4, 4, 21, 19
        Ev = Evecs(q, d, G, k, G - q - 1)
        Es = [Ev[s] for s in range(1, G - q)]
        C = CAvec(q, k)
        ra, rb = ranks(C, Es)
        check((ra, rb) == (3, 3), "wrong rank pin")

    expect_fail("rank pin", bad_rank)

    def bad_period():
        got = periodic_instance(3, 3, 16, 2)
        check(got[2] == [s for s in range(1, 9) if s != 2], "wrong periodic set")

    expect_fail("periodic set", bad_period)

    def bad_zero_set():
        q, d, G, k = 6, 6, 31, 28
        Ev = Evecs(q, d, G, k, G - q - 1)
        Es = [Ev[s] for s in range(1, G - q)]
        zeros = [pword(mask, q) for mask in range(1 << q) if all(E[mask] == 0 for E in Es)]
        check(zeros == [(0,) * q], "wrong zero set")

    expect_fail("zero set", bad_zero_set)

    def bad_cut():
        check(cutA(4, 19, (0, 1, 1, 0)) == 1, "wrong cut_A")

    expect_fail("cut_A value", bad_cut)

    def bad_mind():
        q, d, k, rho, s = 3, 3, 2, 1, 4
        vals = [Evecs(q, d, G, k, s)[s] for G in (10, 13) if G >= s + q + k]
        check(len(set(vals)) == 2, "wrong M-IND")

    expect_fail("M-IND", bad_mind)

    def bad_span_target():
        q, d, G, k = 6, 6, 31, 28
        Ev = Evecs(q, d, G, k, G - q - 1)
        Es = [Ev[s] for s in range(1, G - q)]
        X = tuple(pword(mask, q)[0] * pword(mask, q)[1] for mask in range(1 << q))
        ra, rb = ranks(X, Es)
        check(ra == rb, "span target p0 p1")

    expect_fail("span target", bad_span_target)

    check(total == PINS[("G", 0)], "G count %d != pinned %d" % (total, PINS[("G", 0)]))
    check(caught == total, "G: %d/%d self-tests caught" % (caught, total))
    return "G: %d/%d self-tests caught" % (caught, total)


# ---------------------------------------------------------------------------
# pinned exact values

PINS = {
    ("A", 4): 212144, ("A", 5): 1015216,
    ("B", 5): 1180, ("B", 6): 2210,
    ("C", 5): 4441, ("C", 6): 9704,
    ("D", 6): 504, ("D", 7): 912,
    ("DRANK", 5): 244,
    ("E", 0): 4,
    ("F", 0): 18,
    ("G", 0): 7,
}


def main():
    argv = sys.argv[1:]
    deep = "--deep" in argv
    wide = "--wide" in argv
    print(block_A(5 if wide else 4))
    print(block_B(6 if deep else 5))
    print(block_C(6 if deep else 5))
    print(block_D(7 if deep else 6))
    print(block_E())
    print(block_F())
    print(block_G())
    print("OK")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("FAIL: %s" % (exc,))
        raise SystemExit(1)
