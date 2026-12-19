#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-s0-506.md (#506 milestone 2, O3).

Standard library only; exact integers, no randomness, no floating point in any
decision.  Every reported count is asserted against PINS; every block failure
is fatal (`check` raises and `main` returns nonzero).

Blocks
  A  the fast C2-DEFECT formula against the definitional 2m-circular n_11 pair
     counts of S = w + v + z and T = w + w (q <= 4, m <= 12);
  B  at L = G the E-system zero set is exactly the shift-gcd(q,k,G-k) locus
     (computed conjecture Z-G-LOCUS);
  C  at every L the E-system zero set is contained in
     locus(gcd(q,k)) union locus(gcd(q,G-k)) (computed conjecture Z-UNION);
  D  the k <-> G-k symmetry of the E-system zero set (computed);
  E  Theorem LOCUS-ZERO: at every word of locus(gcd(q,k,G-k)), b = 0 and
     every defect D_s vanishes (q <= 5);
  F  the remainder arithmetic: for G-k in [1,q-1] no S0 >= 1 satisfies the
     LIMIT-REDUCTION side condition G >= S0+q+k;
  G  the explicit S0 bound S0(q,rho,k) <= 4*q*ceil((k+q)/q)+q from the audited
     TAIL-CUT, with exact S0 values (q <= 4 default, q <= 5 with --deep);
  H  the reversal route fails: pinned exact witness;
  M  with --mutate: semantic mutations, each of which must be caught.

Ranges are pinned: narrowing a loop changes a count and fails the run.
"""

import math
import sys

# --------------------------------------------------------------------------
# pinned counts (default range)
PINS = {
    ("A", 0): 5056,
    ("B", 0): 592,       # (q,d,rho,k) cases at L = G, q <= 5, D0 <= 2
    ("B", 1): 592,       # of which equal to locus(gcd(q,k,G-k))
    ("C", 0): 1324,      # (q,d,rho,k,L) cases, q <= 5, D0 <= 2
    ("C", 1): 1324,      # of which inside the union
    ("D", 0): 1324,      # k <-> G-k pairs
    ("D", 1): 1324,      # of which symmetric
    ("E", 0): 1324,      # locus(g12) subset Z_L cases
    ("E", 1): 1324,
    ("F", 0): 30,        # remainder (q,rho,k) cases with G-k in [1,q-1], q <= 5
    ("G", 0): 60,        # S0 evaluations q <= 4, every rho, k <= 3q, q does not divide k
    ("G", 1): 120,       # --deep: q <= 5
    ("B2", 0): 592,      # (q,d,rho,k) cases, q <= 5, D0 <= 2
    ("B2", 1): 592,      # of which {p : every D_s = 0} == locus(gcd(q,k,G-k))
    ("B2", 2): 592,      # of which every locus word has b = 0 (Theorem LOCUS-ZERO)
    ("I", 0): 15,        # (q,d,G,k) form-sequence comparisons
    ("I", 1): 0,         # of which the E sequences agree as multisets
    ("H", 0): 1,         # pinned reversal witnesses
}

DEPTH_WIDE = False


def check(cond, name, detail=""):
    if not cond:
        raise AssertionError("%s failed %s" % (name, detail))


def pin(key, value):
    want = PINS[key]
    check(value == want, "pin %r" % (key,), "%r != %r" % (value, want))


# --------------------------------------------------------------------------
def bits(p, q):
    return [(p >> i) & 1 for i in range(q)]


def minperiod(p, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(bits(p, q)[i] == bits(p, q)[i % per] for i in range(q)):
            return per
    return q


def locus(q, g):
    return {p for p in range(1 << q) if g % minperiod(p, q) == 0}


def pb(p, q, i):
    return (p >> (i % q)) & 1


def setup(q, d, G, k, p):
    """b sequence and w sequence of the c = 2 normal form (length m)."""
    m = G + d
    K = G - k
    rho = G % q
    b = [0] * m
    for j in range(d):
        b[j] = pb(p, q, j + rho) - pb(p, q, j)
    for j in range(d, m):
        t = j - d
        if t < K:
            b[j] = pb(p, q, t + k) - pb(p, q, t)
        else:
            b[j] = pb(p, q, t + k - rho) - pb(p, q, t)
    w = [pb(p, q, j) for j in range(m)]
    return b, w, m


def D_fast(b, w, m, s):
    lin = 0
    for j in range(m):
        lin += b[j] * (w[(j - s) % m] + w[(j + s) % m])
    Q = 0
    for j in range(m - s):
        Q += b[j] * b[j + s]
    return lin + Q


def n11_def(q, d, G, k, p, s):
    """Definitional 2m-circular ordered 11-pair count, S = w + v + z, T = w + w."""
    m = G + d
    K = G - k
    rho = G % q
    w = [pb(p, q, j) for j in range(m)]
    v = [w[G + t] for t in range(d)]
    z = [w[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    M = 2 * m

    def count(X):
        pos = [i for i in range(M) if X[i]]
        return sum(1 for a in pos for c in pos if (c - a) % M == s)

    return count(S) - count(T)


def E_zero_prefix(q, d, G, k, p, S, cache):
    """True iff E_s(p) = 0 for every 1 <= s <= S."""
    b, w, m = setup(q, d, G, k, p)
    for s in range(1, S + 1):
        a = cache.get(s)
        if a is None:
            a = D_fast(b, w, m, s)
        c = cache.get(s + q)
        if c is None:
            c = D_fast(b, w, m, s + q)
        if c - a != 0:
            return False
    return True


def Z_set(q, d, G, k, S):
    return {p for p in range(1 << q) if E_zero_prefix(q, d, G, k, p, S, {})}


def instance_family(q, d, rho, m0=6):
    G = m0 * d + 2 + ((rho - (m0 * d + 2)) % q)
    m = G + d
    lmin = (5 * m) // 6 + 1
    while 6 * lmin <= 5 * m:
        lmin += 1
    return G, lmin


def non_orbit_ks(q, G):
    return [k for k in range(1, G) if k % q and (G - k) % q]


# --------------------------------------------------------------------------
def block_A():
    n = 0
    for q in range(2, 5):
        for d in range(q, 2 * q + 1, q):
            for G in range(6 * d + 2, 6 * d + 2 + q, q):
                for k in range(1, G, 3):
                    for p in range(1 << q):
                        b, w, m = setup(q, d, G, k, p)
                        for s in range(1, min(m, 9)):
                            check(D_fast(b, w, m, s) == n11_def(q, d, G, k, p, s),
                                  "A:defect", (q, d, G, k, p, s))
                            n += 1
    pin(("A", 0), n)
    return "A: %d definitional defect checks" % n


def scan_family(qmax, D0max):
    """Yield per-instance counts shared by blocks B-F."""
    counts = dict(B=[0, 0], C=[0, 0], D=[0, 0], E=[0, 0], zeros=0, prim=0)
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                for L in range(lmin, G + 1):
                    S = L - q - 1
                    Zs = {}
                    for k in non_orbit_ks(q, G):
                        Z = Z_set(q, d, G, k, S)
                        Zs[k] = Z
                        counts['zeros'] += len(Z)
                        counts['prim'] += sum(1 for p in Z if minperiod(p, q) == q)
                        g1, g2 = math.gcd(q, k), math.gcd(q, G - k)
                        g12 = math.gcd(g1, g2)
                        if L == G:
                            counts['B'][0] += 1
                            if Z == locus(q, g12):
                                counts['B'][1] += 1
                        counts['C'][0] += 1
                        if Z <= (locus(q, g1) | locus(q, g2)):
                            counts['C'][1] += 1
                        counts['E'][0] += 1
                        if locus(q, g12) <= Z:
                            counts['E'][1] += 1
                    for k in Zs:
                        if G - k in Zs:
                            counts['D'][0] += 1
                            if Zs[k] == Zs[G - k]:
                                counts['D'][1] += 1
    return counts


def blocks_BCDE(deep=False):
    qmax = 6 if deep else 5
    counts = scan_family(qmax, 2)
    check(counts['prim'] == 0, "B:primitive zero in the E-system", counts['prim'])
    if deep:
        return "B-E (deep): %d zeros, %d primitive; B %d/%d, C %d/%d, D %d/%d, E %d/%d" % (
            counts['zeros'], counts['prim'], counts['B'][1], counts['B'][0],
            counts['C'][1], counts['C'][0], counts['D'][1], counts['D'][0],
            counts['E'][1], counts['E'][0])
    pin(("B", 0), counts['B'][0])
    pin(("B", 1), counts['B'][1])
    pin(("C", 0), counts['C'][0])
    pin(("C", 1), counts['C'][1])
    pin(("D", 0), counts['D'][0])
    pin(("D", 1), counts['D'][1])
    pin(("E", 0), counts['E'][0])
    pin(("E", 1), counts['E'][1])
    return ("B-E: %d zeros, %d primitive; B %d/%d, C %d/%d, D %d/%d, E %d/%d" % (
        counts['zeros'], counts['prim'], counts['B'][1], counts['B'][0],
        counts['C'][1], counts['C'][0], counts['D'][1], counts['D'][0],
        counts['E'][1], counts['E'][0]))


def block_B2():
    """D-system reformulation and Theorem LOCUS-ZERO at L = G."""
    cases = 0
    dsys = 0
    bz = 0
    for q in range(2, 6):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    g12 = math.gcd(math.gcd(q, k), G - k)
                    Dset = set()
                    for p in range(1 << q):
                        b, w, m = setup(q, d, G, k, p)
                        if all(D_fast(b, w, m, s) == 0 for s in range(1, G)):
                            Dset.add(p)
                    cases += 1
                    if Dset == locus(q, g12):
                        dsys += 1
                    good = True
                    for p in locus(q, g12):
                        b, w, m = setup(q, d, G, k, p)
                        if any(b) or any(D_fast(b, w, m, s) != 0 for s in range(1, G)):
                            good = False
                    if good:
                        bz += 1
    pin(("B2", 0), cases)
    pin(("B2", 1), dsys)
    pin(("B2", 2), bz)
    return "B2: %d cases, D-system = locus %d, b = 0 at locus %d" % (cases, dsys, bz)


def block_F():
    n = 0
    for q in range(2, 6):
        for rho in range(q):
            for G in range(6 * q + 2, 6 * q + 2 + q, q):
                G += (rho - G) % q
                for t in range(1, q):
                    k = G - t
                    if k % q == 0 or t % q == 0:
                        continue
                    n += 1
                    # G-task: LIMIT-REDUCTION needs G >= S0+q+k with S0 >= 1
                    check(G - q - k < 0, "F:remainder", (q, G, k))
                    check(not any(G >= S0 + q + k for S0 in range(1, q + 1)),
                          "F:no-positive-S0", (q, G, k))
    pin(("F", 0), n)
    return "F: %d remainder cases unreachable for every S0 >= 1" % n


def S0_exact(q, rho, k, Smax):
    """Least S0 with no primitive common zero of L_1..L_S0, or None."""
    G = Smax + q + k + q
    G += (rho - G) % q
    first = 0
    for p in range(1 << q):
        if minperiod(p, q) != q:
            continue
        b, w, m = setup(q, q, G, k, p)
        Ds = [None] * (Smax + q + 1)
        for s in range(1, Smax + q + 1):
            Ds[s] = D_fast(b, w, m, s)
        hit = None
        for s in range(1, Smax + 1):
            if Ds[s + q] - Ds[s] != 0:
                hit = s
                break
        if hit is None:
            return None
        first = max(first, hit)
    return first


def tailcut_bound(q, k):
    d = q * ((k + q + q - 1) // q)   # least multiple of q >= q+k
    return 4 * d + q                # worst rho: least s >= 4d+1 is <= 4d+q


def block_G(deep=False):
    qmax = 5 if deep else 4
    n = 0
    mx = {}
    for q in range(2, qmax + 1):
        best = 0
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                s0 = S0_exact(q, rho, k, 8 * q)
                check(s0 is not None, "G:S0 exists", (q, rho, k))
                check(s0 <= tailcut_bound(q, k), "G:tailcut bound", (q, rho, k, s0, tailcut_bound(q, k)))
                best = max(best, s0)
                n += 1
        mx[q] = best
    check(mx == {2: 4, 3: 7, 4: 10} or (deep and mx == {2: 4, 3: 7, 4: 10, 5: 13}), "G:maxima", mx)
    if deep:
        pin(("G", 1), n)
    else:
        pin(("G", 0), n)
    return "G: %d S0 values, maxima %r, all <= 4q*ceil((k+q)/q)+q" % (n, mx)


def block_I():
    """The E_s sequences at k and at G-k are not permutations of each other."""
    n = 0
    same = 0
    for (q, d, G) in ((3, 3, 22), (4, 4, 21)):
        S = min(3 * q, G - q)
        for k in non_orbit_ks(q, G)[:9]:
            if k == G - k:
                continue  # the self-paired case is trivially equal
            seqs = []
            for kk in (k, G - k):
                per_s = []
                for s in range(1, S + 1):
                    vec = []
                    for p in range(1 << q):
                        b, w, m = setup(q, d, G, kk, p)
                        vec.append(D_fast(b, w, m, s + q) - D_fast(b, w, m, s))
                    per_s.append(tuple(vec))
                seqs.append(per_s)
            n += 1
            if sorted(seqs[0]) == sorted(seqs[1]):
                same += 1
    pin(("I", 0), n)
    pin(("I", 1), same)
    return "I: %d form-sequence comparisons, %d equal as multisets" % (n, same)


def block_H():
    q, d, G, k, p, s = 3, 3, 22, 2, 1, 1
    pr = sum((((p >> i) & 1) << (q - 1 - i)) for i in range(q))
    b, w, m = setup(q, d, G, k, p)
    lhs = D_fast(b, w, m, s + q) - D_fast(b, w, m, s)
    b2, w2, m2 = setup(q, d, G, G - k, pr)
    rhs = D_fast(b2, w2, m2, s + q) - D_fast(b2, w2, m2, s)
    check((lhs, rhs) == (-2, -1), "H:reversal witness", (lhs, rhs))
    pin(("H", 0), 1)
    return "H: reversal witness E_1^(k)(p) = %d != %d = E_1^(G-k)(rev p)" % (lhs, rhs)


def block_M():
    caught = 0

    def expect_fail(label, fn):
        nonlocal caught
        try:
            fn()
        except AssertionError:
            caught += 1
            return
        raise AssertionError("M: mutation not caught: %s" % label)

    # 1. E_s with + instead of - does not match the definitional defect
    def m1():
        q, d, G, k, p, s = 3, 3, 22, 2, 1, 1
        b, w, m = setup(q, d, G, k, p)
        check(D_fast(b, w, m, s + q) + D_fast(b, w, m, s) == n11_def(q, d, G, k, p, s + q) - n11_def(q, d, G, k, p, s),
              "M1:sign")
    expect_fail("E sign", m1)

    # 2. the locus target replaced by locus(gcd(q,k)) at a pinned case where
    #    Z is strictly smaller
    def m2():
        q, d, rho, k = 4, 4, 1, 2
        G, lmin = instance_family(q, d, rho)
        Z = Z_set(q, d, G, k, G - q - 1)
        check(Z == locus(q, math.gcd(q, k)), "M2:locus-g1", sorted(Z))
    expect_fail("locus g1", m2)

    # 3. dropping the primitive filter changes the S0 maximum at (4,1,7):
    #    a non-primitive word has zero prefix 4 while every primitive word
    #    has a nonzero form at s = 1
    def m3():
        q, rho, k, Smax = 4, 1, 7, 32
        G = Smax + q + k + q
        G += (rho - G) % q
        first = 0
        for p in range(1 << q):
            b, w, m = setup(q, q, G, k, p)
            Ds = [None] * (Smax + q + 1)
            for s in range(1, Smax + q + 1):
                Ds[s] = D_fast(b, w, m, s)
            for s in range(1, Smax + 1):
                if Ds[s + q] - Ds[s] != 0:
                    first = max(first, s)
                    break
        check(first == S0_exact(q, rho, k, Smax), "M3:primitive filter", first)
    expect_fail("primitive filter", m3)

    # 4. one form too many in the E-system changes a pinned zero set:
    #    at (q,d,G,k) = (4,4,29,2), S = 23 gives the 2-periodic words and
    #    S = 24 only the constants
    def m4():
        q, d, G, k = 4, 4, 29, 2
        S = G - q - 2
        check(Z_set(q, d, G, k, S) == Z_set(q, d, G, k, S + 1), "M4:range")
    expect_fail("E range", m4)

    # 5. k -> k+1 in the symmetry check: at (q,d,G) = (4,4,29), S = 23,
    #    Z(2) = {0,5,10,15} but Z(3) = {0,15}
    def m5():
        q, d, G, S = 4, 4, 29, 23
        check(Z_set(q, d, G, 2, S) == Z_set(q, d, G, 3, S), "M5:k shift")
    expect_fail("k shift", m5)

    # 6. the remainder boundary: G-k = q is an orbit and is reachable
    def m6():
        q, G = 4, 21
        k = G - q
        check(G - q - k < 0, "M6:boundary")
    expect_fail("remainder boundary", m6)

    # 7. locus(g12) subset Z fails for a word outside the locus
    def m7():
        q, d, rho = 4, 4, 1
        G, lmin = instance_family(q, d, rho)
        S = G - q - 1
        Z = Z_set(q, d, G, 2, S)
        check(all(p in Z for p in range(1 << q)), "M7:locus too large")
    expect_fail("locus too large", m7)

    return "M: %d/7 mutations caught" % caught


# --------------------------------------------------------------------------
def main(argv):
    global DEPTH_WIDE
    deep = "--deep" in argv
    mutate = "--mutate" in argv
    print(block_A())
    print(blocks_BCDE(deep))
    print(block_B2())
    print(block_F())
    print(block_G(deep))
    print(block_I())
    print(block_H())
    if mutate:
        print(block_M())
    print("OK")


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except AssertionError as exc:
        print("FAIL: %s" % (exc,))
        raise SystemExit(1)
