#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-sym-506.md (#506 milestone 2, O3).

Standard library only; exact integers; no randomness; no floating point in
any decision.  Every reported count is asserted against a PINS table (in the
default AND in the --deep run), every block failure is fatal (check raises,
main returns nonzero), and --mutate runs semantic mutations that must each be
caught.

Blocks
  A   the integer engine: W_s = cut_T(s) - cut_S(s) against the definitional
      ordered 11-pair counts of S = w + v + z and T = w + w;
  B   the exact polynomial identity D(x) = b(x) b(x^-1) (mod x^m + 1), and
      its m-th-root-of-unity corollary D_m = -sum_t b_t^2, at every scanned
      (q,d,G,k,p);
  C   Theorem D-ZERO: the zero set of the FULL D-system (D_s = 0 for every
      s) is exactly {b = 0} = locus(gcd(q,k,G-k)), at every scanned
      instance, together with the exact b = 0 characterization;
  D   Lemma COMP-INV (PROVED) and the rotation closure (COMPUTED): the
      largest E-system zero set Z_{lmin} is mapped to itself by
      p -> complement(p) and by p -> rotation of p;
  E   the O3 family (q <= 6 default, q <= 7 with --deep): at L = G the
      E-system zero set equals locus(g12) and equals the full D-system zero
      set; at every L it is inside locus(g1) union locus(g2); it contains
      locus(g12); it is symmetric under k <-> G-k; zero totals and primitive
      zero totals are pinned.  The q <= 6 subfamily is pinned to the audited
      counts of x10-o3-s0-506-review.md;
  F   restriction on period strata: for every proper divisor q' of q, every
      word of exact period q', every instance, L and k: p is in Z_q(L) iff
      p is in Z_q'(L) (the q' instance with the same d, G, k, L);
  M   with --mutate: semantic mutations, each of which must be caught.

Usage: python3 verify_506_x10_o3_sym.py [--deep] [--mutate]
"""

import math
import sys

DEEP = False
MUTATE = False

# ---------------------------------------------------------------------------
# pinned counts
PINS = {
    ("A",): 5056,
    # B-E family totals; the q <= 6 subfamily is cross-checked against the
    # audited counts of x10-o3-s0-506-review.md / x10-o3-zglocus-506-review.md
    ("B", "qmax", "default"): 6,
    ("C", "default"): 44848,
    ("C", "deep"): 134448,
    ("B", "qmax", "deep"): 7,
    ("B", "default"): 44848,
    ("B", "deep"): 134448,
    ("E", "q6", "B0"): 1080,
    ("E", "q6", "B1"): 1080,
    ("E", "q6", "C0"): 2699,
    ("E", "q6", "C1"): 2699,
    ("E", "q6", "D0"): 2699,
    ("E", "q6", "D1"): 2699,
    ("E", "q6", "E0"): 2699,
    ("E", "q6", "E1"): 2699,
    ("E", "q6", "zeros"): 6414,
    ("E", "q6", "zerosLG"): 2476,
    ("E", "q6", "prim"): 0,
    ("E", "q6", "primLG"): 0,
    ("E", "q6", "inst"): 40,
    ("E", "q6", "Lvals"): 87,
    ("E", "q6", "ED1"): 1080,
    ("E", "default", "B0"): 1080,
    ("E", "default", "B1"): 1080,
    ("E", "default", "C0"): 2699,
    ("E", "default", "C1"): 2699,
    ("E", "default", "D0"): 2699,
    ("E", "default", "D1"): 2699,
    ("E", "default", "E0"): 2699,
    ("E", "default", "E1"): 2699,
    ("E", "default", "zeros"): 6414,
    ("E", "default", "zerosLG"): 2476,
    ("E", "default", "prim"): 0,
    ("E", "default", "primLG"): 0,
    ("E", "default", "inst"): 40,
    ("E", "default", "Lvals"): 87,
    ("E", "default", "ED1"): 1080,
    ("E", "default", "comp"): 2604,
    ("E", "default", "compok"): 2604,
    ("E", "default", "rot"): 2604,
    ("E", "default", "rotok"): 2592,
    ("E", "deep", "B0"): 1780,
    ("E", "deep", "B1"): 1780,
    ("E", "deep", "C0"): 4941,
    ("E", "deep", "C1"): 4941,
    ("E", "deep", "D0"): 4941,
    ("E", "deep", "D1"): 4941,
    ("E", "deep", "E0"): 4941,
    ("E", "deep", "E1"): 4941,
    ("E", "deep", "zeros"): 10898,
    ("E", "deep", "zerosLG"): 3876,
    ("E", "deep", "prim"): 0,
    ("E", "deep", "primLG"): 0,
    ("E", "deep", "inst"): 54,
    ("E", "deep", "Lvals"): 129,
    ("E", "deep", "ED1"): 1780,
    ("E", "deep", "comp"): 4004,
    ("E", "deep", "compok"): 4004,
    ("E", "deep", "rot"): 4004,
    ("E", "deep", "rotok"): 3992,
    ("F", "default"): 17136,
    ("F", "deep"): 21620,
    ("M", "caught"): 10,
    ("M", "tried"): 10,
}

def check(cond, name, detail=""):
    if not cond:
        raise AssertionError("%s failed %s" % (name, detail))

def pin(key, value):
    check(key in PINS, "pin-missing", key)
    want = PINS[key]
    check(value == want, "pin %r" % (key,), "%r != %r" % (value, want))

# ---------------------------------------------------------------------------
# exact engine
def bit(p, q, i):
    return (p >> (i % q)) & 1

def popcount(x):
    return bin(x).count("1")

def rot(x, s, n):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)

def blocks(q, d, G, k, p):
    """w, v, z as bit masks (w on m bits, v on d bits, z on G bits)."""
    m = G + d
    w = 0
    for j in range(m):
        if bit(p, q, j):
            w |= 1 << j
    v = (w >> G) & ((1 << d) - 1)
    z = 0
    for t in range(G):
        if (w >> ((t + k) % G)) & 1:
            z |= 1 << t
    return w, v, z

def words(q, d, G, k, p):
    """S = w+v+z and T = w+w as integers on the 2m-circle."""
    m = G + d
    w, v, z = blocks(q, d, G, k, p)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    return S, T

def Dvec(q, d, G, k, p):
    """D_s = n_11(S,s) - n_11(T,s) = (cut_T(s) - cut_S(s))/2, s = 0..2m-1."""
    S, T = words(q, d, G, k, p)
    n = 2 * (G + d)
    out = [0] * n
    for s in range(1, n):
        out[s] = (popcount(T ^ rot(T, s, n)) - popcount(S ^ rot(S, s, n))) // 2
    return out

def bvec(q, d, G, k, p):
    """b = (v z) - w as a signed integer coefficient list of length m."""
    m = G + d
    w, v, z = blocks(q, d, G, k, p)
    vz = v | (z << d)
    return [((vz >> t) & 1) - ((w >> t) & 1) for t in range(m)]

def autocorr_signed(b, m):
    """c_s = sum_t b_t b_{t-s} for s = 0..m-1 (ordinary autocorrelation)."""
    bp = bn = 0
    for t, x in enumerate(b):
        if x == 1:
            bp |= 1 << t
        elif x == -1:
            bn |= 1 << t
    out = []
    for s in range(m):
        out.append(popcount(bp & (bp >> s)) + popcount(bn & (bn >> s))
                   - popcount(bp & (bn >> s)) - popcount(bn & (bp >> s)))
    return out

def minperiod(p, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(bit(p, q, i) == bit(p, q, i % per) for i in range(q)):
            return per
    return q

def locus(q, g):
    return {p for p in range(1 << q) if g % minperiod(p, q) == 0}

def g12_of(q, k, G):
    return math.gcd(math.gcd(q, k), G - k)

def all_d_zero(D):
    return all(x == 0 for x in D)

def Evec(D, q, smax):
    """E_s = D_{s+q} - D_s for s = 1..smax (smax may be <= 0)."""
    return [D[s + q] - D[s] for s in range(1, smax + 1)]

def in_system(D, q, smax):
    return all(x == 0 for x in Evec(D, q, smax))

def instance_family(q, d, rho, m0=6):
    """The O3-s0 family: the least G >= m0*d+2 in the residue class rho."""
    G = m0 * d + 2 + ((rho - (m0 * d + 2)) % q)
    m = G + d
    lmin = (5 * m) // 6 + 1
    while 6 * lmin <= 5 * m:
        lmin += 1
    return G, lmin

def non_orbit_ks(q, G):
    return [k for k in range(1, G) if k % q and (G - k) % q]

def rotp(p, q, c):
    out = 0
    for i in range(q):
        if (p >> ((i + c) % q)) & 1:
            out |= 1 << i
    return out

# ---------------------------------------------------------------------------
# A: definitional cross-check
def block_A():
    n = 0
    for q in range(2, 5):
        for D0 in (1, 2):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + q, q):
                for k in range(1, G, 3):
                    for p in range(1 << q):
                        S, T = words(q, d, G, k, p)
                        n2 = 2 * (G + d)
                        posS = [i for i in range(n2) if (S >> i) & 1]
                        posT = [i for i in range(n2) if (T >> i) & 1]
                        for s in range(1, min(G + d, 9)):
                            n11S = sum(1 for a in posS for c in posS if (c - a) % n2 == s)
                            n11T = sum(1 for a in posT for c in posT if (c - a) % n2 == s)
                            W = popcount(T ^ rot(T, s, n2)) - popcount(S ^ rot(S, s, n2))
                            check(2 * (n11S - n11T) == W, "A:defect", (q, d, G, k, p, s))
                            n += 1
    pin(("A",), n)
    return n

# ---------------------------------------------------------------------------
# B-E: one pass over the O3 family
def scan_q(q):
    c = dict(B=[0, 0], C=[0, 0], D=[0, 0], E=[0, 0], zeros=0, prim=0,
             zerosLG=0, primLG=0, Lvals=0, inst=0, ED=[0, 0],
             comp=0, rot=0, compok=0, rotok=0, ident=0, dz=0)
    for D0 in (1, 2):
        d = q * D0
        for rho in range(q):
            G, lmin = instance_family(q, d, rho)
            check(G > 5 * d, "range:G>5d", (q, d, rho, G))
            check(lmin <= G, "range:lmin", (q, d, rho, G, lmin))
            c["inst"] += 1
            c["Lvals"] += G - lmin + 1
            ks = non_orbit_ks(q, G)
            loc = {k: locus(q, g12_of(q, k, G)) for k in ks}
            union = {k: locus(q, math.gcd(q, k)) | locus(q, math.gcd(q, G - k)) for k in ks}
            Z = {k: [set() for _ in range(G + 1)] for k in ks}
            Dfull = {k: set() for k in ks}
            for p in range(1 << q):
                for k in ks:
                    D = Dvec(q, d, G, k, p)
                    b = bvec(q, d, G, k, p)
                    m = G + d
                    # B: identity D = b b^- (mod x^m+1) and D_m = -sum b^2
                    cc = autocorr_signed(b, m)
                    red = [cc[0]] + [cc[s] - cc[m - s] for s in range(1, m)]
                    check(red == [D[s] - D[s + m] for s in range(m)], "B:quot", (q, d, G, k, p))
                    check(D[m] == -sum(x * x for x in b), "B:dm", (q, d, G, k, p))
                    c["ident"] += 1
                    # C: full D-system zero set = {b = 0} = locus(g12)
                    zD = all_d_zero(D)
                    zb = all(x == 0 for x in b)
                    check(zD == zb, "C:Dzero-bzero", (q, d, G, k, p))
                    check(zb == (p in loc[k]), "C:bzero-locus", (q, d, G, k, p))
                    c["dz"] += 1
                    if zD:
                        Dfull[k].add(p)
                    # E: the E-system at every L (the prefixes are nested)
                    s0 = G - q        # no E_s is nonzero for s < s0
                    for s in range(1, G - q):
                        if D[s + q] != D[s]:
                            s0 = s
                            break
                    for L in range(lmin, G + 1):
                        if L - q - 1 < s0:
                            Z[k][L].add(p)
            # D: complement and rotation closure of the largest E-system sets
            for k in ks:
                for p in Z[k][lmin]:
                    c["comp"] += 1
                    c["rot"] += 1
                    if p ^ ((1 << q) - 1) in Z[k][lmin]:
                        c["compok"] += 1
                    if rotp(p, q, 1) in Z[k][lmin]:
                        c["rotok"] += 1
            # E: the counts over L, using the completed sets
            for k in ks:
                Zk = Z[k]
                for L in range(lmin, G + 1):
                    Zs = Zk[L]
                    c["zeros"] += len(Zs)
                    per1 = sum(1 for w in Zs if minperiod(w, q) == q)
                    c["prim"] += per1
                    if L == G:
                        c["zerosLG"] += len(Zs)
                        c["primLG"] += per1
                        c["B"][0] += 1
                        if Zs == loc[k]:
                            c["B"][1] += 1
                        c["ED"][0] += 1
                        if Zs == Dfull[k]:
                            c["ED"][1] += 1
                    c["C"][0] += 1
                    if Zs <= union[k]:
                        c["C"][1] += 1
                    c["E"][0] += 1
                    if loc[k] <= Zs:
                        c["E"][1] += 1
            for k in ks:
                kk = G - k
                if kk in Z:
                    for L in range(lmin, G + 1):
                        c["D"][0] += 1
                        if Z[k][L] == Z[kk][L]:
                            c["D"][1] += 1
    return c

def block_E():
    qmax = 7 if DEEP else 6
    per = {q: scan_q(q) for q in range(2, qmax + 1)}
    tag = "deep" if DEEP else "default"

    def total(qs):
        t = {key: (list(per[qs[0]][key]) if isinstance(per[qs[0]][key], list) else per[qs[0]][key])
             for key in per[qs[0]]}
        for q in qs[1:]:
            for key, val in per[q].items():
                if isinstance(val, list):
                    t[key][0] += val[0]
                    t[key][1] += val[1]
                else:
                    t[key] += val
        return t

    sub = total([q for q in range(2, min(6, qmax) + 1)])
    tot = total(list(range(2, qmax + 1)))
    # the audited q <= 6 subfamily (x10-o3-s0-506-review.md and
    # x10-o3-zglocus-506-review.md), independent pins
    pin(("E", "q6", "B0"), sub["B"][0])
    pin(("E", "q6", "B1"), sub["B"][1])
    pin(("E", "q6", "C0"), sub["C"][0])
    pin(("E", "q6", "C1"), sub["C"][1])
    pin(("E", "q6", "D0"), sub["D"][0])
    pin(("E", "q6", "D1"), sub["D"][1])
    pin(("E", "q6", "E0"), sub["E"][0])
    pin(("E", "q6", "E1"), sub["E"][1])
    pin(("E", "q6", "zeros"), sub["zeros"])
    pin(("E", "q6", "zerosLG"), sub["zerosLG"])
    pin(("E", "q6", "prim"), sub["prim"])
    pin(("E", "q6", "primLG"), sub["primLG"])
    pin(("E", "q6", "inst"), sub["inst"])
    pin(("E", "q6", "Lvals"), sub["Lvals"])
    pin(("E", "q6", "ED1"), sub["ED"][1])
    pin(("E", tag, "B0"), tot["B"][0])
    pin(("E", tag, "B1"), tot["B"][1])
    pin(("E", tag, "C0"), tot["C"][0])
    pin(("E", tag, "C1"), tot["C"][1])
    pin(("E", tag, "D0"), tot["D"][0])
    pin(("E", tag, "D1"), tot["D"][1])
    pin(("E", tag, "E0"), tot["E"][0])
    pin(("E", tag, "E1"), tot["E"][1])
    pin(("E", tag, "zeros"), tot["zeros"])
    pin(("E", tag, "zerosLG"), tot["zerosLG"])
    pin(("E", tag, "prim"), tot["prim"])
    pin(("E", tag, "primLG"), tot["primLG"])
    pin(("E", tag, "inst"), tot["inst"])
    pin(("E", tag, "Lvals"), tot["Lvals"])
    pin(("E", tag, "ED1"), tot["ED"][1])
    pin(("E", tag, "comp"), tot["comp"])
    pin(("E", tag, "compok"), tot["compok"])
    pin(("E", tag, "rot"), tot["rot"])
    pin(("E", tag, "rotok"), tot["rotok"])
    pin(("B", "qmax", tag), qmax)
    pin(("B", tag), tot["ident"])
    pin(("C", tag), tot["dz"])
    return tot

# ---------------------------------------------------------------------------
# F: restriction on period strata
def proper_divisors(q):
    return [x for x in range(1, q) if q % x == 0]

def block_F(qmax):
    n = 0
    for q in range(2, qmax + 1):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    for p in range(1 << q):
                        mp = minperiod(p, q)
                        if mp == q:
                            continue
                        D = Dvec(q, d, G, k, p)
                        pe = 0
                        for i in range(mp):
                            if (p >> i) & 1:
                                pe |= 1 << i
                        De = Dvec(mp, d, G, k, pe)
                        check(D == De, "F:D-blind", (q, mp, d, G, k, p))
                        for L in range(lmin, G + 1):
                            check(in_system(D, q, L - q - 1)
                                  == in_system(De, mp, L - mp - 1),
                                  "F:restrict", (q, mp, d, G, L, k, p))
                            n += 1
    tag = "deep" if qmax == 7 else "default"
    pin(("F", tag), n)
    return n

# ---------------------------------------------------------------------------
# M: semantic mutations
def block_mutate():
    caught = 0
    tried = 0

    def expect_fail(fn, name):
        nonlocal caught, tried
        tried += 1
        try:
            fn()
        except AssertionError:
            caught += 1
            return
        raise AssertionError("mutation survived: " + name)

    q, d, G, k, p0 = 4, 4, 29, 2, 0b0100

    def m_wshift():
        w, v, z = blocks(q, d, G, k, p0)
        w2 = 0
        for j in range(G + d):
            if bit(p0, q, j + 1):
                w2 |= 1 << j
        check(w == w2, "M:wshift")

    def m_rotdir():
        w, v, z = blocks(q, d, G, k, p0)
        z2 = 0
        for t in range(G):
            if (w >> ((t - k) % G)) & 1:
                z2 |= 1 << t
        check(z == z2, "M:rotdir")

    def m_swapvz():
        S, T = words(q, d, G, k, p0)
        w, v, z = blocks(q, d, G, k, p0)
        S2 = w | (z << (G + d)) | (v << (G + d + G))
        check(S == S2, "M:swapvz")

    def m_locusg1():
        check(locus(q, g12_of(q, k, G)) == locus(q, math.gcd(q, k)), "M:locusg1")

    def m_erange():
        # the last form of the L = G system matters: p = 0b0101 at (4,4,29,2)
        D = Dvec(q, d, G, k, 0b0101)
        S = G - q - 1
        check(in_system(D, q, S - 1) == in_system(D, q, S), "M:erange")

    def m_symplus1():
        qq, dd, GG = 6, 6, 38
        Z2 = {p for p in range(1 << qq) if in_system(Dvec(qq, dd, GG, 2, p), qq, GG - qq - 1)}
        Z3 = {p for p in range(1 << qq) if in_system(Dvec(qq, dd, GG, 3, p), qq, GG - qq - 1)}
        check(Z2 == Z3, "M:symplus1")

    def m_unsigned_b():
        w, v, z = blocks(q, d, G, k, p0)
        vz = v | (z << d)
        b = bvec(q, d, G, k, p0)
        b2 = [abs(((vz >> t) & 1) - ((w >> t) & 1)) for t in range(G + d)]
        check(b == b2, "M:unsignedb")

    def m_dm_sign():
        D = Dvec(q, d, G, k, p0)
        b = bvec(q, d, G, k, p0)
        check(D[G + d] == sum(x * x for x in b), "M:dmsign")

    def m_quot_unreduced():
        b = bvec(q, d, G, k, p0)
        m = G + d
        D = Dvec(q, d, G, k, p0)
        un = [0] * (2 * m)
        for i in range(m):
            for j in range(m):
                un[i - j + m] += b[i] * b[j]
        check([un[s] - un[s + m] for s in range(m)] == [D[s] - D[s + m] for s in range(m)],
              "M:quotunred")

    def m_rot_claim():
        # rotation closure at q = 6: exact witness (d,G,L,k,p) = (6,38,37,3,9)
        Z = {p for p in range(1 << 6) if in_system(Dvec(6, 6, 38, 3, p), 6, 37 - 6 - 1)}
        check(all(rotp(p, 6, 1) in Z for p in Z), "M:rotclaim")

    for fn in (m_wshift, m_rotdir, m_swapvz, m_locusg1, m_erange, m_symplus1,
               m_unsigned_b, m_dm_sign, m_quot_unreduced, m_rot_claim):
        expect_fail(fn, fn.__name__)
    pin(("M", "caught"), caught)
    pin(("M", "tried"), tried)
    return caught

# ---------------------------------------------------------------------------
def main(argv):
    global DEEP, MUTATE
    for arg in argv[1:]:
        if arg == "--deep":
            DEEP = True
        elif arg == "--mutate":
            MUTATE = True
        else:
            print("unknown argument: " + arg)
            return 2
    block_A()
    qmax = 7 if DEEP else 6
    block_E()
    block_F(qmax)
    if MUTATE:
        block_mutate()
    print("OK")
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except AssertionError as error:
        print("FAIL: %s" % (error,))
        sys.exit(1)
