#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-sym-506.md (#506, O3).

Written from scratch for this audit, with no code shared with the packet
verifier verify_506_x10_o3_sym.py.  Standard library only, exact integers,
no randomness, no floating point.

Independent engine
  * the words w, P, v, z are plain Python lists of bits;
  * the ordered 11-pair counts n_11(X, s) are one cyclic correlation, computed
    by a single exact integer multiplication in base 2^8 (the coefficients are
    < 2^8, so there are no carries), never the packet's cut/popcount formula;
  * the Lemma ID-D product b(x) b(x^-1) is reduced mod x^m + 1 by a direct
    double loop over the signed coefficients.

Blocks
  P   exact polynomial identity D = b b^- (mod x^m+1) and D_m = -sum b_t^2 by
      a second, dense Laurent double loop at small m;
  B   the same identity and D-M coefficientwise at every scanned
      (q,d,G,k,p), together with the exact b = Delta ++ e description;
  C   Theorem D-ZERO: {every D_s = 0} = {b = 0} = locus(gcd(q,k,G-k)),
      and the zero set does not depend on L;
  D   the restricted D-system s = 1..G-1 versus the full one at L = G (the
      range used by the note's Sec. 3.2 equivalence);
  E   the O3 family: Z_G = locus(g12) and Z_G = full D-system at L = G,
      Z_L inside locus(g1) union locus(g2), locus(g12) inside Z_L, the
      k <-> G-k symmetry, zero totals, primitive zeros, per-q counts;
  F   restriction on exact-period strata: Z(q) and Z(q') at the same L;
  K   complement invariance, and the rotation-closure refutation (witnesses);
  W   the Sec. 5.3 witness (Z_L strictly larger than Z_G, not in the locus).

Usage: python3 verify_506_x10_o3_sym_audit.py [--deep] [--long]
"""

import math
import sys

DEEP = False
LONG = False

# ---------------------------------------------------------------------------
PINS = {
    # P: dense small-m instances (q <= 4, d = q, three k, every p)
    ("P", "inst"): 288,
    ("P", "checks"): 1728,
    # B: coefficientwise identity checks
    ("B", "default"): 44848,
    ("B", "deep"): 134448,
    # C: full D-system checks (same loop as B)
    ("C", "default"): 44848,
    ("C", "deep"): 134448,
    # E family
    ("E", "qmax", "default"): 6,
    ("E", "qmax", "deep"): 7,
    ("E", "q6", "B0"): 1080, ("E", "q6", "B1"): 1080,
    ("E", "q6", "C0"): 2699, ("E", "q6", "C1"): 2699,
    ("E", "q6", "D0"): 2699, ("E", "q6", "D1"): 2699,
    ("E", "q6", "E0"): 2699, ("E", "q6", "E1"): 2699,
    ("E", "q6", "zeros"): 6414, ("E", "q6", "zerosLG"): 2476,
    ("E", "q6", "prim"): 0, ("E", "q6", "primLG"): 0,
    ("E", "q6", "inst"): 40, ("E", "q6", "Lvals"): 87,
    ("E", "q6", "ED0"): 1080, ("E", "q6", "ED1"): 1080,
    ("E", "default", "B0"): 1080, ("E", "default", "B1"): 1080,
    ("E", "default", "C0"): 2699, ("E", "default", "C1"): 2699,
    ("E", "default", "D0"): 2699, ("E", "default", "D1"): 2699,
    ("E", "default", "E0"): 2699, ("E", "default", "E1"): 2699,
    ("E", "default", "zeros"): 6414, ("E", "default", "zerosLG"): 2476,
    ("E", "default", "prim"): 0, ("E", "default", "primLG"): 0,
    ("E", "default", "inst"): 40, ("E", "default", "Lvals"): 87,
    ("E", "default", "ED0"): 1080, ("E", "default", "ED1"): 1080,
    ("E", "deep", "B0"): 1780, ("E", "deep", "B1"): 1780,
    ("E", "deep", "C0"): 4941, ("E", "deep", "C1"): 4941,
    ("E", "deep", "D0"): 4941, ("E", "deep", "D1"): 4941,
    ("E", "deep", "E0"): 4941, ("E", "deep", "E1"): 4941,
    ("E", "deep", "zeros"): 10898, ("E", "deep", "zerosLG"): 3876,
    ("E", "deep", "prim"): 0, ("E", "deep", "primLG"): 0,
    ("E", "deep", "inst"): 54, ("E", "deep", "Lvals"): 129,
    ("E", "deep", "ED0"): 1780, ("E", "deep", "ED1"): 1780,
    # per q, the L = G family size
    ("E", "perq", "B0"): [20, 80, 178, 314, 488, 700],
    ("E", "perq", "zeros"): [40, 278, 838, 1592, 3666, 4484],
    # the restricted D-system s = 1..G-1 coincides with the full one in the
    # family (COMPUTED, not proved: R-O3SY-1)
    ("E", "q6", "rest0"): 1080, ("E", "q6", "resteq"): 1080,
    ("E", "default", "rest0"): 1080, ("E", "default", "resteq"): 1080,
    ("E", "deep", "rest0"): 1780, ("E", "deep", "resteq"): 1780,
    # --long: the m0 = 7 scan of the PROVED blocks and the containments
    ("W", "long", "checks"): 218952,
    ("W", "long", "unionfail"): 0,
    # F: restriction checks
    ("F", "default"): 17136,
    ("F", "deep"): 21620,
    # K: complement / rotation closure of the largest E-system set
    ("K", "default", "words"): 2604, ("K", "default", "compok"): 2604,
    ("K", "default", "rotok"): 2592,
    ("K", "deep", "words"): 4004, ("K", "deep", "compok"): 4004,
    ("K", "deep", "rotok"): 3992,
    ("K", "q5", "words"): 1240, ("K", "q5", "rotok"): 1240,
    ("K", "q6", "words"): 1364, ("K", "q6", "rotok"): 1352,
    ("K", "q7", "words"): 1400, ("K", "q7", "rotok"): 1400,
}

CHECKS = 0


def check(cond, name, detail=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("%s failed %s" % (name, detail))


def pin(key, value):
    check(key in PINS, "pin-missing", key)
    check(value == PINS[key], "pin", "%r = %r != %r" % (key, value, PINS[key]))


# ---------------------------------------------------------------------------
# the independent engine
def pbit(p, q, i):
    return (p >> (i % q)) & 1


def blocks(q, d, G, k, p):
    """w (length m), v = w[G:m], z = rot_k(P), P = w[:G], as bit lists."""
    m = G + d
    w = [pbit(p, q, j) for j in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    return w, v, z


def eleven_counts(X):
    """n_11(X,s) = #{(a,c): X_a = X_c = 1, c-a = s mod n} by one product.

    With left = sum X_i 2^(W i) and right = sum X_j 2^(W (n-j)), the
    coefficient of 2^(W t) in left*right is #{(a,c): a-c = t-n}.
    Hence n_11(0) is the coefficient at t = n and, for s >= 1,
    n_11(s) is the sum of the coefficients at t = n-s and t = 2n-s.
    W = 8 is large enough because every coefficient is at most n <= 128.
    """
    n = len(X)
    W = 8
    left = 0
    right = 0
    for i, x in enumerate(X):
        if x:
            left |= 1 << (W * i)
            right |= 1 << (W * (n - i))
    prod = left * right
    mask = (1 << W) - 1
    coeff = [(prod >> (W * t)) & mask for t in range(2 * n)]
    out = [0] * n
    out[0] = coeff[n]
    for s in range(1, n):
        out[s] = coeff[n - s] + coeff[2 * n - s]
    return out


def defect(q, d, G, k, p):
    w, v, z = blocks(q, d, G, k, p)
    S = w + v + z
    T = w + w
    cS = eleven_counts(S)
    cT = eleven_counts(T)
    return [a - b for a, b in zip(cS, cT)]


def bcoeff(q, d, G, k, p):
    w, v, z = blocks(q, d, G, k, p)
    vz = v + z
    return [a - b for a, b in zip(vz, w)]


def reduce_bb(b, m):
    """b(x) b(x^-1) reduced mod x^m + 1, by a direct double loop."""
    red = [0] * m
    for i in range(m):
        if not b[i]:
            continue
        for j in range(m):
            if not b[j]:
                continue
            u = i - j
            if u >= 0:
                red[u] += b[i] * b[j]
            else:
                red[m + u] -= b[i] * b[j]
    return red


def laurent_reduce(X, m):
    """X(x) X(x^-1) reduced mod x^m+1 by a dense Laurent double loop."""
    prod = {}
    for i, xi in enumerate(X):
        for j, xj in enumerate(X):
            if xi and xj:
                prod[i - j] = prod.get(i - j, 0) + xi * xj
    red = [0] * m
    for u, val in prod.items():
        # x^u = (-1)^floor(u/m) x^(u mod m) in Z[x,x^-1]/(x^m+1)
        red[u % m] += val if (u // m) % 2 == 0 else -val
    return red


def minperiod(p, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(pbit(p, q, i) == pbit(p, q, i % per)
                                for i in range(q)):
            return per
    return q


def locus(q, g):
    return {p for p in range(1 << q) if g % minperiod(p, q) == 0}


def g12(q, k, G):
    return math.gcd(math.gcd(q, k), G - k)


def complement(p, q):
    return p ^ ((1 << q) - 1)


def rotword(p, q, c):
    out = 0
    for i in range(q):
        if (p >> ((i + c) % q)) & 1:
            out |= 1 << i
    return out


def in_system(D, q, smax):
    return all(D[s + q] == D[s] for s in range(1, smax + 1))


def instance_family(q, d, rho, m0=6):
    """The O3-s0 family: least G >= m0*d + 2 with G = rho (mod q)."""
    G = m0 * d + 2 + ((rho - (m0 * d + 2)) % q)
    m = G + d
    lmin = (5 * m) // 6 + 1
    while 6 * lmin <= 5 * m:
        lmin += 1
    return G, lmin


def non_orbit_ks(q, G):
    return [k for k in range(1, G) if k % q and (G - k) % q]


# ---------------------------------------------------------------------------
# P: the exact polynomial identity at small m, dense Laurent double loop
def direct11(X):
    """The definitional ordered 11-pair count, by two explicit loops."""
    n = len(X)
    out = []
    for s in range(n):
        out.append(sum(1 for a in range(n) for c in range(n)
                       if X[a] == 1 and X[c] == 1 and (c - a) % n == s))
    return out


def block_P():
    inst = 0
    checks = 0
    for q in range(2, 5):
        d = q
        for rho in range(q):
            G, _ = instance_family(q, d, rho)
            m = G + d
            for k in (1, 2, 3):
                if k >= G:
                    continue
                for p in range(1 << q):
                    D = defect(q, d, G, k, p)
                    b = bcoeff(q, d, G, k, p)
                    w, v, z = blocks(q, d, G, k, p)
                    S = w + v + z
                    T = w + w
                    # 1-2: the multiplication correlation is the definition
                    check(eleven_counts(S) == direct11(S), "P:engine-S",
                          (q, d, G, k, p))
                    check(eleven_counts(T) == direct11(T), "P:engine-T",
                          (q, d, G, k, p))
                    check(D == [a - b for a, b in
                                zip(direct11(S), direct11(T))],
                          "P:defect", (q, d, G, k, p))
                    # 3-4: the exact polynomial identity, dense Laurent form
                    DS = laurent_reduce(S, m)
                    DT = laurent_reduce(T, m)
                    red = reduce_bb(b, m)
                    check(red == [DS[u] - DT[u] for u in range(m)],
                          "P:ID-D", (q, d, G, k, p))
                    # 5: the same identity read off the defect vector
                    check(red == [D[u] - D[u + m] for u in range(m)],
                          "P:ID-D-defect", (q, d, G, k, p))
                    check(D[m] == -sum(x * x for x in b), "P:D-M",
                          (q, d, G, k, p))
                    inst += 1
                    checks += 6
    pin(("P", "inst"), inst)
    pin(("P", "checks"), checks)
    return inst


# ---------------------------------------------------------------------------
# B, C, D, E: one pass over the O3 family
def scan_q(q):
    c = dict(B0=0, B1=0, C0=0, C1=0, D0=0, D1=0, E0=0, E1=0, zeros=0, prim=0,
             zerosLG=0, primLG=0, inst=0, Lvals=0, ED0=0, ED1=0,
             ident=0, dz=0, rest0=0, resteq=0, restwit=None)
    for D0 in (1, 2):
        d = q * D0
        for rho in range(q):
            G, lmin = instance_family(q, d, rho)
            m = G + d
            check(6 * lmin > 5 * m, "range:admissible", (q, d, rho, G, lmin))
            check(lmin <= G, "range:L<=G", (q, d, rho, G, lmin))
            c["inst"] += 1
            c["Lvals"] += G - lmin + 1
            ks = non_orbit_ks(q, G)
            loc = {k: locus(q, g12(q, k, G)) for k in ks}
            union = {k: locus(q, math.gcd(q, k)) | locus(q, math.gcd(q, G - k))
                     for k in ks}
            Z = {k: {L: set() for L in range(G + 1)} for k in ks}
            Dfull = {k: set() for k in ks}
            Drest = {k: set() for k in ks}
            for p in range(1 << q):
                for k in ks:
                    D = defect(q, d, G, k, p)
                    b = bcoeff(q, d, G, k, p)
                    check(D[0] == 0, "D0", (q, d, G, k, p))
                    red = reduce_bb(b, m)
                    check(red == [D[u] - D[u + m] for u in range(m)],
                          "B:ID-D", (q, d, G, k, p))
                    check(D[m] == -sum(x * x for x in b), "B:D-M",
                          (q, d, G, k, p))
                    c["ident"] += 1
                    zD = all(x == 0 for x in D)
                    zb = all(x == 0 for x in b)
                    check(zD == zb, "C:Dzero-bzero", (q, d, G, k, p))
                    check(zb == (p in loc[k]), "C:bzero-locus", (q, d, G, k, p))
                    c["dz"] += 1
                    if zD:
                        Dfull[k].add(p)
                    if all(D[s] == 0 for s in range(1, G)):
                        Drest[k].add(p)
                    s0 = G - q
                    for s in range(1, G - q):
                        if D[s + q] != D[s]:
                            s0 = s
                            break
                    for L in range(lmin, G + 1):
                        if L - q - 1 < s0:
                            Z[k][L].add(p)
            for k in ks:
                c["rest0"] += 1
                if Drest[k] == Dfull[k]:
                    c["resteq"] += 1
                elif c["restwit"] is None:
                    c["restwit"] = (q, d, G, sorted(Drest[k] - Dfull[k])[0])
                for L in range(lmin, G + 1):
                    Zs = Z[k][L]
                    c["zeros"] += len(Zs)
                    per1 = sum(1 for x in Zs if minperiod(x, q) == q)
                    c["prim"] += per1
                    if L == G:
                        c["zerosLG"] += len(Zs)
                        c["primLG"] += per1
                        c["B0"] += 1
                        if Zs == loc[k]:
                            c["B1"] += 1
                        c["ED0"] += 1
                        if Zs == Dfull[k]:
                            c["ED1"] += 1
                    c["C0"] += 1
                    if Zs <= union[k]:
                        c["C1"] += 1
                    c["E0"] += 1
                    if loc[k] <= Zs:
                        c["E1"] += 1
                kk = G - k
                if kk in Z:
                    for L in range(lmin, G + 1):
                        c["D0"] += 1
                        if Z[k][L] == Z[kk][L]:
                            c["D1"] += 1
    return c


def total(per):
    out = {}
    for q, c in per.items():
        for key, val in c.items():
            if key == "restwit":
                continue
            out[key] = out.get(key, 0) + val
    return out


def block_E():
    qmax = 7 if DEEP else 6
    per = {q: scan_q(q) for q in range(2, qmax + 1)}
    tag = "deep" if DEEP else "default"

    def subset(qs):
        out = {}
        for q in qs:
            for key, val in per[q].items():
                if key == "restwit":
                    continue
                out[key] = out.get(key, 0) + val
        return out

    sub = subset([q for q in range(2, min(6, qmax) + 1)])
    tot = total(per)
    for key in ("B0", "B1", "C0", "C1", "D0", "D1", "E0", "E1", "zeros",
                "zerosLG", "prim", "primLG", "inst", "Lvals", "ED0", "ED1"):
        pin(("E", "q6", key), sub[key])
        pin(("E", tag, key), tot[key])
    pin(("E", "qmax", tag), qmax)
    pin(("B", tag), tot["ident"])
    pin(("C", tag), tot["dz"])
    perq = [per[q]["B0"] for q in range(2, qmax + 1)]
    check(perq == PINS[("E", "perq", "B0")][:qmax - 1], "E:perq:B0", perq)
    zq = [per[q]["zeros"] for q in range(2, qmax + 1)]
    check(zq == PINS[("E", "perq", "zeros")][:qmax - 1], "E:perq:zeros", zq)
    # the restricted D-system s = 1..G-1 vs the full one
    check(tot["rest0"] == tot["ED0"], "D:rest-count", (tot["rest0"], tot["ED0"]))
    for key in ("rest0", "resteq"):
        pin(("E", "q6", key), sub[key])
        pin(("E", tag, key), tot[key])
    for q in range(2, qmax + 1):
        check(per[q]["resteq"] == per[q]["rest0"], "D:rest-eq",
              (q, per[q]["resteq"], per[q]["rest0"], per[q]["restwit"]))
    return per


# ---------------------------------------------------------------------------
# F: restriction on exact-period strata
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
                        pe = p & ((1 << mp) - 1)
                        D = defect(q, d, G, k, p)
                        De = defect(mp, d, G, k, pe)
                        check(D == De, "F:word-blind", (q, mp, d, G, k, p))
                        for L in range(lmin, G + 1):
                            check(in_system(D, q, L - q - 1)
                                  == in_system(De, mp, L - mp - 1),
                                  "F:restrict", (q, mp, d, G, L, k, p))
                            n += 1
    pin(("F", "deep" if qmax == 7 else "default"), n)
    return n


# ---------------------------------------------------------------------------
# K: complement invariance and the rotation-closure refutation
def block_K():
    tag = "deep" if DEEP else "default"
    qmax = 7 if DEEP else 6
    per_q = {}
    witnesses = []
    for q in range(2, qmax + 1):
        words = 0
        rotok = 0
        compok = 0
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    Z = {p for p in range(1 << q)
                         if in_system(defect(q, d, G, k, p), q, lmin - q - 1)}
                    for p in sorted(Z):
                        words += 1
                        if complement(p, q) in Z:
                            compok += 1
                        if rotword(p, q, 1) in Z:
                            rotok += 1
                        else:
                            witnesses.append((q, d, rho, G, lmin, k, p))
        per_q[q] = (words, rotok, compok)
        check(compok == words, "K:complement", (q, words, compok))
        if q <= 5:
            check(rotok == words, "K:rotation-q5", (q, words, rotok))
    min_tag = "default" if qmax == 6 else "deep"
    pin(("K", min_tag, "words"), sum(v[0] for v in per_q.values()))
    pin(("K", min_tag, "compok"), sum(v[2] for v in per_q.values()))
    pin(("K", min_tag, "rotok"), sum(v[1] for v in per_q.values()))
    if qmax >= 6:
        pin(("K", "q5", "words"), sum(per_q[q][0] for q in range(2, 6)))
        pin(("K", "q5", "rotok"), sum(per_q[q][1] for q in range(2, 6)))
        pin(("K", "q6", "words"), per_q[6][0])
        pin(("K", "q6", "rotok"), per_q[6][1])
    if qmax >= 7:
        pin(("K", "q7", "words"), per_q[7][0])
        pin(("K", "q7", "rotok"), per_q[7][1])
    # the pinned first witness at q = 6, and the exact Z_37
    if qmax >= 6:
        q, d, rho, G, L, k, p = 6, 6, 2, 38, 37, 3, 9
        Z = {x for x in range(1 << 6)
             if in_system(defect(q, d, G, k, x), q, L - q - 1)}
        check(Z == {0, 9, 18, 45, 54, 63}, "K:Z37", sorted(Z))
        check(p in Z and rotword(p, q, 1) not in Z, "K:witness", (p, rotword(p, q, 1)))
        check(rotword(p, q, 1) == 36, "K:rotwitness", rotword(p, q, 1))
        first = min(witnesses) if witnesses else None
        check(first == (6, 6, 2, 38, 37, 3, 9), "K:first", first)
        check(len(witnesses) == 12, "K:nwitness", len(witnesses))
    return witnesses


# ---------------------------------------------------------------------------
# W: the Sec. 5.3 witness
def block_W():
    q, d, G, L, k = 4, 4, 29, 28, 2
    m = G + d
    lmin = (5 * m) // 6 + 1
    while 6 * lmin <= 5 * m:
        lmin += 1
    check(lmin == L, "W:admissible", (lmin, L))
    ZL = set()
    ZG = set()
    Dfull = set()
    for p in range(1 << q):
        D = defect(q, d, G, k, p)
        if in_system(D, q, L - q - 1):
            ZL.add(p)
        if in_system(D, q, G - q - 1):
            ZG.add(p)
        if all(x == 0 for x in D):
            Dfull.add(p)
    check(ZL == {0, 5, 10, 15}, "W:ZL", sorted(ZL))
    check(ZG == {0, 15}, "W:ZG", sorted(ZG))
    check(Dfull == {0, 15}, "W:Dfull", sorted(Dfull))
    check(ZG < ZL, "W:strict", (sorted(ZG), sorted(ZL)))
    g1, g2 = math.gcd(q, k), math.gcd(q, G - k)
    check(5 in locus(q, g1) and 5 not in locus(q, g2), "W:g1g2", (g1, g2))
    check(5 not in locus(q, g12(q, k, G)), "W:not-g12", g12(q, k, G))
    return sorted(ZL), sorted(ZG)


# ---------------------------------------------------------------------------
def main(argv):
    global DEEP, LONG
    for arg in argv[1:]:
        if arg == "--deep":
            DEEP = True
        elif arg == "--long":
            LONG = True
        else:
            print("unknown argument: " + arg)
            return 2
    block_P()
    block_E()
    block_F(7 if DEEP else 6)
    block_K()
    block_W()
    if LONG:
        # a second G offset (m0 = 7): only the PROVED blocks and the
        # containments, never an equality that is a conjecture
        n = 0
        union_fail = 0
        for q in range(2, 7):
            for D0 in (1, 2):
                d = q * D0
                for rho in range(q):
                    G, lmin = instance_family(q, d, rho, m0=7)
                    check(6 * lmin > 5 * (G + d), "L:admissible",
                          (q, d, rho, G, lmin))
                    for k in non_orbit_ks(q, G):
                        lo = locus(q, g12(q, k, G))
                        un = (locus(q, math.gcd(q, k))
                              | locus(q, math.gcd(q, G - k)))
                        for p in range(1 << q):
                            D = defect(q, d, G, k, p)
                            zb = all(x == 0 for x in bcoeff(q, d, G, k, p))
                            check(all(x == 0 for x in D) == zb, "L:Dzero",
                                  (q, G, k, p))
                            check(zb == (p in lo), "L:locus", (q, G, k, p))
                            for L in range(lmin, G + 1):
                                if in_system(D, q, L - q - 1) and p not in un:
                                    union_fail += 1
                                n += 1
        pin(("W", "long", "checks"), n)
        pin(("W", "long", "unionfail"), union_fail)
    print("OK (%d checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except AssertionError as error:
        print("FAIL: %s" % (error,))
        sys.exit(1)
