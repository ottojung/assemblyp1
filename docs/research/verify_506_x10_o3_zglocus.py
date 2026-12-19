#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-zglocus-506.md (#506 milestone 2, O3).

Standard library only; exact integers and Fractions; no randomness; no
floating point in any decision.  Every reported count is asserted against a
PINS table (in the default AND in the --deep run), every block failure is
fatal, and --mutate runs semantic mutations that must each be caught.

Blocks
  A   the fast integer engine W_s = cut_T(s) - cut_S(s), and
      n_11(S)-n_11(T) = W_s/2, against the definitional ordered 11-pair
      counts of S = w + v + z and T = w + w;
  B-E the E-system zero set on the O3-s0 family, q <= 5 (q <= 6 with
      --deep): at L = G it is exactly the shift-gcd(q,k,G-k) locus, at
      every L it is inside locus(gcd(q,k)) union locus(gcd(q,G-k)), it is
      symmetric under k <-> G-k, and it contains locus(gcd(q,k,G-k)).
      Every count is pinned, including the all-L zero total and the
      L = G zero total (this closes the gap recorded as R-O3S0-5);
  F   exact ideal certificates cut_{g12} = sum g_s E_s in the Boolean
      quotient at L = G: the full q <= 5 (--deep: q <= 6) family is
      certified with multiplier degree <= 2, and four certificates are
      pinned coefficient by coefficient and re-evaluated at every p;
  G   transfer: a certificate whose support lies in [1, G-q-k] is valid at
      every G' = G (mod q), G' >= G, because E_s is m-independent there
      (M-IND, audited); the same certificate is checked exactly at G+q;
  M   with --mutate: eight semantic mutations, each of which must be caught.

Usage: python3 verify_506_x10_o3_zglocus.py [--deep] [--mutate]
"""

import sys
from fractions import Fraction

DEEP = False
MUTATE = False

# ---------------------------------------------------------------------------
# pinned counts
PINS = {
    ("A",): 5056,
    # O3-s0 family, default q <= 5 and deep q <= 6; every count pinned
    ("BE", "default", "B0"): 592,
    ("BE", "default", "B1"): 592,
    ("BE", "default", "C0"): 1324,
    ("BE", "default", "C1"): 1324,
    ("BE", "default", "D0"): 1324,
    ("BE", "default", "D1"): 1324,
    ("BE", "default", "E0"): 1324,
    ("BE", "default", "E1"): 1324,
    ("BE", "default", "zeros"): 2748,
    ("BE", "default", "prim"): 0,
    ("BE", "default", "zerosLG"): 1224,
    ("BE", "default", "primLG"): 0,
    ("BE", "default", "Lvals"): 55,
    ("BE", "default", "inst"): 28,
    ("BE", "deep", "B0"): 1080,
    ("BE", "deep", "B1"): 1080,
    ("BE", "deep", "C0"): 2699,
    ("BE", "deep", "C1"): 2699,
    ("BE", "deep", "D0"): 2699,
    ("BE", "deep", "D1"): 2699,
    ("BE", "deep", "E0"): 2699,
    ("BE", "deep", "E1"): 2699,
    ("BE", "deep", "zeros"): 6414,
    ("BE", "deep", "prim"): 0,
    ("BE", "deep", "zerosLG"): 2476,
    ("BE", "deep", "primLG"): 0,
    ("BE", "deep", "Lvals"): 87,
    ("BE", "deep", "inst"): 40,
    # ideal certificates at L = G, by minimal multiplier degree
    ("F", "default", "deg0"): 584,
    ("F", "default", "deg2"): 8,
    ("F", "default", "total"): 592,
    ("F", "default", "deg2_mins"): ((4, 2),) * 8,
    ("F", "deep", "deg0"): 1044,
    ("F", "deep", "deg2"): 36,
    ("F", "deep", "total"): 1080,
    # transferable classes (q <= 5)
    ("G", "ok"): 476,
    ("G", "no_stable"): 60,
    ("G", "no_cert"): 56,
    ("G", "total"): 592,
    # rho = 0 structural checks (Block H)
    ("H", "default"): (200, 13840),
    ("H", "deep"): (300, 45840),
    # mutations
    ("M", "caught"): 9,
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
def pb(p, q, i):
    return (p >> (i % q)) & 1

def popcount(x):
    return bin(x).count("1")

def rot(x, s, n):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | (x << (n - s))) & ((1 << n) - 1)

def words(q, d, G, k, p, mut=None):
    """S = w+v+z and T = w+w as integers on the 2m-circle, and w on m bits."""
    m = G + d
    w = 0
    for j in range(m):
        idx = (j + 1) % q if mut == "w_shift" else j
        if pb(p, q, idx):
            w |= 1 << j
    T = w | (w << m)
    v = (w >> G) & ((1 << d) - 1)
    z = 0
    for t in range(G):
        kk = k if mut != "rot_dir" else (-k) % G
        if (w >> ((t + kk) % G)) & 1:
            z |= 1 << t
    if mut == "swap_vz":
        S = w | (z << m) | (v << (m + G))
    else:
        S = w | (v << m) | (z << (m + d))
    return S, T, w

def Wvec(q, d, G, k, p, smax, mut=None):
    """W_s = cut_T(s) - cut_S(s), 1 <= s <= smax."""
    S, T, w = words(q, d, G, k, p, mut)
    n = 2 * (G + d)
    out = [0]
    for s in range(1, smax + 1):
        out.append(popcount(T ^ rot(T, s, n)) - popcount(S ^ rot(S, s, n)))
    return out

def minperiod(p, q):
    for per in range(1, q + 1):
        if q % per == 0 and all(pb(p, q, i) == pb(p, q, i % per) for i in range(q)):
            return per
    return q

def locus(q, g):
    return {p for p in range(1 << q) if g % minperiod(p, q) == 0}

def cutg(q, g, p):
    return sum((pb(p, q, c) - pb(p, q, c + g)) ** 2 for c in range(q))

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

def g12_of(q, k, G):
    import math
    return math.gcd(math.gcd(q, k), G - k)

# ---------------------------------------------------------------------------
# A: definitional cross-check
def words_def(q, d, G, k, p):
    """Independent definitional construction: S = w+v+z, T = w+w."""
    m = G + d
    w = [pb(p, q, j) for j in range(m)]
    v = w[G:m]
    z = [w[(t + k) % G] for t in range(G)]
    S = w + v + z
    T = w + w
    def word(X):
        x = 0
        for i, c in enumerate(X):
            if c:
                x |= 1 << i
        return x
    return word(S), word(T)

def block_A(mut=None):
    n = 0
    for q in range(2, 5):
        for D0 in (1, 2):
            d = q * D0
            for G in range(6 * d + 2, 6 * d + 2 + q, q):
                for k in range(1, G, 3):
                    for p in range(1 << q):
                        S, T = words_def(q, d, G, k, p)
                        Sf, Tf, w = words(q, d, G, k, p, mut)
                        check((S, T) == (Sf, Tf), "A:words", (q, d, G, k, p))
                        n2 = 2 * (G + d)
                        posS = [i for i in range(n2) if (S >> i) & 1]
                        posT = [i for i in range(n2) if (T >> i) & 1]
                        for s in range(1, min(G + d, 9)):
                            n11S = sum(1 for a in posS for c in posS if (c - a) % n2 == s)
                            n11T = sum(1 for a in posT for c in posT if (c - a) % n2 == s)
                            W = popcount(T ^ rot(T, s, n2)) - popcount(S ^ rot(S, s, n2))
                            # n_11(S)-n_11(T) = -(cut_S-cut_T)/2 = W/2
                            check(2 * (n11S - n11T) == W, "A:defect", (q, d, G, k, p, s))
                            n += 1
    if mut is None:
        pin(("A",), n)
    return n

# ---------------------------------------------------------------------------
# B-E: zero-set scan on the O3-s0 family
def scan_family(qmax, D0max, mut=None):
    import math
    counts = dict(B=[0, 0], C=[0, 0], D=[0, 0], E=[0, 0], zeros=0, prim=0,
                  zerosLG=0, primLG=0, Lvals=0, inst=0)
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for rho in range(q):
                G, lmin = instance_family(q, d, rho)
                check(G > 5 * d, "range:G>5d", (q, d, rho, G))
                check(lmin <= G, "range:lmin", (q, d, rho, G, lmin))
                counts["inst"] += 1
                counts["Lvals"] += G - lmin + 1
                for L in range(lmin, G + 1):
                    S = L if mut == "erange_extra" else L - q - 1
                    Zs = {}
                    for k in non_orbit_ks(q, G):
                        Z = set()
                        for p in range(1 << q):
                            W = Wvec(q, d, G, k, p, S + q)
                            if all(W[s + q] == W[s] for s in range(1, S + 1)):
                                Z.add(p)
                        Zs[k] = Z
                        counts["zeros"] += len(Z)
                        per1 = sum(1 for u in Z if minperiod(u, q) == (1 if mut == "prim_one" else q))
                        counts["prim"] += per1
                        if L == G:
                            counts["zerosLG"] += len(Z)
                            counts["primLG"] += per1
                        g1, g2 = math.gcd(q, k), math.gcd(q, G - k)
                        g12 = math.gcd(g1, g2)
                        if L == G:
                            counts["B"][0] += 1
                            if Z == locus(q, g1 if mut == "locus_g1" else g12):
                                counts["B"][1] += 1
                        counts["C"][0] += 1
                        if Z <= (locus(q, g1) | locus(q, g2)):
                            counts["C"][1] += 1
                        counts["E"][0] += 1
                        if locus(q, g12) <= Z:
                            counts["E"][1] += 1
                    for k in Zs:
                        kk = (k + 1) % G if mut == "sym_plus1" else G - k
                        if kk in Zs:
                            counts["D"][0] += 1
                            if Zs[k] == Zs[kk]:
                                counts["D"][1] += 1
    return counts

def blocks_BCDE():
    qmax = 6 if DEEP else 5
    counts = scan_family(qmax, 2)
    tag = "deep" if DEEP else "default"
    check(counts["prim"] == 0, "B:primitive zero", counts["prim"])
    check(counts["primLG"] == 0, "B:primitive zero at L=G", counts["primLG"])
    pin(("BE", tag, "B0"), counts["B"][0])
    pin(("BE", tag, "B1"), counts["B"][1])
    pin(("BE", tag, "C0"), counts["C"][0])
    pin(("BE", tag, "C1"), counts["C"][1])
    pin(("BE", tag, "D0"), counts["D"][0])
    pin(("BE", tag, "D1"), counts["D"][1])
    pin(("BE", tag, "E0"), counts["E"][0])
    pin(("BE", tag, "E1"), counts["E"][1])
    pin(("BE", tag, "zeros"), counts["zeros"])
    pin(("BE", tag, "prim"), counts["prim"])
    pin(("BE", tag, "zerosLG"), counts["zerosLG"])
    pin(("BE", tag, "primLG"), counts["primLG"])
    pin(("BE", tag, "Lvals"), counts["Lvals"])
    pin(("BE", tag, "inst"), counts["inst"])
    return counts

# ---------------------------------------------------------------------------
# F: exact ideal certificates in the Boolean quotient
def masks_by_degree(q, maxdeg):
    ms = [m for m in range(1 << q) if bin(m).count("1") <= maxdeg]
    ms.sort(key=lambda m: (bin(m).count("1"), m))
    return ms

def mono_vec(q, mask):
    return tuple(1 if (m & mask) == mask else 0 for m in range(1 << q))

def mul(a, b):
    return tuple(x * y for x, y in zip(a, b))

def evals_fast(q, d, G, k, smax, mut=None):
    out = {s: [] for s in range(1, smax + 1)}
    for p in range(1 << q):
        W = Wvec(q, d, G, k, p, smax + q, mut)
        for s in range(1, smax + 1):
            out[s].append(W[s + q] - W[s])
    return {s: tuple(v) for s, v in out.items()}

def basis_add(basis, pivots, vec, exprs=None, col=None):
    v = list(vec)
    ex = {col: Fraction(1)} if exprs is not None else None
    for bi, pv in enumerate(pivots):
        if v[pv]:
            c = Fraction(v[pv], basis[bi][pv])
            v = [a - c * b for a, b in zip(v, basis[bi])]
            if ex is not None:
                for cc, co in exprs[bi].items():
                    ex[cc] = ex.get(cc, Fraction(0)) - c * co
                ex = {cc: co for cc, co in ex.items() if co}
    if any(v):
        pv = next(i for i in range(len(v)) if v[i])
        basis.append(v)
        pivots.append(pv)
        if exprs is not None:
            exprs.append(ex)
        return True
    return False

def reduce_vec(basis, pivots, vec, exprs=None):
    v = list(vec)
    comb = {}
    for bi, pv in enumerate(pivots):
        if v[pv]:
            c = Fraction(v[pv], basis[bi][pv])
            v = [a - c * b for a, b in zip(v, basis[bi])]
            if exprs is not None:
                for cc, co in exprs[bi].items():
                    comb[cc] = comb.get(cc, Fraction(0)) + c * co
    comb = {cc: co for cc, co in comb.items() if co}
    return (not any(v)), comb

def search(q, d, G, k, target, maxdeg=2, want_expr=False, smax=None, mut=None):
    if smax is None:
        smax = G - q - 1
    E = evals_fast(q, d, G, k, smax, mut)
    basis, pivots, exprs = [], [], []
    masks = masks_by_degree(q, maxdeg)
    for deg in range(maxdeg + 1):
        for mask in [m for m in masks if bin(m).count("1") == deg]:
            mono = mono_vec(q, mask)
            for s in range(1, smax + 1):
                col = (s - 1) * (1 << q) + mask
                if want_expr:
                    basis_add(basis, pivots, mul(mono, E[s]), exprs=exprs, col=col)
                else:
                    basis_add(basis, pivots, mul(mono, E[s]))
        ok, comb = reduce_vec(basis, pivots, target, exprs if want_expr else None)
        if ok:
            return deg, comb
    return None, {}

def decode_cert(q, comb):
    out = {}
    for col, co in comb.items():
        s = col // (1 << q) + 1
        mask = col % (1 << q)
        out.setdefault(s, {})[mask] = co
    return out

# pinned certificates (s, mask, numerator, denominator), L = G
CERT_PINS = {
    (2, 4, 22, 7): [(1, 0, 1, 2)],
    (5, 5, 26, 2): [(2, 0, 2, 1), (3, 0, 1, 1)],
    (4, 4, 21, 19): [
        (1, 0, -5, 2), (1, 1, 5, 4), (1, 4, 1, 1), (1, 2, 1, 4),
        (1, 3, -1, 2), (1, 5, -2, 1),
        (3, 0, -7, 4), (3, 1, 3, 4), (3, 4, 3, 4), (3, 5, -3, 2),
        (16, 0, 2, 1), (16, 4, -3, 2), (16, 1, -3, 2), (16, 5, 3, 1)],
    (6, 6, 31, 28): [
        (1, 0, -9, 2), (1, 1, 21, 4), (1, 2, 7, 2), (1, 4, 2, 1),
        (1, 8, 1, 2), (1, 3, -25, 4), (1, 5, -13, 4), (1, 9, -1, 1),
        (1, 6, -3, 4),
        (2, 0, -2, 1), (2, 1, 9, 4), (2, 2, 7, 2), (2, 4, -1, 1),
        (2, 8, 1, 2), (2, 3, -25, 4), (2, 5, 11, 4), (2, 6, -3, 4),
        (2, 9, -1, 1),
        (3, 0, -3, 2), (3, 1, 3, 2), (3, 2, 5, 4), (3, 4, -7, 4),
        (3, 8, 11, 4), (3, 3, -7, 4), (3, 5, 17, 4), (3, 6, -3, 4),
        (3, 9, -11, 2),
        (4, 0, -7, 2), (4, 1, 9, 2), (4, 2, 3, 1), (4, 4, 3, 2),
        (4, 3, -6, 1), (4, 5, -3, 1),
        (24, 0, 7, 2), (24, 1, -3, 1), (24, 4, -3, 2), (24, 2, -3, 2),
        (24, 3, 3, 1), (24, 5, 3, 1),
        (23, 0, 2, 1), (23, 1, -3, 2), (23, 8, -3, 2), (23, 9, 3, 1)],
}

def cert_eval(cert, q, d, G, k, p):
    """Value of sum g_s E_s at p (E'_s = W_{s+q}-W_s)."""
    smax = max(s for s, _, _, _ in cert)
    W = Wvec(q, d, G, k, p, smax + q)
    tot = 0
    for s, mask, num, den in cert:
        if (p & mask) == mask:
            tot += Fraction(num, den) * (W[s + q] - W[s])
    return tot

def block_F(mut=None):
    qmax = 6 if DEEP else 5
    tag = "deep" if DEEP else "default"
    degs = {"deg0": 0, "deg1": 0, "deg2": 0}
    deg2_mins = []
    total = 0
    for q in range(2, qmax + 1):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, _ = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    g12 = g12_of(q, k, G)
                    target = tuple(cutg(q, g12, p) for p in range(1 << q))
                    deg, _ = search(q, d, G, k, target, 2, mut=mut)
                    check(deg is not None, "F:no certificate", (q, d, G, k))
                    degs["deg%d" % deg] += 1
                    if deg == 2:
                        deg2_mins.append((q, min(k, G - k)))
                    total += 1
    if mut is None:
        check(degs["deg1"] == 0, "F:degree one", degs)
        check(all(mn in (2, 3) for _, mn in deg2_mins), "F:degree-2 shifts", deg2_mins)
        if tag == "default":
            pin(("F", "default", "deg2_mins"), tuple(sorted(deg2_mins)))
        pin(("F", tag, "deg0"), degs["deg0"])
        pin(("F", tag, "deg2"), degs["deg2"])
        pin(("F", tag, "total"), total)
        check(total == PINS[("BE", tag, "B0")], "F:total = B0", total)
        # the pinned certificates are exact identities at every binary p
        for (q, d, G, k), cert in CERT_PINS.items():
            g12 = g12_of(q, k, G)
            for p in range(1 << q):
                check(cert_eval(cert, q, d, G, k, p) == cutg(q, g12, p),
                      "F:cert-pin", (q, d, G, k, p))
    return degs, total

# ---------------------------------------------------------------------------
# G: transfer of stable-support certificates
def block_G(mut=None):
    stats = {"ok": 0, "no_stable": 0, "no_cert": 0, "total": 0}
    for q in range(2, 6):
        for D0 in (1, 2):
            d = q * D0
            for rho in range(q):
                G, _ = instance_family(q, d, rho)
                for k in non_orbit_ks(q, G):
                    stats["total"] += 1
                    g12 = g12_of(q, k, G)
                    sst = G - q - k
                    if sst < 1:
                        stats["no_stable"] += 1
                        continue
                    target = tuple(cutg(q, g12, p) for p in range(1 << q))
                    deg, comb = search(q, d, G, k, target, 2, want_expr=True, smax=sst)
                    if deg is None:
                        stats["no_cert"] += 1
                        continue
                    cert = decode_cert(q, comb)
                    for p in range(1 << q):
                        W_G = Wvec(q, d, G, k, p, sst + q)
                        W_Gq = Wvec(q, d, G + q, k, p, sst + q)
                        rhs = 0
                        for s, mm in cert.items():
                            check(W_G[s + q] - W_G[s] == W_Gq[s + q] - W_Gq[s],
                                  "G:mind", (q, d, G, k, p, s))
                            e = W_Gq[s + q] - W_Gq[s]
                            for mask, co in mm.items():
                                if (p & mask) == mask:
                                    rhs += co * e
                        if mut == "transfer_sign":
                            rhs = -rhs
                        check(rhs == cutg(q, g12, p), "G:transfer", (q, d, G, k, p))
                    stats["ok"] += 1
    if mut is None:
        pin(("G", "ok"), stats["ok"])
        pin(("G", "no_stable"), stats["no_stable"])
        pin(("G", "no_cert"), stats["no_cert"])
        pin(("G", "total"), stats["total"])
        check(stats["total"] == PINS[("BE", "default", "B0")], "G:total = B0", stats)
    return stats

# ---------------------------------------------------------------------------
# H: rho = 0, the E-system forces e = 0 (E-FORCE-0 argument, re-derived)
def e_word(q, d, G, k, p):
    """e_t = z_t - P_t for t < G, as a q-periodic list of length q."""
    m = G + d
    w = [pb(p, q, j) for j in range(m)]
    return [w[(t + k) % G] - w[t] for t in range(q)]

def block_H():
    n = 0
    cases = 0
    qmax = 6 if DEEP else 5
    for q in range(2, qmax + 1):
        for D0 in (1, 2):
            d = q * D0
            rho = 0
            G, lmin = instance_family(q, d, rho)
            check(G % q == 0, "H:G divisible", (q, d, G))
            for k in non_orbit_ks(q, G):
                g1 = __import__("math").gcd(q, k)
                check(g12_of(q, k, G) == g1, "H:g12 = g1", (q, G, k))
                Z = set()
                for p in range(1 << q):
                    W = Wvec(q, d, G, k, p, G - 1 + q)
                    ok = all(W[s + q] == W[s] for s in range(1, G - q))
                    e = e_word(q, d, G, k, p)
                    for s in range(1, q):
                        # W = cut_T - cut_S = 2 (n11_S - n11_T) and E = -R(s),
                        # so W_{s+q} - W_s = 2 E_s = -2 R(s)
                        check(W[s + q] - W[s] == -2 * sum(e[c] * e[(c + s) % q] for c in range(q)),
                              "H:E = -R(s)", (q, d, G, k, p, s))
                        n += 1
                    if ok:
                        Z.add(p)
                cases += 1
                check(Z == locus(q, g1), "H:Z = locus(g1)", (q, d, G, k))
    if DEEP:
        pin(("H", "deep"), (cases, n))
    else:
        pin(("H", "default"), (cases, n))
    return cases, n

# ---------------------------------------------------------------------------
# M: semantic mutations
def expect_failure(name, fn):
    try:
        fn()
    except AssertionError:
        return True
    raise AssertionError("M:mutation not caught " + name)

def block_M():
    caught = 0
    # 1. swap the two arc pieces v and z in S (definitional check catches it)
    expect_failure("swap_vz", lambda: block_A(mut="swap_vz")); caught += 1
    # 2. rotate z by -k instead of k
    expect_failure("rot_dir", lambda: block_A(mut="rot_dir")); caught += 1
    # 3. read w with a one-step index shift
    expect_failure("w_shift", lambda: block_A(mut="w_shift")); caught += 1
    # 4. use locus(gcd(q,k)) instead of locus(g12) at L = G
    def m_locus():
        c = scan_family(5, 2, mut="locus_g1")
        pin(("BE", "default", "B1"), c["B"][1])
    expect_failure("locus_g1", m_locus); caught += 1
    # 5. extend the E-system by one form (the all-L zero count changes)
    def m_erange():
        c = scan_family(5, 2, mut="erange_extra")
        pin(("BE", "default", "zeros"), c["zeros"])
    expect_failure("erange_extra", m_erange); caught += 1
    # 6. compare Z(k) with Z(k+1) instead of Z(G-k)
    def m_sym():
        c = scan_family(5, 2, mut="sym_plus1")
        pin(("BE", "default", "D1"), c["D"][1])
    expect_failure("sym_plus1", m_sym); caught += 1
    # 6b. read the primitive filter as minperiod == 1
    def m_prim():
        c = scan_family(5, 2, mut="prim_one")
        pin(("BE", "default", "prim"), c["prim"])
    expect_failure("prim_one", m_prim); caught += 1
    # 7. a changed coefficient in a pinned certificate
    def m_cert():
        (q, d, G, k), cert = next(iter(CERT_PINS.items()))
        bad = [(s, mask, num + 1, den) for s, mask, num, den in cert]
        for p in range(1 << q):
            check(cert_eval(bad, q, d, G, k, p) == cutg(q, g12_of(q, k, G), p), "M:cert")
    expect_failure("cert_coeff", m_cert); caught += 1
    # 8. transfer with the sign of the E-form reversed
    def m_transfer():
        block_G(mut="transfer_sign")
    expect_failure("transfer_sign", m_transfer); caught += 1
    pin(("M", "caught"), caught)
    return caught

# ---------------------------------------------------------------------------
def main(argv):
    global DEEP, MUTATE
    DEEP = "--deep" in argv
    MUTATE = "--mutate" in argv
    unknown = [a for a in argv if a not in ("--deep", "--mutate")]
    check(not unknown, "usage", unknown)
    print("A: %d definitional cross-checks" % block_A())
    c = blocks_BCDE()
    tag = "deep" if DEEP else "default"
    print("B-E (%s): zeros %d (%d at L=G), primitive %d; B %d/%d, C %d/%d, D %d/%d, E %d/%d" % (
        tag, c["zeros"], c["zerosLG"], c["prim"], c["B"][1], c["B"][0],
        c["C"][1], c["C"][0], c["D"][1], c["D"][0], c["E"][1], c["E"][0]))
    degs, total = block_F()
    print("F: %d certified instances (deg0 %d, deg1 %d, deg2 %d)" % (
        total, degs["deg0"], degs["deg1"], degs["deg2"]))
    st = block_G()
    print("G: transfer %d, no stable support %d, no certificate %d (total %d)" % (
        st["ok"], st["no_stable"], st["no_cert"], st["total"]))
    cases, n = block_H()
    print("H: rho = 0, %d instances, %d exact E_s = -R(s) checks, Z = locus(gcd(q,k))" % (cases, n))
    if MUTATE:
        print("M: %d/%d semantic mutations caught" % (block_M(), PINS[("M", "caught")]))
    print("OK")
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except AssertionError as exc:
        print("FAIL:", exc)
        sys.exit(1)
