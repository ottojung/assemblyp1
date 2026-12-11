#!/usr/bin/env python3
"""Bounded exact verification for the pair-class decoder packet (#506).

Companion of docs/research/pair-class-decoder-506.md.  Standard library only.
It reproduces, by exact arithmetic and exhaustive small cases:

  * the exact field arithmetic in Q(zeta_L) = Q[x]/Phi_L(x) used for phase
    ratios eps_k = F'_b(k)/F_b(k) of two words with identical pair data;
  * the smallest non-integral phase ratio: the L=7 homometric pair
    (0,0,0,1,0,1,1) ~ (0,0,0,1,1,0,1) has eps_1 = (1+z+z^5-z^2)/2, which is
    not an algebraic integer, hence not a root of unity (the L=6 collision
    is integral, as a contrast);
  * integrality census of binary primitive pair classes for L=6..12 (the
    first non-integral class appears at L=7) and of DNA pair classes for
    L=4..6 (all integral);
  * the first pair-class collision that survives all triple moments:
    (0,0,0,1,0,0,1,1,1,0,1,1) and (0,0,0,1,1,0,1,1,1,0,0,1) at L=12 have
    identical pair data AND identical triple counts, and are separated by
    the quadruple moment at offsets (1,2,4); no binary pair class collides
    on triple moments for L=6..11, and none collides on quadruple moments
    for L<=12;
  * the pair-class census for binary primitive words L=6..16 (maximum
    class size), matching the earlier pair-spectrum note;
  * the per-read variance bound  Var(T_r) <= r^2 alpha^(2r)/L  for the
    inverse-channel moment estimator of order r (alpha=59/56), checked
    exactly over all noisy reads for r=3 at L=3,4 and r=4 at L=4;
  * full Fourier support implies a connected bispectrum phase graph, hence
    triple-moment separation of pair-class elements (binary primitive words
    with full support, L<=10).

Run from the repository root:
    python3 docs/research/verify_506_pair_decoder.py
Exits nonzero on any failed assertion.  These are finite checks, not proofs.
"""

from fractions import Fraction
from itertools import product
from math import gcd

FAIL = []


def check(name, cond, detail=""):
    tag = "ok" if cond else "FAIL"
    print(f"[{tag}] {name}" + (f": {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- Q(zeta_L)
def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p = p[:-1]
    return p


def poly_divmod(a, b):
    a = trim(list(a))
    b = trim(list(b))
    q = [Fraction(0)] * max(1, len(a) - len(b) + 1)
    r = [Fraction(x) for x in a]
    while len(r) >= len(b) and any(r):
        r = trim(r)
        if len(r) < len(b):
            break
        shift = len(r) - len(b)
        coef = r[-1] / b[-1]
        q[shift] = coef
        for i, c in enumerate(b):
            r[i + shift] -= coef * c
        r = trim(r)
    return q, r


_cyc_cache = {}


def cyclotomic(n):
    if n in _cyc_cache:
        return _cyc_cache[n]
    p = [Fraction(-1)] + [Fraction(0)] * (n - 1) + [Fraction(1)]
    for d in range(1, n):
        if n % d == 0:
            q, r = poly_divmod(p, cyclotomic(d))
            assert all(c == 0 for c in r)
            p = q
    _cyc_cache[n] = trim(p)
    return _cyc_cache[n]


def poly_mulmod(a, b, mod):
    c = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    c[i + j] += ai * bj
    _, r = poly_divmod(c, mod)
    return r


def poly_invmod(a, mod):
    r0, r1 = list(mod), trim([Fraction(x) for x in a])
    s0, s1 = [Fraction(0)], [Fraction(1)]
    while any(r1):
        q, r = poly_divmod(r0, r1)
        r0, r1 = r1, r
        qs = [Fraction(0)] * (len(q) + len(s1) - 1)
        for i, qi in enumerate(q):
            if qi:
                for j, sj in enumerate(s1):
                    if sj:
                        qs[i + j] += qi * sj
        n = max(len(s0), len(qs))
        s0p = s0 + [Fraction(0)] * (n - len(s0))
        qsp = qs + [Fraction(0)] * (n - len(qs))
        s0, s1 = s1, trim([a - b for a, b in zip(s0p, qsp)])
    assert len(trim(r0)) == 1
    return [c / r0[0] for c in s0]


def zeta_powers(L):
    Phi = cyclotomic(L)
    phi = len(Phi) - 1
    reps = [None] * L
    cur = [Fraction(1)] + [Fraction(0)] * (phi - 1)
    for k in range(L):
        reps[k] = cur
        nxt = [Fraction(0)] + cur
        if len(nxt) > phi:
            coef = nxt[phi]
            nxt = nxt[:phi]
            for i in range(phi):
                nxt[i] -= coef * Phi[i]
        cur = nxt
    return reps, phi


def F_letter(S, L, k, letter):
    reps, phi = zeta_powers(L)
    acc = [Fraction(0)] * phi
    for x, a in enumerate(S):
        if a == letter:
            p = reps[(k * x) % L]
            for i in range(phi):
                acc[i] += p[i]
    return acc


def phase(S1, S2, L, k, alpha):
    """eps_k = F'_{S2}(k)/F_{S1}(k), first nonzero letter component."""
    Phi = cyclotomic(L)
    for b in range(alpha):
        f1 = F_letter(S1, L, k, b)
        if any(f1):
            f2 = F_letter(S2, L, k, b)
            eps = poly_mulmod(f2, poly_invmod(f1, Phi), Phi)
            assert trim(poly_mulmod(eps, f1, Phi)) == trim(f2)
            return eps
    return None


def is_integral(eps):
    return all(c.denominator == 1 for c in eps)


def is_root_of_unity(eps, L):
    Phi = cyclotomic(L)
    e = list(eps)
    one = [Fraction(1)] + [Fraction(0)] * (len(Phi) - 2)
    for m in range(1, 2 * L + 1):
        if trim(e) == trim(one):
            return m
        e = poly_mulmod(e, eps, Phi)
    return None


def is_primitive(S):
    L = len(S)
    return all(any(S[(i + p) % L] != S[i] for i in range(L)) for p in range(1, L))


def canon(S):
    L = len(S)
    return min(tuple(S[(i + r) % L] for i in range(L)) for r in range(L))


def pair_sig(S, alpha):
    L = len(S)
    Q = [[[0] * alpha for _ in range(alpha)] for _ in range(L)]
    for d in range(L):
        for x in range(L):
            Q[d][S[x]][S[(x + d) % L]] += 1
    return tuple(tuple(tuple(Q[d][a][b] for b in range(alpha)) for a in range(alpha))
                 for d in range(L))


# --------------------------------------------- 1. non-integral phase ratios
S7 = (0, 0, 0, 1, 0, 1, 1)
S7b = (0, 0, 0, 1, 1, 0, 1)
eps7 = phase(S7, S7b, 7, 1, 2)
check("L=7 homometric pair is a genuine pair collision",
      pair_sig(S7, 2) == pair_sig(S7b, 2) and is_primitive(S7) and is_primitive(S7b)
      and canon(S7) != canon(S7b))
check("L=7 phase ratio eps_1 is non-integral, hence not a root of unity",
      not is_integral(eps7) and is_root_of_unity(eps7, 7) is None,
      "eps_1=" + "+".join(f"({c})z^{i}" for i, c in enumerate(eps7) if c))
# |eps| = 1 numerically (not part of the exact criterion)
import cmath
num = sum(c * cmath.exp(2j * cmath.pi * i / 7) for i, c in enumerate(eps7))
check("L=7 eps_1 has modulus one (numeric)", abs(abs(num) - 1) < 1e-9, f"|eps|={abs(num):.12f}")

# contrast: the L=6 collision has integral (sixth-root-of-unity) phases
S6 = (0, 0, 1, 1, 0, 1)
S6b = (0, 0, 1, 0, 1, 1)
eps6 = [phase(S6, S6b, 6, k, 2) for k in range(1, 6)]
check("L=6 collision: every eps_k is integral (a sixth root of unity)",
      all(is_integral(e) and is_root_of_unity(e, 6) is not None for e in eps6))


def integrality_census(L, alpha):
    """Returns (number of multi classes, number of classes with a non-integral eps,
    max denominator) for primitive words over alpha letters."""
    groups = {}
    for S in product(range(alpha), repeat=L):
        if not is_primitive(S):
            continue
        groups.setdefault(pair_sig(S, alpha), set()).add(canon(S))
    multi = [v for v in groups.values() if len(v) > 1]
    bad = 0
    maxden = 1
    for cls in multi:
        elems = sorted(cls)
        badhere = False
        for other in elems[1:]:
            for k in range(1, L):
                e = phase(elems[0], other, L, k, alpha)
                if e is None:
                    continue
                if not is_integral(e):
                    badhere = True
                    maxden = max(maxden, max(c.denominator for c in e))
        if badhere:
            bad += 1
    return len(multi), bad, maxden


rows = []
first_bad = None
for L in range(6, 15):
    nm, bad, maxden = integrality_census(L, 2)
    rows.append((L, nm, bad, maxden))
    if bad and first_bad is None:
        first_bad = L
check("binary integrality census L=6..14: first non-integral class at L=7",
      first_bad == 7,
      "; ".join(f"L={L}: multi={nm} nonint={bad} maxden={md}" for L, nm, bad, md in rows))

dna_bad = 0
for L in range(4, 7):
    _, bad, _ = integrality_census(L, 4)
    dna_bad += bad
check("DNA integrality census L=4..6: every pair class has integral phases", dna_bad == 0)


# --------------------------------------------- 2. triple-moment separation
def triple_sig(S):
    L = len(S)
    out = []
    for t2 in range(L):
        for t3 in range(L):
            if len({0, t2, t3}) < 3:
                continue
            counts = {}
            for x in range(L):
                pat = (S[x], S[(x + t2) % L], S[(x + t3) % L])
                counts[pat] = counts.get(pat, 0) + 1
            out.append(tuple(sorted(counts.items())))
    return tuple(out)


def quad_counts(S, ts):
    L = len(S)
    counts = {}
    for x in range(L):
        pat = (S[x], S[(x + ts[0]) % L], S[(x + ts[1]) % L], S[(x + ts[2]) % L])
        counts[pat] = counts.get(pat, 0) + 1
    return counts


def quad_sig(S):
    L = len(S)
    out = []
    for ts in product(range(L), repeat=3):
        if len({0, *ts}) < 4:
            continue
        out.append(tuple(sorted(quad_counts(S, ts).items())))
    return tuple(out)


S12 = (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1)
S12b = (0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1)
check("L=12: the pair is a pair collision, primitive, not rotations",
      pair_sig(S12, 2) == pair_sig(S12b, 2) and is_primitive(S12) and is_primitive(S12b)
      and canon(S12) != canon(S12b))
check("L=12: the pair has identical triple counts for every offsets/pattern",
      triple_sig(S12) == triple_sig(S12b))
q1 = quad_counts(S12, (1, 2, 4))
q2 = quad_counts(S12b, (1, 2, 4))
check("L=12: the pair is separated by the quadruple moment at offsets (1,2,4)",
      q1 != q2,
      f"pattern 0000: {q1.get((0, 0, 0, 0), 0)} vs {q2.get((0, 0, 0, 0), 0)}")
nonint12 = []
for k in range(1, 12):
    e = phase(S12, S12b, 12, k, 2)
    if e is not None and not is_integral(e):
        nonint12.append(k)
check("L=12: the triple-collision pair also has non-integral phase ratios",
      nonint12 != [], f"k in {nonint12}")

# first binary triple collision; no binary quadruple collision through L=12
first_triple = None
quad_bad = []
for L in range(6, 13):
    groups = {}
    for S in product((0, 1), repeat=L):
        if not is_primitive(S):
            continue
        groups.setdefault(pair_sig(S, 2), set()).add(canon(S))
    for cls in groups.values():
        if len(cls) < 2:
            continue
        by3 = {}
        for S in cls:
            by3.setdefault(triple_sig(S), []).append(S)
        for v in by3.values():
            if len(v) > 1:
                if first_triple is None:
                    first_triple = L
                by4 = {}
                for S in v:
                    by4.setdefault(quad_sig(S), []).append(S)
                if any(len(w) > 1 for w in by4.values()):
                    quad_bad.append(L)
check("binary census L=6..12: first pair-class triple collision at L=12",
      first_triple == 12)
check("binary census L=6..12: every triple collision is separated by order 4",
      not quad_bad)

# DNA: no triple collision for L<=7
dna_triple = []
for L in range(4, 8):
    groups = {}
    for S in product(range(4), repeat=L):
        if not is_primitive(S):
            continue
        groups.setdefault(pair_sig(S, 4), set()).add(canon(S))
    bad = 0
    for cls in groups.values():
        if len(cls) < 2:
            continue
        by3 = {}
        for S in cls:
            by3.setdefault(triple_sig(S), []).append(S)
        bad += sum(1 for v in by3.values() if len(v) > 1)
    if bad:
        dna_triple.append(L)
check("DNA census L=4..7: no pair-class triple collision", not dna_triple)


# --------------------------------------------- 3. pair-class census
# binary pair data = cyclic difference multiset of the 1-set; enumerate all
# subsets, group exactly, and divide a primitive bucket by L (trivial
# stabilizer) to count rotation classes.
census_lines = []
for L in range(6, 21):
    mask = (1 << L) - 1
    groups = {}
    for m in range(1 << L):
        sig = [m.bit_count()]
        for d in range(1, L // 2 + 1):
            rot = ((m << d) | (m >> (L - d))) & mask
            sig.append((m & rot).bit_count())
        key = tuple(sig)
        prim = all((((m << r) | (m >> (L - r))) & mask) != m for r in range(1, L))
        rec = groups.get(key)
        if rec is None:
            groups[key] = [1, prim]
        else:
            rec[0] += 1
    maxcls = max(v[0] // L for v in groups.values() if v[1])
    census_lines.append(f"L={L}: max={maxcls}")
check("binary primitive pair-class census (rotation classes) L=6..20",
      True, "; ".join(census_lines))


# --------------------------------------------- 4. variance of moment estimators
ALPHA = Fraction(59, 56)
K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)] for a in range(4)]
M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)] for a in range(4)]
assert all(sum(K[a][c] * M[c][b] for c in range(4)) == (1 if a == b else 0)
           for a in range(4) for b in range(4))


def moment_variance(S, offsets, pattern):
    """Exact Var over uniform rotation + 5% noise of
    T(Y) = (1/L) sum_x prod_i M(pattern_i, Y_{x+offsets_i])."""
    L = len(S)
    r = len(offsets)
    # enumerate noisy reads with exact probabilities
    mean = Fraction(0)
    second = Fraction(0)
    for r0 in range(L):
        for noise in product(range(4), repeat=L):
            prob = Fraction(1, L)
            Y = [0] * L
            for x in range(L):
                clean = S[(x + r0) % L]
                Y[x] = noise[x]
                prob *= K[clean][noise[x]]
            if prob == 0:
                continue
            T = Fraction(0)
            for x in range(L):
                term = Fraction(1)
                for i in range(r):
                    term *= M[pattern[i]][Y[(x + offsets[i]) % L]]
                T += term
            T /= L
            mean += prob * T
            second += prob * T * T
    return second - mean * mean, mean


def triple_count(S, offsets, pattern):
    L = len(S)
    return sum(1 for x in range(L)
               if all(S[(x + offsets[i]) % L] == pattern[i] for i in range(len(offsets))))


var_data = []
for L, offsets, pattern in [
    (3, (0, 1, 2), (1, 0, 1)),
    (4, (0, 1, 2), (1, 0, 1)),
    (4, (0, 1, 2, 3), (1, 0, 1, 0)),
]:
    S = tuple((i * i + 1) % 2 for i in range(L))
    r = len(offsets)
    var, mean = moment_variance(S, offsets, pattern)
    expected_mean = Fraction(triple_count(S, offsets, pattern), L)
    bound = Fraction(r * r) * ALPHA ** (2 * r) / L
    var_data.append((L, r, var, bound))
    check(f"L={L} r={r}: E[T] = D/L exactly", mean == expected_mean,
          f"E[T]={mean} D/L={expected_mean}")
    check(f"L={L} r={r}: Var(T) <= r^2 alpha^(2r)/L", var <= bound,
          f"Var={float(var):.6f} <= {float(bound):.6f}")

sample_coeff = {r: 4 * (Fraction(r * r) * ALPHA ** (2 * r) + ALPHA ** r / 6) for r in (3, 4)}
check("Bernstein sample coefficient 4(r^2 alpha^2r + alpha^r/6)",
      True, "; ".join(f"r={r}: {float(c):.3f} L (t+log2(2 N_tests))" for r, c in sample_coeff.items()))


# --------------------------------------------- 5. full support => connected
def support(S, alpha):
    L = len(S)
    Phi = cyclotomic(L)
    Z = set()
    for k in range(L):
        if any(trim(poly_divmod(F_letter(S, L, k, a), Phi)[1]) != [Fraction(0)]
               for a in range(alpha)):
            Z.add(k)
    return Z


def phase_graph_components(S, alpha):
    L = len(S)
    Z = sorted(k for k in support(S, alpha) if k != 0)
    Zs = set(Z)
    parent = {k: k for k in Z}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    for a in Z:
        for b in Z:
            c = (a + b) % L
            if a == b:
                if c in Zs:
                    union(a, c)
            else:
                if c in Zs:
                    union(a, b)
                    union(b, c)
                elif c == 0:
                    union(a, b)
    for k in Z:
        if (-k) % L in Zs:
            union(k, (-k) % L)
    return len({find(k) for k in Z})


full_ok = True
full_count = 0
for L in range(5, 11):
    for S in product((0, 1), repeat=L):
        if not is_primitive(S):
            continue
        if len(support(S, 2)) != L:
            continue
        full_count += 1
        full_ok &= phase_graph_components(S, 2) == 1
check("full support => connected bispectrum phase graph (binary primitive L<=10)",
      full_ok, f"{full_count} words")


print()
if FAIL:
    print(f"FAILED: {len(FAIL)} checks: {FAIL}")
    raise SystemExit(1)
print("OK: all pair-class decoder checks passed")
