#!/usr/bin/env python3
"""Independent audit checks for the #506 milestone-2 packet

    docs/research/b-gt-l-map-506.md      (the B > L map)
    docs/research/b-gt-l-width9-506.md   (the width-k attack)

Auditor's own code: it imports neither audited verifier
(verify_506_b_gt_l_map.py, verify_506_b_gt_l_width9.py) nor any other
branch verifier.  Standard library and fractions.Fraction only; exact
integer/Fraction arithmetic; no randomness; no floating point.

Blocks
    A  citations of both notes (note, section, verbatim quote);
    B  the eps=1/20 channel K, its exact inverse M, tensor identity;
    C  literal read law (uniform start mod h, oriented): exact
       E[p_hat_w] and Var(p_hat_w) by enumeration, the two variance
       terms separately, and the factorised E[T^2];
    D  union-bound arithmetic with rational ln2 bounds derived here,
       in the shipped range, in the ti=u family, and failure points;
    E  own cross-length read-law collision search + the merged
       AACC/AAACCCAC pair with fibre checks;
    F  the two-run pair: counts, primitivity, width equality, A^L,
       h_min, exact L_0 threshold and monotonicity beyond it;
    G  gap lemma |a/h - b/m| >= 1/lcm(h,m) on a grid;
    H  the literal Psi_k predicate (windows of g only) with exact and
       perturbed p_hat.
"""

import itertools
import math
import re
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
SIGMA = "ACGT"
IDX = {c: i for i, c in enumerate(SIGMA)}
CHECKS = 0
FAILS = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(msg)
        print("[FAIL] " + msg)
    return cond


def words(alphabet, n):
    return ("".join(t) for t in itertools.product(alphabet, repeat=n))


# ------------------------------------------------------------------ channel

def inv4(A):
    n = 4
    M = [row[:] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        d = M[c][c]
        M[c] = [x / d for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [row[n:] for row in M]


K = [[F(19, 20) if a == b else F(1, 60) for b in range(4)] for a in range(4)]
MINV = inv4(K)
ALPHA = F(59, 56)


def tensor_entry(A, x, y):
    v = F(1)
    for i in range(len(x)):
        v *= A[IDX[x[i]]][IDX[y[i]]]
    return v


def block_b():
    for a in range(4):
        for b in range(4):
            check(MINV[a][b] == (F(59, 56) if a == b else F(-1, 56)),
                  "M[%d][%d]=%s" % (a, b, MINV[a][b]))
    ident = [[sum(MINV[a][c] * K[c][b] for c in range(4)) for b in range(4)]
             for a in range(4)]
    check(all(ident[a][b] == F(int(a == b)) for a in range(4) for b in range(4)),
          "M K != I")
    for k in (1, 2):
        ws = list(words(SIGMA, k))
        for x in ws:
            for y in ws:
                s = sum((tensor_entry(MINV, x, w) * tensor_entry(K, w, y)
                         for w in ws), F(0))
                check(s == F(int(x == y)), "tensor identity k=%d %s %s" % (k, x, y))
    print("[ok] B: K at eps=1/20, M=K^-1 diagonal 59/56 off-diagonal -1/56; tensors invert")


# ------------------------------------------------------------------ helpers

def kmer_counts(word, k):
    n = len(word)
    d = {}
    for x in range(n):
        w = "".join(word[(x + i) % n] for i in range(k))
        d[w] = d.get(w, 0) + 1
    return d


def is_primitive(w):
    n = len(w)
    return all(w != w[:p] * (n // p) for p in range(1, n) if n % p == 0)


_TW = {}


def Tw(w, y):
    key = (w, y)
    v = _TW.get(key, F(0))
    if key in _TW:
        return v
    L, k = len(y), len(w)
    s = F(0)
    wi = [IDX[c] for c in w]
    yi = [IDX[c] for c in y]
    for j in range(L - k + 1):
        p = F(1)
        for i in range(k):
            p *= MINV[wi[i]][yi[j + i]]
        s += p
    v = s / (L - k + 1)
    _TW[key] = v
    return v


def read_dist(S, L, r=None):
    """Exact law of one read; if r given, conditioned on start r."""
    h = len(S)
    starts = range(h) if r is None else (r,)
    q = {}
    for rr in starts:
        base = [IDX[S[(rr + i) % h]] for i in range(L)]
        for y in words(SIGMA, L):
            p = F(1, h) if r is None else F(1)
            for i in range(L):
                p *= K[base[i]][IDX[y[i]]]
            if p:
                q[y] = q.get(y, F(0)) + p
    return q


# ------------------------------------------------------------------ block C

def block_c():
    strict = 0
    total = 0
    cases = []
    for L in (2, 3):
        for h in range(L, 7):
            for S in words("AC", h):
                if is_primitive(S):
                    cases.append((S, L))
    for S in ("AAAAAC", "ACGTA", "ACGTAC", "TTTACG"):
        for L in (2, 3, 4):
            if len(S) >= L:
                cases.append((S, L))
    for S, L in cases:
        h = len(S)
        q = read_dist(S, L)
        check(sum(q.values(), F(0)) == 1, "read law does not sum to 1")
        for k in range(1, L + 1):
            beta = (2 * k - 1) * ALPHA ** (2 * k)
            for w in words(SIGMA, k):
                D = kmer_counts(S, k).get(w, 0)
                e1 = sum((q[y] * Tw(w, y) for y in q), F(0))
                e2 = sum((q[y] * Tw(w, y) ** 2 for y in q), F(0))
                var = e2 - e1 * e1
                check(e1 == F(D, h), "E[p_hat]!=D/h S=%s L=%d k=%d w=%s" % (S, L, k, w))
                check(var <= beta / (L - k + 1) + F(D, h),
                      "Var bound fails S=%s L=%d k=%d w=%s" % (S, L, k, w))
                check(var <= 9 * beta / L + 1, "9beta/L+1 step fails")
                if var < beta / (L - k + 1) + F(D, h):
                    strict += 1
                total += 1
    print("[ok] C: %d (S,L,k,w) cases: E[p_hat]=D_w/h exact; Var bound holds;"
          " strict in %d cases (bound, not an equality)" % (total, strict))

    # the two variance terms separately, on samples
    split = 0
    for (S, L) in (("AACC", 2), ("AAACCCAC", 3), ("ACGTA", 3), ("ACGTAC", 4)):
        h = len(S)
        for k in range(1, L + 1):
            beta = (2 * k - 1) * ALPHA ** (2 * k)
            m = L - k + 1
            for w in words(SIGMA, k):
                D = kmer_counts(S, k).get(w, 0)
                means, vars_ = [], []
                for r in range(h):
                    qr = read_dist(S, L, r)
                    mu = sum((qr[y] * Tw(w, y) for y in qr), F(0))
                    v2 = sum((qr[y] * Tw(w, y) ** 2 for y in qr), F(0))
                    means.append(mu)
                    vars_.append(v2 - mu * mu)
                ter1 = sum(vars_, F(0)) / h
                mu_all = sum(means, F(0)) / h
                ter2 = sum(((x - mu_all) ** 2 for x in means), F(0)) / h
                check(mu_all == F(D, h), "conditional means do not average to D/h")
                check(ter1 <= beta / m, "first variance term bound fails")
                check(ter2 <= F(D, h), "second variance term bound fails")
                # factorised E[T^2] against enumeration
                fac = F(0)
                for r in range(h):
                    prod = F(1)
                    for pos in range(L):
                        s = IDX[S[(r + pos) % h]]
                        val = F(0)
                        # position pos contributes offset j=pos only for k=L;
                        # for general k use the full termwise product below
                        val = sum((MINV[IDX[w[pos]]][a] ** 2 * K[s][a]
                                   for a in range(4)), F(0)) if k == L else None
                        prod *= val if val is not None else F(1)
                    if k == L:
                        fac += prod
                if k == L:
                    q = read_dist(S, L)
                    e2 = sum((q[y] * Tw(w, y) ** 2 for y in q), F(0))
                    check(fac / h == e2, "factorised E[T^2] mismatch S=%s w=%s" % (S, w))
                split += 1
    print("[ok] C2: E_r Var(T|r) <= beta/(L-k+1), Var_r E[T|r] <= D_w/h,"
          " means average to D_w/h; factorised E[T^2] exact at k=L (%d splits)" % split)


# ------------------------------------------------------------------ block D

def ln2_interval(terms=30):
    x = F(1, 3)
    s = sum((x ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), F(0))
    lo = 2 * s
    tail = 2 * x ** (2 * terms + 1) / (2 * terms + 1) / (1 - x * x)
    return lo, lo + tail


def block_d():
    ln2lo, ln2hi = ln2_interval()
    check(ln2hi - ln2lo < F(1, 10 ** 25), "ln2 interval too wide")
    ln4hi = 2 * ln2hi
    G = 10 ** 9
    Ls = [2, 3, 4, 5, 9, 10, 100, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 1600000]

    def expo(k, L, ti):
        beta = (2 * k - 1) * ALPHA ** (2 * k)
        return F(G * ti) / (32 * (9 * beta + L + ALPHA ** k / 12))

    # shipped range with the CORRECT union bound (u+1) ln2: ti=3 is worst for LHS
    for k in range(1, 10):
        for L in Ls:
            for u in (3, 4, 8, 16, 64):
                check(expo(k, L, 3) > k * (2 * ln2hi) + (u + 1) * ln2hi,
                      "shipped union bound (corrected) fails k=%d L=%d u=%d" % (k, L, u))
    # ti=u family: LHS-RHS linear in ti with positive slope at Lmax (LHS dec. in L)
    for k in range(1, 10):
        beta = (2 * k - 1) * ALPHA ** (2 * k)
        coeff = F(G) / (32 * (9 * beta + 1600000 + ALPHA ** k / 12))
        check(coeff > ln2hi, "ti=u slope not > ln2 at k=%d" % k)
        check(expo(k, 1600000, 3) > k * ln4hi + 4 * ln2hi,
              "ti=u base case fails k=%d" % k)
    # beta/(L-k+1) <= 9 beta/L for k=min(9,L)
    for L in range(2, 5001):
        k = min(9, L)
        check(L <= 9 * (L - k + 1), "9beta/L step fails L=%d" % L)
    # c_B = 1/52500 <= (ln2)/(684 v5)
    check(ln2lo > F(684 * 45472, 855 * 52500), "c_B=1/52500 not justified")
    # failure points showing both restrictions are needed
    check(expo(9, 1600000, 3) < 9 * ln4hi + 201 * ln2hi,
          "ti=3,u=200 should fail but does not")
    check(expo(9, 10 ** 9, 3) < 9 * ln4hi + 4 * ln2hi,
          "L=1e9,ti=u=3 should fail but does not")
    print("[ok] D: ln2 interval width < 1e-25; corrected union bound holds in"
          " shipped range and ti=u family to L=1.6e6; fails at ti=3,u=200"
          " and at L=1e9 (restrictions are load-bearing)")


# ------------------------------------------------------------------ block E

def block_e():
    found = None
    prim = []
    for h in range(2, 10):
        for w in words("AC", h):
            if is_primitive(w):
                prim.append(w)
    for L in (2, 3):
        groups = {}
        for w in prim:
            if len(w) >= L:
                spec = tuple(sorted((x, F(c, len(w))) for x, c in kmer_counts(w, L).items()))
                groups.setdefault(spec, []).append(w)
        for ws in groups.values():
            if len({len(x) for x in ws}) > 1 and found is None:
                for x in ws:
                    for y in ws:
                        if len(x) < len(y):
                            found = (L, x, y)
    check(found is not None, "no cross-length collision found")
    if found:
        L, S, g = found
        check(read_dist(S, L) == read_dist(g, L), "own collision: read laws differ")
        print("    own collision: L=%d S=%s (h=%d) g=%s (m=%d), identical read laws"
              % (L, S, len(S), g, len(g)))
    # merged pair with fibre checks
    S, g, L = "AACC", "AAACCCAC", 2
    check(is_primitive(S) and is_primitive(g), "merged pair primitivity")
    check({w: 2 * c for w, c in kmer_counts(S, L).items()} == kmer_counts(g, L),
          "merged pair spectra not proportional")
    check(read_dist(S, L) == read_dist(g, L), "merged pair read laws differ")
    target = kmer_counts(S, L)
    fibre = [x for x in words(SIGMA, 4) if kmer_counts(x, L) == target]
    rots = {S[i:] + S[:i] for i in range(4)}
    check(set(fibre) == rots, "AACC fibre is not its rotation class: %s" % sorted(fibre))
    target_g = kmer_counts(g, L)
    other = ("AACC" * 2)
    check(kmer_counts(other, L) == target_g and other not in
          {g[i:] + g[:i] for i in range(len(g))},
          "S^2 should witness g fibre non-singleton")
    print("[ok] E: cross-length collisions exist over primitive words;"
          " S=AACC in C_506(2) (fibre = rotations), g primitive, q_S=q_g")


# ------------------------------------------------------------------ block F

def block_f():
    for L in range(10, 26):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        check(is_primitive(S) and is_primitive(g), "pair primitivity L=%d" % L)
        for k in range(1, L):
            cs, cg = kmer_counts(S, k), kmer_counts(g, k)
            check(all(cg.get(w, 0) == 2 * c for w, c in cs.items()) and
                  all(w in cs for w in cg), "D_k equality L=%d k=%d" % (L, k))
        check(kmer_counts(S, L).get("A" * L) == 6 and
              kmer_counts(g, L).get("A" * L) == 13, "A^L counts L=%d" % L)
    for L in range(10, 41):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        check(kmer_counts(g, 9) == {w: 2 * c for w, c in kmer_counts(S, 9).items()},
              "width-9 equality L=%d" % L)
    L = 10
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    hmins = []
    for word in (S, g):
        hmin = 1
        for c in kmer_counts(word, 9).values():
            den = F(c, len(word)).denominator
            hmin = hmin * den // math.gcd(hmin, den)
        hmins.append(hmin)
    # normalised spectra are identical, hence so are the denominators:
    # h_min(S_L) = L+6 and h_min(g_L) = L+6 (not 2L+12)
    check(hmins[0] == len(S), "h_min(S_L) != |S_L|: %d" % hmins[0])
    check(hmins[1] == len(S), "h_min(g_L) != |S_L|: %d" % hmins[1])
    # exact threshold V^L <= C c_B m^4 t/L * h/(24 m^2), m=2L+12, h=L+6
    cB, t, C = F(1, 52500), 3, 2 * 10 ** 15
    num, den = 1, 1
    for L in range(4, 3001):
        num *= 3307
        den *= 3136
        m, h = 2 * L + 12, L + 6
        rhs = C * cB * F(m ** 4) * t / L * h / (24 * m * m)
        check((F(num, den) <= rhs) == (L <= 695), "threshold at L=%d" % L)
    # beyond 3000: rhs ratio < V for all L>=695 (each factor decreasing, drop L/(L+1)<1)
    def ratio_bound(L):
        return F((2 * L + 14) ** 2, (2 * L + 12) ** 2) * F(L + 7, L + 6)
    check(ratio_bound(695) < F(3307, 3136), "ratio bound at 695 not < V")
    print("[ok] F: pair primitive, D_k(g)=2D_k(S) all k<L, A^L 6/13, h_min=h;"
          " V^L<=rhs iff L<=695 (checked to 3000, ratio<V beyond)")


# ------------------------------------------------------------------ block G

def block_g():
    for h in range(2, 13):
        for m in range(2, 13):
            lcm = h * m // math.gcd(h, m)
            for a in range(h + 1):
                for b in range(m + 1):
                    x = F(a, h) - F(b, m)
                    if x != 0:
                        check(abs(x) >= F(1, lcm), "gap lemma h=%d m=%d" % (h, m))
    print("[ok] G: nonzero normalised gaps >= 1/lcm(h,m) on grid")


# ------------------------------------------------------------------ block H

def block_h():
    primbin = {}
    for n in range(2, 8):
        primbin[n] = [w for w in words("AC", n) if is_primitive(w)]
    for h in range(2, 8):
        for m in range(2, 8):
            U = max(h, m)
            eps = F(1, 4 * U * U)
            for S in primbin[h]:
                for g in primbin[m]:
                    for k in (1, 2, 3):
                        if k > h or k > m:
                            continue
                        pS = {w: F(c, h) for w, c in kmer_counts(S, k).items()}
                        pg = {w: F(c, m) for w, c in kmer_counts(g, k).items()}
                        wins = ["".join(g[(x + i) % m] for i in range(k))
                                for x in range(m)]
                        equal = all(pS.get(w, F(0)) == pg.get(w, F(0))
                                    for w in set(pS) | set(pg))
                        acc = all(abs(pS.get(w, F(0)) - pg.get(w, F(0))) <= eps
                                  for w in wins)
                        check(acc == equal, "Psi_k exact-phat S=%s g=%s k=%d" % (S, g, k))
                        uni = sorted(set(pS) | set(pg))
                        for pat in range(3):
                            ph = {}
                            for idx_, w in enumerate(uni):
                                sgn = (1 if idx_ % 2 == 0 else -1) if pat == 0 else \
                                    (1 if pat == 1 else -1)
                                ph[w] = pS.get(w, F(0)) + sgn * eps / 2
                            acc2 = all(abs(ph[w] - pg.get(w, F(0))) <= eps for w in wins)
                            check(acc2 == equal,
                                  "Psi_k perturbed S=%s g=%s k=%d pat=%d" % (S, g, k, pat))
    print("[ok] H: literal windows-only Psi_k decides p_k equality"
          " (exact and eps/2-perturbed p_hat)")


# ------------------------------------------------------------------ block A

def norm(s):
    s = s.strip()
    if s.startswith("<<") and s.endswith(">>"):
        s = s[2:-2]
    return re.sub(r"\s+", " ", s).strip()


def section_of(text, name):
    lines = text.splitlines()
    if name == "Status":
        out, started = [], False
        for line in lines:
            if line.startswith("#"):
                if started:
                    break
                started = True
                continue
            if started:
                out.append(line)
        return norm("\n".join(out))
    want = norm(name)
    start = level = None
    for i, line in enumerate(lines):
        mm = re.match(r"^(#+)\s+(.*)$", line)
        if mm and norm(mm.group(2)).startswith(want):
            start, level = i, len(mm.group(1))
            break
    if start is None:
        return None
    out = []
    for line in lines[start + 1:]:
        mm = re.match(r"^(#+)\s+", line)
        if mm and len(mm.group(1)) <= level:
            break
        out.append(line)
    return norm("\n".join(out))


def block_a():
    total = 0
    for note in ("b-gt-l-map-506.md", "b-gt-l-width9-506.md"):
        text = (HERE / note).read_text()
        seen = set()
        for line in text.splitlines():
            mm = re.match(r"^CITE (\S+) §(.+?) :: <<(.+)>>\s*$", line)
            if not mm:
                continue
            total += 1
            cited, section, quote = mm.group(1), mm.group(2), mm.group(3)
            path = HERE / cited
            check(path.is_file(), "%s cites missing %s" % (note, cited))
            if not path.is_file():
                continue
            body = section_of(path.read_text(), section)
            check(body is not None, "%s section %r missing in %s" % (note, section, cited))
            if body is None:
                continue
            check(norm(quote) in body, "%s quote not verbatim in %s §%s" % (note, cited, section))
            if cited not in seen:
                seen.add(cited)
                st = section_of(path.read_text(), "Status")
                print("    cited %-40s %s" % (cited, st[:105]))
    print("[ok] A: %d citation lines checked" % total)


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    if FAILS:
        print("FAILED: %d failures" % len(FAILS))
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
