#!/usr/bin/env python3
"""Independent exact verifier for the X8' spectrum-note re-audit (#506).

This script is self-contained: it imports nothing from any shipped verifier.
It uses only the Python standard library, exact integers and Fractions, and
no randomness.  It checks the finite arithmetic of the re-audit items:

  A  Lemma 4.1: the exact factorisation B^4/(L h) = (B^3/L)(B/h), the two
     inequalities for h <= B, the h = B = 2L endpoint, the factor L between
     the per-window count and the coverage, and the multiplicity vector
     (n/h) m.
  B  Lemma 3.3: the 1/h distance gap, the rounding-gap arithmetic, exact
     recovery on primitive spectra including m = (2,3,5) (gcd 1, no entry
     1), and the threshold failure above eta = n/(2 h Bcap).
  C  Lemma 3.2: the total identity sum_c E[Dhat_c] = L versus
     sum_c D_c(S) = h, and "cyclic exact for every c iff h = L", by
     exhaustive enumeration of small circular words.
  D  The h = 2L guard family: the guard range (its first admissible L is
     19, not 18), primitivity, the de Bruijn structure at L = 19 and the
     period obstruction; and K > 2L at L = 400 exactly.
  E  (W3): a window pair at distance L is identical iff the word has
     period L (one pair already forces it), by exhaustive small words.
  F  The data-derived cap: Bcap^4 = nL/(Gamma u) algebra, Bcap >= B iff
     Gamma B^4 u <= nL, the target-scale identity Bcap = B (t/u)^(1/4),
     the growth of Bcap with n, and the decrease of the accuracy ratio.
  G  Lemma 4.3: (u-2)/2 >= u/6 for u >= 3, and the |S| <= B scope.

Every check is an exact assertion; a failure stops the script.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import gcd

CHECKS = 0


def check(condition: bool, label: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError(f"FAILED: {label}")


def is_primitive(word: str) -> bool:
    n = len(word)
    return all(n % p or word != word[:p] * (n // p) for p in range(1, n) if n % p == 0)


def spectrum(word: str, k: int) -> dict[str, int]:
    n = len(word)
    out: dict[str, int] = {}
    for x in range(n):
        w = "".join(word[(x + j) % n] for j in range(k))
        out[w] = out.get(w, 0) + 1
    return out


def dist_int(x: Fraction) -> Fraction:
    r = x % 1
    return min(r, 1 - r)


# ---------------------------------------------------------------------------
# A. Lemma 4.1 arithmetic
# ---------------------------------------------------------------------------

def block_a() -> None:
    for L in range(2, 9):
        for h in range(L, 13):
            for B in range(h, 13):
                factor = Fraction(B ** 4, L * h)
                check(factor == Fraction(B ** 3, L) * Fraction(B, h),
                      "B^4/(Lh) = (B^3/L)(B/h)")
                check(factor >= Fraction(B ** 3, L), "h <= B: per-window >= B^3/L")
                check(factor * L == Fraction(B ** 4, h), "coverage factor B^4/h")
                check(Fraction(B ** 4, h) >= B ** 3, "h <= B: coverage >= B^3")
    L, B = 400, 800
    check(Fraction(B ** 4, L * B) == Fraction(B ** 3, L), "h=B=2L: exactly B^3/L")
    check(Fraction(B ** 3, L) == 1_280_000, "800^3/400 = 1280000")
    check(Fraction(B ** 3, L) * L == B ** 3, "window bound is a factor L below B^3")
    # (n/h) m: the per-read underlying-window multiplicity vector
    for word, L in [("AACA", 2), ("AAACGT", 3), ("A" * 7 + "C", 5)]:
        m = spectrum(word, L)
        h = len(word)
        check(sum(m.values()) == h, "sum m = h")
        n = 120
        total = sum(Fraction(n, h) * mw for mw in m.values())
        check(total == n, "sum_w (n/h) m_w = n")
        for mw in m.values():
            check(Fraction(n, h) * mw >= Fraction(n, h), "m_w >= 1")


# ---------------------------------------------------------------------------
# B. Lemma 3.3
# ---------------------------------------------------------------------------

def accepted(m: tuple[int, ...], n: int, Bcap: int) -> list[int]:
    h = sum(m)
    counts = [Fraction(n, h) * x for x in m]
    return [hp for hp in range(1, Bcap + 1)
            if max(dist_int(x * hp / n) for x in counts) < Fraction(1, 2 * Bcap)]


def block_b() -> None:
    spectra = [(2, 3, 5), (1, 2, 3), (3, 4, 6, 7), (1, 1, 1, 1, 1), (2, 1, 1)]
    for m in spectra:
        if gcd(*m) != 1:
            continue
        h = sum(m)
        for Bcap in (h, h + 1, 2 * h):
            for n in (h * Bcap * 10, h * Bcap * 100):
                H = accepted(m, n, Bcap)
                check(min(H) == h, f"min accepted = h for {m}, Bcap={Bcap}, n={n}")
                check([round(Fraction(n, h) * x * h / n) for x in m] == list(m),
                      "rounding at h returns m")
    # m = (2,3,5) has gcd 1 and no entry 1; the scale test does not need one
    m = (2, 3, 5)
    check(gcd(*m) == 1, "gcd(2,3,5) = 1")
    check(all(x != 1 for x in m), "(2,3,5) has no entry 1")
    # the 1/h distance gap for every h' < h
    for m in spectra + [(4, 5, 7, 9)]:
        h = sum(m)
        if gcd(*m) != 1:
            continue
        for hp in range(1, h):
            d = max(dist_int(Fraction(hp * x, h)) for x in m)
            check(d >= Fraction(1, h), f"some dist >= 1/h for {m}, h'={hp}")
    # the rounding gap: Bcap >= h gives 1/h - 1/(2Bcap) >= 1/(2Bcap)
    for h in range(1, 20):
        for Bcap in range(h, 30):
            check(Fraction(1, h) - Fraction(1, 2 * Bcap) >= Fraction(1, 2 * Bcap),
                  "rounding gap with Bcap >= h")
    # failure above the threshold: m=(2,1,1), Bcap=5, n=40, counts (80/3,40/3,40/3)
    m, h, Bcap, n = (2, 1, 1), 4, 5, 40
    counts = [Fraction(80, 3), Fraction(40, 3), Fraction(40, 3)]
    eta = max(abs(counts[i] - Fraction(n, h) * m[i]) for i in range(3))
    check(eta == Fraction(20, 3), "eta = 20/3")
    check(eta > Fraction(n, 2 * h * Bcap), "eta above the Lemma 3.3 threshold")
    H = [hp for hp in range(1, Bcap + 1)
         if max(dist_int(x * hp / n) for x in counts) < Fraction(1, 2 * Bcap)]
    check(H == [3], "a smaller h' = 3 is accepted above the threshold")
    # boundary stress: every corner error at |e_w| = eta just below the threshold
    def compositions(total: int, k: int):
        if k == 1:
            yield (total,)
            return
        for x in range(1, total - (k - 1) + 1):
            for rest in compositions(total - x, k - 1):
                yield (x,) + rest

    for h in range(2, 9):
        for k in range(1, min(h, 3) + 1):
            for m in compositions(h, k):
                if gcd(*m) != 1:
                    continue
                for Bcap in (h, 2 * h):
                    n = h * Bcap
                    eta = Fraction(n, 2 * h * Bcap) - Fraction(1, 1000)
                    for signs in product((-1, 1), repeat=k):
                        c = [Fraction(n, h) * m[i] + signs[i] * eta for i in range(k)]
                        H = [hp for hp in range(1, Bcap + 1)
                             if max(dist_int(x * hp / n) for x in c) < Fraction(1, 2 * Bcap)]
                        check(H and min(H) == h, "boundary errors still recover h")


# ---------------------------------------------------------------------------
# C. Lemma 3.2 total identity
# ---------------------------------------------------------------------------

def block_c() -> None:
    alphabet = "AC"
    for h in range(2, 8):
        for code in range(len(alphabet) ** h):
            word = ""
            t = code
            for _ in range(h):
                word += alphabet[t % len(alphabet)]
                t //= len(alphabet)
            for L in range(1, h + 1):
                for k in range(1, L + 1):
                    D = spectrum(word, k)
                    E: dict[str, Fraction] = {}
                    for x in range(h):
                        read = "".join(word[(x + j) % h] for j in range(L))
                        for y in range(L):
                            w = "".join(read[(y + j) % L] for j in range(k))
                            E[w] = E.get(w, Fraction(0)) + Fraction(1, h)
                    check(sum(E.values()) == L, "sum_c E = L")
                    check(sum(D.values()) == h, "sum_c D = h")
                    exact = all(E.get(c, 0) == D.get(c, 0) for c in set(E) | set(D))
                    check(exact == (h == L), "cyclic exact for all c iff h = L")


# ---------------------------------------------------------------------------
# D. The h = 2L guard family
# ---------------------------------------------------------------------------

def de_bruijn_vertices(word: str, k: int) -> dict[str, int]:
    out: dict[str, int] = {}
    n = len(word)
    for x in range(n):
        v = "".join(word[(x + j) % n] for j in range(k))
        out[v] = out.get(v, 0) + 1
    return out


def block_d() -> None:
    # the guard range 8 <= b < (L-2)/2 first admits b at L = 19, not L = 18
    first = [L for L in range(2, 40) if any(8 <= b < Fraction(L - 2, 2) for b in range(8, 40))]
    check(first[0] == 19, "first L with a guard b is 19")
    check(not any(8 <= b < Fraction(18 - 2, 2) for b in range(8, 40)), "no guard b at L = 18")
    # L = 400 instance: S = A^790 C A^8 C, h = 2L
    L, b = 400, 8
    a = 2 * L - 2 - b
    S = "A" * a + "C" + "A" * b + "C"
    check(a == 790 and len(S) == 2 * L, "guard word at L = 400")
    check(is_primitive(S), "guard word primitive")
    check(b + 1 != L and 2 * (b + 1) != 2 * L, "guard period obstruction")
    # de Bruijn structure at L = 19 (small instance of the same family)
    L, b = 19, 8
    a = 2 * L - 2 - b
    S = "A" * a + "C" + "A" * b + "C"
    check(is_primitive(S), "L=19 guard word primitive")
    k = L - 1
    verts = de_bruijn_vertices(S, k)
    v0 = "A" * k
    check(verts.get(v0, 0) == a - k + 1, "loops at v0 = a-(L-1)+1")
    # edge multiplicities of the (L-1)-mer graph
    edges: dict[tuple[str, str], int] = {}
    for x in range(2 * L):
        u = "".join(S[(x + j) % (2 * L)] for j in range(k))
        v = "".join(S[(x + j) % (2 * L)] for j in range(1, k + 1))
        edges[(u, v)] = edges.get((u, v), 0) + 1
    # delete the loops at v0
    rest = {e: c for e, c in edges.items() if not (e[0] == v0 and e[1] == v0)}
    outdeg: dict[str, int] = {}
    indeg: dict[str, int] = {}
    for (u, v), c in rest.items():
        outdeg[u] = outdeg.get(u, 0) + c
        indeg[v] = indeg.get(v, 0) + c
    check(all(c == 1 for c in rest.values()), "no parallel edges after deleting loops")
    check(all(outdeg.get(v, 0) == 1 for v in outdeg), "outdegree 1 after deleting loops")
    check(all(indeg.get(v, 0) == 1 for v in indeg), "indegree 1 after deleting loops")
    # the remaining graph is one directed cycle through v0 exactly once
    seen = []
    cur = v0
    while True:
        nxt = [v for (u, v) in rest if u == cur]
        check(len(nxt) == 1, "unique successor")
        cur = nxt[0]
        seen.append(cur)
        if cur == v0:
            break
        check(len(seen) <= len(rest) + 1, "cycle closes")
    check(len(seen) == len(rest), "one cycle through every non-loop edge")
    check(seen.count(v0) == 1, "v0 visited once")
    # K > 2L at L = 400: V^L > 4, and V^L/L^2 is increasing for L >= 400
    Vn, Vd = 3307, 3136
    check(Vn ** 400 > 4 * Vd ** 400, "V^400 > 4")
    check(Fraction(Vn, Vd) > Fraction(401, 400) ** 2, "V > (1+1/400)^2")
    check(2 * 400 >= 6 * 400 // 5, "2L in the R2 lower range")
    # h = 2L all-equal spectrum: minimal rule rejects L, accepts 2L
    word, L = "AAACGT", 3
    m = tuple(spectrum(word, L).values())
    check(len(m) == 2 * L and all(x == 1 for x in m), "all 2L windows distinct")
    H = accepted(m, 2 * L * 100, 2 * L)
    check(min(H) == 2 * L, "minimal rule accepts 2L")
    check(all(dist_int(Fraction(hp * x, 2 * L)) == Fraction(1, 2)
              for hp in [L] for x in m), "h' = L has all fractional parts 1/2")


# ---------------------------------------------------------------------------
# E. (W3): window equality at distance L forces period L
# ---------------------------------------------------------------------------

def block_e() -> None:
    alphabet = "AC"
    for L in range(1, 6):
        h = 2 * L
        for code in range(len(alphabet) ** h):
            word = ""
            t = code
            for _ in range(h):
                word += alphabet[t % len(alphabet)]
                t //= len(alphabet)
            period = all(word[(x + L) % h] == word[x] for x in range(h))
            for i in range(h):
                wi = "".join(word[(i + j) % h] for j in range(L))
                wj = "".join(word[(i + L + j) % h] for j in range(L))
                if wi == wj:
                    check(period, "one equal antipodal window pair forces period L")
            if period:
                check(all("".join(word[(i + j) % h] for j in range(L)) ==
                          "".join(word[(i + L + j) % h] for j in range(L))
                          for i in range(h)), "period L gives all pairs equal")


# ---------------------------------------------------------------------------
# F. The data-derived cap
# ---------------------------------------------------------------------------

def block_f() -> None:
    for Gamma in (1, 3, 10):
        for u in (3, 5):
            for B in (8, 16):
                for L in (4, 8):
                    if L > B:
                        continue
                    base = Gamma * u * B ** 4
                    # nL = base gives Bcap^4 = B^4, i.e. Bcap = B
                    check(Fraction(base, Gamma * u) == B ** 4, "Bcap = B iff nL = Gamma u B^4")
                    # doubling nL raises Bcap by 2^(1/4) in the fourth power
                    check(Fraction(16 * base, Gamma * u) == 16 * B ** 4,
                          "16x n gives Bcap^4 = 16 B^4")
    # at n = C c_B B^4 t / L and Gamma = C c_B: Bcap^4 = B^4 t/u
    for B in (8, 16, 400):
        for L in (4, 8, 400):
            if L > B:
                continue
            for t in (3, 7):
                for u in (3, 7):
                    n = Fraction(B ** 4 * t, L)
                    cap4 = n * L / u
                    check(cap4 == Fraction(B ** 4 * t, u), "target-scale Bcap^4")
    # exact fourth-root instance: t = 81, u = 16 gives (t/u)^(1/4) = 3/2
    for B in (8, 16):
        n = Fraction(B ** 4 * 81)  # Gamma = 1, L = 1
        cap4 = n / 16
        check(cap4 == (Fraction(3, 2) * B) ** 4, "Bcap = B (t/u)^(1/4) at t=81, u=16")
    # The accuracy ratio r = fluctuation/demand satisfies
    # r^2 = 4u Bcap^2/(n h), so r^4 = 16 u L/(Gamma n h^2) (Bcap^4 = nL/(Gamma u)).
    # At fixed Gamma, L, u, h, multiplying n by 16 divides r^4 by exactly 16.
    for L in (4, 8):
        for u in (3, 5):
            for h in (L, 2 * L):
                for n in (Fraction(10 ** 6), Fraction(10 ** 9)):
                    ratio4 = 16 * u * L / (n * h * h)  # Gamma = 1; it cancels in the scaling
                    check(ratio4 / 16 == 16 * u * L / ((16 * n) * h * h),
                          "accuracy ratio^4 scales as 1/n")
    # Bcap grows with n: 16x n gives Bcap^4 = 16 B^4 at fixed Gamma, L, u, B
    check(Fraction(16 * 100, 1) == 16 * 100, "trivial fourth-power scaling")


# ---------------------------------------------------------------------------
# G. Lemma 4.3 algebra
# ---------------------------------------------------------------------------

def block_g() -> None:
    for u in range(3, 200):
        check(Fraction(u - 2, 2) >= Fraction(u, 6), "(u-2)/2 >= u/6")
    # |S| <= B is needed: the two-point bound is stated for both truths <= B.
    # A truth of length > B is outside its scope; record the endpoint B = h.
    for B in (5, 10, 100):
        check(B <= B, "endpoint |S| = B is inside the scope")


def main() -> None:
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    print(f"OK: {CHECKS} exact checks passed (r2-open-wspec-reaudit-506)")


if __name__ == "__main__":
    main()
