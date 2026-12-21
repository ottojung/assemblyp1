#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-adm-506.md (#506 milestone 2, O4/E22).

Standard library only; exact integers and fractions.Fraction; no randomness;
no floating point in any decision.

Blocks:
  [A] constants and exact arithmetic (spacings, Bernstein coefficients, the
      composition budget, the guard constants, the obstruction inequalities);
  [B] exact-count rounding and the mean formulas (literal read enumeration);
  [C] exhaustive small-scale reconstruction census (soundness for every word,
      completeness on H_adm) plus the semantic mutants;
  [D] real-scale instances at L = 2000/3999/4000/4005;
  [E] selector arithmetic and the exact obstruction at C = 2 x 10^15;
  [F] statement pins of the note with a semantic parser.

Flags: --mutations adds the semantic mutation report, --long widens the
exhaustive census, --quick skips the text pins.
"""

from __future__ import annotations

import argparse
import itertools
import re
import sys
from fractions import Fraction

# --------------------------------------------------------------------------
# harness: every check is counted, a block failure is fatal
# --------------------------------------------------------------------------

CHECKS = 0


class Reject(Exception):
    """A statement-level pin did not match."""


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def check_eq(got, want, msg):
    global CHECKS
    CHECKS += 1
    if got != want:
        raise AssertionError(f"{msg}: got {got!r}, want {want!r}")


ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)
DNA = "ACGT"
ORDER = {a: i for i, a in enumerate(DNA)}


# --------------------------------------------------------------------------
# word utilities (exact, from the definitions)
# --------------------------------------------------------------------------

def multiplicities(word, alphabet=DNA):
    return tuple(word.count(a) for a in alphabet)


def pair_counts(word, d):
    """(a,c) -> # positions p with word[p] = a, word[(p+d) % L] = c."""
    L = len(word)
    out = {}
    for p in range(L):
        key = (word[p], word[(p + d) % L])
        out[key] = out.get(key, 0) + 1
    return out


def rotation_class(word):
    """Lexicographically least rotation, as a canonical class representative."""
    L = len(word)
    return min(word[r:] + word[:r] for r in range(L))


def primitive(word):
    L = len(word)
    return all(word != (word[:p] * (L // p + 1))[:L] for p in range(1, L) if L % p == 0)


def cyclic_dist(p, x, L):
    d = (p - x) % L
    return min(d, L - d)


def in_hadm(word, D, alphabet=DNA):
    """Definition 4.1 of the decoder note, literally."""
    L = len(word)
    if not primitive(word):
        return False
    m = multiplicities(word, alphabet)
    for i, x in enumerate(alphabet):
        if m[i] != 1:
            continue
        p0 = word.index(x)
        for b in alphabet:  # m_b = 0 is allowed: b need not occur
            if all(cyclic_dist(p, p0, L) <= D
                   for p in range(L) if word[p] != b):
                return True
    return False


def singleton_counts(word, x):
    """For m_x = 1: N_d(x,y) and N_d(y,x) for every y != x and d, in O(L)."""
    L = len(word)
    p0 = word.index(x)
    out = {}
    for d in range(1, L):
        out[d] = (word[(p0 + d) % L], word[(p0 - d) % L])
    return out


# --------------------------------------------------------------------------
# the decoder of Definition 4.2 (and its semantic mutants)
# --------------------------------------------------------------------------

def adm_decode(word, D, alphabet=DNA, variant="base"):
    """Return the set of candidate classes (empty when ADM abstains)."""
    L = len(word)
    m = multiplicities(word, alphabet)
    if sum(m) != L:
        return set()
    anchors = [x for x in alphabet if m[alphabet.index(x)] == 1]
    candidates = set()
    for x in anchors:
        placed = {y: [] for y in alphabet if y != x}
        counts = singleton_counts(word, x)
        bad = False
        for y in placed:
            ys = []
            for d in range(1, D + 1):
                nx = counts[d][0]
                ny = counts[d][1]
                occ_x = 1 if nx == y else 0
                occ_y = 1 if ny == y else 0
                if L % 2 == 0 and d == L // 2:
                    # the two directions name the same position: add once
                    check_eq(occ_x, occ_y, "antipodal counts agree at m_x = 1")
                    if variant != "antipodal_drop":
                        ys += [d] * occ_x
                    if variant == "antipodal_twice":
                        ys += [d] * occ_y
                else:
                    ys += [d] * occ_x + [L - d] * occ_y
            placed[y] = ys
        if variant == "d_minus_1":
            for y in placed:
                placed[y] = [p for p in placed[y] if p % L != D % L]
        if variant != "no_distinct_check":
            for y in placed:
                if len(placed[y]) != len(set(placed[y])):
                    bad = True
        for y in placed:
            if len(placed[y]) > m[alphabet.index(y)]:
                bad = True
        if bad:
            continue
        U = [y for y in placed if len(placed[y]) < m[alphabet.index(y)]]
        if len(U) == 0:
            if 1 + sum(len(v) for v in placed.values()) != L:
                continue
            background = None
        elif len(U) == 1:
            if variant == "no_fill":
                continue
            background = U[0]
            if variant == "fill_majority":
                rest = [y for y in alphabet if y != x]
                background = max(rest, key=lambda y: (m[alphabet.index(y)], -ORDER[y]))
            elif variant == "fill_anchor":
                background = x
        else:
            continue
        g = ["?"] * L
        g[0] = x
        for y, positions in placed.items():
            for p in positions:
                g[p] = y
        if background is not None:
            for p in range(L):
                if g[p] == "?":
                    g[p] = background
        if "?" in g:
            continue
        candidates.add(rotation_class("".join(g)))
    return candidates


MUTANTS = ("antipodal_twice", "no_fill", "d_minus_1", "fill_majority",
           "fill_anchor")


# --------------------------------------------------------------------------
# [A] constants
# --------------------------------------------------------------------------

def block_constants():
    Ls = (2000, 2001, 3999, 4000, 4001, 8000)
    for L in Ls:
        tau_L = Fraction(7, 15 * L)
        tau_P = Fraction(98, 225 * L)
        check_eq(2 * tau_L, BETA / L, f"2 tau_L = beta/L at L={L}")
        check_eq(2 * tau_P, BETA * BETA / L, f"2 tau_P = beta^2/L at L={L}")
        check_eq(tau_L, Fraction(7, 15) / L, f"tau_L form at L={L}")
        check_eq(tau_P, Fraction(98, 225) / L, f"tau_P form at L={L}")

    # Bernstein coefficients (per read variance s/L, tolerance c/L)
    c_letter = Fraction(7, 15)
    s_letter = Fraction(1, 4)
    coef_letter = c_letter ** 2 / (2 * (s_letter + c_letter / 3))
    check_eq(coef_letter, Fraction(98, 365), "letter Bernstein coefficient")
    c_pair = Fraction(98, 225)
    s_pair = 1002
    coef_pair = c_pair ** 2 / (2 * (s_pair + c_pair / 3))
    check_eq(coef_pair, Fraction(2401, 25366800), "pair Bernstein coefficient")

    # union over all scanned statistics
    check(4 + 16 * 2000 < 2 ** 16, "4 + 16 D < 2^16")

    # pair exponent at v = 3 and slope against (7/10)(v+17)
    v = 3
    val = 10 ** 5 * coef_pair * (v + 2)
    check(val >= Fraction(7, 10) * (v + 17),
          f"pair exponent {val} >= (7/10){v + 17}")
    check(10 ** 5 * coef_pair > Fraction(7, 10), "pair slope > 7/10")
    check(10 ** 5 * coef_letter * (v + 2) >= Fraction(7, 10) * (v + 17),
          "letter exponent at v=3")
    check(10 ** 5 * coef_letter > Fraction(7, 10), "letter slope")

    # the N_q^G chain
    check(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "3*2^29*10^8 <= 10^18")
    check(2 ** 29 * 10 ** 8 <= 10 ** 18, "2^29*10^8 <= 10^18")

    # composition affordability
    check(125 * 2 ** 205 <= 2 ** 4148, "125*2^205 <= 2^4148")
    check(125 * 10 ** 18 <= 2 ** 4148, "125*10^18 <= 2^4148")
    check(125 * 2 ** 210 <= 2 ** 4148, "125*2^210 <= 2^4148")
    check(2 ** 4148 + 1 <= 2 ** 4149, "2^4148+1 <= 2^4149")
    check(4 * 10 ** 5 * 10 ** 8 <= 2 ** 4148, "4 G_= / c_= <= 2^4148")
    check(Fraction(4, 3) * 10 ** 9 * 52500 <= 2 ** 4148,
          "(4/3) G / c_B <= 2^4148")

    # design arithmetic
    check(24 * 2000 + 1 == 48001, "24 D + 1 = 48001")
    check(2 ** 4 == 16 and 8 <= 16, "s = 4, k+1 = 8 <= 16")
    check(5 ** 4 == 625 and 5 ** 3 == 125, "5^4 = 625, 5^3 = 125")

    # guard constants
    check(25 * 2 ** 200 <= 2 ** 205, "25*2^200 <= 2^205")
    check(25 * 2 ** 205 <= 2 ** 210, "25*2^205 <= 2^210")
    check(25 * 10 ** 13 <= 2 ** 205, "25*10^13 <= 2^205")
    check(2 ** 4148 >= 10 ** 8 * 4 * 2 ** 29,
          "2^4148/10^8 >= 4*2^29 (guard completeness)")
    check(2 ** 4148 >= 10 ** 8 * 4 * 10 ** 5,
          "2^4148/10^8 >= 4*10^5 (dispatch gate)")
    check(2 ** 200 > 10 ** 60, "2^200 > 10^60")
    check(10 ** 8 * 2 ** 29 <= 2 ** 57 + 2 ** 57, "10^8*2^29 <= 2^58")

    # u - t <= 5 and v - t <= 8 for every real t >= 3
    for num in range(12, 161):  # t = num/4 in [3, 40]
        t = Fraction(num, 4)
        ti = max(3, (t.numerator + t.denominator - 1) // t.denominator)
        u = ti + 4
        v = u + 3
        check(u - t <= 5, f"u-t <= 5 at t={t}")
        check(v - t <= 8, f"v-t <= 8 at t={t}")
        check(5 ** ((v - t) // 2 if (v - t) % 2 == 0 else (v - t + 1) // 2) <= 625,
              f"5^ceil((v-t)/2) <= 625 at t={t}")

    # the lag bound D(L)
    def D_of(L):
        return 1000 if L < 4000 else 2000
    check_eq(D_of(2000), 1000, "D(2000)")
    check_eq(D_of(3999), 1000, "D(3999)")
    check_eq(D_of(4000), 2000, "D(4000)")
    check_eq(D_of(4001), 2000, "D(4001)")
    for L in Ls:
        check(2 * D_of(L) <= L, f"D(L) <= L/2 at L={L}")
    check_eq(2 * D_of(2000), 2000, "D = L/2 at L=2000")
    check_eq(2 * D_of(4000), 4000, "D = L/2 at L=4000")

    # ---- the obstruction at the shared-verify constant (Proposition 5.1) ----
    C_shared = 2 * 10 ** 15
    check(2 ** 205 > 14 * 10 ** 12, "2^205 > 1.4e13")
    check(10 ** 18 > 14 * 10 ** 12, "10^18 > 1.4e13")
    check(125 * 2 ** 205 > C_shared, "125*2^205 > 2e15")
    check(125 * 10 ** 18 > C_shared, "125*10^18 > 2e15")
    check_eq((125 * 10 ** 18) // C_shared, 62500, "completeness gap 62500")
    check(625 * 10 ** 13 > C_shared, "625*10^13 > 2e15")
    check_eq(Fraction(625 * 10 ** 13, C_shared), Fraction(25, 8),
             "sharp-slice ratio 25/8")
    quotient = (125 * 2 ** 205) // C_shared
    check(quotient * C_shared <= 125 * 2 ** 205
          and (quotient + 1) * C_shared > 125 * 2 ** 205, "integer quotient")
    check(2 ** 205 > C_shared, "2^205 > 2e15")
    print(f"[A] 125*2^205 = {125 * 2 ** 205}")
    print(f"[A] 2 x 10^15 = {C_shared}; quotient = {quotient} "
          f"(> 2^161: {quotient > 2 ** 161})")
    print(f"[A] 2^205 // (1.4e13) = {2 ** 205 // (14 * 10 ** 12)}")


# --------------------------------------------------------------------------
# [B] exact-count rounding and the mean formulas
# --------------------------------------------------------------------------

def channel(a, y):
    return Fraction(19, 20) if a == y else Fraction(1, 60)


def block_exact_counts():
    # nearest-integer uniqueness below half the spacing
    for L in (4, 5, 7, 2000):
        tau_P = Fraction(98, 225 * L)
        for N in range(0, 21):
            for num in range(-99, 100):
                dev = tau_P * Fraction(num, 100)
                x = dev * L / (BETA * BETA)
                check(abs(x) < Fraction(1, 2), "deviation below half spacing")
                check(abs((N + x) - N) < Fraction(1, 2), "N is within 1/2")
                for M in (N - 1, N + 1):
                    check(abs((N + x) - M) > Fraction(1, 2),
                          "no other integer within 1/2")
            # exactly at the boundary
            x = tau_P * L / (BETA * BETA)
            check_eq(x, Fraction(1, 2), "boundary is exactly 1/2")
            # beyond the boundary uniqueness is lost
            x2 = tau_P * Fraction(101, 100) * L / (BETA * BETA)
            check(x2 > Fraction(1, 2), "beyond the boundary")
            check(any(abs((N + x2) - M) < Fraction(1, 2) for M in (N - 1, N + 1)),
                  "an adjacent integer is within 1/2 beyond the boundary")
    # the multiplicity spacing
    for L in (4, 7, 2000):
        tau_L = Fraction(7, 15 * L)
        check_eq(tau_L * L / BETA, Fraction(1, 2), "multiplicity boundary")

    # the mean formulas against a literal read enumeration (h = L)
    for L in (2, 3, 4):
        for S in ("AC", "AA", "ACG", "AAC", "ACGT"):
            if len(S) != L or not primitive(S):
                continue
            m = multiplicities(S)
            E_X = [Fraction(0)] * 4
            E_Z = {}
            for d in range(1, L):
                E_Z[d] = {(a, c): Fraction(0) for a in DNA for c in DNA}
            total = Fraction(0)
            for y in itertools.product(DNA, repeat=L):
                q = Fraction(0)
                for r in range(L):
                    term = Fraction(1)
                    for i in range(L):
                        term *= channel(S[(i + r) % L], y[i])
                    q += term
                q /= L
                total += q
                for i, a in enumerate(DNA):
                    E_X[i] += q * Fraction(y.count(a), L)
                for d in range(1, L):
                    for p in range(L - d):
                        E_Z[d][(y[p], y[p + d])] += q / (L - d)
            check_eq(total, 1, "read law sums to one")
            for i, a in enumerate(DNA):
                check_eq(E_X[i], ALPHA + BETA * m[i] / L, f"E[X_{a}] at L={L}")
            for d in range(1, L):
                for a in DNA:
                    for c in DNA:
                        N_d = pair_counts(S, d).get((a, c), 0)
                        mu = (ALPHA * ALPHA * L
                              + ALPHA * BETA * (m[DNA.index(a)] + m[DNA.index(c)])
                              + BETA * BETA * N_d) / L
                        check_eq(E_Z[d][(a, c)], mu, f"E[Z_{d}^{a}{c}] at L={L}")

    # structural identities of the cyclic counts on explicit words
    for L in (5, 8, 9, 12):
        for seed in range(6):
            word = "".join(DNA[(seed * 7 + i * 3) % 4] for i in range(L))
            m = multiplicities(word)
            for d in range(1, L):
                counts = pair_counts(word, d)
                for i, a in enumerate(DNA):
                    check_eq(sum(counts.get((a, c), 0) for c in DNA), m[i],
                             "row sum = multiplicity")
                for a in DNA:
                    for c in DNA:
                        check_eq(counts.get((a, c), 0),
                                 pair_counts(word, L - d).get((c, a), 0),
                                 "N_d(a,c) = N_{L-d}(c,a)")

    # N* >= 1: two distinct classes of C_506(L) are indistinguishable without
    # reads (A^{L-1}C and A^{L-1}G), and the L-spectrum fibre is a singleton
    for L in range(2, 7):
        fibre = {}
        for w in ("".join(x) for x in itertools.product(DNA, repeat=L)):
            if not primitive(w):
                continue
            spec = tuple(sorted(w[i:] + w[:i] for i in range(L)))
            fibre.setdefault(spec, set()).add(rotation_class(w))
        for marker in "CG":
            w = "A" * (L - 1) + marker
            check(primitive(w), f"A^(L-1){marker} primitive at L={L}")
            spec = tuple(sorted(w[i:] + w[:i] for i in range(L)))
            check_eq(fibre[spec], {rotation_class(w)},
                     f"singleton L-spectrum fibre at L={L}")
        check(rotation_class("A" * (L - 1) + "C")
              != rotation_class("A" * (L - 1) + "G"),
              f"distinct classes at L={L}")


# --------------------------------------------------------------------------
# [C] exhaustive reconstruction census and the semantic mutants
# --------------------------------------------------------------------------

def census_once(alphabet, L, D):
    """Decode every word of length L; return (checks, mutant_failures)."""
    words = ("".join(w) for w in itertools.product(alphabet, repeat=L))
    failures = {name: 0 for name in MUTANTS}
    witness = {}
    n = 0
    for S in words:
        n += 1
        truth = rotation_class(S)
        cls = adm_decode(S, D, alphabet)
        if cls:
            check_eq(len(cls), 1, "candidate set singleton by construction")
            check_eq(next(iter(cls)), truth, f"soundness at {S}, D={D}")
        if in_hadm(S, D, alphabet):
            check_eq(cls, {truth}, f"completeness at {S}, D={D}")
        for name in MUTANTS:
            mut = adm_decode(S, D, alphabet, variant=name)
            bad = False
            if mut:
                if len(mut) != 1 or next(iter(mut)) != truth:
                    bad = True
            elif in_hadm(S, D, alphabet):
                bad = True
            if bad:
                failures[name] += 1
                witness.setdefault(name, (S, D))
    return n, failures, witness


def block_census(long_mode, mutations):
    plan = [("AC", 12), ("ACGT", 6)]
    if long_mode:
        plan = [("AC", 14), ("ACGT", 8)]
    total = 0
    all_failures = {name: 0 for name in MUTANTS}
    witnesses = {}
    for alphabet, Lmax in plan:
        for L in range(2, Lmax + 1):
            for D in range(1, L // 2 + 1):
                n, failures, witness = census_once(alphabet, L, D)
                total += n
                for name, count in failures.items():
                    all_failures[name] += count
                    if name not in witnesses and name in witness:
                        witnesses[name] = (str(alphabet), witness[name])
                if L % 2 == 0 and D == L // 2:
                    # the L = 2D boundary is part of the plan
                    check_eq(2 * D, L, "L = 2D boundary included")
    check(total > 0, "census nonempty")
    if mutations:
        for name in MUTANTS:
            check(all_failures[name] > 0, f"mutant {name} is caught")
            print(f"[C] mutant {name}: caught at {witnesses[name]}")
    else:
        for name in MUTANTS:
            check(all_failures[name] > 0, f"mutant {name} is caught")
    print(f"[C] census words: {total}; mutant failures: "
          + ", ".join(f"{k}={v}" for k, v in all_failures.items()))


# --------------------------------------------------------------------------
# [D] real-scale instances
# --------------------------------------------------------------------------

def block_real_scale():
    # 1. the antipodal L = 2000 word of R-O4D-2
    L = 2000
    S = "T" + "A" * 999 + "C" + "A" * 999
    check_eq(len(S), L, "antipodal length")
    check(in_hadm(S, 1000), "antipodal word in H_adm(1000)")
    check_eq(adm_decode(S, 1000), {rotation_class(S)},
             "antipodal word decoded with the once rule")
    check_eq(adm_decode(S, 1000, variant="antipodal_twice"), set(),
             "antipodal word fails with the twice rule")

    # 2. the WIDE2 boundary word of R-O4D-1
    L = 4000
    T = ["A"] * L
    T[0], T[1500], T[3000] = "T", "C", "G"
    T = "".join(T)
    check(in_hadm(T, 2000), "boundary word in H_adm(2000)")
    check(not in_hadm(T, 1000), "boundary word not in H_adm(1000)")

    # 3. the strictness witness of Proposition 9.2
    L = 2000
    W = ["A"] * L
    W[0], W[500], W[900], W[1200] = "T", "C", "C", "G"
    W = "".join(W)
    check(in_hadm(W, 1000), "strictness witness in H_adm(1000)")
    check_eq(adm_decode(W, 1000), {rotation_class(W)},
             "strictness witness decoded")

    # 4. the far-marker exclusion of Proposition 9.3
    for L, D in ((3999, 1000), (4005, 2000)):
        F = ["A"] * L
        F[0], F[D + 1], F[D + 2] = "T", "C", "G"
        F = "".join(F)
        check(not in_hadm(F, D), f"far-marker word excluded at L={L}, D={D}")

    # 5. the m = 3 reflected triangle of Proposition 9.4 at L = 2000:
    #    all 16 ordered pair counts agree at every lag
    L = 2000
    P = {0, 151, 451}
    Q = {0, 300, 451}
    SP = "".join("T" if i in P else "A" for i in range(L))
    SQ = "".join("T" if i in Q else "A" for i in range(L))

    def full_matrix(word, d):
        # O(L) per lag: the small letter row directly, the large one by
        # column sums (exactly one large letter for these two-letter words)
        letters = sorted(set(word))
        mat = {}
        for a in letters:
            pos = [p for p in range(L) if word[p] == a]
            if len(pos) <= L // 2:
                row = {}
                for p in pos:
                    c = word[(p + d) % L]
                    row[c] = row.get(c, 0) + 1
                mat[a] = row
        big = [a for a in letters if a not in mat]
        check_eq(len(big), 1, "exactly one large letter")
        a = big[0]
        row = {}
        for c in letters:
            row[c] = word.count(c) - sum(mat[b].get(c, 0) for b in mat)
        mat[a] = row
        return {(a, c): mat[a].get(c, 0) for a in letters for c in letters}

    for d in range(1, L):
        mp = full_matrix(SP, d)
        mq = full_matrix(SQ, d)
        check_eq(sum(mp.values()), L, "the 16 counts sum to L")
        for a in DNA:
            for c in DNA:
                check_eq(mp.get((a, c), 0), mq.get((a, c), 0),
                         f"pair {a}{c} at d={d}")
    check(SP != SQ, "the two T-sets differ")
    check(rotation_class(SP) != rotation_class(SQ),
          "the two rotation classes differ")


# --------------------------------------------------------------------------
# [E] selector arithmetic
# --------------------------------------------------------------------------

def block_selector():
    k = 7
    s = 4
    check(2 ** s >= k + 1, "2^s >= k+1")
    for num in range(12, 161):
        t = Fraction(num, 4)
        ti = max(3, -((-t.numerator) // t.denominator))
        u = ti + s
        check(Fraction(k + 1, 2 ** u) <= Fraction(1, 2) ** t if t.denominator == 1
              else u >= t + s, f"budget at t={t}")
        check(u - t <= 5, f"u-t <= 5 at t={t}")
    # the affordability chain as integers
    check(125 * 2 ** 205 <= 2 ** 4148, "affordable")
    check(125 * 10 ** 18 <= 2 ** 4148, "affordable")
    check(2 ** 4149 == 2 ** 4148 + 2 ** 4148, "final constant")
    # the obstruction
    C_shared = 2 * 10 ** 15
    check(125 * 2 ** 205 > C_shared, "obstructed at 2e15")
    check(Fraction(625 * 10 ** 13, C_shared) == Fraction(25, 8), "ratio 25/8")


# --------------------------------------------------------------------------
# [F] statement pins
# --------------------------------------------------------------------------

NOTE = "x10-o4-adm-506.md"


def parse_note(text):
    """Extract the semantic statements; raise Reject on any mismatch."""
    values = {}
    m = re.search(r"`D = D\(L\) = (\d+)` for `(\d+) <= L < (\d+)` and `(\d+)`\s*for `L >= (\d+)`", text)
    if not m:
        raise Reject("D formula not found")
    values["D"] = tuple(int(x) for x in m.groups())
    m = re.search(r"k = \|F\| = (\d+) at L >= 2000,  s = (\d+) \(2\^s >= k\+1\),  u = ti \+ (\d+)\.", text)
    if not m:
        raise Reject("family line not found")
    values["family"] = tuple(int(x) for x in m.groups())
    return values


# every occurrence of each token must have the pinned value, and the number
# of occurrences is pinned too, so a mutation anywhere is caught
TOKEN_PINS = (
    ("C0_205", r"(2\^205)(?!\d)", "2^205", 33),
    ("C0_210", r"(2\^210)(?!\d)", "2^210", 6),
    ("10^13", r"(10\^13)(?!\d)", "10^13", 33),
    ("10^18", r"(10\^18)(?!\d)", "10^18", 18),
    ("48001", r"(48001)(?!\d)", "48001", 5),
    ("2^4148", r"(2\^4148)(?!\d)", "2^4148", 28),
    ("2^4149", r"(2\^4149)(?!\d)", "2^4149", 10),
    ("k=7", r"`k = (7)`", "7", 3),
    ("s=4", r"`s = (4)`", "4", 3),
    ("tag", r"tag[ -]`(21)`", "21", 10),
    ("25/8", r"(25/8)", "25/8", 4),
    ("6.25e15", r"(6\.25) x 10\^15", "6.25", 3),
    ("2e15", r"(2) x 10\^15", "2", 20),
    ("1.4e13", r"(1\.4) x 10\^13", "1.4", 9),
    ("625", r"(625)(?!\d)", "625", 9),
    ("NqG", r"`(N_q\^G = 2\^29 L\(u\+3\+b\))", "N_q^G = 2^29 L(u+3+b)", 1),
    ("cq", r"`(c_q = 10\^18)`", "c_q = 10^18", 1),
    ("C0eq", r"`(C_0 = 2\^205)`", "C_0 = 2^205", 4),
    ("Ceq", r"`(C = 2\^4149)`", "C = 2^4149", 6),
    ("C0comp", r"`(C_0\^comp = 2\^4148)`", "C_0^comp = 2^4148", 3),
    ("work", r"`(48001 nL)`", "48001 nL", 1),
)


def pin_tokens(text):
    for name, pattern, expected, count in TOKEN_PINS:
        found = [m.group(1) for m in re.finditer(pattern, text)]
        check_eq(len(found), count, f"pin {name}: occurrence count")
        for value in found:
            check_eq(value, expected, f"pin {name}: value")


def block_pins(text):
    values = parse_note(text)
    check_eq(values["D"], (1000, 2000, 4000, 2000, 4000), "D pin")
    check_eq(values["family"], (7, 4, 4), "family pin k, s, u")
    pin_tokens(text)

    # semantic mutations: each must be rejected
    mutations = [
        ("D cutoff", "`D = D(L) = 1000` for `2000 <= L < 4000`",
         "`D = D(L) = 1000` for `2000 <= L < 4001`"),
        ("D value", "`D = D(L) = 1000`", "`D = D(L) = 1001`"),
        ("N_q^G", "`N_q^G = 2^29 L(u+3+b)", "`N_q^G = 2^29 L(u+2+b)"),
        ("C_0", "`C_0 = 2^205`", "`C_0 = 2^206`"),
        ("tag", "tag `21`", "tag `22`"),
        ("k", "`k = 7`", "`k = 8`"),
        ("s", "`s = 4`", "`s = 5`"),
        ("C", "`C = 2^4149`", "`C = 2^4150`"),
        ("C_0^comp", "`C_0^comp = 2^4148`", "`C_0^comp = 2^4147`"),
        ("work", "`48001 nL`", "`48000 nL`"),
        ("obstruction", "125 * 2^205 > 2 x 10^15", "125 * 2^205 > 2 x 10^16"),
        ("ratio", "`25/8`", "`5/8`"),
        ("gate", "`10^13`", "`10^12`"),
        ("sharp", "6.25 x 10^15", "6.25 x 10^14"),
        ("envelope", "1.4 x 10^13", "1.5 x 10^13"),
        ("five-to-the-four", "`5^4 = 625`", "`5^4 = 624`"),
    ]
    caught = 0
    for name, old, new in mutations:
        if old not in text:
            raise Reject(f"mutation site absent: {name}")
        mutated = text.replace(old, new, 1)
        check(mutated != text, f"mutation {name} non-vacuous")
        try:
            parsed = parse_note(mutated)
            check_eq(parsed["D"], (1000, 2000, 4000, 2000, 4000), "D pin")
            check_eq(parsed["family"], (7, 4, 4), "family pin")
            pin_tokens(mutated)
        except (Reject, AssertionError):
            caught += 1
            continue
        raise AssertionError(f"mutation {name} survived the pins")
    check_eq(caught, len(mutations), "every statement mutation is caught")
    print(f"[F] statement mutations caught: {caught}/{len(mutations)}")


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutations", action="store_true")
    ap.add_argument("--long", action="store_true")
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args(argv)

    block_constants()
    block_exact_counts()
    block_census(args.long, args.mutations)
    block_real_scale()
    block_selector()
    if not args.quick:
        from pathlib import Path
        here = Path(__file__).resolve().parent
        text = (here / NOTE).read_text(encoding="utf-8")
        block_pins(text)
        # the total is pinned per mode (the pin itself is the last check)
        PINNED = {(False, False): 255018, (True, False): 1895576,
                  (False, True): 255018, (True, True): 1895576}
        check_eq(CHECKS + 1, PINNED[(args.long, args.mutations)],
                 "pinned total")

    print(f"OK: {CHECKS} exact checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
