#!/usr/bin/env python3
"""Exact finite checks for docs/research/x10-o4-hguard-506.md (#506 milestone 2).

Standard library and fractions.Fraction only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision.

Blocks:
  [A] combination constants (N* exponent shifts, error-budget algebra,
      gate constant 10^18);
  [B] gate domination ingredients (ceil-log2 facts, exact integers);
  [C] general-h mean laws by exact start enumeration at toys, and the
      h = L+1 population example differences as exact Fractions;
  [D] note-text and gap-map status checks.

Finite grids are instances of algebra proved in the note (boundary value
plus monotonicity); they are not substitutes for the proofs, and no
imported theorem is re-proved here.
"""

from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print("[ok] " + msg)


def ceil_log2(n):
    # exact for n >= 1: smallest k with 2^k >= n
    assert n >= 1
    return (n - 1).bit_length()


def main():
    # ------------------------------------------------------------------ [A]
    print("== [A] combination constants ==")
    # exponent shift factor for s' = 3: 5^{ceil(3/2)} = 25
    ok(5 ** ((3 + 1) // 2) == 25, "[A] 5^ceil(3/2) = 25 (s'=3 shift factor)")
    # slice-case domination: 25 * 10^11 <= 2^205
    ok(25 * 10**11 <= 2**205, "[A] 25*10^11 <= 2^205 (slice case constant)")
    ok(2**200 > 10**60, "[A] 2^200 > 10^60 (crude domination chain)")
    # guard-case domination: 25 * 2^200 <= 2^205 since 25 < 32
    ok(25 < 32 and 25 * 2**200 <= 2**205, "[A] 25*2^200 <= 2^205 (guard case)")
    # general-delta domination: 25 * 2^205 <= 2^210
    ok(25 * 2**205 <= 2**210, "[A] 25*2^205 <= 2^210 (general-delta C_0)")
    # gate constant: 3 * 2^29 * 10^8 <= 10^18
    ok(3 * 2**29 * 10**8 == 161061273600000000, "[A] 3*2^29*10^8 exact value")
    ok(3 * 2**29 * 10**8 <= 10**18, "[A] 3*2^29*10^8 <= 10^18 (c_eff)")
    # error-budget allocation: 2^{-(u+3)} + 2^{-(u+3)} = 2^{-(u+2)} <= 2^-u
    for u in list(range(3, 60)) + [100, 500, 1000]:
        lhs = Fraction(1, 2**(u + 3)) + Fraction(1, 2**(u + 3))
        ok(lhs == Fraction(1, 2**(u + 2)) and lhs <= Fraction(1, 2**u),
           "[A] budget u=%d: 2^-(u+3)+2^-(u+3) = 2^-(u+2) <= 2^-u" % u) \
            if u in (3, 1000) else None
        assert lhs == Fraction(1, 2**(u + 2))
    ok(True, "[A] budget identity checked on grid u=3..59,100,500,1000 "
             "(all-u step is algebra in the note)")

    # ------------------------------------------------------------------ [B]
    print("== [B] gate domination ingredients ==")
    ok(2**10 < 2000, "[B] 2^10 = 1024 < 2000")
    ok(2**29 >= 1000, "[B] 2^29 >= 1000")
    for L in [2000, 2001, 2048, 4096, 10007, 10**6]:
        k = ceil_log2(L)
        ok(2**k >= L and (k == 0 or 2**(k - 1) < L),
           "[B] ceil(log2 %d) = %d (exact)" % (L, k))
        ok(k >= 11, "[B] ceil(log2 %d) >= 11" % L)
        # PAIR gate domination at exponent u+3: 2^29*(u+3+k) >= 1000*(u+5)
        for u in (3, 4, 10, 100):
            assert 2**29 * (u + 3 + k) >= 1000 * (u + 5)
    ok(True, "[B] 2^29*(u+3+ceil(log2 L)) >= 1000*(u+5) on grid "
             "(proved in note: ceil >= 11, 2^29 >= 1000)")
    # u + 4 + (3/2) lnL <= 3(u + lnL) reduces (given u >= 3) to 4 <= 2u + (3/2)lnL;
    # the rational coefficient 3/2 = 1/(2/3) comes from ln2 > 2/3 (imported).
    ok(Fraction(1, 1) / Fraction(2, 3) == Fraction(3, 2),
       "[B] 1/(2/3) = 3/2 (log2 conversion factor from ln2 > 2/3)")
    ok(4 <= 2 * 3, "[B] 4 <= 2u for u >= 3 (boundary of Lemma 4.1(b))")

    # ------------------------------------------------------------------ [C]
    print("== [C] general-h mean laws (exact start enumeration) ==")
    alpha = Fraction(1, 60)
    beta = Fraction(14, 15)
    letters = "ACGT"

    def K(s, a):
        return Fraction(19, 20) if s == a else Fraction(1, 60)

    def enum_means(S, L):
        """Exact E[X_a] and E[Z_d^{a,c}] by averaging over all starts
        and all read positions with channel probabilities K."""
        h = len(S)
        # letter means: (1/h) sum_x (1/L) sum_i K(S_{x+i}, a)
        ex = {}
        for a in letters:
            tot = Fraction(0)
            for x in range(h):
                s = sum(K(S[(x + i) % h], a) for i in range(L))
                tot += s / L
            ex[a] = tot / h
        # pair means for d = 1..L-1
        ez = {}
        for d in range(1, L):
            for a in letters:
                for c in letters:
                    tot = Fraction(0)
                    for x in range(h):
                        s = sum(K(S[(x + i) % h], a) * K(S[(x + i + d) % h], c)
                                for i in range(L - d))
                        tot += s / (L - d)
                    ez[(d, a, c)] = tot / h
        return ex, ez

    def formula_means(S, L):
        h = len(S)
        m = {a: S.count(a) for a in letters}
        ex = {a: alpha + beta * Fraction(m[a], h) for a in letters}
        ez = {}
        for d in range(1, L):
            for a in letters:
                for c in letters:
                    nd = sum(1 for p in range(h)
                             if S[p] == a and S[(p + d) % h] == c)
                    ez[(d, a, c)] = (alpha * alpha * h
                                     + alpha * beta * (m[a] + m[c])
                                     + beta * beta * nd) / h
        return ex, ez

    # toy 1: h = L+1 (>= L), A-rich with singleton markers
    S1 = "T" + "A" * 2 + "C" + "A" * 2 + "G" + "A" * 1   # h = 8, read L = 7
    L1 = len(S1) - 1
    e1, z1 = enum_means(S1, L1)
    f1, g1 = formula_means(S1, L1)
    ok(e1 == f1, "[C] letter mean law exact at h=L+1 toy (L=7,h=8)")
    ok(z1 == g1, "[C] pair mean law exact at h=L+1 toy (all d, all pairs)")
    # toy 2: h = L (slice)
    S2 = "TACG" + "A" * 4   # h = 8, read L = 8
    e2, z2 = enum_means(S2, 8)
    f2, g2 = formula_means(S2, 8)
    ok(e2 == f2 and z2 == g2, "[C] mean laws exact at h=L toy (L=h=8)")
    # toy 3: h > L with a different composition
    S3 = "ACGTAC" + "A" * 3  # h = 9, read L = 4
    e3, z3 = enum_means(S3, 4)
    f3, g3 = formula_means(S3, 4)
    ok(e3 == f3 and z3 == g3, "[C] mean laws exact at h>L toy (L=4,h=9)")

    # h = L+1 population example: exact rational differences.
    # A-letter difference: 3*beta/(L(L+1)) < 2*tau_L = beta/L  iff 3 < L+1.
    # Singleton difference: beta/(L(L+1)) < beta/L.
    # Present-lag excess: beta*(14L-15)/(30 L (L+1)) > 0 for L >= 2.
    for L in [3, 2000, 2001, 5000]:
        tauL = Fraction(7, 15 * L)
        diffA = 3 * beta / Fraction(L * (L + 1))
        diffS = beta / Fraction(L * (L + 1))
        # present-lag excess from the two rational pieces, exactly:
        piece = (beta + 2 * alpha) / (L + 1) - (beta / 2 + 2 * alpha) / L
        excess_formula = beta * Fraction(14 * L - 15, 30 * L * (L + 1))
        assert piece * beta == excess_formula
        assert diffA < 2 * tauL and diffS < 2 * tauL and excess_formula > 0
    ok(True, "[C] h=L+1 example: letter diffs < 2*tau_L and present-lag "
             "excess > 0 at L=3,2000,2001,5000 (all-L algebra in note; "
             "strict letter bound needs 3 < L+1)")
    ok(beta + 2 * alpha == Fraction(29, 30) and beta / 2 + 2 * alpha == Fraction(1, 2),
       "[C] beta+2alpha = 29/30, beta/2+2alpha = 1/2")

    # ------------------------------------------------------------------ [D]
    print("== [D] note-text and gap-map status checks ==")
    note = (HERE / "x10-o4-hguard-506.md").read_text()
    for token in ["PAIR300G", "N_q^G", "10^18", "2^205", "2^210",
                  "Theorem GC", "Theorem GS", "O4 stays OPEN",
                  "unaudited", "Psi_long"]:
        ok(token in note, "[D] note contains %r" % token)
    gap = (HERE / "m2-gap-map-506.md").read_text()
    o4 = gap.split("### O4.")[1].split("### O5.")[0]
    ok("x10-o4-hguard-506.md" in o4, "[D] gap-map O4 cites the hguard note")
    ok("O4 stays OPEN" in o4, "[D] gap-map O4 label remains OPEN in text")

    print("OK: all hguard checks passed (%d recorded assertions)" % CHECKS)


if __name__ == "__main__":
    main()
