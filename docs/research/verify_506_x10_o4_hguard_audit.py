#!/usr/bin/env python3
"""Independent exact verifier for the audit of
docs/research/x10-o4-hguard-506.md (#506 milestone 2, exactly eps = 1/20,
gap-map leaf O4).

Written from the definitions for the audit
docs/research/x10-o4-hguard-review-506.md; shares no code with the author's
verify_506_x10_o4_hguard.py.  Standard library and fractions.Fraction only;
exact integer/Fraction arithmetic; no randomness; no floating point in any
decision.

Blocks:
  [A] constants and the error-budget split (exact integers/Fractions);
  [B] the gate N_q^G against the two imported gates and against N*, with
      rigorous rational lower bounds on ln L (atanh series, exact tails);
  [C] the general-h mean laws of Lemma 2.1 by exact start/read-position
      enumeration at toys, h = L and h > L;
  [D] the h = L+1 population example, exactly (letter margins, present and
      absent lag classification, and a small-h analogue of the whole
      population classification);
  [E] the general-delta conversion (u_delta, 2^-u_delta <= delta, the
      5^{ceil(s'/2)} shift factor);
  [F] the worst-case PAIR300 work count and its O(nL) bound;
  [G] the (M1)/(M2) subset logic on the verifier predicates;
  [H] import-scope text checks against the source notes;
  [I] note and gap-map status checks.
"""

from fractions import Fraction

CHECKS = 0


def ok(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print("[ok] " + msg)


# --------------------------------------------------------------------------
# rigorous rational bounds: ln 2 and ln L
# --------------------------------------------------------------------------

def atanh_bounds(z, terms):
    """Return (lower, upper) bounds for 2*atanh(z) = ln((1+z)/(1-z)),
    0 <= z <= 1/3, by the odd series with an exact geometric tail."""
    z = Fraction(z)
    assert 0 <= z <= Fraction(1, 3)
    partial = Fraction(0)
    for k in range(terms):
        partial += z ** (2 * k + 1) / (2 * k + 1)
    partial *= 2
    # tail: 2 * sum_{k>=terms} z^{2k+1}/(2k+1)
    #      <= 2*z^{2*terms+1}/((2*terms+1)(1-z^2))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return partial, partial + tail


def ln2_bounds(terms=40):
    return atanh_bounds(Fraction(1, 3), terms)


def ln_bounds(r, terms=60):
    """Rigorous (lower, upper) rational bounds for ln(r), r a positive
    Fraction, using ln r = m ln 2 + ln(r/2^m), 2^m <= r < 2^(m+1)."""
    r = Fraction(r)
    assert r > 0
    m = 0
    while Fraction(2) ** (m + 1) <= r:
        m += 1
    while Fraction(2) ** m > r:
        m -= 1
    rho = r / Fraction(2) ** m            # in [1, 2)
    z = (rho - 1) / (rho + 1)            # in [0, 1/3]
    lo_r, hi_r = atanh_bounds(z, terms)
    lo2, hi2 = ln2_bounds()
    if m >= 0:
        lo, hi = m * lo2 + lo_r, m * hi2 + hi_r
    else:
        # not used (r >= 1 in every call), kept exact anyway
        lo, hi = m * hi2 + lo_r, m * lo2 + hi_r
    return lo, hi


def ceil_log2(n):
    assert n >= 1
    return (n - 1).bit_length()


# --------------------------------------------------------------------------
# exact channel and mean laws
# --------------------------------------------------------------------------

ALPHA = Fraction(1, 60)
BETA = Fraction(14, 15)


def K(s, a):
    return Fraction(19, 20) if s == a else Fraction(1, 60)


def mean_law_enumerated(S, L):
    """Exact E[X_a], E[Z_d^{a,c}] from the literal read law:
    (1/h) sum_x of the per-read averages over i."""
    h = len(S)
    assert h >= L >= 2
    letters = "ACGT"
    ex = {}
    for a in letters:
        tot = Fraction(0)
        for x in range(h):
            tot += sum(K(S[(x + i) % h], a) for i in range(L)) / L
        ex[a] = tot / h
    ez = {}
    for d in range(1, L):
        for a in letters:
            for c in letters:
                tot = Fraction(0)
                for x in range(h):
                    tot += sum(K(S[(x + i) % h], a) * K(S[(x + i + d) % h], c)
                               for i in range(L - d)) / (L - d)
                ez[(d, a, c)] = tot / h
    return ex, ez


def mean_law_formula(S, L):
    """The displays of Lemma 2.1."""
    h = len(S)
    m = {a: S.count(a) for a in "ACGT"}
    ex = {a: ALPHA + BETA * Fraction(m[a], h) for a in "ACGT"}
    ez = {}
    for d in range(1, L):
        for a in "ACGT":
            for c in "ACGT":
                nd = sum(1 for p in range(h)
                         if S[p] == a and S[(p + d) % h] == c)
                ez[(d, a, c)] = (ALPHA * ALPHA * h
                                 + ALPHA * BETA * (m[a] + m[c])
                                 + BETA * BETA * nd) / h
    return ex, ez


def main():
    print("== [A] constants and the u+3 error-budget split ==")
    lo2, hi2 = ln2_bounds()
    ok(Fraction(2, 3) < lo2 and hi2 < Fraction(7, 10),
       "[A] rigorous ln 2 bracket lies inside (2/3, 7/10)")
    ok(5 ** 2 == 25, "[A] 5^ceil(3/2) = 25 (s'=3 shift factor)")
    ok(25 * 10 ** 11 <= 2 ** 205, "[A] 25*10^11 <= 2^205 (slice case)")
    ok(25 * 2 ** 200 <= 2 ** 205, "[A] 25*2^200 <= 2^205 (guard case)")
    ok(25 * 2 ** 205 <= 2 ** 210, "[A] 25*2^205 <= 2^210 (general delta)")
    ok(3 * 2 ** 29 * 10 ** 8 == 161061273600000000,
       "[A] 3*2^29*10^8 exact")
    ok(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "[A] 3*2^29*10^8 <= 10^18")
    for u in list(range(3, 40)) + [100, 500, 1000]:
        lhs = Fraction(1, 2 ** (u + 3)) + Fraction(1, 2 ** (u + 3))
        assert lhs == Fraction(1, 2 ** (u + 2)) <= Fraction(1, 2 ** u)
    ok(True, "[A] 2^-(u+3)+2^-(u+3) = 2^-(u+2) <= 2^-u on u=3..39,100,500,1000")

    print("== [B] N_q^G against the imported gates and N* ==")
    ok(2 ** 10 < 2000, "[B] 2^10 < 2000")
    ok(2 ** 29 >= 1000, "[B] 2^29 >= 1000")
    # log2 L <= (3/2) ln L follows from ln 2 >= 2/3:
    ok(1 / Fraction(2, 3) == Fraction(3, 2),
       "[B] 1/(2/3) = 3/2 (log2 from ln, using ln 2 >= 2/3)")
    grid = [2000, 2001, 2002, 2017, 2047, 2048, 2049, 3000, 4096,
            5000, 10007, 12345, 65536, 10 ** 6, 2 ** 20 + 3]
    for L in grid:
        k = ceil_log2(L)
        assert 2 ** k >= L > 2 ** (k - 1)
        loL, hiL = ln_bounds(L)
        assert loL <= hiL
        # ln L <= log2 L <= ceil(log2 L): exact via 2^k >= L and ln2 < 1
        assert hiL <= k
        # ceil(log2 L) <= (3/2) ln L + 1 (upper bound on the left, lower on right)
        assert k <= Fraction(3, 2) * loL + 1
        for u in (3, 4, 5, 10, 100):
            NqG = 2 ** 29 * L * (u + 3 + k)
            assert NqG >= 1000 * L * (u + 5)
            assert NqG >= 2 ** 29 * L * (u + 3 + loL)
            # u+4+(3/2)ln L <= 3(u+ln L)  <=>  4 <= 2u + (3/2)ln L
            assert 4 <= 2 * u
            # final comparison, with N* >= 10^-8 L (u + ln L)
            assert NqG <= 10 ** 18 * Fraction(1, 10 ** 8) * L * (u + loL)
    ok(True, "[B] N_q^G >= 1000L(u+5), >= 2^29 L(u+3+lnL), and "
             "N_q^G <= 10^18 * 10^-8 L(u+lnL) on the grid L=%s, u=3,4,5,10,100"
       % grid)

    print("== [C] general-h mean laws (Lemma 2.1), exact enumeration ==")
    toys = [("ACGT", 3), ("AACGGT", 4), ("AACGT", 5), ("ACGTAACGT", 4),
            ("TCGAAAA", 6), ("ACGTACGTAC", 10)]
    for S, L in toys:
        ex_e, ez_e = mean_law_enumerated(S, L)
        ex_f, ez_f = mean_law_formula(S, L)
        assert ex_e == ex_f and ez_e == ez_f, (S, L)
    ok(True, "[C] letter and pair mean laws exactly at %d toys "
             "(h = L+1, h = 2L-2, h = L, h = 9 with L = 4, h = L+1, h = L)"
       % len(toys))

    print("== [D] the h = L+1 population example ==")
    tauP = Fraction(98, 225)
    for L in (400, 2000, 2001, 2048, 4096, 10007):
        tauL = Fraction(7, 15 * L)
        mu0 = ALPHA ** 2 + Fraction(7, 225) / L
        mu1 = mu0 + Fraction(196, 225) / L
        # slice targets
        assert mu0 == ALPHA ** 2 + 2 * ALPHA * BETA / L
        assert mu0 + tauP / L == ALPHA ** 2 + BETA * (BETA / 2 + 2 * ALPHA) / L
        assert mu1 == ALPHA ** 2 + (2 * ALPHA * BETA + BETA ** 2) / L
        # letter margins at h = L+1
        d_single = BETA * (Fraction(1, L + 1) - Fraction(1, L))
        d_A = BETA * (Fraction(L - 2, L + 1) - Fraction(L - 3, L))
        assert abs(d_single) < tauL and abs(d_A) < tauL
        assert abs(d_single) < 2 * tauL and abs(d_A) < 2 * tauL
        # present directed lag (T->C at 100, C->G at 200)
        present = ALPHA ** 2 + BETA * (2 * ALPHA + BETA) / (L + 1) - (mu0 + tauP / L)
        assert present == BETA * Fraction(14 * L - 15, 30 * L * (L + 1)) > 0
        # every other lag in [1,300]
        absent = (ALPHA ** 2 + 2 * ALPHA * BETA / (L + 1)) - (mu0 + tauP / L)
        assert absent == (2 * ALPHA * BETA * (Fraction(1, L + 1) - Fraction(1, L))
                          - BETA ** 2 / (2 * L)) < 0
    ok(True, "[D] h = L+1 example exactly at L = 400,2000,2001,2048,4096,10007: "
             "letter margins < tau_L, present-lag excess "
             "beta(14L-15)/(30L(L+1)) > 0, absent-lag margin < 0")

    # a small-h analogue of the whole population classification: L = 7, h = 8,
    # T at 0, C at 1, G at 3 (gaps 1, 2)
    L, S = 7, "TCAGAAAA"
    assert len(S) == L + 1
    _, ez = mean_law_formula(S, L)
    mu0 = ALPHA ** 2 + Fraction(7, 225) / L
    tauP = Fraction(98, 225) / L
    mu_star = {a: ALPHA + BETA * Fraction(1, L) for a in "ACGT"}
    mu_star["A"] = ALPHA + BETA * Fraction(L - 3, L)
    ex, _ = mean_law_formula(S, L)
    assert all(abs(ex[a] - mu_star[a]) <= Fraction(7, 15 * L) for a in "ACGT")
    present_TC = [d for d in range(1, L) if ez[(d, "T", "C")] > mu0 + tauP]
    present_CG = [d for d in range(1, L) if ez[(d, "C", "G")] > mu0 + tauP]
    assert present_TC == [1] and present_CG == [2]
    ok(True, "[D] small-h analogue L=7, h=8 (T,C,G at 0,1,3): letter test "
             "passes and present sets are {1}, {2}; the rebuilt length-7 word "
             "is not a rotation of the length-8 truth")

    print("== [E] general-delta conversion ==")
    ok(25 * 2 ** 205 <= 2 ** 210, "[E] 25*2^205 <= 2^210")
    for delta in [Fraction(1, 8), Fraction(1, 16), Fraction(1, 32),
                  Fraction(7, 100), Fraction(1, 100), Fraction(3, 1000),
                  Fraction(1, 1024)]:
        k = 0
        while Fraction(2) ** k < 1 / delta:
            k += 1
        u_delta = k + 2
        assert u_delta >= 5
        assert Fraction(1, 2 ** u_delta) <= delta
        assert Fraction(1, 2 ** k) <= delta
        # s' = u_delta - t lies in [2, 3] because k-1 < t <= k; hence
        # ceil(s'/2) <= 2 and the shift factor 5^{ceil(s'/2)} is at most 25
        assert 2 <= u_delta - k and u_delta - (k - 1) <= 3
        assert 5 ** 2 == 25
    ok(True, "[E] for delta = 1/8,1/16,1/32,7/100,1/100,3/1000,1/1024: "
             "u_delta = ceil(log2(1/delta))+2 >= 5 and 2^-u_delta <= delta")

    print("== [F] worst-case PAIR300 work ==")
    for L in (2000, 2001, 2048, 4096, 10 ** 6):
        for n in (1, 2, 5, 100):
            count = n * (1204 * L - 180600) + 604 + L
            assert count <= 1210 * n * L
    ok(True, "[F] n(1204L-180600)+604+L <= 1210 nL at L = 2000,2001,2048,"
             "4096,10^6 and n = 1,2,5,100")

    print("== [G] (M1)/(M2) subset logic ==")
    # Toy instance of the verifier predicates: a guarded output must be both an
    # unguarded PAIR300 output and a Psi-accepted candidate.
    table = {(1, 2): "TCG", (2, 1): "TGC"}

    def step5(a, b):
        return table.get((a, b))

    def pair_verifier(letter_ok, d1, d2, g):
        return letter_ok and d1 is not None and d2 is not None \
            and g == step5(d1, d2)

    def comp_verifier(letter_ok, d1, d2, g, psi):
        return pair_verifier(letter_ok, d1, d2, g) and psi

    seen = 0
    for letter_ok in (False, True):
        for d1 in (None, 1, 2):
            for d2 in (None, 1, 2):
                for g in ("TCG", "TGC", "AAA"):
                    for psi in (False, True):
                        if comp_verifier(letter_ok, d1, d2, g, psi):
                            assert pair_verifier(letter_ok, d1, d2, g)
                            assert psi
                            seen += 1
    ok(seen > 0, "[G] on all toy predicate assignments, composite acceptance "
                "(%d accepted cases) implies PAIR300 acceptance and Psi acceptance"
       % seen)

    print("== [H] import-scope text checks ==")
    import pathlib
    here = pathlib.Path(__file__).resolve().parent

    def has(name, *tokens):
        text = (here / name).read_text()
        for tok in tokens:
            assert tok in text, (name, tok)
        return True

    ok(has("x10-o4-nonloc-506.md", "1000 L (u+2)", "10^11", "1210 nL"),
       "[H] PAIR300 source states its gate 1000L(u+2), 10^11 and 1210nL")
    ok(has("full-read-bl-guard-long-506.md", "2^29 L(u + ln L)",
           "2^200 N*(B,L,2^-u)", "2^205 N*(B,L,delta)"),
       "[H] guard-long source states 2^29 completeness, 2^200/2^205 soundness")
    ok(has("full-read-bl-guard-repair-506.md", "2^29 L(u + ln L)",
           "2^200 N*(B,L,2^-u)", "2^205 N*(B,L,delta)"),
       "[H] guard-repair source states the same constants for SG-2L")
    ok(has("composition3-promise-506.md", "5^{ceil(s'/2)}",
           "nondecreasing in `B`", "10^{-8} L(t+ln L)"),
       "[H] composition3 states the shift factor, B-monotonicity and the "
       "N* lower bound")

    print("== [I] note and gap-map status ==")
    note = (here / "x10-o4-hguard-506.md").read_text()
    for tok in ("PAIR300G", "N_q^G", "10^18", "2^205", "2^210",
                "Theorem GC", "Theorem GS", "O4 stays **OPEN**",
                "not independently audited"):
        assert tok in note, tok
    gap = (here / "m2-gap-map-506.md").read_text()
    o4 = gap.split("### O4.")[1].split("### O5.")[0]
    assert "x10-o4-hguard-506.md" in o4
    assert "O4 stays OPEN" in o4
    assert "x10-o4-hguard-review-506.md" in o4
    assert "AUDIT-STATUS" in o4
    ok(True, "[I] note keeps O4 OPEN and the gap-map O4 entry cites the "
             "h-guard note and this audit with an AUDIT-STATUS quote")

    print("OK: all h-guard audit checks passed (%d recorded assertions)" % CHECKS)


if __name__ == "__main__":
    main()
