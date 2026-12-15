#!/usr/bin/env python3
"""Exact checker for docs/research/x10-anchor-su-audit-506.md (#506 milestone 2).

Standard library and fractions.Fraction only.  Every decision is exact
rational/integer arithmetic; logarithms are bounded by rational series with an
explicit remainder bound.  No randomness, no floating point in any decision
(floats are printed only for readability, after the exact value).

Blocks
  [A] channel constants, the two position-count Bernstein exponents
  [B] Theorem 2.1: literal-law toys, the dependence counterexample, the
      start-conditioned variance identity
  [C] shift profile R = sum_{d != 0} r_d, located mass <= r_d, votes in spans
  [D] route (4): exact conditional corruption maxima and P[C] at L = 17..20
  [E] the S_U closure against the anchor-off use (n, threshold, budget)
  [F] text checks of the repaired note and gap-map entry
"""

from fractions import Fraction as F
import itertools

ALPHA = "ACGT"
K_DIAG = F(19, 20)
K_OFF = F(1, 60)
CHECKS = 0


def ok(cond, label):
    global CHECKS
    if not cond:
        raise SystemExit("FAIL: " + label)
    CHECKS += 1


def K(a, b):
    return K_DIAG if a == b else K_OFF


def match_prob(e, w):
    """prod_s K(e[s], w[s]): the probability that a read window equal to e
    is produced from the truth window w."""
    p = F(1)
    for a, b in zip(e, w):
        p *= K(a, b)
    return p


def windows(S, k):
    L = len(S)
    return ["".join(S[(i + t) % L] for t in range(k)) for i in range(L)]


def mean_S(S, w):
    """Exact sum_e K(e, w) over the L cyclic windows e of S (per-read mean
    position count of w)."""
    return sum((match_prob(e, w) for e in windows(S, len(w))), F(0))


def no_partial_period(w):
    n = len(w)
    return not any(all(w[s] == w[s + h] for s in range(n - h)) for h in range(1, n))


# ---------------------------------------------------------------- log bounds
def atanh_bounds(x, terms=40):
    """Rational lower/upper bounds of atanh(x), |x| < 1."""
    s = sum((x ** (2 * m + 1) / (2 * m + 1) for m in range(terms)), F(0))
    rem = abs(x) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    if x >= 0:
        return s, s + rem
    t = -x
    sp = sum((t ** (2 * m + 1) / (2 * m + 1) for m in range(terms)), F(0))
    rp = t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return -(sp + rp), -sp


def ln_bounds(z):
    """Rational lower/upper bounds of ln(z), z > 0."""
    lo, hi = atanh_bounds((z - 1) / (z + 1))
    return 2 * lo, 2 * hi


def ln2_bounds():
    N = 80
    s = sum((F(1, k * 2 ** k) for k in range(1, N + 1)), F(0))
    return s, s + F(1, (N + 1) * 2 ** N)


# ---------------------------------------------------------------- [A]
def bernstein_exponent(L, mu):
    M = F(L, 16)
    delta = mu - F(1, 4)
    return (4 * L * delta * delta / 2) / (mu + M * delta / 3), delta, M


def truncation_ok(value, dec):
    """dec is a correct truncation of value: value - dec in [0, 10^-len)."""
    a, b = dec.split(".")
    q = F(int(a + b), 10 ** len(b))
    return 0 <= value - q < F(1, 10 ** len(b))


def block_A():
    q16 = K_DIAG ** 16
    ok(q16 == F(288441413567621167681, 655360000000000000000), "q16 exact")
    ln2_lo, ln2_hi = ln2_bounds()
    ok(ln2_lo < ln2_hi < F(7, 10), "ln 2 < 7/10 with rational bounds")

    SU = ["A"] * 2000
    SU[0], SU[100], SU[300] = "T", "C", "G"
    SU = "".join(SU)
    S6 = "A" * 300 + "C" + "G" + "A" * 298
    mu_SU = mean_S(SU, "CG" + "A" * 14)
    mu_6 = mean_S(S6, "C" + "A" * 15)
    ok(mu_SU == F(103408286333690108081, 368640000000000000000), "mu_SU exact")
    ok(mu_6 == F(1248931555845572395241, 276480000000000000000), "mu_600 exact")

    E_SU, d_SU, M_SU = bernstein_exponent(2000, mu_SU)
    E_6, d_6, M_6 = bernstein_exponent(600, mu_6)
    ok(d_SU == mu_SU - F(1, 4) and d_SU > 0, "S_U delta > 0")
    ok(d_6 > 0, "L=600 delta > 0")
    ok(M_SU == 125 and M_6 == F(75, 2), "range bounds L/16")
    ok(E_SU == F(126523945444679653481086563109461502561,
                 52723527189882895391784960000000000000), "S_U exponent exact")
    ok(E_6 == F(1391955307306750190703710295103601919448081,
               3685611111302068378157606400000000000000), "L=600 exponent exact")
    ok(truncation_ok(E_SU, "2.399762538"), "S_U exponent decimal truncation")
    ok(truncation_ok(E_6, "377.6728648"), "L=600 exponent decimal truncation")
    ok(E_SU >= F(7, 10) and E_6 >= F(7, 10), "both exponents >= 7/10")
    ok(E_SU >= ln2_hi and E_6 >= ln2_hi, "both exponents >= ln 2 (upper bound)")
    # the truth window: n D(1/4||q16) >= (u+2) ln 2 via D >= 7/100 at n >= 40000
    D_lo = (ln_bounds(1 / (4 * q16))[0] / 4
            + 3 * ln_bounds(3 / (4 * (1 - q16)))[0] / 4)
    ok(D_lo >= F(7, 100), "D(1/4||q16) >= 7/100")
    ok(F(4 * 2000 * 5) * F(7, 100) >= ln2_hi, "truth-window exponent at u=3")
    print("[A] q16, ln2 bounds, exact means and both Bernstein exponents: ok")


# ---------------------------------------------------------------- [B]
def read_law(S):
    """Literal read law of one read: mixture over the uniform start."""
    L = len(S)
    dist = {}
    for x in range(L):
        per = []
        for u in range(L):
            t = S[(x + u) % L]
            d = {t: K_DIAG}
            for a in ALPHA:
                if a != t:
                    d[a] = d.get(a, F(0)) + K_OFF
            per.append(list(d.items()))
        for letters in itertools.product(*per):
            Y = "".join(a for a, _ in letters)
            p = F(1, L)
            for _, q in letters:
                p *= q
            dist[Y] = dist.get(Y, F(0)) + p
    return dist


def moments_literal(S, w):
    k = len(w)
    L = len(S)
    EX = F(0)
    EX2 = F(0)
    MX = 0
    for Y, p in read_law(S).items():
        X = sum(1 for q in range(L)
                if "".join(Y[(q + s) % L] for s in range(k)) == w)
        EX += p * X
        EX2 += p * X * X
        MX = max(MX, X)
    return EX, EX2 - EX * EX, MX


def phi(S, w, u):
    L = len(S)
    p = F(1)
    for s in range(len(w)):
        p *= K(S[(u + s) % L], w[s])
    return p


def moments_analytic(S, w):
    """EX, Var(X) from the start-conditioned decomposition."""
    L = len(S)
    k = len(w)
    ph = [phi(S, w, u) for u in range(L)]
    EX = sum(ph, F(0))  # E[X|x] = sum_u phi(u), independent of x
    var = F(0)
    for x in range(L):
        f = [ph[(x + q) % L] for q in range(L)]
        EXx = sum(f, F(0))
        EX2 = sum(f, F(0))
        for q in range(L):
            for q2 in range(L):
                if q2 == q:
                    continue
                d = (q2 - q) % L
                if k <= d <= L - k:
                    EX2 += f[q] * f[q2]
        var += EX2 - EXx * EXx
    return EX, var / L


def block_B():
    for w in ["CG" + "A" * 14, "C" + "A" * 15]:
        ok(no_partial_period(w), "no partial period " + w)
    ok(not no_partial_period("AAA") and not no_partial_period("ACACA"),
       "contrast words have partial periods")

    # literal read law, exhaustive binary truths at L = 4
    checked = 0
    var_ok = True
    pack_ok = True
    for S in map("".join, itertools.product("AC", repeat=4)):
        for k in (2, 3):
            for w in map("".join, itertools.product("AC", repeat=k)):
                if not no_partial_period(w):
                    continue
                EX, Var, MX = moments_literal(S, w)
                var_ok = var_ok and Var <= EX
                pack_ok = pack_ok and MX <= 4 // k
                checked += 1
    ok(checked > 0 and var_ok, "literal read law: Var <= E under the hypothesis")
    ok(pack_ok, "literal read law: X <= floor(L/k)")
    EX, Var, _ = moments_literal("AAAA", "CC")
    ok(not no_partial_period("CC") and Var > EX,
       "literal Var > E without the hypothesis")

    # analytic decomposition, exhaustive binary truths at L = 5, 6
    var_ok = True
    for L in (5, 6):
        for S in map("".join, itertools.product("AC", repeat=L)):
            for k in (2, 3):
                for w in map("".join, itertools.product("AC", repeat=k)):
                    if not no_partial_period(w):
                        continue
                    EX, Var = moments_analytic(S, w)
                    var_ok = var_ok and Var <= EX
    ok(var_ok, "start-conditioned decomposition: Var <= E")

    # the mixture-start dependence: disjoint windows are not independent
    S, w = "ACGTACGT", "AC"
    L = len(S)
    ph = [phi(S, w, u) for u in range(L)]
    m = sum(ph, F(0)) / L
    joint = sum((ph[x] * ph[(x + 4) % L] for x in range(L)), F(0)) / L
    ok(joint == F(879667, 4320000), "dependence joint exact")
    ok(m * m == F(73441, 1440000), "dependence product exact")
    ok(joint > m * m, "disjoint-window joint exceeds the product")

    # E[X|x] is constant in x
    const_ok = True
    for S in ("ACGT", "AAAC", "ACGTAC"):
        for k in (2, 3):
            for w in map("".join, itertools.product("AC", repeat=k)):
                ph = [phi(S, w, u) for u in range(len(S))]
                vals = {sum(ph[(x + q) % len(S)] for q in range(len(S)))
                        for x in range(len(S))}
                const_ok = const_ok and len(vals) == 1
    ok(const_ok, "E[X|x] is independent of the start")
    print("[B] no-partial-period toys, dependence counterexample, start identity: ok")


# ---------------------------------------------------------------- [C]
def R_and_profile(S):
    from collections import Counter
    L = len(S)
    cnt = Counter(S)
    singles = sorted(ch for ch in cnt if cnt[ch] == 1)
    c = singles[0]
    p = S.index(c)
    W = ["".join(S[(p - j + t) % L] for t in range(16)) for j in range(16)]
    ok(len(set(W)) == 16, "16 distinct anchor windows")
    R_direct = sum((mean_S(S, w) - K_DIAG ** 16 for w in W), F(0))
    prof = F(0)
    for d in range(1, L):
        for j in range(16):
            wd = "".join(S[(p - j - d + t) % L] for t in range(16))
            dd = sum(1 for a, b in zip(wd, W[j]) if a != b)
            prof += K_DIAG ** (16 - dd) * K_OFF ** dd
    return R_direct, prof


def block_C():
    SU = ["A"] * 2000
    SU[0], SU[100], SU[300] = "T", "C", "G"
    SU = "".join(SU)
    for S, want in [
        (SU, F(29675907316662099138061, 122880000000000000000)),
        ("A" * 300 + "C" + "G" + "A" * 298,
         F(37736242496541452827489, 6635520000000000000000)),
        ("A" * 399 + "C", F(5833547812900836967421, 122880000000000000000)),
        ("A" * 16 + "C", F(799006685782884121, 5120000000000000000)),
    ]:
        Rd, prof = R_and_profile(S)
        ok(Rd == prof, "R = sum_{d != 0} r_d")
        ok(Rd == want, "R value")

    # toy: located shift mass <= r_d, and the vote identity inside a hit span
    S, k = "AAAAC", 3
    L = len(S)
    p = 4
    W = ["".join(S[(p - j + t) % L] for t in range(k)) for j in range(k)]
    r = [F(0)] * L
    for d in range(L):
        for j in range(k):
            wd = "".join(S[(p - j - d + t) % L] for t in range(k))
            r[d] += match_prob(wd, W[j])
    loc = [F(0)] * L
    span_entries = 0
    span_ok = True
    for x in range(L):
        for letters in itertools.product(ALPHA, repeat=L):
            Y = "".join(letters)
            pr = F(1, L)
            for u in range(L):
                pr *= K(S[(x + u) % L], Y[u])
            if not pr:
                continue
            hits = []
            for j in range(k):
                for t in range(L):
                    if "".join(Y[(t + s) % L] for s in range(k)) == W[j]:
                        hits.append((j, t))
            if not hits:
                continue
            vals = set(t + j for j, t in hits)
            if len(vals) != 1:
                continue
            q = vals.pop()
            i0 = (p - x) % L
            loc[(i0 - q) % L] += pr
            J = sorted(j for j, t in hits)
            a, b = J[0], J[-1]
            for u in range(-b, k - a):
                span_ok = span_ok and Y[(q + u) % L] == S[(p + u) % L]
                span_entries += 1
    mass_ok = all(loc[d] <= r[d] for d in range(1, L))
    ok(mass_ok, "located mass <= r_d for every d != 0")
    ok(span_ok and span_entries > 0, "vote identity inside hit spans")
    print("[C] R identity and values, located mass, votes in hit spans: ok")


# ---------------------------------------------------------------- [D]
def route4(L):
    """Exact P[C] and P[corrupt at r | C] for S = A^(L-1) C, located at p."""
    p = L - 1
    m = L - 16

    def wmask(q, j):
        s = (q - j) % L
        return sum(1 << ((s + t) % L) for t in range(16))

    WM = [[wmask(q, j) for j in range(16)] for q in range(L)]

    def wpos(u, st):
        truthC = (u == p)
        if st == 0:
            return K_DIAG if not truthC else K_OFF
        if st == 1:
            return K_DIAG if truthC else K_OFF
        return F(1, 30)

    tot = F(0)
    num = [F(0)] * L

    def active(q, qmask, bmask):
        X = (qmask & ~(1 << q)) | bmask
        return any(X & WM[q][j] == 0 for j in range(16))

    def rec(u, cnt, qmask, bmask, w):
        nonlocal tot
        if cnt > m + 1:
            return
        if u == L:
            if not (qmask >> p) & 1:
                return
            if not active(p, qmask, bmask):
                return
            if any(q != p and (qmask >> q) & 1 and active(q, qmask, bmask)
                   for q in range(L)):
                return
            tot += w
            for r in range(L):
                ur = (p + r) % L
                st = 1 if (qmask >> ur) & 1 else (2 if (bmask >> ur) & 1 else 0)
                truthC = (ur == p)
                good = (st == 1 and truthC) or (st == 0 and not truthC)
                if not good:
                    num[r] += w
            return
        for st in (0, 1, 2):
            rec(u + 1, cnt + (st != 0),
                qmask | ((1 << u) if st == 1 else 0),
                bmask | ((1 << u) if st == 2 else 0), w * wpos(u, st))

    rec(0, 0, 0, 0, F(1))
    return tot, [num[r] / tot for r in range(L)]


def block_D():
    want = {
        17: (F(2, 89),
             F(25671285807518283923609, 39321600000000000000000)),
        18: (F(44, 1775),
             F(20479340363301102905351, 31457280000000000000000)),
        19: (F(959, 35348),
             F(2548956771697068258796997, 3932160000000000000000000)),
        20: (F(2963, 100427),
             F(202771140882488437046898509, 314572800000000000000000000)),
    }
    for L, (wmax, wtot) in want.items():
        tot, cond = route4(L)
        ok(tot == wtot, "P[C] at L=%d" % L)
        ok(max(cond) == wmax, "max conditional at L=%d" % L)
        ok(max(cond) < F(1, 20), "below 1/20 at L=%d" % L)
        print("    L=%d  P[C]=%s  max_r=%s < 1/20" % (L, tot, max(cond)))
    print("[D] route-4 exact values at L = 17..20: ok")


# ---------------------------------------------------------------- [E]
def block_E(notes):
    su = notes["su"]
    off = notes["off"]
    # the S_U step as used in the merged anchor-off note: same n, threshold, budget
    ok("n = 4L(u+2)" in su, "S_U note uses n = 4L(u+2)")
    ok("count(C G A^14) >= n/4" in su, "S_U note threshold n/4")
    ok("2^{-(u+2)}" in su, "S_U note budget 2^-(u+2)")
    ok("this note does not prove that" in off and "`C G A^14` is in `Ahat`" in off,
       "anchor-off note leaves the second word open")
    ok("n D(1/4||mean)" in off, "anchor-off records the rejected exponent")
    print("[E] the S_U closure matches the anchor-off use: ok")


# ---------------------------------------------------------------- [F]
def block_F(notes):
    su = notes["su"]
    gm = notes["gapmap"]
    ok("39 exact" not in su and "39 recorded" not in su, "check count repaired")
    ok("46 exact checks" in su and "46 recorded checks" in su, "46 checks recorded")
    ok("condition on the start" in su, "variance proof conditions on the start")
    ok("independent unconditionally" in su, "dependence stated")
    ok("i = t+j = i0 - d" in su, "hit origin defined")
    ok("E[C] - 9n/80 - (19/20) sum_{d in bad(r)} E[M_d]" in su,
       "vote-margin display re-derived")
    ok("No new truth is decoded and (a) is not closed" in su, "(a) not closed")
    ok("disjoint ones independent" not in gm, "gap-map phrase repaired")
    ok("disjoint windows are independent only" in gm, "gap-map phrase corrected")
    ok("(a) is not closed" in gm, "gap map: (a) not closed")
    print("[F] note and gap-map text checks: ok")


def main():
    base = "docs/research/"
    notes = {}
    for key, name in [("su", "x10-anchor-su-506.md"),
                      ("off", "x10-anchor-off-506.md"),
                      ("gapmap", "m2-gap-map-506.md")]:
        try:
            with open(base + name) as f:
                notes[key] = f.read()
        except FileNotFoundError:
            print("skip: %s not found (run from the repository root)" % name)
            return
    block_A()
    block_B()
    block_C()
    block_D()
    block_E(notes)
    block_F(notes)
    print("all checks passed:", CHECKS)


if __name__ == "__main__":
    main()
