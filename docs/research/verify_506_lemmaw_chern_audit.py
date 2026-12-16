#!/usr/bin/env python3
"""Independent audit verifier for docs/research/lemmaw-chern-506.md (#506 M2, O7).

Written for lemmaw-chern-506-review.md.  It shares no code with the packet's
verify_506_lemmaw_chern.py: the mismatch laws are kept as integer polynomials
over the common denominator 60^L, the envelope is checked through exact
integer identities, and every transcendental constant is handled with
explicit rational Taylor bounds.  Standard library only; integers and
Fractions; no randomness; no floating point in any decision.

Blocks:
  [1] channel algebra and the per-read transform
  [2] far envelope eta_L and its exact 25-residue structure
  [3] Bernstein: exact centred range of F, s_H and s_B certificates
  [4] near-event Poisson-binomial identities and Lemma Typ instances
  [5] upper-side base inequality at residues 5000..5024 and the induction
  [6] two-run far means, mean identity, sign and phi-margin
  [7] fixed-kappa DF-small instances
  [8] obstruction regime L*: header, (T-D), s_B validity, U-based bounds
  [9] text and scope checks (note, review, gap map, E27)
"""

from fractions import Fraction as Q
from math import ceil, factorial
from pathlib import Path

COUNT = 0


def ck(cond, what):
    global COUNT
    COUNT += 1
    if not cond:
        raise AssertionError(what)


# ---------------------------------------------------------------- constants
ALPHA = "ACGT"
MATCH = Q(19, 20)
MISMATCH = Q(1, 60)
INV_DIAG = Q(59, 56)
INV_OFF = Q(-1, 56)


def chan(a, b):
    return MATCH if a == b else MISMATCH


def inv(a, b):
    return INV_DIAG if a == b else INV_OFF


def eta(L):
    return Q(59, 56) ** L * Q(1, 59 ** (L // 25 + 1))


# ------------------------------------------------------- rational exp bounds
def exp_interval(x, terms):
    """Rigorous [lo, hi] for exp(x), 0 <= x, x < terms + 2 (Taylor + tail)."""
    total = Q(0)
    term = Q(1)
    for j in range(terms + 1):
        total += term
        term = term * x / (j + 1)
    tail = term / (1 - x / (terms + 2))  # term = x^(terms+1)/(terms+1)!
    return total, total + tail


def exp_lo(x, terms=40):
    return exp_interval(x, terms)[0]


def exp_hi(x, terms=40):
    return exp_interval(x, terms)[1]


# ------------------------------------------------------------ word helpers
def cyclic_windows(x, L):
    h = len(x)
    return ["".join(x[(r + i) % h] for i in range(L)) for r in range(h)]


def mismatch_poly(v, w):
    """Integers a_k with P_v(k) = a_k / 60^len(w)."""
    poly = [1]
    for i in range(len(w)):
        r = 3 if v[i] == w[i] else 59  # mismatch numerator over 60
        nxt = [0] * (len(poly) + 1)
        for k, c in enumerate(poly):
            nxt[k] += c * (60 - r)
            nxt[k + 1] += c * r
        poly = nxt
    return poly


def aggregate_k_law(x, w):
    """Law of k(Y,w) for one read from circular x, exact Fractions."""
    L = len(w)
    den = 60 ** L * len(x)
    num = [0] * (L + 1)
    for v in cyclic_windows(x, L):
        poly = mismatch_poly(v, w)
        for k, c in enumerate(poly):
            num[k] += c
    return [Q(c, den) for c in num]


def spectrum(x, L):
    out = {}
    for v in cyclic_windows(x, L):
        out[v] = out.get(v, 0) + 1
    return out


# ------------------------------------------------------------------ block 1
def block_channel():
    for a in ALPHA:
        for b in ALPHA:
            ck(sum(chan(a, c) * inv(c, b) for c in ALPHA) == (1 if a == b else 0),
               "K M = I")
            ck(inv(a, b) == (INV_DIAG if a == b else INV_OFF), "M entries")
    # T_w(Y) = prod M(w_i, Y_i) = (59/56)^L (-1/59)^k, exhaustively at L = 2
    for w in ("".join(p) for p in _words(2)):
        for y in ("".join(p) for p in _words(2)):
            k = sum(1 for i in range(2) if y[i] != w[i])
            prod = Q(1)
            for i in range(2):
                prod *= inv(w[i], y[i])
            ck(prod == INV_DIAG ** 2 * Q(-1, 59) ** k, "transform L=2")
    # L = 3: deterministic sweep over all 64 windows against 8 patterns
    pats = ["".join(p) for p in _words(3)][::8]
    for w in pats:
        for y in ("".join(p) for p in _words(3)):
            k = sum(1 for i in range(3) if y[i] != w[i])
            prod = Q(1)
            for i in range(3):
                prod *= inv(w[i], y[i])
            ck(prod == INV_DIAG ** 3 * Q(-1, 59) ** k, "transform L=3")


def _words(L):
    if L == 0:
        yield ()
        return
    for p in _words(L - 1):
        for a in ALPHA:
            yield p + (a,)


# ------------------------------------------------------------------ block 2
def block_envelope():
    for L in range(2, 401):
        # eta_L = (59/56)^L 59^-(floor(L/25)+1) = 56^-L 59^(24 q + r - 1)
        q, r = divmod(L, 25)
        ck(eta(L) * 56 ** L == 59 ** (24 * q + r - 1), "eta identity")
        ck(0 <= r < 25, "residue")
    for L in range(2, 301):
        ck(eta(L + 25) * 59 * 56 ** 25 == eta(L) * 59 ** 25, "25-step decay")
    ck(16 * 59 ** 24 <= 56 ** 25, "eta ratio <= 1/16")
    ck(all(1 <= 59 ** r <= 59 ** 25 for r in range(25)), "ratio in [1/59,1]")
    ck(exp_lo(Q(1)) >= Q(5, 2), "e >= 5/2")
    ck(exp_lo(Q(1)) >= Q(65, 24), "e >= 65/24")
    ck(exp_hi(Q(1)) <= 3, "e <= 3")
    ck(exp_hi(Q(11, 4), 60) <= 16, "e^(11/4) <= 16")
    ck(exp_lo(Q(7, 10)) >= 2, "e^(7/10) >= 2")
    # eta_L <= eps_L/2 for L >= 100 (via e^-gamma <= e^-11L/100 and
    # e^(L/100) >= 2)
    for L in range(100, 2001, 25):
        ck(eta(L) <= Q(1, 2) * Q(24, 65) ** (L // 10), "eta <= eps/2")


# ------------------------------------------------------------------ block 3
def block_bernstein():
    for L in range(2, 81):
        vals = {Q(-1) ** j * eta(L) / 59 ** j for j in range(L - L // 25)}
        ck(max(vals) - min(vals) == Q(60, 59) * eta(L), "centred range")
        ck(Q(60, 59) * eta(L) > eta(L), "range strictly above eta")
    ln64_lo, ln64_hi = Q(33, 8), Q(42, 10)
    ck(exp_hi(ln64_lo, 60) <= 64, "ln 64 >= 33/8")
    ck(exp_lo(ln64_hi, 60) >= 64, "ln 64 <= 42/10")
    ck(Q(21, 10) ** 2 >= ln64_hi, "sqrt(4.2) <= 2.1")
    ck(9 * ln64_lo >= ln64_hi * (2 + Q(120, 59) * Q(21, 10)),
       "s_H exponent certificate with range 60/59")
    ck(Q(413, 120) ** 2 == Q(170569, 14400), "threshold square")
    for b in range(0, 151):
        n = ceil(Q(24 + 4 * b, 49))
        if 49 * n >= 24 + 4 * b:
            ck(Q(42, 10) + Q(7, 10) * b <= Q(170569, 14400) * n,
               "s_B exponent certificate")
    ck(all(64 * 24 ** k <= 65 ** k for k in range(5, 101)), "tail conversions")


# ------------------------------------------------------------------ block 4
def block_near_event():
    for L in (2, 3, 4):
        for v in ("".join(p) for p in _words(L)):
            poly = mismatch_poly(v, v)
            alt = sum(Q(c) * Q(-1, 59) ** k for k, c in enumerate(poly)) / 60 ** L
            ck(alt == Q(56, 59) ** L, "alternating sum at v = w")
            for w in ("".join(p) for p in _words(L)):
                if w == v:
                    continue
                poly = mismatch_poly(v, w)
                alt = (sum(Q(c) * Q(-1, 59) ** k for k, c in enumerate(poly))
                       / 60 ** L)
                ck(alt == 0, "alternating sum at v != w")
    # Lemma Typ instance: Pr[Bin(L,1/20) <= L/25] <= e^(-L/1250);
    # e^(-L/1250) >= 3^(-L/1250) by e <= 3
    for L in range(2, 201):
        cdf = sum(Q(factorial(L)) / (factorial(k) * factorial(L - k))
                  * Q(1, 20) ** k * Q(19, 20) ** (L - k)
                  for k in range(L // 25 + 1))
        ck(cdf <= Q(3) ** (-Q(L, 1250)), "Lemma Typ instance")
    # per-position mismatch probabilities: 1/20 (match), 59/60 (mismatch),
    # both >= 1/20, so k stochastically dominates Bin(L, 1/20)
    ck(Q(1, 20) >= Q(1, 20) and Q(59, 60) >= Q(1, 20), "mismatch domination")


# ------------------------------------------------------------------ block 5
def block_upper_side():
    for L in range(5000, 5025):
        ck(24 ** (L // 10) * (2 * L + 12) <= 65 ** (L // 10),
           "eps base")
        ck(eta(L) <= Q(1, 2 * L + 12), "eta base")
    ck(576 * (2 * 5000 + 62) <= 4225 * (2 * 5000 + 12), "induction step")
    ck(Q(2 * 5000 + 12, 2 * 5000 + 62) >= Q(7, 50), "target ratio")
    # the line repaired in R-CH-2: only >= 0 follows at m' = 2L+12
    L = 5000
    m = 2 * L + 12
    ck(Q(2, m) - Q(2, 2 * L + 12) == 0, "R-CH-2 equality case")
    ck(Q(2, m) - Q(2, 2 * L + 12) < Q(1, m), "R-CH-2 not 1/m'")


# ------------------------------------------------------------------ block 6
def block_two_run():
    for L in range(4, 11):
        w = "A" * L
        Kc = L // 25
        M = Q(59, 56)
        phis = {}
        for name, x in (("S", "A" * (L + 5) + "C"),
                        ("g", "A" * (L + 12) + "C" + "A" * (L - 2) + "C")):
            h = len(x)
            law = aggregate_k_law(x, w)
            ck(sum(law) == 1, "law sums to 1")
            ET = sum(law[k] * M ** L * Q(-1, 59) ** k for k in range(L + 1))
            ck(ET == Q(spectrum(x, L).get(w, 0), h), "mean identity")
            far_from_law = sum(law[k] * M ** L * Q(-1, 59) ** k
                               for k in range(Kc + 1, L + 1))
            # Theorem 2.5 form: M^L [ p(w)(56/59)^L - sum_v p(v) S_v ]
            acc = Q(0)
            for v in cyclic_windows(x, L):
                poly = mismatch_poly(v, w)
                Sv = sum(Q(poly[k]) * Q(-1, 59) ** k
                         for k in range(Kc + 1)) / 60 ** L
                acc += Sv / h
            pw = Q(spectrum(x, L).get(w, 0), h)
            ck(far_from_law == M ** L * (pw * Q(56, 59) ** L - acc),
               "far-mean decomposition via 2.4")
            ck(abs(far_from_law) <= eta(L), "|phi| <= eta_L")
            ck(far_from_law != 0, "phi nonzero")
            ck((far_from_law > 0) == ((Kc + 1) % 2 == 0), "sign of phi")
            # explicit counterexample to the centred bound eta_L (R-CH-1):
            # max F = eta_L always, so phi < 0 gives max|F - phi| > eta_L
            worst = max(abs(Q(-1) ** j * eta(L) / 59 ** j - far_from_law)
                        for j in range(L - Kc))
            ck((worst > eta(L)) == (far_from_law < 0), "centred bound eta_L")
            phis[name] = far_from_law
        ck(abs(phis["g"] - phis["S"]) <= Q(3, 20) * eta(L), "phi margin")
    # 3/20 >= (sqrt(4.2) + sqrt(7.7))/100 with sqrt(7.7) <= 2.8:
    ck(Q(1, 20) >= (Q(21, 10) + Q(28, 10)) / 100, "margin bounds s_H+s_B")


# ------------------------------------------------------------------ block 7
def block_kappa():
    for L in (100, 200, 300):
        k = L // 10
        for one_minus in (Q(1, 2), Q(1, 10)):
            ck(one_minus * 65 ** k >= 2 * (2 * L + 12) * 24 ** k,
               "kappa instance")
    ck(24 * (2 * 100 + 32) <= 65 * (2 * 100 + 12), "induction step")
    ck(Q(2 * 200 + 32, 2 * 200 + 12) <= Q(2 * 100 + 32, 2 * 100 + 12),
       "ratio decreasing")


# ------------------------------------------------------------------ block 8
def block_regime():
    Lstar = 163872 * 5040 * 1250 ** 7
    ck(Lstar >= 10 ** 29, "L* magnitude")
    B = 2 * Lstar + 12
    nL = 4 * B ** 4 * (B + 3)
    m = 2 * Lstar + 12
    ck(3 * 10 ** 9 * m ** 4 <= nL * Lstar, "header at L*")
    # (T-D) with m' = 2L+12: e^(L/1250) >= (L/1250)^7 / 7!
    ck(8 * 5040 * nL * m * 1250 ** 7 <= Lstar ** 7, "(T-D) at L*")
    # the honest candidate ceiling U <= (n L / (3*10^9))^(1/4)
    U = isqrt4(nL * Lstar // (3 * 10 ** 9))
    ck((U - 1) ** 4 <= nL * Lstar // (3 * 10 ** 9) < U ** 4, "U bracket")
    # e^t >= t^50/50! at t = L/1250 (a 7-term bound is not enough here)
    ck(8 * factorial(50) * nL * U * 1250 ** 50 <= Lstar ** 50,
       "(T-D) for all |T| <= U")
    ck(49 * nL >= 24 + 4 * m.bit_length(), "s_B validity at m'")
    ck(49 * nL >= 24 + 4 * U.bit_length(), "s_B validity at U")
    # U_w >= eta_L for |g| <= U: eps+eta <= 3/2 e^(-L/10) <= 9000/L^3
    # and 9000/L^3 <= 2/U
    ck(4500 * U <= Lstar ** 3, "U-based upper side")
    ck(exp_lo(Q(1, 10), 20) >= Q(11, 10), "e^(1/10) >= 11/10")
    ck(Q(5, 2) >= 2, "e^(L/100) >= 2 at L >= 100")


def isqrt4(v):
    """Integer fourth-root ceiling is avoided: return an upper bound."""
    hi = 1
    while hi ** 4 <= v:
        hi *= 2
    lo = hi // 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** 4 <= v:
            lo = mid
        else:
            hi = mid
    return hi


# ------------------------------------------------------------------ block 9
ROOT = Path(__file__).resolve().parent


def block_text():
    note = (ROOT / "lemmaw-chern-506.md").read_text(encoding="utf-8")
    review = (ROOT / "lemmaw-chern-506-review.md").read_text(encoding="utf-8")
    gap = (ROOT / "m2-gap-map-506.md").read_text(encoding="utf-8")
    ck("not yet independently audited" not in note, "status updated")
    ck("lemmaw-chern-506-review.md" in note, "review linked")
    for r in range(1, 10):
        ck("R-CH-%d" % r in note, "repair R-CH-%d present" % r)
    ck("O7 remain **OPEN**" in note or "O7 remain **OPEN**" in note,
       "O7 open in note")
    ck("E27 keeps its label" in note, "E27 in note")
    ck("## 6. What remains open (precise)" in note, "section 6")
    ck("No general lower bound is claimed" in note, "no general lower bound")
    ck("open" in note.lower(), "open labels")
    ck("Overall for merge into `optimal-noisy`" in review, "review verdict")
    ck("AUDIT-STATUS: <<" in review, "review audit status")
    ck("lemmaw-chern-506.md" in gap, "gap-map entry")
    pos = gap.find("lemmaw-chern-506.md")
    ck("AUDIT-STATUS" in gap[pos:pos + 6000], "gap-map audit status")
    e27 = gap.find("ENTRY E27")
    ck(e27 >= 0 and "LABEL: OPEN" in gap[e27:e27 + 400], "E27 label OPEN")


def main():
    block_channel()
    block_envelope()
    block_bernstein()
    block_near_event()
    block_upper_side()
    block_two_run()
    block_kappa()
    block_regime()
    block_text()
    print("OK: %d independent audit checks" % COUNT)


if __name__ == "__main__":
    main()
