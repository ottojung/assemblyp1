#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-o7-be-506.md.

Checks every computed claim of the note with exact integer / Fraction
arithmetic (standard library only, no randomness, no floating point in any
decision, no substring tests, own code).  The two-run pair is
S_L = A^{L+5}C (h = L+6) and g_L = A^{L+12} C A^{L-2} C (m = 2L+12), with
K_L = floor(L/25), eta_L = (59/56)^L 59^{-(K_L+1)}, B_L = 2L+12,
n_L = 4 C0 B_L^4 (B_L+3) (C0 = 1) and the channel K(a,a) = 19/20,
K(a,b) = 1/60 for a != b.

Blocks
  [A] pair data and the inert upper box side eta_L < 1/B_L on [4,600]
  [B] P_d against an independent convolution; normalisation and exact mean
  [C] the closed-form per-read moments against a brute-force 4^L read law
  [D] the third-moment step rho <= 2 f sigma^2 at L = 4, both sides pinned
  [E] the rational Phi lower bound at z = 6/5 and e^{21/10} > 8
  [F] the full sweep L = 4..600: only L = 465 has no certified window
  [G] Table 1 of the note, parsed exactly and re-checked
  [H] real mutations, each killed at a named instance
  [I] (--long only) the certificate at every L in [601,640] and the pinned
      certificate at L = 5000, w_0

Run:  python3 docs/research/verify_506_x10_o7_be.py [--long]
"""

from fractions import Fraction as Fr
from math import comb, factorial, isqrt
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o7-be-506.md"

CHECKS = 0


def check(condition, message):
    global CHECKS
    if not condition:
        raise SystemExit("FAIL: " + message)
    CHECKS += 1


# ---------------------------------------------------------------- basics ---

def P_d(L, d, k):
    """Law of k mismatches at clean distance d (exact)."""
    numerator = 0
    for i in range(max(0, k - d), min(k, L - d) + 1):
        numerator += (comb(L - d, i) * 19 ** (L - d - i)
                      * comb(d, k - i) * 59 ** (k - i))
    return Fr(numerator, 20 ** (L - d) * 60 ** d)


def sqrt_lower(value, bits=64):
    """Rational lower bound of sqrt(value) (value >= 0)."""
    if value == 0:
        return Fr(0)
    p, q = value.numerator, value.denominator
    return Fr(isqrt(p * q * (10 ** bits) ** 2), q * 10 ** bits)


def sqrt_upper(value, bits=64):
    """Rational upper bound of sqrt(value) (value >= 0)."""
    if value == 0:
        return Fr(0)
    p, q = value.numerator, value.denominator
    return Fr(isqrt(p * q * (10 ** bits) ** 2) + 1, q * 10 ** bits)


def profiles(L, name):
    """(clean-window counts under g, under S) at a window type; d from 0."""
    if name == "AL":
        return (13, 2 * L - 2, 1), (6, L)
    if name == "w0":
        return (1, 14, 2 * L - 3), (1, 6, L - 1)
    if name == "w1":
        return (2, 13, 2 * L - 4, 1), (1, 6, L - 1)
    if name == "B":
        return (1, 2, 13, 2 * L - 4), (0, 2, 6, L - 2)
    raise ValueError(name)


def padded(profile, size):
    return tuple(list(profile) + [0] * (size - len(profile)))


def moments(L):
    """(G_d, G2_d) for d <= 3 from the closed forms (exact)."""
    K = L // 25
    alpha = Fr(59, 56) ** L
    A2 = Fr(19, 20) + Fr(1, 20) / 59 ** 2
    B2 = Fr(1, 60) + Fr(59, 60) / 59 ** 2
    g = []
    g2 = []
    for d in range(4):
        full1 = Fr(56, 59) ** L if d == 0 else Fr(0)
        full2 = A2 ** (L - d) * B2 ** d
        near1 = Fr(0)
        near2 = Fr(0)
        for k in range(K + 1):
            pmf = P_d(L, d, k)
            near1 += Fr(-1, 59) ** k * pmf
            near2 += Fr(1, 59 ** k) ** 2 * pmf
        g.append(alpha * (full1 - near1))
        g2.append(alpha ** 2 * (full2 - near2))
    return g, g2


def window_moments(L, name, g, g2):
    """(mu_g, mu_S, e2_S, var_g) at a window type, exact."""
    cg, cs = profiles(L, name)
    size = max(len(cg), len(cs))
    cg = padded(cg, size)
    cs = padded(cs, size)
    m, h = 2 * L + 12, L + 6
    mu_g = sum(Fr(cg[d], m) * g[d] for d in range(size))
    mu_S = sum(Fr(cs[d], h) * g[d] for d in range(size))
    e2_S = sum(Fr(cs[d], h) * g2[d] for d in range(size))
    e2_g = sum(Fr(cg[d], m) * g2[d] for d in range(size))
    return mu_g, mu_S, e2_S, e2_g - mu_g ** 2


def n_of(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def phi_lower(z):
    """The rational lower bound of Lemma Phi-lower (0 <= z <= 2)."""
    return Fr(1, 2) + Fr(100, 251) * (
        z - z ** 3 / 6 + z ** 5 / 40 - z ** 7 / 336)


def phi_upper(z):
    """The rational upper bound of Lemma Phi-upper (0 <= z <= 2)."""
    total = Fr(0)
    for i in range(9):
        total += Fr(-1, 2) ** i * z ** (2 * i + 1) / (factorial(i) * (2 * i + 1))
    return Fr(1, 2) + Fr(399, 1000) * total


def certificate(L, name, g=None, g2=None, *, n_factor=4, z=Fr(6, 5),
                mu_truth="S", fmax_power=1, e_mode="quadratic"):
    """The note's certificate, with switches used only by the mutation block."""
    if g is None:
        g, g2 = moments(L)
    mu_g, mu_S, e2_S, var_g = window_moments(L, name, g, g2)
    K = L // 25
    n = n_factor * (2 * L + 12) ** 4 * (2 * L + 15)
    sqn = isqrt(n)
    fmax = Fr(59, 56) ** L / 59 ** (K + fmax_power)
    sig_lo = sqrt_lower(var_g)
    sig_up = sqrt_upper(var_g)
    eps = 2 * fmax / (sig_lo * sqn)
    mu_ref = mu_g if mu_truth == "g" else mu_S
    d = mu_g - z * sig_up / sqn - mu_ref
    out = {"d": d, "eps": eps, "fmax": fmax, "e2_S": e2_S, "n": n}
    if d <= 0:
        return out
    y = d * fmax / (e2_S + d * fmax)
    check(y < 1, "mutation/real certificate with y >= 1")
    if e_mode == "quadratic":
        E = n * d * d * (1 - y) / (2 * e2_S)
    else:  # deliberately wrong exponent used by the mutation block
        E = n * d * (1 - y) / (2 * e2_S)
    out["E"] = E
    out["y"] = y
    return out


WINDOW_ORDER = ("w1", "B", "w0", "AL")


def sweep_row(L, g, g2):
    """(name, certificate) of the first certified window, or (None, None)."""
    for name in WINDOW_ORDER:
        r = certificate(L, name, g, g2)
        if "E" in r and r["E"] >= Fr(21, 10) and phi_lower(Fr(6, 5)) - r["eps"] >= Fr(7, 8):
            return name, r
    return None, None


# ---------------------------------------------------------------- blocks ---

def block_A():
    # [A] pair data
    for L in (2, 4, 25, 398, 600):
        m, h = 2 * L + 12, L + 6
        check(m == 2 * h, "[A] m = 2h at L=%d" % L)
        for name in WINDOW_ORDER:
            cg, cs = profiles(L, name)
            check(sum(cg) == m, "[A] g profile sums to m at L=%d %s" % (L, name))
            check(sum(cs) == h, "[A] S profile sums to h at L=%d %s" % (L, name))
    check(n_of(398) == 1382694669697024, "[A] n_L pinned at L=398")
    check(398 // 25 == 15, "[A] K_L at L=398")
    # inert upper box side: eta_L < 1/B_L exactly on [4,10] u [25,600] and
    # exactly false on [11,24] (the sawtooth's small-L end)
    bad = []
    for L in range(4, 601):
        K = L // 25
        eta = Fr(59, 56) ** L / 59 ** (K + 1)
        if eta * (2 * L + 12) < 1:
            check(L < 11 or L > 24, "[A] inert side at L=%d" % L)
        else:
            bad.append(L)
    check(bad == list(range(11, 25)), "[A] inert side fails exactly on [11,24]")


def conv_coeffs(base, mult, power):
    """Coefficients of (base + mult*z)^power (integers)."""
    coeffs = [1]
    for _ in range(power):
        nxt = [0] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] += c * base
            nxt[i + 1] += c * mult
        coeffs = nxt
    return coeffs


def block_B():
    # [B] P_d against an independent convolution, L <= 8
    for L in range(2, 9):
        for d in range(min(3, L) + 1):
            poly = [1]
            for factor in (conv_coeffs(19, 1, L - d), conv_coeffs(1, 59, d)):
                prod = [0] * (len(poly) + len(factor) - 1)
                for i, a in enumerate(poly):
                    for j, b in enumerate(factor):
                        prod[i + j] += a * b
                poly = prod
            denom = 20 ** (L - d) * 60 ** d
            total = Fr(0)
            mean = Fr(0)
            for k, c in enumerate(poly):
                check(P_d(L, d, k) == Fr(c, denom),
                      "[B] P_d matches convolution L=%d d=%d k=%d" % (L, d, k))
                total += Fr(c, denom)
                mean += Fr(k * c, denom)
            check(total == 1, "[B] P_d normalised L=%d d=%d" % (L, d))
            check(mean == Fr(L - d, 20) + Fr(59 * d, 60),
                  "[B] P_d mean L=%d d=%d" % (L, d))


def block_C():
    # [C] closed-form G_d, G2_d against brute force over all 4^L reads
    alphabet = "ACGT"
    for L in (4, 5):
        g, g2 = moments(L)
        K = L // 25
        alpha = Fr(59, 56) ** L
        for d in range(4):
            v = "C" * d + "A" * (L - d)
            w = "A" * L
            mass = Fr(0)
            first = Fr(0)
            second = Fr(0)
            for code in range(4 ** L):
                read = []
                rest = code
                for _ in range(L):
                    read.append(alphabet[rest % 4])
                    rest //= 4
                prob = Fr(1)
                for i in range(L):
                    prob *= Fr(19, 20) if read[i] == v[i] else Fr(1, 60)
                kk = sum(1 for i in range(L) if read[i] != w[i])
                f = Fr(0) if kk <= K else alpha * Fr(-1, 59) ** kk
                mass += prob
                first += prob * f
                second += prob * f * f
            check(mass == 1, "[C] brute read law normalised L=%d d=%d" % (L, d))
            check(first == g[d], "[C] G_d closed form L=%d d=%d" % (L, d))
            check(second == g2[d], "[C] G2_d closed form L=%d d=%d" % (L, d))


def block_D():
    # [D] rho <= 2 f sigma^2 at L = 4, both sides pinned (non-vacuous)
    L = 4
    K = L // 25
    g, g2 = moments(L)
    for name in WINDOW_ORDER:
        mu_g, mu_S, e2_S, var_g = window_moments(L, name, g, g2)
        cg, _ = profiles(L, name)
        cg = padded(cg, 4)
        m = 2 * L + 12
        rho = Fr(0)
        for k in range(L + 1):
            pmf = sum(Fr(cg[d], m) * P_d(L, d, k) for d in range(4))
            f = Fr(0) if k <= K else Fr(59, 56) ** L * Fr(-1, 59) ** k
            rho += pmf * abs(f - mu_g) ** 3
        fmax = Fr(59, 56) ** L / 59 ** (K + 1)
        check(rho > 0 and var_g > 0, "[D] non-degenerate at %s" % name)
        check(rho <= 2 * fmax * var_g, "[D] rho <= 2 f sigma^2 at %s" % name)


def block_E():
    # [E] rational Phi bound and e^{21/10} > 8
    z = Fr(6, 5)
    check(phi_lower(z) >= Fr(7, 8) + Fr(1, 1000),
          "[E] Phi_lower(6/5) >= 7/8 + 1/1000")
    check(phi_upper(Fr(115, 100)) < Fr(7, 8),
          "[E] Phi(1.15) < 7/8 by the rational upper bound (the honest deficit)")
    check(phi_upper(Fr(115, 100)) > phi_lower(Fr(115, 100)),
          "[E] the Phi bracket at 1.15 is nonempty")
    exp_lower = sum(Fr(21, 10) ** i / Fr(__import__("math").factorial(i))
                    for i in range(7))
    check(exp_lower > 8, "[E] e^{21/10} > 8 by its partial sum")


def block_F():
    # [F] the full sweep
    certified = []
    uncertified = []
    for L in range(4, 601):
        g, g2 = moments(L)
        name, r = sweep_row(L, g, g2)
        if name is None:
            uncertified.append(L)
        else:
            certified.append(L)
            check(r["d"] > 0, "[F] d > 0 at L=%d %s" % (L, name))
            check(r["E"] >= Fr(21, 10), "[F] E >= 21/10 at L=%d %s" % (L, name))
            check(phi_lower(Fr(6, 5)) - r["eps"] >= Fr(7, 8),
                  "[F] Phi check at L=%d %s" % (L, name))
    check(uncertified == [465], "[F] exactly L = 465 uncertified")
    check(len(certified) == 596, "[F] 596 certified lengths")


TABLE_LINE = re.compile(
    r"^(\d+) (AL|w0|w1|B) (\d+)(?:/(\d+))? (\d+)(?:/(\d+))? (\d+)(?:/(\d+))?$")


def parse_table(text):
    rows = []
    inside = False
    for line in text.splitlines():
        if line.strip() == "TABLE-BEGIN":
            inside = True
            continue
        if line.strip() == "TABLE-END":
            inside = False
            continue
        if inside:
            if line.strip() == "L window shift_lb E_lb eps_ub":
                continue
            match = TABLE_LINE.match(line.strip())
            if match is None:
                raise SystemExit("FAIL: [G] unparsable Table 1 line %r" % line)
            L = int(match.group(1))
            name = match.group(2)
            shift_lb = Fr(int(match.group(3)), int(match.group(4) or 1))
            E_lb = Fr(int(match.group(5)), int(match.group(6) or 1))
            eps_ub = Fr(int(match.group(7)), int(match.group(8) or 1))
            rows.append((L, name, shift_lb, E_lb, eps_ub))
    return rows


def block_G():
    # [G] Table 1 of the note, parsed exactly
    rows = parse_table(NOTE.read_text())
    check(len(rows) == 13, "[G] thirteen rows in Table 1")
    for L, name, shift_lb, E_lb, eps_ub in rows:
        g, g2 = moments(L)
        mu_g, mu_S, e2_S, var_g = window_moments(L, name, g, g2)
        n = n_of(L)
        var_S = e2_S - mu_S ** 2
        check((mu_g - mu_S) > 0, "[G] positive mean gap at L=%d %s" % (L, name))
        shift = (mu_g - mu_S) * isqrt(n) / sqrt_upper(var_S)
        check(shift >= shift_lb, "[G] shift pin at L=%d %s" % (L, name))
        r = certificate(L, name, g, g2)
        check("E" in r, "[G] d > 0 at L=%d %s" % (L, name))
        check(r["E"] >= E_lb, "[G] E pin at L=%d %s" % (L, name))
        check(r["eps"] <= eps_ub, "[G] eps pin at L=%d %s" % (L, name))
        check(E_lb >= Fr(21, 10), "[G] E_lb above the threshold at L=%d" % L)
        check(phi_lower(Fr(6, 5)) - eps_ub >= Fr(7, 8),
              "[G] eps_ub compatible with the Phi check at L=%d" % L)
    # L = 465: every window type fails; the best positive shift is at B
    L = 465
    g, g2 = moments(L)
    n = n_of(L)
    for name in WINDOW_ORDER:
        r = certificate(L, name, g, g2)
        check("E" not in r or r["E"] < Fr(21, 10),
              "[G] no certificate at L=465 %s" % name)
        mu_g, mu_S, e2_S, _ = window_moments(L, name, g, g2)
        var_S = e2_S - mu_S ** 2
        if mu_g - mu_S > 0:
            shift_ub = (mu_g - mu_S) * isqrt(n) / sqrt_lower(var_S)
            check(shift_ub <= Fr(12842, 10000),
                  "[G] no window beats 1.2842 at L=465 (%s)" % name)
    r = certificate(L, "B", g, g2)
    mu_g, mu_S, e2_S, _ = window_moments(L, "B", g, g2)
    var_S = e2_S - mu_S ** 2
    shift_lb = (mu_g - mu_S) * isqrt(n) / sqrt_upper(var_S)
    check(shift_lb >= Fr(12841, 10000), "[G] B shift >= 1.2841 at L=465")
    check(Fr(34, 10000) <= r["E"] <= Fr(35, 10000), "[G] B exponent pinned at L=465")


def block_H():
    # [H] real mutations, each killed at a named instance
    L = 398
    g, g2 = moments(L)
    real = certificate(L, "w1", g, g2)
    check("E" in real and real["E"] >= Fr(3436341, 100), "[H] real instance")

    # m1: n -> B^4 (B+3) (drop the factor 4); killed at L = 554, w0
    L = 554
    g, g2 = moments(L)
    real = certificate(L, "w0", g, g2)
    check(real["E"] >= Fr(697, 100), "[H] m1 real instance")
    mutated = certificate(L, "w0", g, g2, n_factor=1)
    check(mutated["E"] < Fr(21, 10), "[H] m1 killed at L=554 w0")

    # m2: z = 1.15 instead of 6/5; killed by the Phi check at L = 398
    L = 398
    g, g2 = moments(L)
    mutated = certificate(L, "w1", g, g2, z=Fr(115, 100))
    check(phi_upper(Fr(115, 100)) - mutated["eps"] < Fr(7, 8),
          "[H] m2 killed by the Phi check")

    # m3: mu_S replaced by mu_g in d; killed at L = 398, w1 (d <= 0)
    mutated = certificate(L, "w1", g, g2, mu_truth="g")
    check(mutated["d"] <= 0, "[H] m3 killed at L=398 w1")

    # m4: fmax = 59^{-K_L}/56^L; killed by the eps pin of Table 1 at 398 w1
    mutated = certificate(L, "w1", g, g2, fmax_power=0)
    check(mutated["eps"] > Fr(135891, 500000000000),
          "[H] m4 killed by the eps pin at L=398 w1")

    # m5: one exponential term in the Phi bound; killed by the Phi check
    z = Fr(6, 5)
    phi_one_term = Fr(1, 2) + Fr(100, 251) * (z - z ** 3 / 6)
    check(phi_one_term < Fr(7, 8), "[H] m5 killed by the Phi check")
    check(phi_lower(z) > Fr(7, 8), "[H] m5 real instance")


def block_I():
    # [I] beyond the audited range (long)
    for L in range(601, 641):
        g, g2 = moments(L)
        name, r = sweep_row(L, g, g2)
        check(name is not None, "[I] certified at L=%d" % L)
    L = 5000
    g, g2 = moments(L)
    mu_g, mu_S, e2_S, var_g = window_moments(L, "w0", g, g2)
    n = n_of(L)
    var_S = e2_S - mu_S ** 2
    check(mu_g - mu_S > 0, "[I] positive mean gap at L=5000 w0")
    check((mu_g - mu_S) * isqrt(n) / sqrt_upper(var_S) >= Fr(47261, 50),
          "[I] shift pin at L=5000 w0")
    r = certificate(L, "w0", g, g2)
    check("E" in r and r["E"] >= 445558, "[I] E pin at L=5000 w0")
    check(r["eps"] <= Fr(109, 10 ** 10), "[I] eps pin at L=5000 w0")


def main():
    if not NOTE.is_file():
        raise SystemExit("FAIL: missing " + str(NOTE))
    long_run = "--long" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    if long_run:
        block_I()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
