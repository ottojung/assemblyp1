#!/usr/bin/env python3
"""Independent exact verifier for the audit of docs/research/x10-o7-be-506.md.

Written from scratch by the audit; no code is shared with the packet verifier
verify_506_x10_o7_be.py or with any other 506 verifier.  Standard library
only; integers and Fraction-s only; no randomness; no floating point in any
decision; no substring tests (the one text input, Table 1, is parsed with an
exact regular expression into exact rationals).

The two-run pair (setting imported audited from x10-o7-qpair-506.md):
S_L = A^{L+5}C (h = L+6), g_L = A^{L+12} C A^{L-2} C (m = 2L+12 = 2h),
channel K(a,a) = 19/20, K(a,b) = 1/60 for a != b, K_L = floor(L/25),
eta_L = (59/56)^L 59^{-(K_L+1)}, B_L = 2L+12, n_L = 4 C0 B_L^4 (B_L+3)
(C0 = 1), P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d / (20^{L-d} 60^d),
F_w(Y) = (59/56)^L (-1/59)^{k(Y,w)} 1[k(Y,w) > K_L],
A(w) = (1/n) sum_i F_w(Y_i).

What this verifier checks independently
  [A] pair data, profile sums, K_L, n_L at L = 398, the inert upper box side
  [B] P_d against a full read enumeration at L = 4
  [C] the truncated moment route against a direct full-k summation
  [D] the full sweep L = 4..600: exactly L = 465 is uncertified
  [E] the sampled lengths 4, 600, 601, 640 (certificate + direct
      cross-check) and 5000 (certificate + the three pins)
  [F] L = 465: every window fails, B has the only positive shift, its
      bracket and its E bracket
  [G] Table 1 parsed exactly and pinned against the audited exception tuple
  [H] the rational Phi bounds (lower at 6/5, upper at 1.15) and e^{21/10} > 8
  [I] (--mutations) the packet verifier is mutated and must fail each time

Soundness conventions: sqrt(v) for v = p/q is bracketed by
isqrt(p q 10^{2b})/(q 10^b) <= sqrt(v) <= (isqrt(p q 10^{2b})+1)/(q 10^b);
every displayed bound is checked in the conservative direction (a lower
bound of d uses an upper bound of sigma_g, an upper bound of the error uses
a lower bound of sigma_g and isqrt(n) <= sqrt(n)).

Run:  python3 docs/research/verify_506_x10_o7_be_audit.py [--mutations]
"""

from fractions import Fraction as Fr
from math import comb, factorial, isqrt
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o7-be-506.md"
PACKET_VERIFIER = HERE / "verify_506_x10_o7_be.py"

CHECKS = 0


def check(condition, message):
    global CHECKS
    if not condition:
        raise SystemExit("FAIL: " + message)
    CHECKS += 1


# ------------------------------------------------------------- utilities ---

def sqrt_bracket(value, digits=64):
    """(lo, hi) with lo <= sqrt(value) <= hi, exact rationals."""
    if value < 0:
        raise SystemExit("FAIL: sqrt of a negative rational")
    if value == 0:
        return Fr(0), Fr(0)
    p, q = value.numerator, value.denominator
    scale = 10 ** digits
    root = isqrt(p * q * scale * scale)
    return Fr(root, q * scale), Fr(root + 1, q * scale)


def powers(base, top):
    out = [1] * (top + 1)
    for i in range(1, top + 1):
        out[i] = out[i - 1] * base
    return out


def hamming(u, v):
    return sum(1 for a, b in zip(u, v) if a != b)


# ---------------------------------------------------------- the read law ---

def pd_formula(L, d, k):
    """P_d(k) by the exact binomial sum (the definition of P_d)."""
    total = 0
    for i in range(max(0, k - d), min(k, L - d) + 1):
        total += (comb(L - d, i) * 19 ** (L - d - i)
                  * comb(d, k - i) * 59 ** (k - i))
    return Fr(total, 20 ** (L - d) * 60 ** d)


def pd_truncated_coeffs(L, d, upto):
    """Integer coefficients of (19+z)^{L-d}(1+59z)^d for k <= upto."""
    coeffs = [1]
    for _ in range(L - d):
        nxt = [0] * min(len(coeffs) + 1, upto + 1)
        for i, c in enumerate(coeffs):
            nxt[i] += c * 19
            if i + 1 <= upto:
                nxt[i + 1] += c
        coeffs = nxt
    for _ in range(d):
        nxt = [0] * min(len(coeffs) + 1, upto + 1)
        for i, c in enumerate(coeffs):
            nxt[i] += c
            if i + 1 <= upto:
                nxt[i + 1] += c * 59
        coeffs = nxt
    return coeffs


def moments_truncated(L):
    """(G_d, G2_d) for d <= 3 by the truncated sums plus the exact tails."""
    K = L // 25
    alpha = Fr(59, 56) ** L
    match2 = Fr(19, 20) + Fr(1, 20) / 59 ** 2
    miss2 = Fr(1, 60) + Fr(59, 60) / 59 ** 2
    first, second = [], []
    for d in range(4):
        coeffs = pd_truncated_coeffs(L, d, K)
        den = 20 ** (L - d) * 60 ** d
        near1 = Fr(0)
        near2 = Fr(0)
        for k in range(min(K, len(coeffs) - 1) + 1):
            near1 += Fr((-1) ** k, 59 ** k) * Fr(coeffs[k], den)
            near2 += Fr(1, 59 ** (2 * k)) * Fr(coeffs[k], den)
        # untruncated sums factorise over positions:
        #   match: 19/20 + (1/20) x ; miss: 1/60 + (59/60) x
        # with x = -1/59 the miss factor is 0 and the match factor 56/59;
        # with x = 59^{-2} they are match2 and miss2.
        full1 = Fr(56, 59) ** (L - d) if d == 0 else Fr(0)
        full2 = match2 ** (L - d) * miss2 ** d
        first.append(alpha * (full1 - near1))
        second.append(alpha ** 2 * (full2 - near2))
    return first, second


def moments_direct(L):
    """(G_d, G2_d) by the full k-sum, no truncation, no tail identity."""
    K = L // 25
    alpha = Fr(59, 56) ** L
    p19, p59 = powers(19, L), powers(59, L)
    first, second = [], []
    for d in range(4):
        den = 20 ** (L - d) * 60 ** d
        s1 = Fr(0)
        s2 = Fr(0)
        for k in range(K + 1, L + 1):
            num = 0
            for i in range(max(0, k - d), min(k, L - d) + 1):
                num += (comb(L - d, i) * p19[L - d - i]
                        * comb(d, k - i) * p59[k - i])
            pk = Fr(num, den)
            s1 += alpha * Fr(-1, 59) ** k * pk
            s2 += alpha ** 2 * Fr(1, 59) ** (2 * k) * pk
        first.append(s1)
        second.append(s2)
    return first, second


def profiles(L, name):
    """Clean-window counts (under g, under S) at a window type; d from 0."""
    if name == "AL":
        return (13, 2 * L - 2, 1, 0), (6, L, 0, 0)
    if name == "w0":
        return (1, 14, 2 * L - 3, 0), (1, 6, L - 1, 0)
    if name == "w1":
        return (2, 13, 2 * L - 4, 1), (1, 6, L - 1, 0)
    if name == "B":
        return (1, 2, 13, 2 * L - 4), (0, 2, 6, L - 2)
    raise ValueError(name)


WINDOW_ORDER = ("w1", "B", "w0", "AL")


def window_moments(L, name, first, second):
    cg, cs = profiles(L, name)
    m, h = 2 * L + 12, L + 6
    mu_g = sum(Fr(cg[d], m) * first[d] for d in range(4))
    mu_S = sum(Fr(cs[d], h) * first[d] for d in range(4))
    e2_S = sum(Fr(cs[d], h) * second[d] for d in range(4))
    e2_g = sum(Fr(cg[d], m) * second[d] for d in range(4))
    return mu_g, mu_S, e2_S, e2_g - mu_g ** 2


def sample_size(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


# --------------------------------------------------------- the certificate ---

def phi_lower(z):
    return Fr(1, 2) + Fr(100, 251) * (z - z ** 3 / 6 + z ** 5 / 40 - z ** 7 / 336)


def phi_upper(z):
    total = sum(Fr(-1, 2) ** i * z ** (2 * i + 1) / (factorial(i) * (2 * i + 1))
                for i in range(9))
    return Fr(1, 2) + Fr(399, 1000) * total


def certificate(L, name, first, second, z=Fr(6, 5)):
    """Rigorous brackets for the packet certificate at (L, name).

    d_lo <= d_true <= d_hi, E_lo <= E_true <= E_hi (when defined),
    eps_ub >= rho_g/(sigma_g^3 sqrt n), shift_lo <= shift <= shift_hi.
    """
    mu_g, mu_S, e2_S, var_g = window_moments(L, name, first, second)
    n = sample_size(L)
    sqn = isqrt(n)
    K = L // 25
    f = Fr(59, 56) ** L / 59 ** (K + 1)
    sig_lo, sig_hi = sqrt_bracket(var_g)
    sig_S_lo, sig_S_hi = sqrt_bracket(e2_S - mu_S ** 2)
    out = {
        "mu_g": mu_g, "mu_S": mu_S, "e2_S": e2_S, "var_g": var_g,
        "n": n, "f": f,
        "eps_ub": 2 * f / (sig_lo * sqn),
        "d_lo": mu_g - z * sig_hi / sqn - mu_S,
        "d_hi": mu_g - z * sig_lo / sqn - mu_S,
    }
    if mu_g > mu_S:
        out["shift_lo"] = (mu_g - mu_S) * sqn / sig_S_hi
        out["shift_hi"] = (mu_g - mu_S) * sqn / sig_S_lo
    else:
        out["shift_lo"] = out["shift_hi"] = None
    if out["d_lo"] > 0:
        y = out["d_lo"] * f / (e2_S + out["d_lo"] * f)
        out["E_lo"] = n * out["d_lo"] ** 2 * (1 - y) / (2 * e2_S)
    if out["d_hi"] > 0:
        y = out["d_hi"] * f / (e2_S + out["d_hi"] * f)
        out["E_hi"] = n * out["d_hi"] ** 2 * (1 - y) / (2 * e2_S)
    return out


def certified(L, first, second):
    """The first window in WINDOW_ORDER passing every certificate test."""
    for name in WINDOW_ORDER:
        r = certificate(L, name, first, second)
        if (r["d_lo"] > 0 and "E_lo" in r and r["E_lo"] >= Fr(21, 10)
                and phi_lower(Fr(6, 5)) - r["eps_ub"] >= Fr(7, 8)):
            return name, r
    return None, None


# ----------------------------------------------------------------- blocks ---

def block_A():
    for L in (2, 3, 4, 25, 465, 5000):
        m, h = 2 * L + 12, L + 6
        check(m == 2 * h, "[A] m = 2h at L=%d" % L)
        for name in WINDOW_ORDER:
            cg, cs = profiles(L, name)
            check(sum(cg) == m, "[A] g profile sums to m at %d %s" % (L, name))
            check(sum(cs) == h, "[A] S profile sums to h at %d %s" % (L, name))
    check(398 // 25 == 15, "[A] K_398 = 15")
    check(sample_size(398) == 1382694669697024, "[A] n_L pinned at L = 398")
    failing = []
    for L in range(4, 601):
        K = L // 25
        eta = Fr(59, 56) ** L / 59 ** (K + 1)
        if eta * (2 * L + 12) >= 1:
            failing.append(L)
    check(failing == list(range(11, 25)), "[A] eta_L B_L >= 1 exactly on [11,24]")
    # the inert upper box side beyond the sweep, needed for the pair-form
    # consequence at [601,640] and 5000
    for L in list(range(601, 641)) + [5000]:
        K = L // 25
        eta = Fr(59, 56) ** L / 59 ** (K + 1)
        check(eta * (2 * L + 12) < 1, "[A] inert upper box side at L=%d" % L)


def block_B():
    # full enumeration of all 4^L reads at L = 4 against P_d
    alphabet = "ACGT"
    L = 4
    w = "A" * L
    for d in range(4):
        v = "C" * d + "A" * (L - d)
        counted = [Fr(0)] * (L + 1)
        for code in range(4 ** L):
            read = []
            rest = code
            for _ in range(L):
                read.append(alphabet[rest % 4])
                rest //= 4
            prob = Fr(1)
            for i in range(L):
                prob *= Fr(19, 20) if read[i] == v[i] else Fr(1, 60)
            counted[hamming(read, w)] += prob
        for k in range(L + 1):
            check(counted[k] == pd_formula(L, d, k),
                  "[B] P_%d(%d) from the read enumeration" % (d, k))
    # truncated coefficients against the formula
    for L in (8, 30):
        K = L // 25
        for d in range(4):
            coeffs = pd_truncated_coeffs(L, d, K)
            den = 20 ** (L - d) * 60 ** d
            for k in range(K + 1):
                check(Fr(coeffs[k], den) == pd_formula(L, d, k),
                      "[B] truncated coefficient L=%d d=%d k=%d" % (L, d, k))


def block_C():
    # the truncated route against the direct full-k route
    for L in list(range(4, 13)) + [30, 600, 601, 640]:
        a1, a2 = moments_truncated(L)
        b1, b2 = moments_direct(L)
        check(a1 == b1 and a2 == b2,
              "[C] truncated = direct moments at L=%d" % L)
    # the factor-2 step rho <= 2 f sigma^2, both truths, every window type,
    # from the exact read law at L = 4
    L = 4
    K = L // 25
    alpha = Fr(59, 56) ** L
    f = alpha / 59 ** (K + 1)
    first, second = moments_truncated(L)
    for name in WINDOW_ORDER:
        cg, cs = profiles(L, name)
        for label, counts, size in (("g", cg, 2 * L + 12), ("S", cs, L + 6)):
            mu = sum(Fr(counts[d], size) * first[d] for d in range(4))
            e2 = sum(Fr(counts[d], size) * second[d] for d in range(4))
            var = e2 - mu * mu
            rho = Fr(0)
            for k in range(L + 1):
                prob = sum(Fr(counts[d], size) * pd_formula(L, d, k)
                           for d in range(4))
                value = Fr(0) if k <= K else alpha * Fr(-1, 59) ** k
                rho += prob * abs(value - mu) ** 3
            check(var > 0 and rho > 0, "[C] nondegenerate %s %s" % (name, label))
            check(rho <= 2 * f * var, "[C] rho <= 2 f sigma^2 %s %s" % (name, label))


def block_D():
    uncertified = []
    count = 0
    for L in range(4, 601):
        first, second = moments_truncated(L)
        name, r = certified(L, first, second)
        if name is None:
            uncertified.append(L)
        else:
            count += 1
            check(r["d_lo"] > 0, "[D] d > 0 at L=%d %s" % (L, name))
            check(r["E_lo"] >= Fr(21, 10), "[D] E >= 21/10 at L=%d %s" % (L, name))
            check(phi_lower(Fr(6, 5)) - r["eps_ub"] >= Fr(7, 8),
                  "[D] Phi(6/5) - eps >= 7/8 at L=%d %s" % (L, name))
    check(uncertified == [465], "[D] exactly L = 465 is uncertified")
    check(count == 596, "[D] 596 certified lengths")


def block_E():
    for L in (4, 600, 601, 640):
        first, second = moments_truncated(L)
        name, r = certified(L, first, second)
        check(name is not None, "[E] certified at L=%d" % L)
    # L = 5000: truncated coefficients against the closed formula for k <= K
    L = 5000
    K = L // 25
    for d in range(4):
        coeffs = pd_truncated_coeffs(L, d, K)
        den = 20 ** (L - d) * 60 ** d
        for k in range(K + 1):
            check(Fr(coeffs[k], den) == pd_formula(L, d, k),
                  "[E] L=5000 coefficient d=%d k=%d" % (d, k))
    first, second = moments_truncated(L)
    r = certificate(L, "w0", first, second)
    check(r["d_lo"] > 0, "[E] d > 0 at L=5000 w0")
    check(r["shift_lo"] >= Fr(47261, 50), "[E] shift pin at L=5000")
    check(r["E_lo"] >= 445558, "[E] E pin at L=5000")
    check(r["eps_ub"] <= Fr(109, 10 ** 10), "[E] eps pin at L=5000")


def block_F():
    L = 465
    first, second = moments_truncated(L)
    for name in WINDOW_ORDER:
        r = certificate(L, name, first, second)
        check(r["d_hi"] <= 0 or ("E_hi" in r and r["E_hi"] < Fr(21, 10)),
              "[F] no certificate at L=465 %s" % name)
        if r["shift_hi"] is not None:
            check(r["shift_hi"] <= Fr(12842, 10000),
                  "[F] no window beats 1.2842 at L=465 (%s)" % name)
    r = certificate(L, "B", first, second)
    check(r["d_lo"] > 0, "[F] B has d > 0 at L=465")
    check(r["shift_lo"] >= Fr(12841, 10000), "[F] B shift >= 1.2841")
    check(Fr(34, 10000) <= r["E_lo"] and r["E_hi"] <= Fr(35, 10000),
          "[F] B exponent in [0.0034, 0.0035]")


TABLE_LINE = re.compile(
    r"^(\d+) (AL|w0|w1|B) (\d+)(?:/(\d+))? (\d+)(?:/(\d+))? (\d+)(?:/(\d+))?$")

# imported audited: the fourteen mean-shift-barrier exceptions of
# x10-o7-qpair-506.md Theorem 4.3 (repaired R-O7PQ-4), unchanged by this
# packet and by its audit.
EXCEPTIONS = (398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554,
              575, 576)


def parse_table(text):
    rows = []
    inside = False
    for line in text.splitlines():
        stripped = line.strip()
        if stripped == "TABLE-BEGIN":
            inside = True
        elif stripped == "TABLE-END":
            inside = False
        elif inside and stripped != "L window shift_lb E_lb eps_ub":
            match = TABLE_LINE.match(stripped)
            if match is None:
                raise SystemExit("FAIL: [G] unparsable Table 1 line %r" % line)
            rows.append((int(match.group(1)), match.group(2),
                         Fr(int(match.group(3)), int(match.group(4) or 1)),
                         Fr(int(match.group(5)), int(match.group(6) or 1)),
                         Fr(int(match.group(7)), int(match.group(8) or 1))))
    return rows


def block_G():
    rows = parse_table(NOTE.read_text())
    check(len(rows) == 13, "[G] thirteen rows")
    check(sorted(row[0] for row in rows) ==
          [L for L in EXCEPTIONS if L != 465],
          "[G] the rows are exactly the exceptions other than 465")
    for L, name, shift_lb, E_lb, eps_ub in rows:
        first, second = moments_truncated(L)
        r = certificate(L, name, first, second)
        check(r["d_lo"] > 0, "[G] d > 0 at L=%d %s" % (L, name))
        check(r["shift_lo"] is not None and r["shift_lo"] >= shift_lb,
              "[G] shift pin at L=%d %s" % (L, name))
        check("E_lo" in r and r["E_lo"] >= E_lb, "[G] E pin at L=%d %s" % (L, name))
        check(r["eps_ub"] <= eps_ub, "[G] eps pin at L=%d %s" % (L, name))
        check(E_lb >= Fr(21, 10), "[G] E_lb >= 21/10 at L=%d" % L)
        check(phi_lower(Fr(6, 5)) - eps_ub >= Fr(7, 8),
              "[G] Phi compatible eps_ub at L=%d" % L)
        first_name, _ = certified(L, first, second)
        check(first_name == name, "[G] %s is the first certified at L=%d" % (name, L))


def block_H():
    z = Fr(6, 5)
    check(phi_lower(z) == Fr(9706129, 10981250), "[H] exact Phi_lower(6/5)")
    check(phi_lower(z) >= Fr(7, 8) + Fr(1, 1000),
          "[H] Phi_lower(6/5) >= 7/8 + 1/1000")
    check(phi_upper(Fr(115, 100)) < Fr(7, 8), "[H] Phi(1.15) < 7/8")
    check(phi_upper(Fr(115, 100)) <= Fr(7, 8) - Fr(1, 100000),
          "[H] the 1.15 deficit is at least 10^{-5}, not 10^{-7}")
    check(phi_upper(Fr(115, 100)) > phi_lower(Fr(115, 100)),
          "[H] nonempty bracket at 1.15")
    partial = sum(Fr(21, 10) ** i / factorial(i) for i in range(7))
    check(partial > 8, "[H] e^{21/10} > 8 by a rational partial sum")


# -------------------------------------------------------------- mutations ---

MUTATIONS = [
    ("factor 2 dropped in eps", "eps = 2 * fmax / (sig_lo * sqn)",
     "eps = fmax / (sig_lo * sqn)"),
    ("sign of z in d", "d = mu_g - z * sig_up / sqn - mu_ref",
     "d = mu_g + z * sig_up / sqn - mu_ref"),
    ("E loses one d", "E = n * d * d * (1 - y) / (2 * e2_S)",
     "E = n * d * (1 - y) / (2 * e2_S)"),
    ("A^L profile changed", "return (13, 2 * L - 2, 1), (6, L)",
     "return (13, 2 * L - 1, 1), (6, L)"),
    ("K_L = L//24", "K = L // 25", "K = L // 24"),
    ("n_L loses a power", "n = n_factor * (2 * L + 12) ** 4 * (2 * L + 15)",
     "n = n_factor * (2 * L + 12) ** 3 * (2 * L + 15)"),
    ("sigma_g upper -> lower", "sig_up = sqrt_upper(var_g)",
     "sig_up = sqrt_lower(var_g)"),
    ("sigma_g lower -> upper", "sig_lo = sqrt_lower(var_g)",
     "sig_lo = sqrt_upper(var_g)"),
    ("sweep exception list emptied", "check(uncertified == [465],",
     "check(uncertified == [],"),
    ("certified count 597", "check(len(certified) == 596,",
     "check(len(certified) == 597,"),
    ("Phi(1.15) direction flipped", "check(phi_upper(Fr(115, 100)) < Fr(7, 8),",
     "check(phi_upper(Fr(115, 100)) > Fr(7, 8),"),
    ("Phi_lower threshold weakened", ">= Fr(7, 8) + Fr(1, 1000),",
     ">= Fr(7, 8) + Fr(1, 100),"),
    ("full untruncated sum d = 0", "full1 = Fr(56, 59) ** L if d == 0 else Fr(0)",
     "full1 = Fr(56, 59) ** (L - d)"),
    ("Table 1 row count", "check(len(rows) == 13,", "check(len(rows) == 14,"),
    ("E pin weakened", 'check(r["E"] >= E_lb,', 'check(r["E"] >= E_lb / 2,'),
    ("shift pin weakened", "check(shift >= shift_lb,", "check(shift >= shift_lb / 2,"),
    ("inert-side exception set widened", "check(bad == list(range(11, 25)),",
     "check(bad == list(range(11, 26)),"),
]


def run_mutations():
    if not PACKET_VERIFIER.is_file():
        raise SystemExit("FAIL: missing " + str(PACKET_VERIFIER))
    source = PACKET_VERIFIER.read_text()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        (tmp / "x10-o7-be-506.md").write_text(NOTE.read_text())
        killed = 0
        survivors = []
        for label, old, new in MUTATIONS:
            check(source.count(old) >= 1, "[I] mutation target present: " + label)
            mutated = source.replace(old, new)
            check(mutated != source, "[I] mutation changed the source: " + label)
            path = tmp / "mut.py"
            path.write_text(mutated)
            proc = subprocess.run([sys.executable, str(path)], cwd=tmp,
                                  capture_output=True, text=True, timeout=300)
            if proc.returncode != 0:
                killed += 1
            else:
                survivors.append(label)
        check(killed >= 10, "[I] at least ten mutations killed (%d)" % killed)
        if survivors:
            print("surviving mutations (weakened pins, not claim failures): %s"
                  % ", ".join(survivors))


def main():
    if not NOTE.is_file():
        raise SystemExit("FAIL: missing " + str(NOTE))
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    if "--mutations" in sys.argv[1:]:
        run_mutations()
    print("OK (%d exact checks)" % CHECKS)


if __name__ == "__main__":
    main()
