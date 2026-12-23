#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-forceshort2-506.md (#506 milestone 2).

Written from scratch for the independent audit
`research/506-s50-o3forceshort2audit-20261223`; no code is shared with the
packet verifier `verify_506_x10_o3_forceshort2.py`.  Standard library only,
exact integers, no randomness, no floating point in any decision.

Model (definitional, written on tuples): a binary `q`-periodic word `p` is
laid out as `w = p^infinity[:m]` with `m = G + q`, `P = w[:G]`,
`v = w[G:m]`, `z[i] = P[(i-k) mod G]`, `S = w + v + z`, `T = w + w`, and
`D_s = #11(S,s) - #11(T,s)` on the `2m` circle; `E_s = D_{s+q} - D_s`.
The limit form `L_s` is evaluated from the published formula
`L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))` for `s >= k` (its proved
range) and from the definitional `E_s` at the least limit `G` for `s < k`;
block A cross-checks the formula against the definition in its range.

Blocks (each pin is the value claimed by the audited note):
  A  LIMIT-FORM against the definitional `E_s`: 5208 (deep 22008).
  B  exact `S0(q,rho,t)`, `t < q`, `q <= 9`: 240 values (deep 330),
     maxima (1,2,3,5,5,9,9,13) and digest 1101527312327223081.
  C  exact `S0(q,rho,k)`, `k <= 3q`: 336 cases (deep 504), the three
     maxima rows and the pinned witnesses `S0(6,5,59) = 58`,
     `S0(6,4,59) = 4`.
  D  the `d = q` window: 57816 instances (deep 115427), 12276 covered by
     `S0 <= s0` (deep 25382), 0 by MID-COVER, 57816 interval identities,
     the exact `S0` covers 712/712; the `L` side condition, omitted by the
     packet verifier, is checked here for every covered instance.
  E  the arithmetic of the `NONORBIT-S0` cover: 15899902 window pairs
     (`k <= G/2`, `G >= 6q-3`), hence 31799804 inequalities, 0 violations.
  F  the short-end arithmetic: 21173600 in the packet's counting
     convention (`2` per `t` at `d = q`, `3` per `t` at `d = 2q, 3q`), 0
     violations; the number of distinct conditions actually evaluated is
     reported too.

Controls (always run): a mutated limit form is rejected, the primitive
filter is shown to matter, and at `(q,rho,G,k) = (4,0,21,10)` the `s0`-based
hypothesis of Theorem MID-COVER-S0 fails while the `S0`-based reduction
still applies -- this is the witness for audit repair R-O3FS2-1.

`--deep` widens A-D (as the note does); `--quiet` only prints the summary.
"""

import sys

DEEP = "--deep" in sys.argv
QUIET = "--quiet" in sys.argv


class Failure(Exception):
    pass


CHECKS = 0


def require(cond, message):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Failure(message)


# ------------------------------------------------------- definitional engine

def repeat(word, length):
    q = len(word)
    return tuple(word[i % q] for i in range(length))


def backward_rotation(word, shift):
    """z[i] = word[(i - shift) mod n] (the C2-FORM `z = rot_k(P)`)."""
    n = len(word)
    return tuple(word[(i - shift) % n] for i in range(n))


def eleven_pairs(word, s):
    n = len(word)
    total = 0
    for i in range(n):
        if word[i] and word[(i + s) % n]:
            total += 1
    return total


def defect_e(p, q, rho, k, s, G):
    m = G + q
    w = repeat(p, m)
    P = w[:G]
    v = w[G:m]
    z = backward_rotation(P, k)
    S = w + v + z
    T = w + w
    return (eleven_pairs(S, s + q) - eleven_pairs(S, s)
            - eleven_pairs(T, s + q) + eleven_pairs(T, s))


def least_limit_G(s, q, k, rho):
    need = s + q + k
    return need + ((rho - need) % q)


def limit_form(p, q, rho, k, s):
    """Published Theorem LIMIT-FORM, evaluated directly."""
    def F(a):
        return p[(a + k) % q] - p[a % q]

    def Delta(j):
        return p[(j + rho) % q] - p[j % q]

    R = 0
    for c in range(q):
        R += F(c) * F(c + s)
    total = -R
    for j in range(q):
        total += Delta(j) * (F(s + j) - F(rho - s + j))
    return total


def limit_at_G(p, q, rho, k, s):
    return defect_e(p, q, rho, k, s, least_limit_G(s, q, k, rho))


def limit_value(word, q, rho, k, s):
    """L_s on a bitmask word: the formula for s >= k, the definition below."""
    bits = word_bits(word, q)
    if s >= k:
        return limit_form(bits, q, rho, k, s)
    return defect_e(bits, q, rho, k, s, least_limit_G(s, q, k, rho))


# ---------------------------------------------------------- exact S0 engine

def minperiods(q):
    table = []
    for word in range(1 << q):
        value = q
        for t in range(1, q + 1):
            if q % t:
                continue
            if all(((word >> i) & 1) == ((word >> ((i + t) % q)) & 1)
                   for i in range(q)):
                value = t
                break
        table.append(value)
    return table


def word_bits(word, q):
    return tuple((word >> i) & 1 for i in range(q))


def form_coefficients(q, rho, k, s):
    """(constant, linear, quadratic) coefficients of L_s by basis values."""
    def value(word):
        return limit_value(word, q, rho, k, s)

    base = value(0)
    linear = []
    for i in range(q):
        linear.append(value(1 << i) - base)
    quadratic = {}
    for i in range(q):
        for j in range(i + 1, q):
            quadratic[(i, j)] = (value((1 << i) | (1 << j))
                                 - base - linear[i] - linear[j])
    return base, linear, quadratic


def evaluate_form(coeffs, word):
    base, linear, quadratic = coeffs
    total = base
    for i, coefficient in enumerate(linear):
        if (word >> i) & 1:
            total += coefficient
    for (i, j), coefficient in quadratic.items():
        if ((word >> i) & 1) and ((word >> j) & 1):
            total += coefficient
    return total


PERIOD_TABLES = {}


def exact_s0(q, rho, k, cap):
    if q not in PERIOD_TABLES:
        PERIOD_TABLES[q] = minperiods(q)
    periods = PERIOD_TABLES[q]
    survivors = list(range(1 << q))
    for s in range(1, cap + 1):
        coeffs = form_coefficients(q, rho, k, s)
        survivors = [w for w in survivors if evaluate_form(coeffs, w) == 0]
        if not any(periods[w] == q for w in survivors):
            return s
    return None


def is_orbit(q, k, rho):
    return k % q == 0 or k % q == rho % q


def s0_value(q, rho, k):
    return k + ((rho - k) % q)


# ------------------------------------------------------------------- blocks

def block_a():
    count = 0
    for q in range(2, 6 if DEEP else 5):
        for rho in range(q):
            for k in range(1, 3 * q):
                for s in range(k, 3 * q):
                    for p in range(1 << q):
                        bits = word_bits(p, q)
                        require(limit_form(bits, q, rho, k, s)
                                == limit_at_G(bits, q, rho, k, s),
                                "LIMIT-FORM mismatch %r"
                                % ((q, rho, k, s, p),))
                        count += 1
    return count


def block_b():
    values = 0
    maxima = []
    digest = 0
    for q in range(2, 10 if not DEEP else 11):
        top = 0
        for rho in range(q):
            for t in range(1, q):
                value = exact_s0(q, rho, t, q + t - 1)
                require(value is not None, "S0 not reached at %r" % ((q, rho, t),))
                require(value <= q + t - 1, "S0 > q+t-1 at %r" % ((q, rho, t),))
                top = max(top, value)
                digest = (digest * 1000003 + value * 97 + rho * 7 + t) % (1 << 61)
                values += 1
        maxima.append(top)
    return values, tuple(maxima), digest


def block_c():
    rows_low = []
    rows_high = []
    rows_orbit = []
    cases = 0
    for q in range(2, 8 if not DEEP else 9):
        best_low = best_high = best_orbit = 0
        for rho in range(q):
            for k in range(1, 3 * q + 1):
                if k % q == 0:
                    continue
                value = exact_s0(q, rho, k, q + k - 1)
                require(value is not None, "S0 not reached at %r" % ((q, rho, k),))
                if k % q == rho:
                    best_orbit = max(best_orbit, value)
                elif k < q:
                    best_low = max(best_low, value)
                else:
                    best_high = max(best_high, value)
                    require(value <= q - 1, "non-orbit S0 > q-1 at %r" % ((q, rho, k),))
                cases += 1
        rows_low.append(best_low)
        rows_high.append(best_high)
        rows_orbit.append(best_orbit)
    orbit_witness = exact_s0(6, 5, 59, 6 + 59 - 1)
    nonorbit_witness = exact_s0(6, 4, 59, 6 + 59 - 1)
    require(orbit_witness == 58, "orbit witness %r" % (orbit_witness,))
    require(nonorbit_witness == 4, "non-orbit witness %r" % (nonorbit_witness,))
    return (cases, tuple(rows_low), tuple(rows_high), tuple(rows_orbit),
            orbit_witness, nonorbit_witness)


def block_d():
    total = direct_or_mirror = 0
    identities = 0
    for q in range(2, 25 if not DEEP else 31):
        for rho in range(q):
            for G in range(5 * q + 1, 12 * q + 1):
                if G % q != rho:
                    continue
                for k in range(1, G):
                    if is_orbit(q, k, rho):
                        continue
                    if not (G - 2 * q + 1 < 2 * k < G + 2 * q - 1):
                        continue
                    L = (5 * (G + q)) // 6 + 1
                    if L > G:
                        continue
                    total += 1
                    delta = (rho - k) % q
                    dprime = k % q
                    direct = 2 * k + delta <= G - q
                    mirror = 2 * k >= G + q + dprime
                    midcover = 2 * k <= G - 2 * q + 1 or 2 * k >= G + 2 * q - 1
                    require(not midcover, "MID-COVER inside the window %r"
                            % ((q, rho, G, k),))
                    inside = G - q - delta < 2 * k < G + q + dprime
                    require(inside == (not (direct or mirror)),
                            "interval identity %r" % ((q, rho, G, k),))
                    identities += 1
                    if direct or mirror:
                        direct_or_mirror += 1
                        # the packet verifier checks only the G side; the L side
                        # is part of Theorem MID-COVER-S0 and is checked here
                        lag = s0_value(q, rho, k) if direct else s0_value(q, rho, G - k)
                        require(lag <= L - q - 1, "L side condition %r"
                                % ((q, rho, G, k),))
    exact_instances = exact_covered = 0
    cache = {}
    for q in range(2, 9):
        for rho in range(q):
            for G in range(5 * q + 1, 12 * q + 1):
                if G % q != rho:
                    continue
                for k in range(1, 4 * q + 1):
                    if is_orbit(q, k, rho):
                        continue
                    if not (G - 2 * q + 1 < 2 * k < G + 2 * q - 1):
                        continue
                    L = (5 * (G + q)) // 6 + 1
                    if L > G:
                        continue
                    if (q, rho, k) not in cache:
                        cache[(q, rho, k)] = exact_s0(q, rho, k, q + k - 1)
                    value = cache[(q, rho, k)]
                    exact_instances += 1
                    if value <= G - q - k and value <= L - q - 1:
                        exact_covered += 1
    require(exact_covered == exact_instances,
            "true S0 fails a window instance %r" % ((exact_covered, exact_instances),))
    # Sec. 4.4: every window instance with G <= 6q-4 has k <= 4q-3
    low_G_instances = 0
    for q in range(2, 9):
        low_G_max_k = 0
        for rho in range(q):
            for G in range(5 * q + 1, 6 * q - 3):
                if G % q != rho:
                    continue
                for k in range(1, G):
                    if is_orbit(q, k, rho):
                        continue
                    if not (G - 2 * q + 1 < 2 * k < G + 2 * q - 1):
                        continue
                    L = (5 * (G + q)) // 6 + 1
                    if L > G:
                        continue
                    low_G_instances += 1
                    low_G_max_k = max(low_G_max_k, k)
        require(low_G_max_k <= 4 * q - 3,
                "G <= 6q-4 window reaches k = %r at q = %r" % (low_G_max_k, q))
    # Sec. 3.3 pinned strict examples: direct (4,0,28,11), mirror (4,0,28,17)
    require(2 * 11 + (0 - 11) % 4 <= 28 - 4
            and 28 - 8 + 1 < 2 * 11 < 28 + 8 - 1, "direct strict example")
    require(2 * 17 >= 28 + 4 + 17 % 4
            and 28 - 8 + 1 < 2 * 17 < 28 + 8 - 1, "mirror strict example")
    return total, direct_or_mirror, identities, exact_instances, exact_covered


def block_e():
    pairs = 0
    violations = 0
    for q in range(2, 201):
        for rho in range(q):
            for G in range(6 * q - 3, 12 * q + 1):
                if G % q != rho:
                    continue
                L = (5 * (G + q)) // 6 + 1
                if L > G:
                    continue
                low = max(1, (G - 2 * q + 3) // 2)
                high = min(G // 2, (G + 2 * q - 2) // 2)
                for k in range(low, high + 1):
                    if k % q == 0 or k % q == rho:
                        continue
                    pairs += 1
                    if 2 * q - 2 + k > G:
                        violations += 1
                    if s0_value(q, rho, k) > L - q - 1:
                        violations += 1
    require(violations == 0, "cover arithmetic violations: %d" % violations)
    return pairs


def block_f():
    reported = 0
    evaluated = 0
    violations = 0
    for q in range(2, 201):
        for rho in range(q):
            G = 5 * q + 1 + ((rho - 5 * q - 1) % q)
            L = (5 * (G + q)) // 6 + 1
            require(L <= G, "L > G at d=q %r" % ((q, rho),))
            evaluated += 1
            for t in range(1, q):
                if t % q == 0 or (rho - t) % q == 0:
                    continue
                reported += 2
                evaluated += 2
                if q + t - 1 > L - q - 1:
                    violations += 1
                if G < (q + t - 1) + q + t:
                    violations += 1
            for D0 in (2, 3):
                d = q * D0
                G = 5 * d + 1 + ((rho - 5 * d - 1) % q)
                L = (5 * (G + d)) // 6 + 1
                s0 = 8 * q + 1 + ((rho - 8 * q - 1) % q)
                evaluated += 3
                if s0 > 9 * q:
                    violations += 1
                if s0 != G - (5 * D0 - 8) * q:
                    violations += 1
                if s0 > L - q - 1:
                    violations += 1
                for t in range(1, q):
                    if (G - t) % q == 0:
                        continue
                    reported += 3
                    evaluated += 1
                    if G < s0 + q + t:
                        violations += 1
    require(violations == 0, "short-end arithmetic violations: %d" % violations)
    return reported, evaluated


# ----------------------------------------------------------------- controls

def controls():
    # a wrong LIMIT-FORM (R(s+1)) is rejected somewhere in the checked range
    found = False
    for q in range(2, 5):
        for rho in range(q):
            for k in range(1, 3 * q):
                for s in range(k, 3 * q):
                    for p in range(1 << q):
                        bits = word_bits(p, q)

                        def F(a, bits=bits, q=q, k=k):
                            return bits[(a + k) % q] - bits[a % q]

                        def Delta(j, bits=bits, q=q, rho=rho):
                            return bits[(j + rho) % q] - bits[j % q]

                        wrong = -sum(F(c) * F(c + s + 1) for c in range(q))
                        wrong += sum(Delta(j) * (F(s + j) - F(rho - s + j))
                                     for j in range(q))
                        if wrong != limit_at_G(bits, q, rho, k, s):
                            found = True
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found:
            break
    require(found, "mutated LIMIT-FORM survives")

    # dropping the primitive filter leaves the constant words alive forever
    survivors = list(range(1 << 8))
    for s in range(1, 51):
        coeffs = form_coefficients(8, 2, 5, s)
        survivors = [w for w in survivors if evaluate_form(coeffs, w) == 0]
    require(len(survivors) > 0, "primitive filter control vacuous")

    # the s0-based hypothesis fails where the S0-based reduction applies
    q, rho, G, k = 4, 0, 21, 10
    require(s0_value(q, rho, k) > G - q - k, "s0 witness")
    require(exact_s0(q, rho, k, q + k - 1) <= q - 1, "S0 side of the witness")
    return found


# --------------------------------------------------------------------- main

def main():
    results = {}
    results["A"] = block_a()
    results["B"] = block_b()
    results["C"] = block_c()
    results["D"] = block_d()
    results["E"] = block_e()
    results["F"] = block_f()
    controls()

    pins = {
        "A": 22008 if DEEP else 5208,
        "B_values": 330 if DEEP else 240,
        "B_maxima": ((1, 2, 3, 5, 5, 9, 9, 13, 13) if DEEP
                     else (1, 2, 3, 5, 5, 9, 9, 13)),
        "B_digest": 2158045671333637497 if DEEP else 1101527312327223081,
        "C_cases": 504 if DEEP else 336,
        "C_low": (1, 1, 2, 5, 4, 9) if not DEEP else (1, 1, 2, 5, 4, 9, 9),
        "C_high": (1, 1, 2, 3, 4, 5) if not DEEP else (1, 1, 2, 3, 4, 5, 6),
        "C_orbit": (4, 7, 10, 13, 16, 19) if not DEEP else (4, 7, 10, 13, 16, 19, 22),
        "D_total": 115427 if DEEP else 57816,
        "D_covered": 25382 if DEEP else 12276,
        "D_exact": 712,
        "E_pairs": 15899902,
        "F_reported": 21173600,
    }
    require(results["A"] == pins["A"], "A %r" % (results["A"],))
    values, maxima, digest = results["B"]
    require(values == pins["B_values"], "B values %r" % (values,))
    require(maxima == pins["B_maxima"], "B maxima %r" % (maxima,))
    require(digest == pins["B_digest"], "B digest %r" % (digest,))
    cases, low, high, orbit, ow, nw = results["C"]
    require(cases == pins["C_cases"], "C cases %r" % (cases,))
    require(low == pins["C_low"], "C low %r" % (low,))
    require(high == pins["C_high"], "C high %r" % (high,))
    require(orbit == pins["C_orbit"], "C orbit %r" % (orbit,))
    require((ow, nw) == (58, 4), "C witnesses %r" % ((ow, nw),))
    total, covered, identities, exact_instances, exact_covered = results["D"]
    require(total == pins["D_total"], "D total %r" % (total,))
    require(covered == pins["D_covered"], "D covered %r" % (covered,))
    require(identities == pins["D_total"], "D identities %r" % (identities,))
    require(exact_instances == pins["D_exact"], "D exact %r" % (exact_instances,))
    require(exact_covered == pins["D_exact"], "D exact covered %r" % (exact_covered,))
    require(results["E"] == pins["E_pairs"], "E pairs %r" % (results["E"],))
    reported, evaluated = results["F"]
    require(reported == pins["F_reported"], "F reported %r" % (reported,))

    if not QUIET:
        print("A limit-form checks      :", results["A"])
        print("B S0 values/maxima/digest:", results["B"])
        print("C S0 cases/rows/witness  :", results["C"])
        print("D window total/covered/id/exact:", results["D"])
        print("E window pairs (x2)      :", results["E"], results["E"] * 2)
        print("F reported/evaluated     :", results["F"])
    print("OK x10-o3-forceshort2-audit %s %d" % ("deep" if DEEP else "default", CHECKS))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Failure as error:
        print("FAIL x10-o3-forceshort2-audit:", error)
        raise SystemExit(1)
