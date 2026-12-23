#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-forceshort2-506.md (#506 milestone 2).

Standard library only, exact integers, no randomness, no floating point in any
decision.  The engine is the definitional `d = q` two-arc model: a binary
`q`-periodic word `p` is laid out as `w = p^infinity[:m]` with `m = G + q`,
`P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`, `S = w + v + z`, `T = w + w`, and the
defect is the exact circular pair count `D_s = n_11(S,s) - n_11(T,s)` on the
`2m`-circle (bit-mask popcounts).  `E_s = D_{s+q} - D_s`; the limit form is
`L_s(q,rho,k) = E_s` at the least `G >= s+q+k` with `G = rho (mod q)`.

Blocks
  A  Theorem LIMIT-FORM (period note) cross-checked against the definitional
     `E_s` for every `p`, every `rho`, every `k < 3q`, every `s >= k`.
  B  Exact least `S0(q,rho,t)` for `t < q`: per-`q` maxima, digest, and
     `S0 <= q+t-1` case by case.
  C  Exact least `S0(q,rho,k)` at non-orbit `(rho,k)`: per-`q` maxima for
     `k >= q`, and the orbit contrast (the large values sit at `rho = k mod q`).
  D  Window cover arithmetic: the exact set identity for the `S0 <= s0` cover,
     its containment of the MID-COVER range, and the counts of covered window
     instances.
  E  Arithmetic of the implication `S0 <= q-1 (non-orbit) => window covered
     for G >= 6q-3`, including the `L` side condition.
  F  Short-end arithmetic: the SHORT-CLOSE-ALL side conditions at `d = q` and
     the SHORT-FORCE side conditions at `d = 2q, 3q`.

Every count is pinned; a block failure raises `CheckError` and `main` returns
nonzero.  `--deep` widens the ranges, `--mutate` asserts that each named
semantic mutation is rejected.
"""

import sys

DEEP = "--deep" in sys.argv
MUTATE = "--mutate" in sys.argv
PRINT_PINS = "--print-pins" in sys.argv

CHECKS = 0


class CheckError(Exception):
    pass


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckError(msg)


# ---------------------------------------------------------------- word engine

def rot(value, shift, width):
    shift %= width
    if shift == 0:
        return value
    mask = (1 << width) - 1
    return ((value << shift) | (value >> (width - shift))) & mask


def repeat_word(p, q, length):
    geom = 0
    for j in range((length + q - 1) // q):
        geom |= 1 << (j * q)
    return (p * geom) & ((1 << length) - 1)


def defect_pair(S, T, s, m):
    width = 2 * m
    return ((S & rot(S, s, width)).bit_count()
            - (T & rot(T, s, width)).bit_count())


def e_defect(p, q, rho, k, s, G):
    """E_s at the explicit d = q instance with parameters (G, rho, k)."""
    m = G + q
    w = repeat_word(p, q, m)
    P = w & ((1 << G) - 1)
    v = (w >> G) & ((1 << (m - G)) - 1)
    z = rot(P, k, G)
    S = w | (v << m) | (z << (2 * m - G))
    T = w | (w << m)
    D = defect_pair(S, T, s, m)
    return defect_pair(S, T, s + q, m) - D


def limit_G(s, q, k, rho):
    need = s + q + k
    return need + ((rho - need) % q)


def limit_form(p, q, rho, k, s):
    """Theorem LIMIT-FORM (period note): L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))."""
    def F(a):
        return ((p >> ((a + k) % q)) & 1) - ((p >> (a % q)) & 1)

    def Delta(j):
        return ((p >> ((j + rho) % q)) & 1) - ((p >> (j % q)) & 1)

    R = sum(F(c) * F(c + s) for c in range(q))
    return -R + sum(Delta(j) * (F(s + j) - F(rho - s + j)) for j in range(q))


def eval_limit(p, q, rho, k, s):
    return e_defect(p, q, rho, k, s, limit_G(s, q, k, rho))


def form_coeffs(q, rho, k, s, engine):
    """Multilinear quadratic form of L_s: (c, linear, quadratic) by basis values."""
    def val(word):
        return engine(word, q, rho, k, s)
    c = val(0)
    lin = [val(1 << i) - c for i in range(q)]
    quad = {}
    for i in range(q):
        for j in range(i + 1, q):
            quad[(i, j)] = val((1 << i) | (1 << j)) - c - lin[i] - lin[j]
    return c, lin, quad


def eval_form(coeffs, word):
    c, lin, quad = coeffs
    total = c
    for i, li in enumerate(lin):
        if (word >> i) & 1:
            total += li
    for (i, j), mij in quad.items():
        if ((word >> i) & 1) and ((word >> j) & 1):
            total += mij
    return total


def minperiod_table(q):
    table = []
    for word in range(1 << q):
        value = q
        for t in range(1, q + 1):
            if q % t:
                continue
            if all(((word >> i) & 1) == ((word >> ((i + t) % q)) & 1) for i in range(q)):
                value = t
                break
        table.append(value)
    return table


def exact_s0(q, rho, k, cap, engine=eval_limit):
    """Least S with no primitive p zero on L_1..L_S; None if not reached by cap."""
    period = minperiod_table(q)
    survivors = list(range(1 << q))
    for s in range(1, cap + 1):
        coeffs = form_coeffs(q, rho, k, s, engine)
        survivors = [w for w in survivors if eval_form(coeffs, w) == 0]
        if not any(period[w] == q for w in survivors):
            return s
    return None


def is_orbit(q, k, rho):
    return k % q == 0 or k % q == rho % q


# ---------------------------------------------------------------------- blocks

def block_a():
    total = 0
    for q in range(2, 5 if not DEEP else 6):
        for rho in range(q):
            for k in range(1, 3 * q):
                for s in range(k, 3 * q):
                    G = limit_G(s, q, k, rho)
                    for p in range(1 << q):
                        check(limit_form(p, q, rho, k, s) == e_defect(p, q, rho, k, s, G),
                              "LIMIT-FORM mismatch at %r" % ((q, rho, k, s, p),))
                        total += 1
    return {"limit_form_checks": total}


def block_b():
    maxima = []
    digest = 0
    values = 0
    for q in range(2, 10 if not DEEP else 11):
        top = 0
        for rho in range(q):
            for t in range(1, q):
                S0 = exact_s0(q, rho, t, q + t - 1)
                check(S0 is not None, "S0 not reached at %r" % ((q, rho, t),))
                check(S0 <= q + t - 1, "S0 > q+t-1 at %r" % ((q, rho, t),))
                top = max(top, S0)
                digest = (digest * 1000003 + S0 * 97 + rho * 7 + t) % (1 << 61)
                values += 1
        maxima.append(top)
    return {"values": values, "maxima": tuple(maxima), "digest": digest}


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
                S0 = exact_s0(q, rho, k, q + k - 1)
                check(S0 is not None, "S0 not reached at %r" % ((q, rho, k),))
                if k % q == rho:
                    best_orbit = max(best_orbit, S0)
                elif k < q:
                    best_low = max(best_low, S0)
                else:
                    best_high = max(best_high, S0)
                    check(S0 <= q - 1, "non-orbit S0 > q-1 at %r" % ((q, rho, k),))
                cases += 1
        rows_low.append(best_low)
        rows_high.append(best_high)
        rows_orbit.append(best_orbit)
    # explicit witnesses at q = 6, k = 59: the orbit rho = 5 against rho = 4
    orbit_witness = exact_s0(6, 5, 59, 6 + 59 - 1)
    nonorbit_witness = exact_s0(6, 4, 59, 6 + 59 - 1)
    check(orbit_witness is not None and nonorbit_witness is not None,
          "witness not reached")
    return {"cases": cases, "nonorbit_k_lt_q_maxima": tuple(rows_low),
            "nonorbit_k_ge_q_maxima": tuple(rows_high),
            "orbit_maxima": tuple(rows_orbit),
            "orbit_witness": orbit_witness, "nonorbit_witness": nonorbit_witness}


def window_edges(G, k, q, rho):
    """(direct covered, mirror covered, MID-COVER covered) by the exact tables."""
    delta = (rho - k) % q
    dprime = k % q
    direct = 2 * k + delta <= G - q
    mirror = 2 * k >= G + q + dprime
    midcover = 2 * k <= G - 2 * q + 1 or 2 * k >= G + 2 * q - 1
    return direct, mirror, midcover, delta, dprime


def block_d():
    total = covered = 0
    strict = 0
    identity = 0
    for q in range(2, 25 if not DEEP else 31):
        for rho in range(q):
            for G in range(5 * q + 1, 12 * q + 1):
                if G % q != rho:
                    continue
                for k in range(1, G):
                    if is_orbit(q, k, rho):
                        continue
                    if not (2 * k > G - 2 * q + 1 and 2 * k < G + 2 * q - 1):
                        continue
                    L = (5 * (G + q)) // 6 + 1
                    if L > G:
                        continue
                    direct, mirror, midcover, delta, dprime = window_edges(G, k, q, rho)
                    total += 1
                    covered += direct or mirror
                    check(not midcover, "MID-COVER covers an in-window k at %r" % ((q, rho, G, k),))
                    # exact interval identity for the uncovered set
                    inside = G - q - delta < 2 * k < G + q + dprime
                    check(inside == (not (direct or mirror)),
                          "interval identity fails at %r" % ((q, rho, G, k),))
                    identity += 1
                    if direct or mirror:
                        strict += 1
    # The true S0 at the window instances whose k <= 3q (q <= 8): it is known
    # exactly there (block C), and it covers every such instance.
    exact_cache = {}
    exact_instances = exact_covered = 0
    for q in range(2, 9):
        for rho in range(q):
            for G in range(5 * q + 1, 12 * q + 1):
                if G % q != rho:
                    continue
                for k in range(1, 4 * q + 1):
                    if is_orbit(q, k, rho):
                        continue
                    if not (2 * k > G - 2 * q + 1 and 2 * k < G + 2 * q - 1):
                        continue
                    L = (5 * (G + q)) // 6 + 1
                    if L > G:
                        continue
                    if (q, rho, k) not in exact_cache:
                        exact_cache[(q, rho, k)] = exact_s0(q, rho, k, q + k - 1)
                    exact_instances += 1
                    if exact_cache[(q, rho, k)] <= G - q - k:
                        exact_covered += 1
    check(exact_covered == exact_instances, "true S0 fails a window instance")
    # pinned strict in-window instances: direct cover (4,0,28,11) and mirror cover
    check(window_edges(28, 11, 4, 0)[:3] == (True, False, False), "direct example")
    check(window_edges(28, 17, 4, 0)[:3] == (False, True, False), "mirror example")
    return {"window_instances": total, "s0_covered": covered,
            "interval_identity": identity, "nonvacuous": strict,
            "exact_window_instances": exact_instances,
            "exact_window_covered": exact_covered}


def least_G(threshold, rho, q):
    """Least G > threshold with G = rho (mod q)."""
    return threshold + 1 + ((rho - (threshold + 1)) % q)


def block_e():
    checks = 0
    for q in range(2, 201):
        for rho in range(q):
            for G in range(6 * q - 3, 12 * q + 1):
                if G % q != rho:
                    continue
                L = (5 * (G + q)) // 6 + 1
                if L > G:
                    continue
                for k in range(1, G):
                    if is_orbit(q, k, rho):
                        continue
                    if not (2 * k > G - 2 * q + 1 and 2 * k < G + 2 * q - 1):
                        continue
                    if 2 * k > G:      # use REFL: check the half k <= G/2
                        continue
                    s0 = k + ((rho - k) % q)
                    check(2 * q - 2 + k <= G, "S0<=q-1 does not reach G at %r" % ((q, rho, G, k),))
                    check(s0 <= L - q - 1, "s0 outside E-system at %r" % ((q, rho, G, k, L),))
                    checks += 2
    return {"inequalities": checks}


def block_f():
    checks = 0
    for q in range(2, 201):
        for rho in range(q):
            # d = q: the audited SHORT-CLOSE-ALL side conditions
            G = least_G(5 * q, rho, q)
            L = (5 * (G + q)) // 6 + 1
            check(L <= G, "L > G at d=q")
            for t in range(1, q):
                if t % q == 0 or (rho - t) % q == 0:
                    continue
                check(q + t - 1 <= L - q - 1, "S0 bound outside E-system at %r" % ((q, t),))
                check(G >= (q + t - 1) + q + t, "G condition fails at %r" % ((q, t),))
                checks += 2
            # d = 2q and 3q: the audited SHORT-FORCE side conditions
            for D0 in (2, 3):
                d = q * D0
                G = least_G(5 * d, rho, q)
                L = (5 * (G + d)) // 6 + 1
                s0 = 8 * q + 1 + ((rho - (8 * q + 1)) % q)
                check(s0 <= 9 * q, "s0 > 9q")
                check(s0 == G - (5 * D0 - 8) * q, "s0 != G-(5D0-8)q at %r" % ((q, rho, D0),))
                check(s0 <= L - q - 1, "SHORT-FORCE s0 outside E-system at %r" % ((q, rho, D0),))
                for t in range(1, q):
                    if (G - t) % q == 0:
                        continue
                    check(G >= s0 + q + t, "SHORT-FORCE G condition fails at %r" % ((q, rho, D0, t),))
                    checks += 3
    return {"inequalities": checks}


BLOCKS = {"A": block_a, "B": block_b, "C": block_c, "D": block_d, "E": block_e, "F": block_f}


# ---------------------------------------------------------------------- pins

PINS = {
    "A": {"limit_form_checks": 5208},
    "B": {"values": 240, "maxima": (1, 2, 3, 5, 5, 9, 9, 13),
          "digest": 1101527312327223081},
    "C": {"cases": 336, "nonorbit_k_lt_q_maxima": (1, 1, 2, 5, 4, 9),
          "nonorbit_k_ge_q_maxima": (1, 1, 2, 3, 4, 5),
          "orbit_maxima": (4, 7, 10, 13, 16, 19),
          "orbit_witness": 58, "nonorbit_witness": 4},
    "D": {"window_instances": 57816, "s0_covered": 12276,
          "interval_identity": 57816, "nonvacuous": 12276,
          "exact_window_instances": 712, "exact_window_covered": 712},
    "E": {"inequalities": 31799804},
    "F": {"inequalities": 21173600},
}

DEEP_PINS = {
    "A": {"limit_form_checks": 22008},
    "B": {"values": 330, "maxima": (1, 2, 3, 5, 5, 9, 9, 13, 13),
          "digest": 2158045671333637497},
    "C": {"cases": 504, "nonorbit_k_lt_q_maxima": (1, 1, 2, 5, 4, 9, 9),
          "nonorbit_k_ge_q_maxima": (1, 1, 2, 3, 4, 5, 6),
          "orbit_maxima": (4, 7, 10, 13, 16, 19, 22),
          "orbit_witness": 58, "nonorbit_witness": 4},
    "D": {"window_instances": 115427, "s0_covered": 25382,
          "interval_identity": 115427, "nonvacuous": 25382,
          "exact_window_instances": 712, "exact_window_covered": 712},
}


# ------------------------------------------------------------------ mutations

def mutate_limit_form(p, q, rho, k, s):
    """Wrong variant: R(s) replaced by R(s+1)."""
    def F(a):
        return ((p >> ((a + k) % q)) & 1) - ((p >> (a % q)) & 1)

    def Delta(j):
        return ((p >> ((j + rho) % q)) & 1) - ((p >> (j % q)) & 1)

    R = sum(F(c) * F(c + s + 1) for c in range(q))
    return -R + sum(Delta(j) * (F(s + j) - F(rho - s + j)) for j in range(q))


def mutate_s0_primitive(q, rho, k, cap):
    """Wrong variant: primitive filter dropped (the constant words survive)."""
    survivors = list(range(1 << q))
    for s in range(1, cap + 1):
        coeffs = form_coeffs(q, rho, k, s, eval_limit)
        survivors = [w for w in survivors if eval_form(coeffs, w) == 0]
        if not survivors:
            return s
    return None


def mutate_window(G, k, q, rho):
    """Wrong variant: s0 taken without the residue (s0 = k)."""
    delta = (rho - k) % q
    direct = 2 * k + delta <= G - q
    mirror = 2 * k >= G + q + k % q
    return direct or mirror, 2 * k + (q - 1) <= G - q or 2 * k >= G + q


def mutate_short_s0(q, rho, D0):
    """Wrong variant: SHORT-FORCE s0 without the residue offset."""
    G = least_G(5 * q * D0, rho, q)
    return 8 * q + 1, G - (5 * D0 - 8) * q


def run_mutations():
    caught = 0
    total = 0

    # M1: LIMIT-FORM with R(s+1)
    total += 1
    found = False
    for q in range(2, 5):
        for rho in range(q):
            for k in range(1, 3 * q):
                for s in range(k, 3 * q):
                    G = limit_G(s, q, k, rho)
                    for p in range(1 << q):
                        if mutate_limit_form(p, q, rho, k, s) != e_defect(p, q, rho, k, s, G):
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
    caught += found

    # M2: primitive filter dropped (the constant words then survive forever)
    total += 1
    caught += mutate_s0_primitive(8, 2, 5, 50) is None

    # M3: cover with s0 = k (no residue) -- must disagree with the exact table
    total += 1
    disagreements = 0
    for q in range(4, 9):
        for rho in range(q):
            for G in range(5 * q + 1, 8 * q + 1):
                if G % q != rho:
                    continue
                for k in range(1, G):
                    if is_orbit(q, k, rho):
                        continue
                    if not (2 * k > G - 2 * q + 1 and 2 * k < G + 2 * q - 1):
                        continue
                    correct, _, _, _, _ = window_edges(G, k, q, rho)
                    wrong, wrong_mid = mutate_window(G, k, q, rho)
                    if correct != wrong:
                        disagreements += 1
    caught += disagreements > 0
    check(disagreements > 0, "M3 survivor")

    # M4: SHORT-FORCE s0 without the residue offset
    total += 1
    disagreements = 0
    for q in range(2, 30):
        for rho in range(q):
            for D0 in (2, 3):
                wrong, right = mutate_short_s0(q, rho, D0)
                if wrong != right:
                    disagreements += 1
    caught += disagreements > 0
    check(disagreements > 0, "M4 survivor")

    return {"caught": caught, "total": total}


def main():
    if MUTATE:
        result = run_mutations()
        if result["caught"] != result["total"]:
            print("FAIL x10-o3-forceshort2 mutate %d/%d" % (result["caught"], result["total"]))
            return 1
        print("OK x10-o3-forceshort2 mutate %d/%d" % (result["caught"], result["total"]))
        return 0

    pins = DEEP_PINS if DEEP else PINS
    names = ["A", "B", "C", "D"] + ([] if DEEP else ["E", "F"])
    out = {}
    for name in names:
        try:
            result = BLOCKS[name]()
        except CheckError as error:
            print("FAIL x10-o3-forceshort2 block %s: %s" % (name, error))
            return 1
        out[name] = result
        pin = pins.get(name)
        if pin is not None and not PRINT_PINS:
            if result != pin:
                print("FAIL x10-o3-forceshort2 block %s pin: %r != %r"
                      % (name, result, pin))
                return 1
    if PRINT_PINS:
        print(repr(out))
        return 0
    print("OK x10-o3-forceshort2 %s %s" % ("deep" if DEEP else "default", CHECKS))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
