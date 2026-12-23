#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-nonorbit-506.md (#506 milestone 2).

Standard library only, exact integers, no randomness, no floating point in any
decision.  Convention A is the documented two-arc convention
``z = p[k:k+G]``, i.e. ``z_x = P[(x+k) % G]`` with ``P = w[:G]``
([x10-o3-c2-506.md](x10-o3-c2-506.md) Sec. 3.2).  The instance is the
definitional ``d``-multiple one: ``m = G + d``, ``w = p^infinity[:m]``,
``v = w[G:m]``, ``S = w + v + z``, ``T = w + w``, and the defect is the exact
circular pair count ``D_s = n_11(S,s) - n_11(T,s)`` on the ``2m``-circle;
``E_s = D_{s+q} - D_s``; the limit form is
``L_s(q,rho,k) = E_s`` at the least ``G >= s+q+k`` with ``G = rho (mod q)``
(independent of ``d`` by Corollary L-IND, of ``G`` by Lemma M-IND).

Blocks
  A  Theorem FRONT-FORM (proved in the note): for ``1 <= s <= k-q-1``,
     ``L_s = -R(s) + Y(s) - RH(s) + X(s) - X_H(rho-s)``, checked at every
     word against the definitional ``L_s``.
  B  Corollary K-RED (proved): for ``k >= 2q`` and ``1 <= s <= q-1``,
     ``L_s(q,rho,k) = L_s(q,rho,k+q)`` as forms.
  C  Theorem NONORBIT-S0-RHO0 (proved): at ``rho = 0``, ``L_s = -R(s)`` for
     every ``s``, and every primitive ``p`` with ``q ∤ k`` has some
     ``1 <= s <= q-1`` with ``R(s) != 0``.
  D  No counterexample to NONORBIT-S0 for ``q <= 11``: no primitive common
     zero of ``L_1..L_{q-1}`` at any non-orbit pair, ``k in [q,3q]``
     (complete for every ``k >= q`` by B).
  E  REFUTATION of NONORBIT-S0 at ``q = 12``: five non-orbit pairs with
     pinned primitive witnesses, all ``q-1`` prefix values zero (checked
     definitionally at three ``G`` and two ``d``), the pinned exact ``S0``
     values and the maximum ``24 = 2q``.
  F  Context pins of the audited chain reproduced in convention A.

Every count is pinned in PINS (or DEEP_PINS); a block failure raises
CheckError and main returns nonzero.  --deep widens the ranges, --mutate
asserts that each named semantic mutation is rejected.
"""

import sys
from fractions import Fraction
from math import gcd

DEEP = "--deep" in sys.argv
MUTATE = "--mutate" in sys.argv

CHECKS = 0
MUT = ""


class CheckError(Exception):
    pass


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise CheckError(msg)


def mut(name):
    return MUT == name


def pin(name):
    if DEEP and name in DEEP_PINS:
        return DEEP_PINS[name]
    return PINS[name]


# ---------------------------------------------------------------- word engine

def repeat_word(p, q, length):
    geom = 0
    for j in range((length + q - 1) // q):
        geom |= 1 << (j * q)
    return (p * geom) & ((1 << length) - 1)


def rot(value, shift, width):
    """Rotate bits left by shift (bit x moves to x+shift)."""
    shift %= width
    if shift == 0:
        return value
    mask = (1 << width) - 1
    return ((value << shift) | (value >> (width - shift))) & mask


def defect_pair(S, T, s, m):
    width = 2 * m
    return ((S & rot(S, s, width)).bit_count()
            - (T & rot(T, s, width)).bit_count())


def e_defect(p, q, rho, k, s, G, d=None):
    """E_s at the instance (G, d = q D0).  Convention A: z_x = P[(x+k) % G]."""
    if d is None:
        d = q
    m = G + d
    w = repeat_word(p, q, m)
    P = w & ((1 << G) - 1)
    v = (w >> G) & ((1 << (m - G)) - 1)
    z = rot(P, -k, G)  # rot right by k: z_y = P[(y+k) % G]
    S = w | (v << m) | (z << (2 * m - G))
    T = w | (w << m)
    D = defect_pair(S, T, s, m)
    return defect_pair(S, T, s + q, m) - D


def limit_G(s, q, k, rho):
    need = s + q + k
    return need + ((rho - need) % q)


def eval_limit(p, q, rho, k, s):
    return e_defect(p, q, rho, k, s, limit_G(s, q, k, rho))


def form_coeffs(q, rho, k, s, engine=eval_limit):
    """Multilinear quadratic form of L_s by its values on weight <= 2 words."""
    def val(word):
        return engine(word, q, rho, k, s)
    c = val(0)
    lin = [val(1 << i) - c for i in range(q)]
    quad = {}
    for i in range(q):
        for j in range(i + 1, q):
            quad[(i, j)] = val((1 << i) | (1 << j)) - c - lin[i] - lin[j]
    return (c, tuple(lin), tuple(sorted(quad.items())))


def eval_form(coeffs, word):
    c, lin, quad = coeffs
    total = c
    for i, li in enumerate(lin):
        if (word >> i) & 1:
            total += li
    for (i, j), mij in quad:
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


def exact_s0(q, rho, k, cap):
    """Least S with no primitive p common zero of L_1..L_S; None past cap."""
    period = minperiod_table(q)
    forms = []
    for S in range(1, cap + 1):
        forms.append(form_coeffs(q, rho, k, S))
        if not any(period[word] == q and all(eval_form(f, word) == 0 for f in forms)
                   for word in range(1 << q)):
            return S
    return None


def R(word, q, k, s):
    """Integer-valued correlation sum_c e_c e_{c+s}, e_c = p_{c+k} - p_c in {-1,0,1}."""
    def F(a):
        return ((word >> ((a + k) % q)) & 1) - ((word >> (a % q)) & 1)
    return sum(F(c) * F(c + s) for c in range(q))


def atom(word, q, rho, k, name, t):
    def F(a):
        return ((word >> ((a + k) % q)) & 1) - ((word >> (a % q)) & 1)

    def H(a):
        return ((word >> ((a + k - rho) % q)) & 1) - ((word >> (a % q)) & 1)

    def D(a):
        return ((word >> ((a + rho) % q)) & 1) - ((word >> (a % q)) & 1)

    if name == "R":
        return sum(F(c) * F(c + t) for c in range(q))
    if name == "Y":
        return sum(F(c) * H(c + t) for c in range(q))
    if name == "RH":
        return sum(H(c) * H(c + t) for c in range(q))
    if name == "X":
        return sum(D(c) * F(c + t) for c in range(q))
    if name == "XH":
        return sum(D(c) * H(c + t) for c in range(q))
    if name == "RD":
        return sum(D(c) * D(c + t) for c in range(q))
    raise ValueError(name)


# --------------------------------------------------------------------- blocks

PINS = {
    "A_evaluations": 18800,
    "B_cases": 770,
    "C_rho0_lags": 1680,
    "C_support_triples": 5752,
    "D_cases": 770,
    "D_primitive": 670612,
    "E_pairs": 5,
    "E_s0": [(2, 20, 12), (2, 30, 20), (2, 32, 24), (10, 28, 20), (10, 30, 20)],
    "E_max": 24,
    "E_over": 5,
    "F_tmax": (1, 2, 3, 5, 5, 9, 9),
    "F_witnesses": (58, 4, 20, 4, 2),
    "G_comparisons": 12928,
    "H_cases": 60,
    "H_cut_k": 55,
    "H_cut_g": 54,
}

DEEP_PINS = {
    "A_evaluations": 69488,
    "B_cases": 1400,
    "C_rho0_lags": 2520,
    "C_support_triples": 13816,
    "D_cases": 1058,
    "D_primitive": 3029332,
}


def block_A():
    count = 0
    qmax = 6 if DEEP else 5
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(q + 2, 3 * q + 1):
                for s in range(1, min(k - q - 1, 2 * q) + 1):
                    f = form_coeffs(q, rho, k, s)
                    for word in range(1 << q):
                        lhs = eval_form(f, word)
                        ysign = -1 if mut("front_y_sign") else 1
                        xh_lag = s if mut("front_xh_lag") else (rho - s) % q
                        rhs = (-atom(word, q, rho, k, "R", s)
                               + ysign * atom(word, q, rho, k, "Y", s)
                               - atom(word, q, rho, k, "RH", s)
                               + atom(word, q, rho, k, "X", s)
                               - atom(word, q, rho, k, "XH", xh_lag))
                        check(lhs == rhs, f"FRONT-FORM q={q} rho={rho} k={k} s={s} word={word}")
                        count += 1
                        rhs_rd = (-atom(word, q, rho, k, "R", s)
                                  + atom(word, q, rho, k, "X", s)
                                  - atom(word, q, rho, k, "X", (rho - s) % q)
                                  + atom(word, q, rho, k, "X", (rho + s - k) % q)
                                  - atom(word, q, rho, k, "RD", s)
                                  + atom(word, q, rho, k, "RD", (k - s) % q))
                        check(lhs == rhs_rd, f"FRONT-RD q={q} rho={rho} k={k} s={s} word={word}")
                        count += 1
    check(count == pin("A_evaluations"), f"A count {count}")
    return f"A {count}"


def block_B():
    count = 0
    qmax = 7 if DEEP else 6
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(2 * q, 4 * q + 1):
                for s in range(1, q):
                    step = 1 if mut("kred_shift") else q
                    check(form_coeffs(q, rho, k, s) == form_coeffs(q, rho, k + step, s),
                          f"K-RED q={q} rho={rho} k={k} s={s}")
                    count += 1
    check(count == pin("B_cases"), f"B count {count}")
    return f"B {count}"


def block_C():
    lags = 0
    qmax = 8 if DEEP else 7
    for q in range(2, qmax + 1):
        for k in range(1, 5 * q + 1):
            if k % q == 0:
                continue
            for s in range(1, 3 * q + 1):
                shift = 1 if mut("rho0_R_shift") else 0
                # exact form identity: L_s(rho=0) == -R(s) as a form
                c, lin, quad = _R_form(q, k, s + shift)
                target = (-c, tuple(-x for x in lin), tuple((mn, -x) for mn, x in quad))
                check(form_coeffs(q, 0, k, s) == target, f"RHO0 q={q} k={k} s={s}")
                lags += 1
    check(lags == pin("C_rho0_lags"), f"C lag count {lags}")
    triples = 0
    qmax = 9 if DEEP else 8
    for q in range(2, qmax + 1):
        period = minperiod_table(q)
        prim = [w for w in range(1 << q) if period[w] == q]
        for k in range(q, 3 * q + 1):
            if k % q == 0:
                continue
            for word in prim:
                triples += 1
                check(any(R(word, q, k, s) != 0 for s in range(1, q)),
                      f"support q={q} k={k} word={word}")
    check(triples == pin("C_support_triples"), f"C support count {triples}")
    return f"C {lags}/{triples}"


def _R_form(q, k, s):
    def val(word):
        return R(word, q, k, s)
    c = val(0)
    lin = [val(1 << i) - c for i in range(q)]
    quad = {}
    for i in range(q):
        for j in range(i + 1, q):
            quad[(i, j)] = val((1 << i) | (1 << j)) - c - lin[i] - lin[j]
    return (c, tuple(lin), tuple(sorted(quad.items())))


def block_D():
    cases = 0
    prims = 0
    qmax = 13 if DEEP else 11
    for q in range(2, qmax + 1):
        if q == 12:
            continue  # q = 12 is the REFUTATION of block E, not a no-counterexample range
        period = minperiod_table(q)
        prim = [w for w in range(1 << q) if period[w] == q]
        for rho in range(q):
            for k in range(q, 3 * q + 1):
                if k % q == 0 or rho == k % q:
                    continue
                forms = [form_coeffs(q, rho, k, s) for s in range(1, q)]
                cases += 1
                for word in prim:
                    prims += 1
                    zero = all(eval_form(f, word) == 0 for f in forms)
                    if mut("primitive_filter_dropped"):
                        zero = all(eval_form(f, 0) == 0 for f in forms)
                    check(not zero, f"NONORBIT counterexample q={q} rho={rho} k={k} word={word}")
    check(cases == pin("D_cases"), f"D cases {cases}")
    check(prims == pin("D_primitive"), f"D primitive {prims}")
    return f"D {cases}/{prims}"


def block_E():
    q = 12
    period = minperiod_table(q)
    pairs = [(2, 20, 923), (2, 30, 403), (2, 32, 403), (10, 28, 403), (10, 30, 403)]
    check(len(pairs) == PINS["E_pairs"], "E pairs")
    for rho, k, word in pairs:
        check(period[word] == q, f"E witness primitive {rho} {k} {word}")
        check(k % q != 0 and rho != k % q and k >= q, f"E non-orbit {rho} {k}")
        forms = [form_coeffs(q, rho, k, s) for s in range(1, q)]
        bad_rho = (rho + 1) % q if mut("witness_rho") else rho
        forms = [form_coeffs(q, bad_rho, k, s) for s in range(1, q)]
        check(all(eval_form(f, word) == 0 for f in forms),
              f"E witness prefix {rho} {k} {word}")
        # definitional cross-check at each s's own least limit G, at G+q
        # (Lemma M-IND) and at d = 2q (Corollary L-IND)
        for s in range(1, q):
            G = limit_G(s, q, k, rho)
            check(e_defect(word, q, rho, k, s, G, q) == 0,
                  f"E definitional {rho} {k} {word} s={s} G={G} d=q")
            check(e_defect(word, q, rho, k, s, G + q, q) == 0,
                  f"E definitional {rho} {k} {word} s={s} G={G + q} d=q")
            check(e_defect(word, q, rho, k, s, G, 2 * q) == 0,
                  f"E definitional {rho} {k} {word} s={s} G={G} d=2q")
            check(naive_E(word, q, rho, k, s, G, q, +1) == 0,
                  f"E tuple convention A {rho} {k} {word} s={s}")
        # the opposite rotation convention has its own witness at the same pair
        if (rho, k) == (2, 20):
            other = 806
            check(period[other] == q, "E opposite witness primitive")
            for s in range(1, q):
                G = limit_G(s, q, k, rho)
                check(naive_E(other, q, rho, k, s, G, q, -1) == 0,
                      f"E opposite convention {rho} {k} {other} s={s}")
    cap = q - 2 if mut("s0_cap") else 4 * q
    s0s = [(rho, k, exact_s0(q, rho, k, cap)) for (rho, k, _) in pairs]
    check(s0s == PINS["E_s0"], f"E S0 values {s0s}")
    rows = []
    for rho in range(q):
        for k in range(q, 3 * q + 1):
            if k % q == 0 or rho == k % q:
                continue
            rows.append(exact_s0(q, rho, k, 4 * q))
    check(max(rows) == PINS["E_max"], f"E max {max(rows)}")
    check(sum(1 for v in rows if v is not None and v > q - 1) == PINS["E_over"], "E over count")
    return "E 5/24"


def naive_E(p, q, rho, k, s, G, d, direction=1):
    """Independent tuple implementation of E_s, explicit loops.

    direction = +1 is convention A (z_x = P[(x+k) % G]); -1 is the opposite
    rotation used by some bitmask engines (z_x = P[(x-k) % G]).
    """
    bits = [(p >> i) & 1 for i in range(q)]
    m = G + d
    w = [bits[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + direction * k) % G] for x in range(G)]
    S = w + v + z
    T = w + w

    def n11(W, s):
        M = len(W)
        return sum(W[i] * W[(i + s) % M] for i in range(M))

    return n11(S, s + q) - n11(S, s) - (n11(T, s + q) - n11(T, s))


def block_G():
    count = 0
    for q in range(2, 5):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                for G in (rho + q * (k // q + 2), rho + q * (k // q + 3)):
                    for d in (q, 2 * q):
                        for s in range(1, q + 2):
                            for p in range(1 << q):
                                check(e_defect(p, q, rho, k, s, G, d)
                                      == naive_E(p, q, rho, k, s, G, d),
                                      f"engine q={q} rho={rho} k={k} s={s} G={G} d={d} p={p}")
                                count += 1
    check(count == pin("G_comparisons"), f"G count {count}")
    return f"G {count}"


def _cut_form(q, t):
    lin = [0] * q
    quad = {}
    for c in range(q):
        a, b = c, (c + t) % q
        lin[a] += 1
        lin[b] += 1
        key = (min(a, b), max(a, b))
        quad[key] = quad.get(key, 0) - 2
    return (0, tuple(lin), tuple(sorted(quad.items())))


def _vec(f, q):
    c, lin, quad = f
    d = dict(quad)
    return ([Fraction(c)] + [Fraction(x) for x in lin]
            + [Fraction(d.get((i, j), 0)) for i in range(q) for j in range(i + 1, q)])


def _in_span(vecs, target):
    basis = []
    t = list(target)
    for v in vecs:
        w = list(v)
        for piv, bv in basis:
            if w[piv]:
                f = w[piv] / bv[piv]
                w = [x - f * y for x, y in zip(w, bv)]
        nz = next((i for i, x in enumerate(w) if x), None)
        if nz is not None:
            basis.append((nz, w))
    for piv, bv in basis:
        if t[piv]:
            f = t[piv] / bv[piv]
            t = [x - f * y for x, y in zip(t, bv)]
    return all(x == 0 for x in t)


def block_H():
    cases = mem_k = mem_g = 0
    for q in range(2, 6):
        for rho in range(q):
            for k in range(q, 3 * q + 1):
                if k % q == 0 or rho == k % q:
                    continue
                cases += 1
                S = 2 * q if mut("span_at_2q") else q - 1
                vecs = [_vec(form_coeffs(q, rho, k, s), q) for s in range(1, S + 1)]
                mem_k += _in_span(vecs, _vec(_cut_form(q, k % q), q))
                mem_g += _in_span(vecs, _vec(_cut_form(q, gcd(q, k)), q))
    check(cases == pin("H_cases"), f"H cases {cases}")
    check(mem_k == pin("H_cut_k"), f"H cut_k {mem_k}")
    check(mem_g == pin("H_cut_g"), f"H cut_g {mem_g}")
    return f"H {cases}/{mem_k}/{mem_g}"


def block_F():
    tmax = tuple(max(exact_s0(q, rho, t, 4 * q) for rho in range(q) for t in range(1, q))
                 for q in range(2, 9))
    check(tmax == PINS["F_tmax"], f"F t<q maxima {tmax}")
    wit = (exact_s0(6, 5, 59, 70), exact_s0(6, 4, 59, 70),
           exact_s0(8, 5, 21, 30), exact_s0(8, 4, 21, 30), exact_s0(4, 0, 10, 20))
    check(wit == PINS["F_witnesses"], f"F witnesses {wit}")
    return "F pins"


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D),
          ("E", block_E), ("F", block_F), ("G", block_G), ("H", block_H)]

MUTATIONS = ["front_y_sign", "front_xh_lag", "kred_shift", "rho0_R_shift",
             "witness_rho", "primitive_filter_dropped", "s0_cap", "span_at_2q"]


def run_block(name, fn):
    global CHECKS
    before = CHECKS
    out = fn()
    return out, CHECKS - before


def main():
    global MUT
    if MUTATE:
        caught = 0
        for name in MUTATIONS:
            MUT = name
            failed = False
            try:
                for _, fn in BLOCKS:
                    fn()
            except CheckError:
                failed = True
            if not failed:
                print(f"mutation NOT caught: {name}")
                return 1
            caught += 1
        MUT = ""
        print(f"OK x10-o3-nonorbit mutate {caught}/{len(MUTATIONS)}")
        return 0
    total = 0
    for name, fn in BLOCKS:
        before = CHECKS
        out = fn()
        total += CHECKS - before
        print(f"block {name}: {out}")
    print(f"OK x10-o3-nonorbit {'deep' if DEEP else 'default'} {total}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
