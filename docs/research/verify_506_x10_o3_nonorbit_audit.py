#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-nonorbit-506.md.

Written from scratch for the audit of the O3 non-orbit packet (#506
milestone 2, exactly eps = 1/20).  No code is shared with
docs/research/verify_506_x10_o3_nonorbit.py.

Engines (two, cross-checked against each other in block G):

  * a plain list engine: the 2m circular word is a Python list and the
    ``#11`` pairs are counted by an explicit double loop;
  * a bit-mask engine: the same word is an integer and the pair count is
    ``popcount(W & rotate(W, s))``.

The instance is the definitional one of the two-arc normal form:
``m = G + d``, ``w = p^infinity[:m]``, ``P = w[:G]``, ``v = w[G:m]``,
``z = rot_k(P)`` in the documented convention ``z_x = P[(x+k) % G]``,
``S = w + v + z``, ``T = w + w``, ``D_s = n11(S,s) - n11(T,s)`` and
``E_s = D_{s+q} - D_s``.  The limit form is ``L_s(q,rho,k) = E_s`` at the
least ``G >= s+q+k`` with ``G = rho (mod q)``.

Blocks (every count pinned; a failure raises and main returns nonzero):

  A  Theorem FRONT-FORM and Corollary FRONT-RD against the definitional
     ``L_s``, every word.
  B  Corollary K-RED: ``L_s(q,rho,k) = L_s(q,rho,k+q)`` for ``k >= 2q``.
  C  Theorem NONORBIT-S0-RHO0: at ``rho = 0`` the identity
     ``L_s = -R(s)``, and some ``s <= q-1`` with ``R(s) != 0`` at every
     primitive word.
  D  No primitive common zero of ``L_1..L_{q-1}`` at any non-orbit pair
     ``k in [q,3q]``, for ``q <= 11`` (``--deep`` adds ``q = 13``).
  E  The ``q = 12`` refutation: five pinned pairs with primitive witnesses,
     all ``q-1`` prefix values zero (definitionally at three ``G`` and two
     ``d``, and in both rotation conventions), exact ``S0`` values, maximum
     ``24`` and exactly five pairs above ``q-1``.
  F  Context pins of the audited chain (``t < q`` maxima and witnesses).
  G  The two engines agree on small instances.
  H  Span census at ``q <= 5``: ``cut_k`` in the span of the prefix in
     ``55`` of ``60`` cases, ``cut_g`` in ``54``.

``--deep`` widens the ranges, ``--mutate`` requires each wrong variant to be
rejected.
"""

import sys
from fractions import Fraction
from math import gcd

DEEP = "--deep" in sys.argv
MUTATE = "--mutate" in sys.argv

MUT = ""
CHECKS = 0


class Fail(Exception):
    pass


def expect(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise Fail(message)


def wrong(name):
    return MUT == name


# --------------------------------------------------------------- word tools

def bits(word, q):
    return [(word >> i) & 1 for i in range(q)]


def bit(word, q, index):
    return (word >> (index % q)) & 1


def periodic(word, q, length):
    base = bits(word, q)
    return [base[i % q] for i in range(length)]


def minperiod(word, q):
    for t in range(1, q + 1):
        if q % t == 0 and all(bit(word, q, i) == bit(word, q, i + t) for i in range(q)):
            return t
    return q


def primitive_words(q):
    return [w for w in range(1 << q) if minperiod(w, q) == q]


def limit_G(s, q, k, rho):
    need = s + q + k
    return need + ((rho - need) % q)


# ------------------------------------------------------- definitional engines

def pairs_list(W, s):
    M = len(W)
    total = 0
    for i in range(M):
        total += W[i] * W[(i + s) % M]
    return total


def defect_list(word, q, rho, k, s, G, d):
    m = G + d
    w = periodic(word, q, m)
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    return pairs_list(S, s + q) - pairs_list(T, s + q) - (pairs_list(S, s) - pairs_list(T, s))


def defect_list_other(word, q, rho, k, s, G, d):
    """Opposite rotation convention, z_x = P[(x-k) % G]."""
    m = G + d
    w = periodic(word, q, m)
    P = w[:G]
    v = w[G:m]
    z = [P[(x - k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    return pairs_list(S, s + q) - pairs_list(T, s + q) - (pairs_list(S, s) - pairs_list(T, s))


def rotate(value, shift, width):
    shift %= width
    if shift == 0:
        return value
    mask = (1 << width) - 1
    return ((value << shift) | (value >> (width - shift))) & mask


def defect_bits(word, q, rho, k, s, G, d):
    m = G + d
    w = 0
    for j in range(m):
        if bit(word, q, j):
            w |= 1 << j
    P = w & ((1 << G) - 1)
    v = (w >> G) & ((1 << (m - G)) - 1)
    z = rotate(P, -k, G)
    S = w | (v << m) | (z << (2 * m - G))
    T = w | (w << m)
    width = 2 * m
    return ((S & rotate(S, s + q, width)).bit_count() - (T & rotate(T, s + q, width)).bit_count()
            - (S & rotate(S, s, width)).bit_count() + (T & rotate(T, s, width)).bit_count())


# ------------------------------------------------------------ quadratic forms

class Form:
    __slots__ = ("c", "lin", "quad")

    def __init__(self, c, lin, quad):
        self.c = c
        self.lin = tuple(lin)
        self.quad = dict(quad)

    def at(self, word, q):
        total = self.c
        for i in range(q):
            if (word >> i) & 1:
                total += self.lin[i]
        for (i, j), value in self.quad.items():
            if ((word >> i) & 1) and ((word >> j) & 1):
                total += value
        return total

    def key(self):
        return (self.c, self.lin, tuple(sorted(self.quad.items())))

    def __eq__(self, other):
        return self.key() == other.key()

    def negated(self):
        return Form(-self.c, [-x for x in self.lin], {ij: -x for ij, x in self.quad.items()})


def build_form(fn, q):
    c = fn(0)
    lin = [fn(1 << i) - c for i in range(q)]
    quad = {}
    for i in range(q):
        for j in range(i + 1, q):
            quad[(i, j)] = fn((1 << i) | (1 << j)) - c - lin[i] - lin[j]
    return Form(c, lin, quad)


def limit_form(q, rho, k, s):
    G = limit_G(s, q, k, rho)
    return build_form(lambda w: defect_list(w, q, rho, k, s, G, q), q)


def atom(name, word, q, rho, k, t):
    def F(a):
        return bit(word, q, a + k) - bit(word, q, a)

    def H(a):
        return bit(word, q, a + k - rho) - bit(word, q, a)

    def Delta(a):
        return bit(word, q, a + rho) - bit(word, q, a)

    if name == "R":
        return sum(F(c) * F(c + t) for c in range(q))
    if name == "Y":
        return sum(F(c) * H(c + t) for c in range(q))
    if name == "RH":
        return sum(H(c) * H(c + t) for c in range(q))
    if name == "X":
        return sum(Delta(c) * F(c + t) for c in range(q))
    if name == "XH":
        return sum(Delta(c) * H(c + t) for c in range(q))
    if name == "RD":
        return sum(Delta(c) * Delta(c + t) for c in range(q))
    raise ValueError(name)


def correlation_R(word, q, k, s):
    """sum_c e_c e_{c+s} with e_c = p_{c+k} - p_c, as an integer."""
    total = 0
    for c in range(q):
        total += (bit(word, q, c + k) - bit(word, q, c)) * (bit(word, q, c + s + k) - bit(word, q, c + s))
    return total


def exact_S0(q, rho, k, cap):
    """Least S with no primitive common zero of L_1..L_S (None past cap)."""
    words = primitive_words(q)
    for S in range(1, cap + 1):
        form = limit_form(q, rho, k, S)
        words = [w for w in words if form.at(w, q) == 0]
        if not words:
            return S
    return None


# ------------------------------------------------------------------- blocks

PINS = {
    "A": 18800,
    "B": 770,
    "C_lags": 1680,
    "C_support": 5752,
    "D_pairs": 770,
    "D_words": 670612,
    "E_pairs": 5,
    "E_S0": [(2, 20, 12), (2, 30, 20), (2, 32, 24), (10, 28, 20), (10, 30, 20)],
    "E_least": (923, 403, 403, 403, 403),
    "E_survivors": (4, 24, 24, 24, 24),
    "E_max": 24,
    "E_over": 5,
    "F_tmax": (1, 2, 3, 5, 5, 9, 9),
    "F_witness": (58, 4, 20, 4, 2),
    "F_nonorbit_max": (1, 1, 2, 3, 4, 5, 6),
    "F_orbit_max": (4, 7, 10, 13, 16, 19, 22),
    "G": 12928,
    "H_cases": 60,
    "H_cut_k": 55,
    "H_cut_g": 54,
}

DEEP_PINS = {
    "A": 69488,
    "B": 1400,
    "C_lags": 2520,
    "C_support": 13816,
    "D_pairs": 1058,
    "D_words": 3029332,
}


def pin(name):
    return DEEP_PINS[name] if DEEP and name in DEEP_PINS else PINS[name]


def block_A():
    count = 0
    qmax = 6 if DEEP else 5
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(q + 2, 3 * q + 1):
                for s in range(1, min(k - q - 1, 2 * q) + 1):
                    form = limit_form(q, rho, k, s)
                    for word in range(1 << q):
                        lhs = form.at(word, q)
                        ysign = -1 if wrong("front_y_sign") else 1
                        xh_lag = s if wrong("front_xh_lag") else (rho - s) % q
                        rhs = (-atom("R", word, q, rho, k, s)
                               + ysign * atom("Y", word, q, rho, k, s)
                               - atom("RH", word, q, rho, k, s)
                               + atom("X", word, q, rho, k, s)
                               - atom("XH", word, q, rho, k, xh_lag))
                        expect(lhs == rhs, f"FRONT-FORM q={q} rho={rho} k={k} s={s} word={word}")
                        count += 1
                        rd = (-atom("R", word, q, rho, k, s)
                              + atom("X", word, q, rho, k, s)
                              - atom("X", word, q, rho, k, (rho - s) % q)
                              + atom("X", word, q, rho, k, (rho + s - k) % q)
                              - atom("RD", word, q, rho, k, s)
                              + atom("RD", word, q, rho, k, (k - s) % q))
                        expect(lhs == rd, f"FRONT-RD q={q} rho={rho} k={k} s={s} word={word}")
                        count += 1
    expect(count == pin("A"), f"A count {count}")
    return f"A {count}"


def block_B():
    count = 0
    qmax = 7 if DEEP else 6
    for q in range(2, qmax + 1):
        for rho in range(q):
            for k in range(2 * q, 4 * q + 1):
                for s in range(1, q):
                    step = 1 if wrong("kred_shift") else q
                    expect(limit_form(q, rho, k, s) == limit_form(q, rho, k + step, s),
                           f"K-RED q={q} rho={rho} k={k} s={s}")
                    count += 1
    expect(count == pin("B"), f"B count {count}")
    return f"B {count}"


def block_C():
    lags = 0
    qmax = 8 if DEEP else 7
    for q in range(2, qmax + 1):
        for k in range(1, 5 * q + 1):
            if k % q == 0:
                continue
            for s in range(1, 3 * q + 1):
                lag = s + (1 if wrong("rho0_R_shift") else 0)
                target = build_form(lambda w: correlation_R(w, q, k, lag), q).negated()
                expect(limit_form(q, 0, k, s) == target, f"RHO0 q={q} k={k} s={s}")
                lags += 1
    expect(lags == pin("C_lags"), f"C lag count {lags}")
    triples = 0
    qmax = 9 if DEEP else 8
    for q in range(2, qmax + 1):
        for k in range(q, 3 * q + 1):
            if k % q == 0:
                continue
            for word in primitive_words(q):
                triples += 1
                expect(any(correlation_R(word, q, k, s) != 0 for s in range(1, q)),
                       f"support q={q} k={k} word={word}")
    expect(triples == pin("C_support"), f"C support count {triples}")
    return f"C {lags}/{triples}"


def block_D():
    pairs = 0
    evaluations = 0
    qmax = 13 if DEEP else 11
    for q in range(2, qmax + 1):
        if q == 12:
            continue  # q = 12 is the refutation of block E
        prim = primitive_words(q)
        for rho in range(q):
            for k in range(q, 3 * q + 1):
                if k % q == 0 or rho == k % q:
                    continue
                pairs += 1
                candidates = prim
                for s in range(1, q):
                    form = limit_form(q, rho, k, s)
                    candidates = [w for w in candidates if form.at(w, q) == 0]
                    if not candidates:
                        break
                evaluations += len(prim)
                if wrong("primitive_filter_dropped"):
                    candidates = [0]
                expect(not candidates, f"NONORBIT counterexample q={q} rho={rho} k={k} {candidates[:3]}")
    expect(pairs == pin("D_pairs"), f"D pairs {pairs}")
    expect(evaluations == pin("D_words"), f"D words {evaluations}")
    return f"D {pairs}/{evaluations}"


def block_E():
    q = 12
    pairs = [(2, 20, 923), (2, 30, 403), (2, 32, 403), (10, 28, 403), (10, 30, 403)]
    expect(len(pairs) == PINS["E_pairs"], "E pairs")
    for rho, k, word in pairs:
        expect(minperiod(word, q) == q, f"E primitive {rho} {k} {word}")
        expect(k % q != 0 and rho != k % q and k >= q, f"E non-orbit {rho} {k}")
        bad_rho = (rho + 1) % q if wrong("witness_rho") else rho
        for s in range(1, q):
            G = limit_G(s, q, k, rho)
            form = limit_form(q, bad_rho, k, s)
            expect(form.at(word, q) == 0, f"E prefix form {rho} {k} {word} s={s}")
            expect(defect_list(word, q, rho, k, s, G, q) == 0, f"E definitional {rho} {k} s={s} G={G}")
            expect(defect_list(word, q, rho, k, s, G + q, q) == 0, f"E definitional G+q {rho} {k} s={s}")
            expect(defect_list(word, q, rho, k, s, G, 2 * q) == 0, f"E definitional d=2q {rho} {k} s={s}")
            expect(defect_bits(word, q, rho, k, s, G, q) == 0, f"E bit engine {rho} {k} s={s}")
        if (rho, k) == (2, 20):
            other = 806
            expect(minperiod(other, q) == q, "E other witness primitive")
            for s in range(1, q):
                G = limit_G(s, q, k, rho)
                expect(defect_list_other(other, q, rho, k, s, G, q) == 0,
                       f"E other witness {rho} {k} s={s}")
    cap = q - 2 if wrong("s0_cap") else 4 * q
    values = [(rho, k, exact_S0(q, rho, k, cap)) for rho, k, _ in pairs]
    expect(values == PINS["E_S0"], f"E S0 {values}")
    prim = primitive_words(q)
    least = []
    survivors = []
    for rho, k, _ in pairs:
        candidates = prim
        for s in range(1, q):
            form = limit_form(q, rho, k, s)
            candidates = [w for w in candidates if form.at(w, q) == 0]
        least.append(min(candidates))
        survivors.append(len(candidates))
    expect(tuple(least) == PINS["E_least"], f"E least {least}")
    expect(tuple(survivors) == PINS["E_survivors"], f"E survivors {survivors}")
    rows = []
    for rho in range(q):
        for k in range(q, 3 * q + 1):
            if k % q == 0 or rho == k % q:
                continue
            rows.append((exact_S0(q, rho, k, 4 * q), rho, k))
    expect(max(v for v, _, _ in rows) == PINS["E_max"], f"E max {max(v for v, _, _ in rows)}")
    expect(sum(1 for v, _, _ in rows if v is not None and v > q - 1) == PINS["E_over"], "E over")
    expect(sorted((rho, k) for v, rho, k in rows if v > q - 1)
           == [(2, 20), (2, 30), (2, 32), (10, 28), (10, 30)], "E over set")
    return "E 5/24"


def block_F():
    tmax = tuple(max(exact_S0(q, rho, t, 4 * q) for rho in range(q) for t in range(1, q))
                 for q in range(2, 9))
    expect(tmax == PINS["F_tmax"], f"F tmax {tmax}")
    witnesses = (exact_S0(6, 5, 59, 70), exact_S0(6, 4, 59, 70), exact_S0(8, 5, 21, 30),
                 exact_S0(8, 4, 21, 30), exact_S0(4, 0, 10, 20))
    expect(witnesses == PINS["F_witness"], f"F witnesses {witnesses}")
    nonorbit_max = []
    orbit_max = []
    for q in range(2, 9):
        best_nonorbit = 0
        best_orbit = 0
        for rho in range(q):
            for k in range(q, 3 * q + 1):
                if k % q == 0:
                    continue
                value = exact_S0(q, rho, k, 4 * q)
                if rho == k % q:
                    best_orbit = max(best_orbit, value)
                else:
                    best_nonorbit = max(best_nonorbit, value)
        nonorbit_max.append(best_nonorbit)
        orbit_max.append(best_orbit)
    expect(tuple(nonorbit_max) == PINS["F_nonorbit_max"], f"F nonorbit max {nonorbit_max}")
    expect(tuple(orbit_max) == PINS["F_orbit_max"], f"F orbit max {orbit_max}")
    return "F pins"


def block_G():
    count = 0
    for q in range(2, 5):
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                for G in (rho + q * (k // q + 2), rho + q * (k // q + 3)):
                    for d in (q, 2 * q):
                        for s in range(1, q + 2):
                            for word in range(1 << q):
                                expect(defect_list(word, q, rho, k, s, G, d)
                                       == defect_bits(word, q, rho, k, s, G, d),
                                       f"engine q={q} rho={rho} k={k} s={s} G={G} d={d} word={word}")
                                count += 1
    expect(count == pin("G"), f"G count {count}")
    return f"G {count}"


def cut_form(q, t):
    return build_form(lambda w: sum((bit(w, q, c) - bit(w, q, c + t)) ** 2 for c in range(q)), q)


def vector(form, q):
    return [Fraction(form.c)] + [Fraction(x) for x in form.lin] + [
        Fraction(form.quad.get((i, j), 0)) for i in range(q) for j in range(i + 1, q)]


def in_span(vectors, target):
    basis = []
    for vec in vectors:
        row = list(vec)
        for pivot, base in basis:
            if row[pivot]:
                factor = row[pivot] / base[pivot]
                row = [a - factor * b for a, b in zip(row, base)]
        pivot = next((i for i, x in enumerate(row) if x), None)
        if pivot is not None:
            basis.append((pivot, row))
    row = list(target)
    for pivot, base in basis:
        if row[pivot]:
            factor = row[pivot] / base[pivot]
            row = [a - factor * b for a, b in zip(row, base)]
    return all(x == 0 for x in row)


def block_H():
    cases = cut_k = cut_g = 0
    for q in range(2, 6):
        for rho in range(q):
            for k in range(q, 3 * q + 1):
                if k % q == 0 or rho == k % q:
                    continue
                cases += 1
                S = 2 * q if wrong("span_at_2q") else q - 1
                vectors = [vector(limit_form(q, rho, k, s), q) for s in range(1, S + 1)]
                cut_k += in_span(vectors, vector(cut_form(q, k % q), q))
                cut_g += in_span(vectors, vector(cut_form(q, gcd(q, k)), q))
    expect(cases == PINS["H_cases"], f"H cases {cases}")
    expect(cut_k == PINS["H_cut_k"], f"H cut_k {cut_k}")
    expect(cut_g == PINS["H_cut_g"], f"H cut_g {cut_g}")
    return f"H {cases}/{cut_k}/{cut_g}"


BLOCKS = [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D),
          ("E", block_E), ("F", block_F), ("G", block_G), ("H", block_H)]

MUTATIONS = ["front_y_sign", "front_xh_lag", "kred_shift", "rho0_R_shift",
             "witness_rho", "primitive_filter_dropped", "s0_cap", "span_at_2q"]


def main():
    global MUT
    if MUTATE:
        caught = 0
        for name in MUTATIONS:
            MUT = name
            try:
                for _, fn in BLOCKS:
                    fn()
            except Fail:
                caught += 1
            else:
                print(f"mutation NOT caught: {name}")
                return 1
        MUT = ""
        print(f"OK x10-o3-nonorbit-audit mutate {caught}/{len(MUTATIONS)}")
        return 0
    total = 0
    for name, fn in BLOCKS:
        before = CHECKS
        out = fn()
        total += CHECKS - before
        print(f"block {name}: {out}")
    print(f"OK x10-o3-nonorbit-audit {'deep' if DEEP else 'default'} {total}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
