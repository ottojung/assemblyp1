#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-s0bound-506.md (#506).

Written from scratch for [x10-o3-s0bound-506-review.md]; no code is shared
with the packet verifier verify_506_x10_o3_s0bound.py.  Standard library
only, exact integers, no randomness, no floating point in any decision.

The engine is different from the packet's bit-mask pair counter: for a binary
word W of length n the ordered pair counts n_11(W, s) are read off the exact
integer convolution of the one-position polynomial with its reverse, in base
2^width with width = n.bit_length() (so every convolution coefficient is a
single digit and no carry can occur), and the circular count is the sum of
the two linear lags s and s-n.  The engine is checked against a naive double
loop on every binary word of length <= 12 and every shift.

Blocks:
  A  ID-CUT: L_{q+rho}(q,rho,t) = -cut_t for every rho and 1 <= t < q,
     q <= 9 (q <= 11 with --deep), as evaluation vectors on the full cube;
  B  the PROVED rho = 0 slice at s = q, 2q, 3q, 4q, and the e-structure it
     uses (e is q-periodic and e_c = p_{c+t} - p_c), q <= 8;
  B2 the same e-structure checked on the full word, q <= 6;
  B3 the audited Lemma E-RHO0 itself at its instance scope;
  C  the exact hit set of s -> (L_s == -cut_t) for s in [1, 4q], q <= 6;
  D  exact S0(q,rho,t) for t < q, q <= 7 (q <= 8 with --deep), the maxima
     1,2,3,5,5,9,9, and the ID-CUT consequence S0 <= q+rho in every case;
  E  the range arithmetic of the conditional closure at the remainder
     G-k = t in [1,q-1], q <= 200, and the exact 4q witness;
  F  the statement-level check of Theorem D-Q-COND's premise `t in [1,q-1]`:
     an explicit admissible non-orbit instance with G-k >= q on which the
     reduction side condition fails for S0 = 2q-1;
  G  the exact obstruction witnesses the note cites (G-DIFF-POS is
     cross-instance, TAIL-CUT and BRIDGE hypotheses at d = q);
  M  --mutate: semantic mutations, each a wrong conclusion that must be
     rejected by the verifier's own predicates.

Every count is computed in this file and asserted against an exact pin.
Every block failure is fatal: `require` raises AuditError and `main` returns
nonzero unless every block passes.
"""

import itertools
import sys

# Regression pins of the exact S0 table (q = 2..qmax, rho, t in that order),
# cross-checked case by case against the packet's table in the audit.
DIGESTS = {
    7: ("1,1,1,1,1,1,1,2,2,2,2,1,1,1,2,2,2,2,1,3,2,2,2,2,1,1,5,1,2,2,2,2,2,2,"
        "3,3,3,3,3,4,3,2,3,2,3,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,2,1,4,4,4,3,2,3,"
        "5,3,3,3,3,3,3,1,1,1,7,7,1,2,2,2,2,2,2,3,3,3,3,9,3,3,4,3,4,4,4,4,4,4,4,"
        "5,5,5,5,5,5,5,6"),
    8: ("1,1,1,1,1,1,1,2,2,2,2,1,1,1,2,2,2,2,1,3,2,2,2,2,1,1,5,1,2,2,2,2,2,2,"
        "3,3,3,3,3,4,3,2,3,2,3,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,2,1,4,4,4,3,2,3,"
        "5,3,3,3,3,3,3,1,1,1,7,7,1,2,2,2,2,2,2,3,3,3,3,9,3,3,4,3,4,4,4,4,4,4,4,"
        "5,5,5,5,5,5,5,6,4,4,4,4,4,4,4,1,1,8,1,1,5,1,2,2,2,2,9,2,2,3,3,3,3,3,3,"
        "3,4,4,4,4,4,4,4,4,3,4,1,5,5,5,5,4,5,2,5,6,6,6,5,6,3,6,5,7"),
}

class AuditError(Exception):
    pass

def require(cond, msg):
    if not cond:
        raise AuditError(msg)

# ---------------------------------------------------------------- engine

def autocorr_digits(word):
    """Base-2^width convolution digits of W(x) * W(x^-1) (linear lags)."""
    n = len(word)
    ones = [i for i, bit in enumerate(word) if bit]
    width = max(1, n.bit_length())
    left = 0
    right = 0
    for a in ones:
        left |= 1 << (width * a)
        right |= 1 << (width * (n - 1 - a))
    product = left * right
    mask = (1 << width) - 1
    return tuple((product >> (width * i)) & mask for i in range(2 * n - 1))

def n11_digits(digits, n, shift):
    require(0 <= shift < n, "shift in range")
    total = digits[n - 1 + shift]
    if shift:
        total += digits[shift - 1]
    return total

def n11_naive(word, shift):
    n = len(word)
    return sum(1 for a in range(n) for b in range(n)
               if word[a] and word[b] and (b - a) % n == shift)

def check_engine(nmax=12):
    checks = 0
    for n in range(1, nmax + 1):
        for word in itertools.product((0, 1), repeat=n):
            digits = autocorr_digits(word)
            for shift in range(n):
                checks += 1
                require(n11_digits(digits, n, shift) == n11_naive(word, shift),
                        f"engine mismatch word={word} s={shift}")
    return checks

# ---------------------------------------------------------------- normal form

def words(q):
    return list(itertools.product((0, 1), repeat=q))

def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q

def normal_form(q, d, G, k, p):
    """S = w+v+z, T = w+w of the c = 2 normal form, from the definitions."""
    m = G + d
    w = tuple(p[i % q] for i in range(m))
    P = w[:G]
    v = w[G:m]
    z = tuple(P[(i + k) % G] for i in range(G))
    S = w + v + z
    T = w + w
    require(len(S) == 2 * m and len(T) == 2 * m, "normal-form length")
    return S, T, m

def defects(q, d, G, k, p, smax):
    """D_s = n_11(S,s) - n_11(T,s) for s = 0..smax, definitionally."""
    S, T, m = normal_form(q, d, G, k, p)
    n = 2 * m
    dS = autocorr_digits(S)
    dT = autocorr_digits(T)
    return [n11_digits(dS, n, s) - n11_digits(dT, n, s) for s in range(smax + 1)]

def least_G(rho, q, smax, k):
    G = rho
    while G < smax + q + k:
        G += q
    require(G % q == rho, "G class")
    return G

def limit_forms(q, rho, k, smax):
    """L_s(q,rho,k), s = 1..smax, as a tuple of evaluation vectors."""
    require(q >= 2 and 1 <= k and 0 <= rho < q, "limit parameters")
    G = least_G(rho, q, smax, k)
    out = []
    for p in words(q):
        D = defects(q, q, G, k, p, smax + q)
        out.append(tuple(D[s + q] - D[s] for s in range(1, smax + 1)))
    return tuple(out)

def cut_values(q, t):
    return tuple(sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))
                 for p in words(q))

def neg(vec):
    return tuple(-v for v in vec)

def hit_pred(q, rho, t, s):
    main = (s % q == rho) and (s >= q + rho)
    small = (rho >= 1) and (t <= rho) and (s == rho)
    return main or small

def s0_exact(q, rho, k, cap):
    forms = limit_forms(q, rho, k, cap)
    prim = [i for i, p in enumerate(words(q)) if minperiod(p) == q]
    for S in range(1, cap + 1):
        if all(any(forms[i][s - 1] != 0 for s in range(1, S + 1))
               for i in prim):
            return S
    return None

# ---------------------------------------------------------------- blocks

def block_A(qmax):
    cases = coords = 0
    for q in range(2, qmax + 1):
        ws = words(q)
        for rho in range(q):
            for t in range(1, q):
                s = q + rho
                forms = limit_forms(q, rho, t, s)
                target = neg(cut_values(q, t))
                cases += 1
                require(len(forms) == len(ws) == 2 ** q, "A cube size")
                for vec, want in zip(forms, target):
                    coords += 1
                    require(vec[s - 1] == want,
                            f"A mismatch q={q} rho={rho} t={t} s={s}")
    return cases, coords

def block_B(qmax):
    cases = coords = 0
    for q in range(2, qmax + 1):
        Lmin = 5 * q + 1              # least admissible L at d = q (G > 5q)
        for t in range(1, q):
            for s in (q, 2 * q, 3 * q, 4 * q):
                require(s <= Lmin - q, "B E-RHO0 range s <= L-q")
                forms = limit_forms(q, 0, t, s)
                target = neg(cut_values(q, t))
                cases += 1
                for vec, want in zip(forms, target):
                    coords += 1
                    require(vec[s - 1] == want, f"B mismatch q={q} t={t} s={s}")
    return cases, coords

def block_B_structure(qmax):
    """e_c = p_{c+t} - p_c and e_{c+q} = e_c at rho = 0 (the proof's inputs)."""
    checks = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            G = least_G(0, q, 3 * q, t)
            for p in words(q):
                m = G + q
                w = tuple(p[i % q] for i in range(m))
                P = w[:G]
                z = tuple(P[(i + t) % G] for i in range(G))
                e = tuple(z[i] - P[i] for i in range(G))
                for i in range(G):
                    checks += 1
                    require(e[i] == p[(i + t) % q] - p[i % q], "B e_c = F(c)")
                    if i + q < G:
                        require(e[i + q] == e[i], "B e periodic")
                    else:
                        checks += 1
    return checks

def block_B_erho0(qmax, dmax):
    """The audited Lemma E-RHO0 itself, at its instance scope, rechecked.

    rho = 0 (q | m), 1 <= s <= L-q:
    D_{s+q} - D_s = - sum_{c<q} e_c e_{(c+s) mod q}."""
    forms = 0
    for q in range(2, qmax + 1):
        for d in range(q, dmax * q + 1, q):
            G = q
            while G <= 5 * d:          # least G > 5d with G = 0 (mod q)
                G += q
            m = G + d
            for L in range((5 * m) // 6 + 1, G + 1):
                for p in words(q):
                    w = tuple(p[i % q] for i in range(m))
                    P = w[:G]
                    z = tuple(P[(i + 1) % G] for i in range(G))
                    e = tuple(z[i] - P[i] for i in range(G))
                    D = defects(q, d, G, 1, p, L)
                    for s in range(1, L - q + 1):
                        forms += 1
                        rhs = -sum(e[c] * e[(c + s) % q] for c in range(q))
                        require(D[s + q] - D[s] == rhs,
                                f"E-RHO0 q={q} d={d} G={G} L={L} s={s}")
    return forms

def block_G_witnesses():
    """The exact obstruction witnesses the note cites (Sec. 3)."""
    # G-DIFF-POS is cross-instance: the same-instance form is refuted at
    # (q,d,G,k) = (4,8,45,14), p = 0101 (R-O3M-1).
    q, d, G, k = 4, 8, 45, 14
    p = (0, 1, 0, 1)
    D = defects(q, d, G, k, p, G + q)
    require(D[G + q] - D[G] == -4, "G-DIFF same-instance witness")
    require(cut_values(q, k % q)[words(q).index(p)] == 0, "cut_A witness")
    # TAIL-CUT needs d >= q+k and BRIDGE needs 1 <= k <= d-q; at d = q, k >= 1
    # both fail.
    q, d, k = 4, 4, 1
    require(not (d >= q + k), "TAIL-CUT hypothesis at d = q")
    require(not (k <= d - q), "BRIDGE hypothesis at d = q")
    return 4

def block_C(qmax):
    lags = coords = hits = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(1, q):
                forms = limit_forms(q, rho, t, 4 * q)
                target = neg(cut_values(q, t))
                for s in range(1, 4 * q + 1):
                    lags += 1
                    got = tuple(v[s - 1] for v in forms)
                    is_hit = got == target
                    coords += len(got)
                    require(is_hit == hit_pred(q, rho, t, s),
                            f"C hit set q={q} rho={rho} t={t} s={s}")
                    if is_hit:
                        hits += 1
    return lags, coords, hits

def block_D(qmax):
    table = {}
    flat = []
    for q in range(2, qmax + 1):
        row = []
        for rho in range(q):
            for t in range(1, q):
                v = s0_exact(q, rho, t, 4 * q)
                require(v is not None, f"D no S0 q={q} rho={rho} t={t}")
                # ID-CUT at s = q+rho would give S0 <= q+rho; if this failed
                # the identity would be refuted in this exact case.
                require(v <= q + rho, f"D S0 > q+rho q={q} rho={rho} t={t} v={v}")
                require(v <= 4 * q, f"D S0 > 4q q={q} rho={rho} t={t}")
                row.append(v)
                flat.append(v)
        table[q] = tuple(row)
    maxima = tuple(max(table[q]) for q in range(2, qmax + 1))
    digest = ",".join(str(v) for v in flat)
    return sum(len(v) for v in table.values()), maxima, digest

def block_E(qmax):
    checks = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            S0 = 2 * q - 1
            for G in range(5 * q + 1, 12 * q + 1):
                m = G + q
                Lmin = (5 * m) // 6 + 1
                if Lmin > G:
                    continue
                checks += 1
                require(G >= S0 + q + t, f"E G condition q={q} t={t} G={G}")
                require(S0 <= Lmin - q - 1, f"E L condition q={q} t={t} G={G}")
    witness = (8, 7, 4 * 8 + 8 + 7, 5 * 8 + 1)
    require(witness[3] < witness[2], "E 4q witness")
    return checks, witness

def block_F():
    """Theorem D-Q-COND's proof needs t = G-k in [1,q-1]; outside it fails."""
    q, G, L, k = 4, 42, 42, 1
    m = G + q
    require(5 * m < 6 * L and L <= G, "F admissible")
    require(k % q != 0, "F q does not divide k")
    require((G - k) % q != 0, "F q does not divide G-k")
    t = G - k
    require(t >= q, "F t outside the remainder")
    S0 = 2 * q - 1
    require(not (G >= S0 + q + t), "F reduction side condition")
    # REFL does map k to t, so the same instance is a legitimate test case.
    require(G - t == k, "F REFL complement")
    return q, G, L, k, t, S0

# ---------------------------------------------------------------- mutations

def mutations():
    caught = []
    total = []

    def expect_caught(name, fn):
        total.append(name)
        try:
            fn()
        except AuditError:
            caught.append(name)
            return
        raise AuditError(f"mutation survived: {name}")

    def m_engine():
        word = (1, 0, 1, 1, 0, 0, 1)
        digits = autocorr_digits(word)
        require(n11_digits(digits, len(word), 1) == n11_naive(word, 2),
                "engine off-by-one shift")

    expect_caught("engine_shift", m_engine)

    def m_A_s_q():
        q, rho, t, s = 7, 3, 5, 7
        got = tuple(v[s - 1] for v in limit_forms(q, rho, t, s))
        require(got == neg(cut_values(q, t)), "A at s = q")

    expect_caught("A_s_q", m_A_s_q)

    def m_A_cut_1():
        q, rho, t, s = 5, 1, 2, 6
        got = tuple(v[s - 1] for v in limit_forms(q, rho, t, s))
        require(got == neg(cut_values(q, 1)), "A with cut_1")

    expect_caught("A_cut_1", m_A_cut_1)

    def m_A_k_plus_1():
        q, rho, t, s = 4, 1, 1, 5
        got = tuple(v[s - 1] for v in limit_forms(q, rho, t + 1, s))
        require(got == neg(cut_values(q, t)), "A at k+1")

    expect_caught("A_k_plus_1", m_A_k_plus_1)

    def m_D_no_primitive():
        q, rho, t, cap = 4, 1, 2, 4 * 4
        forms = limit_forms(q, rho, t, cap)
        sep = None
        for S in range(1, cap + 1):
            zero = [i for i in range(len(forms))
                    if all(forms[i][s - 1] == 0 for s in range(1, S + 1))]
            if not zero:
                sep = S
                break
        require(sep is not None, "unfiltered scan separates")

    expect_caught("D_no_primitive", m_D_no_primitive)

    def m_C_strict():
        q, rho, t = 5, 1, 3
        s = q + rho
        got = tuple(v[s - 1] for v in limit_forms(q, rho, t, s))
        is_hit = got == neg(cut_values(q, t))
        require(is_hit, "C true hit")
        require((s > q + rho) or (t <= rho and s == rho) == is_hit,
                "C strict predicate")

    expect_caught("C_strict", m_C_strict)

    def m_E_backward():
        q, rho, t, s = 4, 1, 1, 6
        G = least_G(rho, q, s, t)
        backward = []
        for p in words(q):
            D = defects(q, q, G, t, p, s)
            backward.append(D[s] - D[s - q])
        require(tuple(backward) == neg(cut_values(q, t)), "E backward difference")

    expect_caught("E_backward", m_E_backward)

    def m_B_s_q_minus_1():
        q, t, s = 6, 2, 5
        got = tuple(v[s - 1] for v in limit_forms(q, 0, t, s))
        require(got == neg(cut_values(q, t)), "rho = 0 at s = q-1")

    expect_caught("B_s_q_minus_1", m_B_s_q_minus_1)

    def m_B3_sign():
        q, d, G, L, k, s = 3, 3, 18, 18, 1, 3
        m = G + d
        w = tuple((0, 1, 0)[i % q] for i in range(m))
        P = w[:G]
        z = tuple(P[(i + k) % G] for i in range(G))
        e = tuple(z[i] - P[i] for i in range(G))
        D = defects(q, d, G, k, (0, 1, 0), L)
        require(D[s + q] - D[s] == sum(e[c] * e[(c + s) % q] for c in range(q)),
                "E-RHO0 sign")

    expect_caught("B3_E-RHO0_sign", m_B3_sign)

    def m_E_four_q():
        q, t, G = 8, 7, 5 * 8 + 1
        require(G >= 4 * q + q + t, "4q closes at G = 5q+1")

    expect_caught("E_four_q", m_E_four_q)

    def m_DQC_t_range():
        q, G, L, k, t, S0 = block_F()
        require(t <= q - 1, "D-Q-COND proof covers every non-orbit k")

    expect_caught("DQC_t_range", m_DQC_t_range)

    def m_MIND_below():
        q, rho, k, s = 2, 0, 1, 13
        G_in = least_G(rho, q, s, k)     # least G with G >= s+q+k
        below = G_in - q
        require(below >= 1, "MIND below range positive")
        def form_at(G):
            return tuple(defects(q, q, G, k, p, s + q)[s + q] -
                         defects(q, q, G, k, p, s + q)[s] for p in words(q))
        require(form_at(below) == form_at(G_in), "M-IND below its range")

    expect_caught("MIND_below_range", m_MIND_below)

    return caught, total

# ---------------------------------------------------------------- main

def parse_args(argv):
    allowed = ("--deep", "--mutate")
    for arg in argv:
        require(arg in allowed, f"unknown argument {arg}")
    require(len(set(argv)) == len(argv), "duplicate argument")
    return "--deep" in argv, "--mutate" in argv

def main(argv):
    deep, mutate = parse_args(argv)

    checks = check_engine(12)
    print(f"0: {checks} engine checks against the naive pair count")

    if mutate:
        caught, total = mutations()
        require(len(caught) == len(total), f"M {len(caught)}/{len(total)}")
        print(f"M: {len(caught)}/{len(total)} semantic mutations caught")
        print("OK")
        return 0

    qmaxA = 11 if deep else 9
    cases, coords = block_A(qmaxA)
    expect_cases = sum(q * (q - 1) for q in range(2, qmaxA + 1))
    expect_coords = sum(q * (q - 1) * 2 ** q for q in range(2, qmaxA + 1))
    require(cases == expect_cases, f"A cases {cases} != {expect_cases}")
    require(coords == expect_coords, f"A coords {coords} != {expect_coords}")
    print(f"A: {cases} cases, {coords} coordinates, L_(q+rho) = -cut_t")

    cases, coords = block_B(8)
    require(cases == sum(4 * (q - 1) for q in range(2, 9)), f"B cases {cases}")
    require(coords == sum(4 * (q - 1) * 2 ** q for q in range(2, 9)),
            f"B coords {coords}")
    print(f"B: {cases} cases, {coords} coordinates, rho = 0 slice")

    checks = block_B_structure(6)
    print(f"B2: {checks} e-structure checks")

    forms = block_B_erho0(4, 2)
    require(forms == 1440, f"B3 forms {forms}")
    print(f"B3: {forms} E-RHO0 forms at the audited instance scope")

    block_G_witnesses()
    print("G: obstruction witnesses exact (G-DIFF-POS, TAIL-CUT, BRIDGE)")

    lags, coords, hits = block_C(6)
    require(lags == sum(4 * q * q * (q - 1) for q in range(2, 7)), f"C lags {lags}")
    require(coords == sum(4 * q * q * (q - 1) * 2 ** q for q in range(2, 7)),
            f"C coords {coords}")
    require(hits == 260, f"C hits {hits}")
    print(f"C: {lags} lags, {hits} hits, exact hit set")

    qmaxD = 8 if deep else 7
    n, maxima, digest = block_D(qmaxD)
    require(n == sum(q * (q - 1) for q in range(2, qmaxD + 1)), f"D cases {n}")
    require(maxima == (1, 2, 3, 5, 5, 9, 9)[:qmaxD - 1], f"D maxima {maxima}")
    require(digest == DIGESTS[qmaxD], f"D digest {digest}")
    print(f"D: {n} S0 values, maxima {maxima}")

    checks, witness = block_E(200)
    require(checks == 7 * sum(q * (q - 1) for q in range(2, 201)),
            f"E checks {checks}")
    require(witness == (8, 7, 47, 41), f"E witness {witness}")
    print(f"E: {checks} range checks, 4q witness {witness}")

    q, G, L, k, t, S0 = block_F()
    print(f"F: (q,G,L,k) = ({q},{G},{L},{k}) has non-orbit k, t = G-k = {t} >= q,")
    print(f"   and G < S0+q+t = {S0 + q + t}; the theorem's t < q premise fails")

    print("OK")
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except AuditError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
