#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-span-506.md (#506 milestone 2, eps = 1/20).

Standard library only; exact integers and Fractions; no randomness; no floating
point in any decision.

Setting (the c = 2 normal form of the O3 chain, TWO-ARC-CLASS / C2-FORM /
C2-DEFECT at their audited scope): d = q D0, G = q T + rho, m = G + d,
w = p^infty[:m] for a binary q-periodic p, P = w[:G], v = w[G:m],
z = rot_k(P) (z_t = P[(t+k) mod G]), S = w + v + z, T = w + w, and
D_s = n_11(S, s) - n_11(T, s) on the 2m-circular words.  E_s := D_{s+q} - D_s
and cut_A(p) := sum_c (p_c - p_{c+k})^2.

Blocks (every count is asserted against PINS, every failure is fatal):

  A  The quadratic forms for D_s (from the audited C2-DEFECT identity) agree
     with the definitional circular defect: every p, every (instance, k).
  B  Interior identity: E_s = -cut_A exactly for every s = G (mod q) in the
     window -- [k, G-k-q] when rho != 0, [q, G-q] when rho = 0 -- and for no
     other s in [1, G-q] (asserted as exact set equality per instance).
  C  q-periodicity E_{s+q} = E_s on exactly [k, G-k-2q] (rho != 0) and
     [1, G-2q] (rho = 0).
  D  The span statement: cut_A in the Q-span of {E_s : 1 <= s <= L-q-1} for
     the 504-instance family (q <= 6; --deep q <= 7 gives 912), and some
     single E_s is a nonzero multiple of cut_A in every instance.
  E  Counterexamples to the span statement for large k (exact rank pins),
     with a definitional confirmation of every E_s value.
  F  Semantic mutations of this verifier's own routines, each asserted caught.
"""

import sys
from fractions import Fraction

Fr = Fraction


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# words and the definitional defect


def pword(pmask, q):
    return [(pmask >> c) & 1 for c in range(q)]


def n11(X, s, N):
    return sum(1 for t in range(N) if X[t] and X[(t + s) % N])


def defect_definitional(S, T, s, N):
    return n11(S, s, N) - n11(T, s, N)


def build(q, d, G, k, pmask):
    m = d + G
    p = pword(pmask, q)
    w = [p[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    return m, p, w, P, v, z, w + v + z, w + w


def minperiod(u):
    n = len(u)
    for qq in range(1, n + 1):
        if n % qq == 0 and all(u[i] == u[i % qq] for i in range(n)):
            return qq
    return n


# ---------------------------------------------------------------------------
# quadratic forms in p


def form_at(forms, s, q):
    """E_s = D_{s+q} - D_s as a form (full coefficients of p_i p_j)."""
    E = {}
    for key in set(forms[s + q]) | set(forms[s]):
        v = forms[s + q].get(key, 0) - forms[s].get(key, 0)
        if v:
            E[key] = v
    return E


def evalvec(Q, q):
    out = []
    for pmask in range(1 << q):
        p = pword(pmask, q)
        out.append(sum(c * p[i] * p[j] for (i, j), c in Q.items()))
    return tuple(out)


def forms_all_s(q, d, G, k, mutate=None):
    """The quadratic forms D_s in p for every s in [0, G] (audited C2-DEFECT)."""
    m = d + G
    K = G - k
    rho = G % q

    def pair(x, y):
        out = {}
        for key, val in ((x, 1), (y, -1)):
            out[key] = out.get(key, 0) + val
            if out[key] == 0:
                del out[key]
        return out

    e = []
    for t in range(G):
        a = k if t < K else k - rho
        e.append(pair((t + a) % q, t % q))
    Delta = [pair((c + rho) % q, c) for c in range(q)]
    if mutate == "delta-sign":
        Delta = [{cc: -v for cc, v in Dd.items()} for Dd in Delta]
    b = [Delta[j % q] for j in range(d)] + e

    def linadd(a, c):
        out = dict(a)
        for i, vv in c.items():
            out[i] = out.get(i, 0) + vv
            if out[i] == 0:
                del out[i]
        return out

    def linmul(a, c):
        out = {}
        for i, ai in a.items():
            for j, cj in c.items():
                key = (min(i, j), max(i, j))
                out[key] = out.get(key, 0) + ai * cj
        return out

    forms = []
    for s in range(G + 1):
        Q = {}
        for j in range(m):
            wl = {}
            for off in (-s, s):
                a = j + off
                aa = a % m if a < 0 or a >= m else a
                wl = linadd(wl, {aa % q: 1})
            for key, val in linmul(b[j], wl).items():
                Q[key] = Q.get(key, 0) + val
        for j in range(m - s):
            for key, val in linmul(b[j], b[j + s]).items():
                Q[key] = Q.get(key, 0) + val
        forms.append({a: v for a, v in Q.items() if v})
    return forms


def cutA_form(q, k):
    Q = {}
    for c in range(q):
        i, j = c, (c + k) % q
        for a in (i, j):
            Q[(a, a)] = Q.get((a, a), 0) + 1
        key = (min(i, j), max(i, j))
        Q[key] = Q.get(key, 0) - 2
    return {a: v for a, v in Q.items() if v}


# ---------------------------------------------------------------------------
# exact rational linear algebra on evaluation vectors


def rank_rows(rows, ncols):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(ncols):
        pr = None
        for i in range(r, len(rows)):
            if rows[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def ranks(target, mats):
    n = len(target)
    rows = [[M[i] for M in mats] for i in range(n)]
    ra = rank_rows(rows, len(mats))
    aug = [rows[i] + [target[i]] for i in range(n)]
    return ra, rank_rows(aug, len(mats) + 1)


def in_span(target, mats):
    ra, rb = ranks(target, mats)
    return ra == rb


def proportional(M, C, q):
    mv, cv = evalvec(M, q), evalvec(C, q)
    c = None
    for a, b in zip(mv, cv):
        if b == 0:
            if a != 0:
                return None
        else:
            r = Fr(a, b)
            if c is None:
                c = r
            elif c != r:
                return None
    return c


# ---------------------------------------------------------------------------
# instance families


def span_cases(qmax, D0max, Tsteps):
    out = []
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + Tsteps):
                for rho in range(q):
                    G = q * T + rho
                    m = G + d
                    Ls = sorted({max(2, (5 * m) // 6 + 1, m - G), G})
                    for L in Ls:
                        if 5 * m >= 6 * L or L > G or L - q - 1 < 1:
                            continue
                        for k in range(1, min(G, 2 * q + 1)):
                            if k % q == 0 or (G - k) % q == 0:
                                continue
                            out.append((q, D0, T, rho, L, k))
    return out


def window_cases(qmax, D0max, Tsteps):
    """(q, d, G, k) with the minimal admissible L; k < 2q+1, non-orbit."""
    out = []
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + Tsteps):
                for rho in range(q):
                    G = q * T + rho
                    m = G + d
                    L = max(2, (5 * m) // 6 + 1, m - G)
                    if 5 * m >= 6 * L or L > G or L - q - 1 < 1:
                        continue
                    for k in range(1, min(G, 2 * q + 1)):
                        if k % q == 0 or (G - k) % q == 0:
                            continue
                        out.append((q, d, G, k, L))
    return out


# ---------------------------------------------------------------------------
# blocks


def block_A(qmax, D0max):
    total = 0
    inst = 0
    for q in range(2, qmax + 1):
        for D0 in range(1, D0max + 1):
            d = q * D0
            for T in range(5 * D0, 5 * D0 + 2):
                for rho in range(q):
                    G = q * T + rho
                    for k in range(1, G):
                        if k % q == 0 or (G - k) % q == 0:
                            continue
                        forms = forms_all_s(q, d, G, k)
                        for pmask in range(1 << q):
                            m, p, w, P, v, z, S, T2 = build(q, d, G, k, pmask)
                            for s in range(G + 1):
                                want = defect_definitional(S, T2, s, 2 * m)
                                got = sum(c * p[i] * p[j] for (i, j), c in forms[s].items())
                                check(got == want,
                                      "A: form != definitional at %r s=%d p=%s" % ((q, d, G, k), s, p))
                                total += 1
                        inst += 1
    check(total == PINS[("A", qmax)], "A count %d != pinned %d" % (total, PINS[("A", qmax)]))
    return "A: %d form evaluations over %d (instance,k)" % (total, inst)


def block_B(qmax, D0max):
    total = 0
    inst = 0
    for (q, d, G, k, L) in window_cases(qmax, D0max, 2):
        rho = G % q
        forms = forms_all_s(q, d, G, k)
        C = cutA_form(q, k)
        nC = tuple(-x for x in evalvec(C, q))
        lo, hi = (1, G - q) if rho == 0 else (k, G - k - q)
        good = []
        if lo <= hi:
            for s in range(1, G - q + 1):
                E = form_at(forms, s, q)
                if s % q == G % q and lo <= s <= hi:
                    if evalvec(E, q) == nC:
                        good.append(s)
                    total += 1
                else:
                    check(evalvec(E, q) != nC,
                          "B: E_s = -cut_A outside the window at %r s=%d" % ((q, G, k), s))
        want = [s for s in range(1, G - q + 1) if s % q == G % q and lo <= s <= hi]
        check(good == want, "B: -cut_A set %r != window %r at %r" % (good, want, (q, G, k)))
        if want:
            inst += 1
    check(total == PINS[("B", qmax)], "B count %d != pinned %d" % (total, PINS[("B", qmax)]))
    return "B: %d (instance,k,s) interior identities over %d instances with a window" % (total, inst)


def block_C(qmax, D0max):
    total = 0
    for (q, d, G, k, L) in window_cases(qmax, D0max, 2):
        forms = forms_all_s(q, d, G, k)
        lo, hi = (1, G - 2 * q) if G % q == 0 else (k, G - k - 2 * q)
        for s in range(1, G - 2 * q + 1):
            same = evalvec(form_at(forms, s, q), q) == evalvec(form_at(forms, s + q, q), q)
            if lo <= s <= hi:
                check(same, "C: E not q-periodic inside the window at %r s=%d" % ((q, G, k), s))
                total += 1
    check(total == PINS[("C", qmax)], "C count %d != pinned %d" % (total, PINS[("C", qmax)]))
    return "C: %d (instance,k,s) periodicity identities" % (total,)


def block_D(qmax, D0max, Tsteps):
    cases = span_cases(qmax, D0max, Tsteps)
    hits = 0
    prop = 0
    for (q, D0, T, rho, L, k) in cases:
        d = q * D0
        G = q * T + rho
        forms = forms_all_s(q, d, G, k)
        Es = [form_at(forms, s, q) for s in range(1, L - q)]
        C = cutA_form(q, k)
        check(in_span(evalvec(C, q), [evalvec(E, q) for E in Es]),
              "D: cut_A not in span at %r" % ((q, D0, T, rho, L, k),))
        hits += 1
        if any(proportional(E, C, q) not in (None, 0) for E in Es):
            prop += 1
    check(hits == PINS[("D", qmax)], "D count %d != pinned %d" % (hits, PINS[("D", qmax)]))
    check(prop == hits, "D: only %d/%d instances have a proportional E_s" % (prop, hits))
    return "D: %d span instances, all with cut_A in the span and a proportional E_s" % (hits,)


def block_E():
    out = []
    for (q, d, G, k, L, want_rank_span, want_rank_aug) in CEXAMPLES:
        forms = forms_all_s(q, d, G, k)
        Es = [form_at(forms, s, q) for s in range(1, L - q)]
        mats = [evalvec(E, q) for E in Es]
        C = evalvec(cutA_form(q, k), q)
        ra, rb = ranks(C, mats)
        check((ra, rb) == (want_rank_span, want_rank_aug),
              "E: rank pin %r != %r at %r" % ((ra, rb), (want_rank_span, want_rank_aug), (q, d, G, k)))
        check(not in_span(C, mats), "E: span unexpectedly holds at %r" % ((q, d, G, k),))
        for pmask in range(1 << q):
            m, p, w, P, v, z, S, T2 = build(q, d, G, k, pmask)
            D = [defect_definitional(S, T2, s, 2 * m) for s in range(G + 1)]
            for s, M in zip(range(1, L - q), mats):
                check(D[s + q] - D[s] == M[pmask],
                      "E: definitional E_s mismatch at %r s=%d" % ((q, d, G, k), s))
        out.append((q, G, k, (ra, rb)))
    check(len(out) == PINS[("E", 0)], "E count %d != pinned %d" % (len(out), PINS[("E", 0)]))
    return "E: %d span counterexamples, ranks %s" % (len(out), [o[3] for o in out])


def block_F():
    caught = 0
    total = 0

    def expect_fail(label, fn):
        nonlocal caught, total
        total += 1
        try:
            fn()
        except AssertionError:
            caught += 1
            return
        raise AssertionError("F: mutation not caught: %s" % label)

    # 1. Delta sign flipped: the forms no longer match the definitional defect
    def mut_delta():
        q, d, G, k = 3, 3, 16, 2
        forms = forms_all_s(q, d, G, k, mutate="delta-sign")
        for pmask in range(1 << q):
            m, p, w, P, v, z, S, T2 = build(q, d, G, k, pmask)
            for s in range(G + 1):
                want = defect_definitional(S, T2, s, 2 * m)
                got = sum(c * p[i] * p[j] for (i, j), c in forms[s].items())
                check(got == want, "delta sign")
    expect_fail("Delta sign", mut_delta)

    # 2. the -cut_A target shifted to cut_{k+1}: the window identity must fail
    def mut_target():
        q, d, G, k = 3, 3, 16, 2
        forms = forms_all_s(q, d, G, k)
        C2 = evalvec(cutA_form(q, k + 1), q)
        s = 4  # a window point: E_4 = -cut_A for k = 2
        check(evalvec(form_at(forms, s, q), q) == tuple(-x for x in C2), "shifted target")
    expect_fail("cut target", mut_target)

    # 3. periodicity with the wrong shift s+1 instead of s+q
    def mut_shift():
        q, d, G, k = 3, 3, 16, 2
        forms = forms_all_s(q, d, G, k)
        s = 4
        check(evalvec(form_at(forms, s, q), q) == evalvec(form_at(forms, s + 1, q), q), "shift")
    expect_fail("period shift", mut_shift)

    # 4. span target replaced by p_0 p_1 (not in the span at the counterexample)
    def mut_span_target():
        q, d, G, k, L = 6, 6, 31, 28, 31
        forms = forms_all_s(q, d, G, k)
        Es = [evalvec(form_at(forms, s, q), q) for s in range(1, L - q)]
        X = evalvec({(0, 1): 1}, q)
        check(in_span(X, Es), "span target p0 p1")
    expect_fail("span target", mut_span_target)

    # 5. one step above the window the identity fails
    def mut_window():
        q, d, G, k = 6, 6, 31, 2
        forms = forms_all_s(q, d, G, k)
        C = cutA_form(q, k)
        nC = tuple(-x for x in evalvec(C, q))
        hi = G - k - q
        rem = (G - hi) % q
        s = hi + (rem if rem else q)
        check(evalvec(form_at(forms, s, q), q) == nC, "window edge")
    expect_fail("window edge", mut_window)

    # 6. a non-divisor period: q = 2 for u = 010 (d = 3)
    def mut_period():
        check(minperiod([0, 1, 0]) == 2, "non-divisor period")
    expect_fail("non-divisor period", mut_period)

    # 7. proportionality accepted with c = 0 (the zero form is not a witness)
    def mut_zero_witness():
        q, d, G, k = 3, 3, 16, 2
        forms = forms_all_s(q, d, G, k)
        C = cutA_form(q, k)
        for s in range(1, G - q + 1):
            check(proportional(form_at(forms, s, q), C, q) not in (None, 0),
                  "zero witness at s=%d" % s)
    expect_fail("zero witness", mut_zero_witness)

    check(total == PINS[("F", 0)], "F count %d != pinned %d" % (total, PINS[("F", 0)]))
    check(caught == total, "F: %d/%d caught" % (caught, total))
    return "F: %d/%d semantic mutations caught" % (caught, total)


def block_G():
    """Lemma M-IND (COMPUTED): E_s as a form is the same for every G = rho (mod q)
    with G >= s + q + k, at the pinned families."""
    comparisons = 0
    for (q, d, k, rho, s) in MIND_FAMILIES:
        base = None
        seen = 0
        for j in range(MIND_OFFSETS, MIND_OFFSETS + MIND_COUNT):
            G = rho + j * q if rho else j * q
            if G < s + q + k:
                continue
            forms = forms_all_s(q, d, G, k)
            val = evalvec(form_at(forms, s, q), q)
            if base is None:
                base = val
            else:
                check(val == base, "G: E_s depends on m at %r G=%d" % ((q, d, k, rho, s), G))
                comparisons += 1
            seen += 1
        check(seen >= 2, "G: family %r has fewer than two G" % ((q, d, k, rho, s),))
    check(comparisons == PINS[("G", 0)], "G count %d != pinned %d" % (comparisons, PINS[("G", 0)]))
    return "G: %d m-independence comparisons over %d families" % (comparisons, len(MIND_FAMILIES))


# ---------------------------------------------------------------------------
# pinned exact values (every count reported above is asserted against these)


PINS = {
    ("A", 4): 212144, ("A", 5): 1015216,
    ("B", 5): 1180, ("B", 6): 2210,
    ("C", 5): 4441, ("C", 6): 9704,
    ("D", 6): 504, ("D", 7): 912,
    ("E", 0): 3, ("F", 0): 7, ("G", 0): 18,
}

MIND_OFFSETS = 5
MIND_COUNT = 4
MIND_FAMILIES = [
    # q, d, k, rho, s
    (3, 3, 2, 1, 4),
    (3, 3, 2, 1, 7),
    (3, 3, 1, 0, 3),
    (4, 4, 3, 2, 6),
    (5, 5, 2, 1, 6),
    (6, 6, 2, 1, 13),
]

CEXAMPLES = [
    # q, d, G, k, L, rank{E_s}, rank{E_s, cut_A}: the two ranks differ
    (6, 6, 31, 28, 31, 6, 7),
    (6, 6, 31, 29, 31, 4, 5),
    (4, 4, 21, 19, 21, 3, 4),
]


def main():
    argv = sys.argv[1:]
    deep = "--deep" in argv
    wide = "--wide" in argv
    print(block_A(5 if wide else 4, 2))
    print(block_B(6 if deep else 5, 2))
    print(block_C(6 if deep else 5, 2))
    print(block_D(7 if deep else 6, 2, 2))
    print(block_E())
    print(block_F())
    print(block_G())
    print("OK")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as exc:
        print("FAIL: %s" % (exc,))
        raise SystemExit(1)
