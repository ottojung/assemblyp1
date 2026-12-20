#!/usr/bin/env python3
"""Exact verifier for x10-o3-short-506.md (#506 milestone 2, exactly eps = 1/20).

Statements checked (all exact integer arithmetic, standard library only):

  REFL  (Theorem REFL, PROVED in the note)
        With p a binary q-periodic word, d = q D0, G = m - d, 0 < k < G,
        t = G - k, rho = G mod q and the reflection
            p'_j := p_{rho-1-j mod q},
        the normal-form words satisfy, as cyclic words of length 2m,
            S' = rot_G(rev S),   T' = rev T,
        hence n_11(S,s) - n_11(T,s) = n_11(S',s) - n_11(T',s) for every s,
        i.e. D_s at (G,k,p) equals D_s at (G,t,p').  The map p -> p' is an
        involution preserving minperiod, so it bijects Z_L(G-k) onto Z_L(k).

  SHORT-FORCE  (Corollary SHORT-FORCE, PROVED in the note)
        In the short-end remainder G-k = t in [1,q-1] (q not dividing k),
        let s0 := min{s >= 8q+1 : s = rho (mod q)} (so s0 <= 9q).  If
        s0 <= L-q-1 and G >= s0+q+t then E-FORCE and ROT-CLS-(1) hold at
        the instance: E_{s0}(k)(p) = L_{s0}(q,rho,t)(p') = -cut_t(p').

Every block asserts its exact count against a pinned value, every failure
raises, and --mutate reruns a reduced case with a deliberately wrong variant
of each checked statement and requires the check to fail.
"""

import itertools
import sys


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def expect(name, got, want):
    check(got == want, "%s: got %r, pinned %r" % (name, got, want))


def words_of(q):
    return list(itertools.product((0, 1), repeat=q))


def minperiod(p):
    q = len(p)
    for t in range(1, q + 1):
        if q % t == 0 and all(p[i] == p[(i + t) % q] for i in range(q)):
            return t
    return q


def locus(q, g):
    return {p for p in words_of(q) if g % minperiod(p) == 0}


def cut(p, shift):
    """sum_c (p_c - p_{c+shift})^2; equals the L1 distance for binary p."""
    q = len(p)
    return sum((p[c] - p[(c + shift) % q]) ** 2 for c in range(q))


def build(p, q, d, G, k):
    """The c=2 normal-form words: w, v, z, S = w+v+z, T = w+w."""
    m = G + d
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(t + k) % G] for t in range(G)]
    return w, v, z, w + v + z, w + w


def reflect(p, rho):
    q = len(p)
    return tuple(p[(rho - 1 - j) % q] for j in range(q))


def D_fast(p, q, d, G, k, s):
    """The audited C2-DEFECT formula: linear part plus truncated autocorrelation."""
    m = G + d
    rho = G % q
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    z = [P[(t + k) % G] for t in range(G)]
    Delta = [p[(a + rho) % q] - p[a % q] for a in range(d)]
    e = [z[t] - P[t] for t in range(G)]
    b = Delta + e
    lin = sum(b[j] * (w[(j - s) % m] + w[(j + s) % m]) for j in range(m))
    quad = sum(b[j] * b[j + s] for j in range(m - s))
    return lin + quad


def E_fast(p, q, d, G, k, s):
    return D_fast(p, q, d, G, k, s + q) - D_fast(p, q, d, G, k, s)


def pair_counts(W):
    """Ordered pair counts on the 2m-circle: cnt[r] = #{(a,b): b-a = r mod 2m}."""
    m = len(W)
    pos = [i for i in range(m) if W[i]] + [m + i for i in range(m) if W[i]]
    cnt = [0] * (2 * m)
    for a in pos:
        for b in pos:
            cnt[(b - a) % (2 * m)] += 1
    return cnt


def E_vecs(q, d, G, k, words, smax):
    """E_s evaluation vectors for s = 1..smax, as tuples over words."""
    return [tuple(E_fast(p, q, d, G, k, s) for p in words) for s in range(1, smax + 1)]


def zero_set_of(vecs, words):
    keep = set(range(len(words)))
    for v in vecs:
        keep = {i for i in keep if v[i] == 0}
    return {words[i] for i in keep}


def limit_form(q, rho, k, s):
    """L_s(q,rho,k) as an evaluation vector over all binary q-periodic words."""
    d = q
    G = s + q + k
    G += (rho - G) % q
    return tuple(E_fast(p, q, d, G, k, s) for p in words_of(q))


def least_S0(q, rho, k, smax):
    """Least S0 such that L_1..L_S0 has no primitive zero (None if not found)."""
    words = words_of(q)
    keep = set(range(len(words)))
    for s in range(1, smax + 1):
        v = limit_form(q, rho, k, s)
        keep = {i for i in keep if v[i] == 0}
        if all(minperiod(words[i]) < q for i in keep):
            return s
    return None


def least_G(q, d, rho):
    """Least G > 5d with G = rho (mod q)."""
    G = 5 * d + 1
    return G + ((rho - G) % q)


# ------------------------------------------------------------------- blocks


def block_A(records, qmax=5):
    """The exact cyclic-word identity S' = rot_G(rev S), T' = rev T."""
    count = 0
    for q in range(2, qmax + 1):
        words = words_of(q)
        for d in (q, 2 * q):
            for rho in range(q):
                G = least_G(q, d, rho)
                for k in range(1, G):
                    t = G - k
                    for p in words:
                        w, v, z, S, T = build(p, q, d, G, k)
                        pp = reflect(p, rho)
                        check(minperiod(pp) == minperiod(p), "reflection changed minperiod")
                        w2, v2, z2, S2, T2 = build(pp, q, d, G, t)
                        m2 = len(S)
                        for i in range(m2):
                            check(S[(m2 - 1 - ((i + G) % m2)) % m2] == S2[i],
                                  "S word identity fails at %r" % ((q, d, rho, G, k, p, i),))
                            check(T[m2 - 1 - i] == T2[i],
                                  "T word identity fails at %r" % ((q, d, rho, G, k, p, i),))
                        count += 1
    records.append(("A", count))


def block_B(records, qmax=4):
    """Definitional D_s equality from 2m-circular ordered pair counts."""
    count = 0
    for q in range(2, qmax + 1):
        words = words_of(q)
        for d in (q, 2 * q):
            if q == 4 and d == q:
                continue
            for rho in range(q):
                G = least_G(q, d, rho)
                for k in range(1, G):
                    t = G - k
                    for p in words:
                        _, _, _, S, T = build(p, q, d, G, k)
                        pp = reflect(p, rho)
                        _, _, _, S2, T2 = build(pp, q, d, G, t)
                        cs, ct = pair_counts(S), pair_counts(T)
                        cs2, ct2 = pair_counts(S2), pair_counts(T2)
                        for s in range(0, G + d):
                            check(cs[s] - ct[s] == cs2[s] - ct2[s],
                                  "definitional defect differs at %r" % ((q, d, rho, G, k, p, s),))
                        count += 1
    records.append(("B", count))


def block_C(records, qmax=5):
    """Zero-set bijection at every admissible L; the set equality is recorded."""
    count = 0
    seteq = 0
    proper = 0
    for q in range(2, qmax + 1):
        words = words_of(q)
        for d in (q, 2 * q):
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                lmin = (5 * m) // 6 + 1
                for k in range(1, G):
                    t = G - k
                    if k % q == 0 or t % q == 0:
                        continue
                    if k == t:
                        continue
                    vecs = E_vecs(q, d, G, k, words, G - q - 1)
                    vecs2 = E_vecs(q, d, G, t, words, G - q - 1)
                    for L in range(max(lmin, q + 2), G + 1):
                        S = L - q - 1
                        Z = zero_set_of(vecs[:S], words)
                        Z2 = zero_set_of(vecs2[:S], words)
                        RZ2 = {reflect(p, rho) for p in Z2}
                        check(Z == RZ2,
                              "reflection bijection fails at %r" % ((q, d, rho, G, k, L),))
                        check(not any(minperiod(p) == q for p in Z),
                              "primitive zero at %r" % ((q, d, rho, G, k, L),))
                        if Z == Z2:
                            seteq += 1
                        else:
                            proper += 1
                        count += 1
    records.append(("C", count))
    records.append(("C_seteq", seteq))
    records.append(("C_proper", proper))


def block_D(records, qmax=5):
    """Corollary SHORT-FORCE on its proved range, with every side condition."""
    count = 0
    for q in range(2, qmax + 1):
        words = words_of(q)
        for D0 in (1, 2, 3):
            d = q * D0
            for rho in range(q):
                for t in range(1, q):
                    s0 = 8 * q + 1 + ((rho - 1) % q)
                    if D0 == 1:
                        G = s0 + q + t
                        G += (rho - G) % q
                    else:
                        G = least_G(q, d, rho)
                    m = G + d
                    lmin = (5 * m) // 6 + 1
                    check(lmin <= G, "no admissible L")
                    L = G if D0 == 1 else lmin
                    k = G - t
                    if k % q == 0:
                        continue
                    check(1 <= k < G and t % q != 0, "non-orbit fails")
                    check(s0 <= L - q - 1, "s0 outside the E-system range")
                    check(G >= s0 + q + t, "G side condition fails")
                    d2 = 2 * q
                    check(d2 >= q + t, "TAIL-CUT d condition")
                    G2 = s0 + d2
                    check(G2 >= s0 + q + t and G2 % q == rho, "limit instance")
                    lim = tuple(E_fast(p, q, d2, G2, t, s0) for p in words)
                    check(lim == tuple(-cut(p, t) for p in words), "L_s0(t) != -cut_t")
                    pps = [reflect(p, rho) for p in words]
                    ev = tuple(E_fast(p, q, d, G, k, s0) for p in words)
                    check(ev == tuple(-cut(pp, t) for pp in pps), "E_s0(k) != -cut_t(p')")
                    vecs = E_vecs(q, d, G, k, words, L - q - 1)
                    Z = zero_set_of(vecs, words)
                    check(not any(minperiod(p) == q for p in Z), "primitive zero")
                    count += 1
    records.append(("D", count))


def block_E(records, qmax=7, pinned=(1, 2, 3, 5, 5, 9)):
    """Exact S0(q,rho,t) maxima for t < q (computed table, pinned per q)."""
    maxima = []
    for q in range(2, qmax + 1):
        mx = 0
        for rho in range(q):
            for t in range(1, q):
                s0 = least_S0(q, rho, t, 4 * q + 2)
                check(s0 is not None, "no S0 found at %r" % ((q, rho, t),))
                mx = max(mx, s0)
        maxima.append(mx)
    expect("E maxima", tuple(maxima), pinned)
    records.append(("E", sum(maxima)))


def block_F(records, qmax=6):
    """Range arithmetic of the short end, exactly as in the note."""
    count = 0
    d1_covered = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            s0 = 8 * q + 1 + ((rho - 1) % q)
            check(s0 <= 9 * q, "s0 <= 9q")
            check(s0 == (9 * q if rho == 0 else 8 * q + rho), "s0 formula")
            for t in range(1, q):
                for D0 in (2, 3):
                    d = q * D0
                    G = least_G(q, d, rho)
                    check(G >= s0 + q + t, "D0>=2 range")
                    count += 1
                # d = q: the least G never reaches the TAIL-CUT lag
                check(least_G(q, q, rho) < s0 + q + t, "D0=1 range")
                # d = q: covered once G >= s0+q+t and L >= s0+q+1
                G = s0 + q + t
                G += (rho - G) % q
                L = G
                if G >= s0 + q + t and L >= s0 + q + 1:
                    d1_covered += 1
                count += 1
    expect("F d1_covered", d1_covered, 70)
    records.append(("F", count))


# ---------------------------------------------------------------- mutations


def mutation_report():
    """Run a reduced case with a wrong variant and require the check to fail."""
    caught = []

    def caught_by(name, fn):
        try:
            fn()
        except CheckError:
            caught.append(name)
        else:
            raise CheckError("mutation %s survived" % name)

    def m1():
        q, d, rho, G, k = 4, 8, 1, 41, 39
        t = G - k
        for p in words_of(q):
            _, _, _, S, _ = build(p, q, d, G, k)
            pp = tuple(p[(rho - j) % q] for j in range(q))  # wrong offset
            _, _, _, S2, _ = build(pp, q, d, G, t)
            m2 = len(S)
            for i in range(m2):
                check(S[(m2 - 1 - ((i + G) % m2)) % m2] == S2[i], "wrong-offset reflection")

    caught_by("M1_reflection_offset", m1)

    def m2():
        q, d, rho, G, k = 4, 8, 1, 41, 39
        t = G - k
        for p in words_of(q):
            _, _, _, S, _ = build(p, q, d, G, k)
            pp = tuple(reversed(p))  # no rotation
            _, _, _, S2, _ = build(pp, q, d, G, t)
            m2_ = len(S)
            for i in range(m2_):
                check(S[(m2_ - 1 - ((i + G) % m2_)) % m2_] == S2[i], "plain reversal")

    caught_by("M2_plain_reversal", m2)

    def m3():
        q, d, G, k = 4, 8, 41, 39
        for p in words_of(q):
            for s in range(1, 3 * q):
                check(E_fast(p, q, d, G, k, s) == E_fast(p, q, d, G, k, s + 1),
                      "wrong parameter k")

    caught_by("M3_wrong_parameter", m3)

    def m4():
        q, rho, t, s = 3, 1, 2, 1  # below the proved TAIL-CUT bound 4d+1
        d2 = 2 * q
        G2 = s + d2
        G2 += (rho - G2) % q
        lim = tuple(E_fast(p, q, d2, G2, t, s) for p in words_of(q))
        check(lim == tuple(-cut(p, t) for p in words_of(q)), "TAIL-CUT below 4d+1")

    caught_by("M4_tailcut_lag", m4)

    def m5():
        q, rho, t = 4, 1, 2
        s0 = 8 * q + 1 + ((rho - 1) % q)
        d2, G2 = 2 * q, s0 + 2 * q
        lim = tuple(E_fast(p, q, d2, G2, t, s0) for p in words_of(q))
        ck = tuple(cut(p, G2 - t) for p in words_of(q))  # cut_k instead of cut_t
        check(lim == tuple(-x for x in ck), "separator cut_k")

    caught_by("M5_separator", m5)

    def m6():
        q, t = 5, 3
        G = 70
        Z = zero_set_of(E_vecs(q, q, G, t, words_of(q), G - q - 1), words_of(q))
        check(not any(minperiod(p) <= q for p in Z), "primitive filter")

    caught_by("M6_primitive_filter", m6)

    def m7():
        q, rho, t = 5, 4, 4
        s0 = 8 * q + 1 + ((rho - 1) % q)
        G = s0 + q + t - 1
        check(G >= s0 + q + t, "G off by one")

    caught_by("M7_G_condition", m7)

    def m8():
        q, rho, t = 4, 1, 2
        s0 = 8 * q + 1 + ((rho - 1) % q)
        d2, G2 = 2 * q, s0 + 2 * q + 1  # G2 not = rho (mod q)
        lim = tuple(E_fast(p, q, d2, G2, t, s0) for p in words_of(q))
        check(lim == tuple(-cut(p, t) for p in words_of(q)), "wrong residue limit")

    caught_by("M8_limit_residue", m8)

    return caught


# --------------------------------------------------------------------- main


def main(argv):
    mutate = "--mutate" in argv
    deep = "--deep" in argv
    records = []
    block_A(records, qmax=5 if not deep else 6)
    block_B(records, qmax=4)
    block_C(records, qmax=5)
    block_D(records, qmax=5)
    block_E(records, qmax=7 if not deep else 8,
            pinned=(1, 2, 3, 5, 5, 9) if not deep else (1, 2, 3, 5, 5, 9, 9))
    block_F(records)
    if mutate:
        caught = mutation_report()
        expect("mutations", len(caught), 8)
        records.append(("M", len(caught)))
    pins = {
        "A": 18048 if not deep else 54528,
        "B": 4032,
        "C": 480,
        "C_seteq": 480,
        "C_proper": 0,
        "D": 90,
        "E": 25 if not deep else 34,
        "F": 210,
    }
    if mutate:
        pins["M"] = 8
    got = dict(records)
    expect("block names", tuple(sorted(got)), tuple(sorted(pins)))
    for name in sorted(pins):
        expect("block %s" % name, got[name], pins[name])
    for name, count in records:
        print("%s: %d" % (name, count))
    print("OK: %d blocks" % len(records))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as exc:
        print("FAIL: %s" % exc)
        sys.exit(1)
