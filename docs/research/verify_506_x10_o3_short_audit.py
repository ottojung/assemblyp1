#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-short-506.md (#506 milestone 2).

Written from scratch for the audit; no code is shared with the packet
verifier verify_506_x10_o3_short.py.  The engine is a bitmask engine: a word
of length n is an integer whose bit i is the letter at position i, and the
ordered 1-1 pair count at circular distance s on the doubled word is a
popcount of the doubled word against its rotation.  All arithmetic is exact
integer arithmetic; there is no randomness and no floating point.

Blocks (default):
  A  Theorem REFL: the cyclic word identity S' = rot_G(rev S), T' = rev T,
     and minperiod(p') = minperiod(p), over the finite family.
  B  Theorem REFL: the definitional defect equality D_s(G,k,p) =
     D_s(G,G-k,p') for every s on the 2m circle.
  C  The zero-set bijection Z_L(G-k) = R(Z_L(k)) at every admissible L of
     the family, with the set equality counted separately and a non-vacuity
     count of the cases with nonempty zero set.
  D  Corollary SHORT-FORCE at every instance of its family: all side
     conditions, the TAIL-CUT separator identity L_{s0}(t) = -cut_t, the
     instance identity E_{s0}(k)(p) = -cut_t(p'), and no primitive zero of
     the full E-system.
  E  The least S0(q,rho,t) for t < q and the maxima table, with a
     re-evaluation at a second G class and at d = 2q (S0-FREE / L-IND).
  F  The exact range arithmetic of Sec. 3.2 and of the S0 <= 4q closure.
  --long   adds q = 8 to E and q = 6 to A/B.
  --mutate adds statement-level mutation tests of this verifier's own
           checks and of the packet verifier's checks (mutated copies are
           executed from a temporary file; the committed packet verifier is
           never modified).
"""

import itertools
import os
import sys
import tempfile


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def pin(name, got, want):
    need(got == want, "%s: got %r, pinned %r" % (name, got, want))


COUNTS = {}


def bump(name, by=1):
    COUNTS[name] = COUNTS.get(name, 0) + by


# ---------------------------------------------------------------- words

def bits(p, q, n):
    """Bitmask of the length-n prefix of p^infty (bit i = letter i)."""
    s = "".join(str(p[i % q]) for i in range(n))
    return int(s[::-1] or "0", 2)


def low(x, n):
    return x & ((1 << n) - 1)


def rot(x, s, n):
    """Rotate x so that bit i of the result is bit i+s of x (the note's convention)."""
    s %= n
    if s == 0:
        return x
    return low((x >> s) | (x << (n - s)), n)


def rev(x, n):
    return int(bin(x)[2:].zfill(n)[::-1] or "0", 2)


def minperiod(p):
    q = len(p)
    for t in range(1, q + 1):
        if q % t == 0 and all(p[i] == p[(i + t) % q] for i in range(q)):
            return t
    return q


def words(q):
    return list(itertools.product((0, 1), repeat=q))


def cut(p, shift):
    q = len(p)
    return sum((p[c] - p[(c + shift) % q]) ** 2 for c in range(q))


def reflect(p, rho):
    q = len(p)
    return tuple(p[(rho - 1 - j) % q] for j in range(q))


# ------------------------------------------------------- normal form

def norm_form(p, q, d, G, k):
    """Return (S, T, m) as bitmasks for the c = 2 normal form."""
    m = G + d
    w = bits(p, q, m)
    P = low(w, G)
    v = w >> G
    z = rot(P, k, G)
    S = w | (v << m) | (z << (m + d))
    T = w | (w << m)
    return S, T, m


def pair_counts(W, n, smax):
    """n_11(W, s) for s = 0..smax on the circle of length n = |W|, by popcounts."""
    out = []
    for s in range(smax + 1):
        out.append((W & rot(W, s, n)).bit_count())
    return out


def defect_vector(S, T, m, smax):
    n2 = 2 * m
    cs = pair_counts(S, n2, smax)
    ct = pair_counts(T, n2, smax)
    return [cs[s] - ct[s] for s in range(smax + 1)]


def E_vector(p, q, d, G, k, smax):
    """E_s for s = 1..smax, definitionally (D_{s+q} - D_s)."""
    S, T, m = norm_form(p, q, d, G, k)
    D = defect_vector(S, T, m, smax + q)
    return [D[s + q] - D[s] for s in range(1, smax + 1)]


def cap_vector(p, q, d, G, k, smax):
    """Least s >= 1 with E_s != 0 (smax+1 when all vanish)."""
    ev = E_vector(p, q, d, G, k, smax)
    for i, x in enumerate(ev):
        if x != 0:
            return i + 1
    return smax + 1


def least_G(q, d, rho):
    G = 5 * d + 1
    return G + ((rho - G) % q)


def round_up(G, rho, q):
    return G + ((rho - G) % q)


# ---------------------------------------------------------------- blocks

def block_A(qmax=5):
    """Theorem REFL, cyclic word identity and minperiod, packet family."""
    for q in range(2, qmax + 1):
        ws = words(q)
        for d in (q, 2 * q):
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                n2 = 2 * m
                for k in range(1, G):
                    t = G - k
                    for p in ws:
                        S, T, _ = norm_form(p, q, d, G, k)
                        pp = reflect(p, rho)
                        need(minperiod(pp) == minperiod(p),
                             "reflection changed minperiod at %r" % ((q, d, rho, G, k, p),))
                        S2, T2, _ = norm_form(pp, q, d, G, t)
                        need(rot(rev(S, n2), G, n2) == S2,
                             "S' != rot_G(rev S) at %r" % ((q, d, rho, G, k, p),))
                        need(rev(T, n2) == T2,
                             "T' != rev T at %r" % ((q, d, rho, G, k, p),))
                        bump("A")
    # no admissibility: small G, G < d, and orbit k
    for q, d, G in ((2, 6, 1), (3, 3, 4), (2, 2, 3), (5, 10, 2)):
        m = G + d
        n2 = 2 * m
        for k in range(1, G):
            t = G - k
            for p in words(q):
                S, T, _ = norm_form(p, q, d, G, k)
                pp = reflect(p, G % q)
                S2, T2, _ = norm_form(pp, q, d, G, t)
                need(rot(rev(S, n2), G, n2) == S2, "A_noadm S at %r" % ((q, d, G, k, p),))
                need(rev(T, n2) == T2, "A_noadm T at %r" % ((q, d, G, k, p),))
                bump("A_noadm")


def block_B(qmax=4):
    """Theorem REFL, definitional defect equality for every s."""
    for q in range(2, qmax + 1):
        ws = words(q)
        for d in (q, 2 * q):
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                n2 = 2 * m
                for k in range(1, G):
                    t = G - k
                    for p in ws:
                        S, T, _ = norm_form(p, q, d, G, k)
                        pp = reflect(p, rho)
                        S2, T2, _ = norm_form(pp, q, d, G, t)
                        D = defect_vector(S, T, m, n2 - 1)
                        D2 = defect_vector(S2, T2, m, n2 - 1)
                        need(D == D2,
                             "definitional defect differs at %r" % ((q, d, rho, G, k, p),))
                        bump("B")


def block_C(qmax=5):
    """Zero-set bijection at every admissible L; set equality counted."""
    for q in range(2, qmax + 1):
        ws = words(q)
        for d in (q, 2 * q):
            for rho in range(q):
                G = least_G(q, d, rho)
                m = G + d
                lmin = (5 * m) // 6 + 1
                smax = G - q - 1
                for k in range(1, G):
                    t = G - k
                    if k % q == 0 or t % q == 0 or k == t:
                        continue
                    capk = {(p): cap_vector(p, q, d, G, k, smax) for p in ws}
                    capt = {(p): cap_vector(p, q, d, G, t, smax) for p in ws}
                    for L in range(max(lmin, q + 2), G + 1):
                        S0 = L - q - 1
                        Z = {p for p in ws if capk[p] > S0}
                        Z2 = {p for p in ws if capt[p] > S0}
                        RZ2 = {reflect(p, rho) for p in Z2}
                        need(Z == RZ2,
                             "zero-set bijection fails at %r" % ((q, d, rho, G, k, L),))
                        need(not any(minperiod(p) == q for p in Z),
                             "primitive zero at %r" % ((q, d, rho, G, k, L),))
                        bump("C")
                        if Z == Z2:
                            bump("C_seteq")
                        else:
                            bump("C_proper")
                        if Z:
                            bump("C_nonempty")
                        if len(Z) > 2:  # more than the two constants
                            bump("C_rich")


def block_D(qmax=5):
    """Corollary SHORT-FORCE on its family, every side condition."""
    for q in range(2, qmax + 1):
        ws = words(q)
        for D0 in (1, 2, 3):
            d = q * D0
            for rho in range(q):
                for t in range(1, q):
                    s0 = 8 * q + 1 + ((rho - 1) % q)
                    if D0 == 1:
                        G = round_up(s0 + q + t, rho, q)
                    else:
                        G = least_G(q, d, rho)
                    m = G + d
                    lmin = (5 * m) // 6 + 1
                    need(lmin <= G, "no admissible L at %r" % ((q, D0, rho, t),))
                    L = G if D0 == 1 else lmin
                    k = G - t
                    if k % q == 0:
                        continue
                    need(1 <= k < G and t % q != 0, "non-orbit fails")
                    need(s0 <= L - q - 1, "s0 outside the E-system range")
                    need(G >= s0 + q + t, "G side condition fails")
                    d2 = 2 * q
                    need(d2 >= q + t, "TAIL-CUT d condition")
                    G2 = s0 + d2
                    need(G2 >= s0 + q + t and G2 % q == rho, "limit instance")
                    lim = [E_vector(p, q, d2, G2, t, s0)[-1] for p in ws]
                    need(lim == [-cut(p, t) for p in ws], "L_s0(t) != -cut_t")
                    pps = [reflect(p, rho) for p in ws]
                    ev = [E_vector(p, q, d, G, k, s0)[-1] for p in ws]
                    need(ev == [-cut(pp, t) for pp in pps], "E_s0(k) != -cut_t(p')")
                    smax = L - q - 1
                    capped = [cap_vector(p, q, d, G, k, smax) for p in ws]
                    need(not any(minperiod(p) == q and c > smax
                                 for p, c in zip(ws, capped)), "primitive zero")
                    bump("D")


def _least_S0(q, rho, t, smax, d=1, Gshift=0):
    """Least S0 with no primitive zero of L_1..L_S, at one G class."""
    G = round_up(smax + q + t + Gshift, rho, q)
    ws = words(q)
    caps = [cap_vector(p, q, q * d, G, t, smax) for p in ws]
    for s in range(1, smax + 1):
        if all(minperiod(p) < q for p, c in zip(ws, caps) if c > s):
            return s
    return None


def block_E(qmax=7, pinned=(1, 2, 3, 5, 5, 9)):
    """The exact S0(q,rho,t) maxima for t < q, recomputed at two classes."""
    maxima = []
    for q in range(2, qmax + 1):
        mx = 0
        for rho in range(q):
            for t in range(1, q):
                s0 = _least_S0(q, rho, t, 4 * q + 2)
                need(s0 is not None, "no S0 at %r" % ((q, rho, t),))
                # S0 is (q,rho,k)-only: a second G class and d = 2q agree
                need(_least_S0(q, rho, t, 4 * q + 2, Gshift=q) == s0,
                     "G class changed S0 at %r" % ((q, rho, t),))
                if q <= 4:
                    need(_least_S0(q, rho, t, 4 * q + 2, d=2) == s0,
                         "d changed S0 at %r" % ((q, rho, t),))
                mx = max(mx, s0)
                bump("E_cases")
        maxima.append(mx)
    pin("E maxima", tuple(maxima), pinned)
    bump("E", sum(maxima))


def block_E2(qmax=6):
    """Cross-check the limit forms: at S = 2q the zero set is the shift-gcd locus.

    This is the audited finite statement of x10-o3-force-506.md Sec. 3.3
    (280 cases at q <= 8), and LIMIT-Z later proved the equality.
    """
    import math
    for q in range(2, qmax + 1):
        ws = words(q)
        for rho in range(q):
            for k in range(1, 2 * q):
                if k % q == 0 or (rho - k) % q == 0:
                    continue
                G = round_up(2 * q + q + k, rho, q)
                caps = [cap_vector(p, q, q, G, k, 2 * q) for p in ws]
                Z = {p for p, c in zip(ws, caps) if c > 2 * q}
                g = math.gcd(q, k)
                target = {p for p in ws if minperiod(p) and g % minperiod(p) == 0}
                need(Z == target, "limit locus fails at %r" % ((q, rho, k),))
                need(not any(minperiod(p) == q for p in Z),
                     "primitive limit zero at %r" % ((q, rho, k),))
                bump("E2")


def block_F(qmax=6, qarith=200):
    """Exact range arithmetic of Sec. 3.2 and of the S0 <= 4q closure."""
    covered = 0
    for q in range(2, qmax + 1):
        for rho in range(q):
            s0 = 8 * q + 1 + ((rho - 1) % q)
            need(s0 <= 9 * q, "s0 <= 9q")
            need(s0 == (9 * q if rho == 0 else 8 * q + rho), "s0 formula")
            for t in range(1, q):
                for D0 in (2, 3):
                    d = q * D0
                    G = least_G(q, d, rho)
                    need(G > 5 * d, "G > 5d")
                    need(G >= s0 + q + t, "D0>=2 G side")
                    need(G == s0 + q * (5 * D0 - 8), "G0 = s0 + q(5D0-8)")
                    m = G + d
                    L = (5 * m) // 6 + 1
                    need(L - q - 1 >= 9 * q and s0 <= 9 * q, "D0>=2 L side")
                    bump("F")
                need(least_G(q, q, rho) < s0 + q + t, "D0=1 range")
                G = round_up(s0 + q + t, rho, q)
                need(G == s0 + 2 * q, "D0=1 least G")
                need(G >= s0 + q + t and G >= s0 + q + 1, "D0=1 covered")
                covered += 1
                bump("F")
    pin("F covered", covered, 70)
    # S0 <= 4q would close d = q: check the implication exactly
    for q in range(2, qarith + 1):
        for t in range(1, q):
            for G in range(5 * q + t, 12 * q + 1):
                need(G >= 4 * q + q + t, "S0<=4q gives G >= S0+q+t")
                L = (5 * (G + q)) // 6 + 1
                need(L >= 5 * q + 1 and L - q - 1 >= 4 * q,
                     "S0<=4q fits L-q-1")
                bump("F_closure")
    # and the bound is not available from TAIL-CUT: s0 can exceed 4q
    for q in range(2, 20):
        need(9 * q > 4 * q, "s0 <= 4q is not the TAIL-CUT bound")
        bump("F_sharp")


# ------------------------------------------------------------- mutations

def _expect_fail(name, fn):
    try:
        fn()
    except Fail:
        return True
    raise Fail("mutation %s survived" % name)


def mutation_report():
    caught = []
    # M1: reflection offset rho instead of rho-1 (Block A domain)
    def m1():
        q, d, rho, G, k = 4, 8, 1, 41, 39
        m = G + d
        n2 = 2 * m
        for p in words(q):
            S, _, _ = norm_form(p, q, d, G, k)
            pp = tuple(p[(rho - j) % q] for j in range(q))
            S2, _, _ = norm_form(pp, q, d, G, G - k)
            need(rot(rev(S, n2), G, n2) == S2, "wrong offset")
    _expect_fail("M1_reflect_offset", m1)
    caught.append("M1_reflect_offset")
    # M2: reversal without the word rotation
    def m2():
        q, d, rho, G, k = 4, 8, 1, 41, 39
        m = G + d
        n2 = 2 * m
        for p in words(q):
            S, _, _ = norm_form(p, q, d, G, k)
            pp = tuple(reversed(p))
            S2, _, _ = norm_form(pp, q, d, G, G - k)
            need(rot(rev(S, n2), G, n2) == S2, "plain reversal")
    _expect_fail("M2_plain_reversal", m2)
    caught.append("M2_plain_reversal")
    # M3: the parameter G-k without reflecting the word
    def m3():
        q, d, G, k = 4, 8, 41, 39
        for p in words(q):
            need(E_vector(p, q, d, G, k, 2 * q) == E_vector(p, q, d, G, G - k, 2 * q),
                 "defect differs at k and G-k without reflection")
    _expect_fail("M3_wrong_parameter", m3)
    caught.append("M3_wrong_parameter")
    # M4: TAIL-CUT lag below 4d+1
    def m4():
        q, rho, t, s = 3, 1, 2, 1
        d2 = 2 * q
        G2 = round_up(s + d2, rho, q)
        lim = [E_vector(p, q, d2, G2, t, s)[-1] for p in words(q)]
        need(lim == [-cut(p, t) for p in words(q)], "TAIL-CUT below 4d+1")
    _expect_fail("M4_tailcut_lag", m4)
    caught.append("M4_tailcut_lag")
    # M5: the separator cut_k instead of cut_t
    def m5():
        q, rho, t = 4, 1, 2
        s0 = 8 * q + 1 + ((rho - 1) % q)
        d2, G2 = 2 * q, s0 + 2 * q
        lim = [E_vector(p, q, d2, G2, t, s0)[-1] for p in words(q)]
        ck = [cut(p, G2 - t) for p in words(q)]
        need(lim == [-x for x in ck], "separator cut_k")
    _expect_fail("M5_separator", m5)
    caught.append("M5_separator")
    # M6: primitive filter weakened to minperiod <= q
    def m6():
        q, d, G, t = 5, 5, 70, 3
        smax = G - q - 1
        caps = [cap_vector(p, q, d, G, t, smax) for p in words(q)]
        need(not any(minperiod(p) <= q and c > smax
                     for p, c in zip(words(q), caps)), "primitive filter")
    _expect_fail("M6_primitive_filter", m6)
    caught.append("M6_primitive_filter")
    # M7: the G side condition off by one
    def m7():
        q, rho, t = 5, 4, 4
        s0 = 8 * q + 1 + ((rho - 1) % q)
        G = s0 + q + t - 1
        need(G >= s0 + q + t, "G off by one")
    _expect_fail("M7_G_condition", m7)
    caught.append("M7_G_condition")
    # M8: the limit form evaluated at the wrong residue
    def m8():
        q, rho, t = 4, 1, 2
        s0 = 8 * q + 1 + ((rho - 1) % q)
        d2, G2 = 2 * q, s0 + 2 * q + 1
        lim = [E_vector(p, q, d2, G2, t, s0)[-1] for p in words(q)]
        need(lim == [-cut(p, t) for p in words(q)], "wrong residue limit")
    _expect_fail("M8_limit_residue", m8)
    caught.append("M8_limit_residue")
    # M9: s0 formula with rho instead of rho-1
    def m9():
        for q in range(2, 7):
            for rho in range(q):
                s0 = 8 * q + 1 + (rho % q)
                need(s0 == (9 * q if rho == 0 else 8 * q + rho), "s0 formula")
    _expect_fail("M9_s0_formula", m9)
    caught.append("M9_s0_formula")
    return caught


# -------------------------------------------------- packet verifier mutations

PACKET_MUTATIONS = [
    # (name, old, new, block-call specification)
    ("P1_reflect_offset",
     "return tuple(p[(rho - 1 - j) % q] for j in range(q))",
     "return tuple(p[(rho - j) % q] for j in range(q))",
     ("A", 4)),
    ("P2_plain_reversal",
     "return tuple(p[(rho - 1 - j) % q] for j in range(q))",
     "return tuple(reversed(p))",
     ("A", 4)),
    ("P3_no_G_rotation",
     "check(S[(m2 - 1 - ((i + G) % m2)) % m2] == S2[i],",
     "check(S[(m2 - 1 - i) % m2] == S2[i],",
     ("A", 3)),
    ("P4_B_s_range",
     "for s in range(0, G + d):",
     "for s in range(0, 1):",
     ("B", 3)),
    ("P5_D_separator_k",
     "check(lim == tuple(-cut(p, t) for p in words), \"L_s0(t) != -cut_t\")",
     "check(lim == tuple(-cut(p, k) for p in words), \"L_s0(t) != -cut_t\")",
     ("D", 5)),
    ("P7_E_parameter",
     "s0 = least_S0(q, rho, t, 4 * q + 2)",
     "s0 = least_S0(q, rho, t + 1, 4 * q + 2)",
     ("E", 5)),
    ("P8_C_no_primitive_check",
     "check(not any(minperiod(p) == q for p in Z),",
     "check(True or not any(minperiod(p) == q for p in Z),",
     ("C", 3)),
    ("P9_C_set_equality_only",
     "check(Z == RZ2,",
     "check(Z == Z2,",
     ("C", 5)),
]


def packet_mutations(path):
    """Execute mutated copies of the packet verifier; return caught names."""
    with open(path, encoding="utf-8") as handle:
        source = handle.read()
    caught, survived = [], []
    for name, old, new, (block, qmax) in PACKET_MUTATIONS:
        need(source.count(old) >= 1, "mutation site missing: " + name)
        mutated = source.replace(old, new)
        with tempfile.TemporaryDirectory() as tmp:
            target = os.path.join(tmp, "mutated.py")
            with open(target, "w", encoding="utf-8") as handle:
                handle.write(mutated)
            namespace = {"__name__": "mutated"}
            with open(target, encoding="utf-8") as handle:
                exec(compile(handle.read(), target, "exec"), namespace)
            fn = namespace["block_" + block]
            try:
                if block in ("A", "B", "C"):
                    fn([], qmax=qmax)
                elif block == "D":
                    fn([], qmax=qmax)
                elif block == "E":
                    fn([], qmax=qmax, pinned=tuple((1, 2, 3, 5, 5, 9)[:qmax - 1]))
                else:
                    fn([])
            except Exception:  # CheckError or a pin mismatch
                caught.append(name)
            else:
                survived.append(name)
    return caught, survived


# --------------------------------------------------------------------- main

def main(argv):
    long = "--long" in argv
    mutate = "--mutate" in argv
    here = os.path.dirname(os.path.abspath(__file__))
    packet = os.path.join(here, "verify_506_x10_o3_short.py")

    block_A(qmax=5 if not long else 6)
    block_B(qmax=4 if not long else 6)
    block_C()
    block_D()
    block_E(qmax=7 if not long else 8,
            pinned=(1, 2, 3, 5, 5, 9) if not long else (1, 2, 3, 5, 5, 9, 9))
    block_E2()
    block_F()
    if mutate:
        caught = mutation_report()
        pin("own mutations", len(caught), 9)
        caught2, survived2 = packet_mutations(packet)
        print("packet mutations caught: %r" % (caught2,))
        print("packet mutations survived: %r" % (survived2,))
        pin("packet caught", tuple(caught2),
            ("P1_reflect_offset", "P2_plain_reversal", "P3_no_G_rotation",
             "P5_D_separator_k", "P7_E_parameter"))
        pin("packet survived", tuple(survived2),
            ("P4_B_s_range", "P8_C_no_primitive_check", "P9_C_set_equality_only"))
        COUNTS["M"] = len(caught) + len(caught2)

    pins = {
        "A": 18048 if not long else 54528,
        "A_noadm": 64,
        "B": 5408 if not long else 54528,
        "C": 480,
        "C_seteq": 480,
        "C_proper": 0,
        "C_nonempty": 480,
        "C_rich": 16,
        "D": 90,
        "E": 25 if not long else 34,
        "E_cases": 112 if not long else 168,
        "E2": 110,
        "F": 210,
        "F_closure": 17352800,
        "F_sharp": 18,
    }
    if mutate:
        pins["M"] = 14
    for name in sorted(pins):
        if pins[name] is None:
            continue
        pin("block " + name, COUNTS.get(name, 0), pins[name])
    for name in sorted(COUNTS):
        print("%s: %d" % (name, COUNTS[name]))
    print("OK: %d blocks" % len([k for k in COUNTS if not k.endswith("_cases")]))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Fail as exc:
        print("FAIL: %s" % exc)
        sys.exit(1)
