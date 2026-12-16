#!/usr/bin/env python3
"""Exact checks for docs/research/x10-o3-rot-506.md (#506 milestone 2).

Standard library only; exact integer arithmetic; no randomness; no floating
point in any decision.  Words are Python ints used as bit masks (position
t = bit (G-1-t)); pair counts and Hamming distances come from bit_count on
masked rotations, so every lag check is exact.  Blocks:

  A. End-swap defect (k=+d): b = Delta ++ 0 ++ (-Delta), residue sums B_rho,
     truncated autocorrelation pieces, L^+/L^- evaluations, and the master
     lag formula D_s = 0 (s <= G-d) / -TOP_{G-s} (s > G-d); lag-valid <=> TOP.
  B. Rotation shift: S_{-d} is the right-by-d rotation of S_{+d}; the two
     end-swaps have identical lag vectors and identical spectra.
  C. Slot lemma and the four word equalities (both directions): TOP implies
     the per-slot disjunction, and each of A_t / B_t is equivalent to its
     pair of window equalities.
  D. Census identities: pure-phase counts, U_t / V_t identifications, the
     Zp word form, and the p-word multiset identity (unconditional).
  E. C2-ROT finite extension: for every G >= L instance with m <= 24, every
     lag-valid gap word is a rotation of P (in fact P or rot_{+-d}), and has
     proportional spectrum; exact solution sets at the multi-solution
     instances.
  F. The m = 19, L = 16, d = 2 instances: exactly the three gap words
     P, rot_{+2}(P), rot_{-2}(P); TOP vacuous (h = 2d-1); spectra automatic.
  G. C2-PREF-STRONG: D_G(z) = -ham(z, P) for every gap word, every G < L
     instance; hence lag s = G alone forces z = P.
"""

import itertools
import sys
from collections import Counter

CHECKS = 0
FAILS = 0


def check(cond, msg):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        print("FAIL:", msg)


def word2int(t):
    x = 0
    for c in t:
        x = (x << 1) | c
    return x


def arc_data(m, d, u):
    """Return (w, P, v, r) as tuples."""
    r = m % d
    q = m // d
    w = tuple((u * (q + 2))[:m])
    G = m - d
    return w, w[:G], w[G:m], r


def arc_ints(m, d, u):
    """Return (wi, Pi, vi, r, G) as ints (bit G-1-t at position t)."""
    r = m % d
    q = m // d
    w = tuple((u * (q + 2))[:m])
    G = m - d
    P, v = w[:G], w[G:m]
    return word2int(w), word2int(P), word2int(v), r, G


def rot_mask(x, n, s):
    s %= n
    if s == 0:
        return x
    return ((x >> s) | ((x & ((1 << s) - 1)) << (n - s))) & ((1 << n) - 1)


def spec_of(tup, L):
    n = len(tup)
    c = Counter()
    for i in range(n):
        c[tuple(tup[(i + j) % n] for j in range(L))] += 1
    return c


def anagrams(P):
    G = len(P)
    ones = sum(P)
    for pos in itertools.combinations(range(G), ones):
        z = [0] * G
        for i in pos:
            z[i] = 1
        yield tuple(z)


def rotations(P):
    G = len(P)
    return {tuple(P[(i + j) % G] for j in range(G)) for i in range(G)}


# ---------------------------------------------------------------------------
# Block A: end-swap defect for k = +d
# ---------------------------------------------------------------------------

def block_A(M=20):
    ninst = 0
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    Delta = [u[(t + r) % d] - u[t] for t in range(d)]
                    zd = tuple(P[(d + t) % G] for t in range(G))
                    X = w
                    A = v + zd
                    b = [A[j] - X[j] for j in range(m)]
                    check(b == list(Delta) + [0] * (G - d) + [-x for x in Delta],
                          "A: b-structure m=%d L=%d d=%d" % (m, L, d))
                    # B_rho
                    for rho in range(d):
                        B = sum(b[j] for j in range(rho, m, d))
                        check(B == Delta[rho] - Delta[(rho - r) % d],
                              "A: B_rho m=%d d=%d" % (m, d))
                    # per-lag pieces
                    n = 2 * m
                    Si = word2int(w + v + zd)
                    Ti = word2int(w + w)
                    wm = lambda i: w[i % m]
                    for s in range(1, L):
                        Ts = (sum(Delta[t + s] * Delta[t] for t in range(d - s))
                              if s < d else 0)
                        # Q pieces
                        a = sum(b[j] * b[j + s] for j in range(m - s)
                                if j < d and j + s < d)
                        bb = sum(b[j] * b[j + s] for j in range(m - s)
                                 if j >= G and j + s >= G)
                        c = sum(b[j] * b[j + s] for j in range(m - s)
                                if j < d and j + s >= G)
                        g = G - s
                        cexp = (-sum(Delta[t + g] * Delta[t] for t in range(d - g))
                                if 1 <= g < d else 0)
                        check(a == (Ts if s < d else 0), "A: Qa")
                        check(bb == (Ts if s < d else 0), "A: Qb")
                        check(c == cexp, "A: Qc m=%d L=%d d=%d s=%d" % (m, L, d, s))
                        Lp = sum(b[j] * wm(j + s) for j in range(m))
                        Lm = sum(b[j] * wm(j - s) for j in range(m))
                        check(Lp == -Ts, "A: L+ m=%d d=%d s=%d" % (m, d, s))
                        check(Lm == (-Ts if s < d else 0), "A: L- m=%d d=%d s=%d" % (m, d, s))
                        D = (sum(1 for i in range(n) if (w + v + zd)[i] == 1
                                 and (w + v + zd)[(i + s) % n] == 1)
                             - sum(1 for i in range(n) if (w + w)[i] == 1
                                   and (w + w)[(i + s) % n] == 1))
                        check(D == Lp + Lm + a + bb + c, "A: C2-DEFECT consistency")
                        if s <= G - d:
                            check(D == 0, "A: small/mid m=%d d=%d s=%d" % (m, d, s))
                        else:
                            check(D == -sum(Delta[t + g] * Delta[t]
                                            for t in range(d - g)),
                                  "A: top m=%d L=%d d=%d s=%d" % (m, L, d, s))
                    ninst += 1
    check(ninst > 0, "A: nonempty range")


# ---------------------------------------------------------------------------
# Block B: rotation shift S_m = rot(S_d)
# ---------------------------------------------------------------------------

def block_B(M=26):
    ninst = 0
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G < L or m < 2 * d:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    zd = tuple(P[(d + t) % G] for t in range(G))
                    zm = tuple(P[(t - d) % G] for t in range(G))
                    Sd = w + v + zd
                    Sm = w + v + zm
                    n = 2 * m
                    k = n - d
                    check(tuple(Sd[(k + i) % n] for i in range(n)) == Sm,
                          "B: ROT-SHIFT m=%d L=%d d=%d" % (m, L, d))
                    check(spec_of(Sm, L) == spec_of(Sd, L),
                          "B: mirror spectra equal m=%d d=%d" % (m, d))
                    ninst += 1
    check(ninst > 0, "B: nonempty range")


# ---------------------------------------------------------------------------
# Block C: slot lemma and word equalities
# ---------------------------------------------------------------------------

def block_C(M=40, DMAX=6):
    # (i) TOP => per-slot disjunction, for all binary necklaces Delta with
    #     zero sum is NOT needed: check over all Delta in {-1,0,1}^d.
    for d in range(2, DMAX + 1):
        for g0 in range(1, d):
            g1 = d - g0
            for x in itertools.product((-1, 0, 1), repeat=d):
                if sum(x) != 0:
                    continue
                if not all(sum(x[t] * x[t + g] for t in range(d - g)) == 0
                           for g in range(g0, d)):
                    continue
                for t in range(1, g1 + 1):
                    Acond = all(x[i] == 0 for i in range(d - t, d))
                    Bcond = all(x[i] == 0 for i in range(g1 + 1 - t))
                    check(Acond or Bcond,
                          "C: slot disjunction d=%d g0=%d" % (d, g0))
    # (ii) A_t / B_t <=> word equalities, on arc instances.
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            h = m - L
            for d in range(2, min(m, 9)):
                G = m - d
                if G < L:
                    continue
                g0 = h - d + 1
                g1 = 2 * d - h - 1
                if g1 < 1:
                    continue
                ell2 = G - d
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    Delta = [u[(t + r) % d] - u[t] for t in range(d)]

                    def pword(a, nn):
                        return tuple(u[(a + j) % d] for j in range(nn))

                    def Suf(t):
                        return pword((r - t) % d, t)

                    def Tt(t):
                        return Suf(t) + pword(0, L - t)

                    def Wpure(a):
                        return pword(a, L)

                    def W12(t):
                        return Suf(t) + pword(0, ell2) + pword(0, L - t - ell2)
                    for t in range(1, g1 + 1):
                        Acond = all(Delta[x] == 0 for x in range(d - t, d))
                        Bcond = all(Delta[x] == 0 for x in range(g1 + 1 - t))
                        e1 = (W12(t) == Tt(t + ell2))
                        e2 = (Wpure((d - t) % d) == Tt(t))
                        e3 = (W12(t) == Tt(t))
                        e4 = (Wpure((d - t) % d) == Tt(t + ell2))
                        check(Acond == (e1 and e2),
                              "C: A-iff m=%d L=%d d=%d t=%d" % (m, L, d, t))
                        check(Bcond == (e3 and e4),
                              "C: B-iff m=%d L=%d d=%d t=%d" % (m, L, d, t))


# ---------------------------------------------------------------------------
# Block D: census identities
# ---------------------------------------------------------------------------

def block_D(M=26):
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            h = m - L
            for d in range(1, m):
                G = m - d
                if G < L or m < 2 * d:
                    continue
                g0 = h - d + 1
                g1 = 2 * d - h - 1
                ell2 = G - d
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    n = 2 * m
                    zd = tuple(P[(d + t) % G] for t in range(G))
                    Sd = w + v + zd

                    def pword(a, nn):
                        return tuple(u[(a + j) % d] for j in range(nn))

                    def Suf(t):
                        return pword((r - t) % d, t)
                    # U_t = T_t for t >= g1+1; U_t = W12(t) for t <= g1
                    for tp in range(1, L):
                        i = m + d - tp
                        Uw = tuple(Sd[i:i + L])
                        if tp >= g1 + 1:
                            check(Uw == Suf(tp) + pword(0, L - tp),
                                  "D: U=T m=%d d=%d tp=%d" % (m, d, tp))
                        else:
                            check(Uw == Suf(tp) + pword(0, ell2) + pword(0, L - tp - ell2),
                                  "D: U=W12 m=%d d=%d tp=%d" % (m, d, tp))
                    # V_t = Wpure(d-t) for t <= d; V_t = T_{t-d} for t > d
                    for tp in range(1, L):
                        Vw = tuple(Sd[(n - tp + j) % n] for j in range(L))
                        if tp <= d:
                            check(Vw == pword((d - tp) % d, L),
                                  "D: V=Wpure m=%d d=%d tp=%d" % (m, d, tp))
                        else:
                            check(Vw == Suf(tp - d) + pword(0, L - tp + d),
                                  "D: V=T m=%d d=%d tp=%d" % (m, d, tp))
                    # Zp[t] word form: p[t:t+L] if t+L <= ell2 else
                    # p[t:ell2] ++ p[0:L-ell2+t]
                    for t in range(h - d + 1):
                        Z = tuple(Sd[m + d + t:m + d + t + L])
                        if t + L <= ell2:
                            check(Z == pword(t, L),
                                  "D: Zp pure m=%d d=%d t=%d" % (m, d, t))
                        else:
                            expect = tuple(u[(t + j) % d] for j in range(ell2 - t)) + \
                                tuple(u[j % d] for j in range(L - ell2 + t))
                            check(Z == expect, "D: Zp form m=%d d=%d t=%d" % (m, d, t))
                            s = ell2 - t
                            check(1 <= s <= L - 1 and Z == Suf(s) + pword(0, L - s),
                                  "D: Zp=T m=%d d=%d t=%d" % (m, d, t))
                    # p-identity: V-rem phases + Zp-p phases = pure-left phases
                    from collections import Counter as CC
                    Vrem = [(d - tp) % d for tp in range(max(1, g1 + 1), d + 1)]
                    Zpp = [t % d for t in range(h - d + 1) if t <= h - 2 * d]
                    ch = CC()
                    for a in range(d):
                        c = sum(1 for i in range(h + 1) if i % d == a) - 1
                        if c > 0:
                            ch[a] = c
                    check(CC(Vrem + Zpp) == ch,
                          "D: p-identity m=%d L=%d d=%d" % (m, L, d))


# ---------------------------------------------------------------------------
# Block E: C2-ROT finite extension (full z-enumeration, m <= 24)
# ---------------------------------------------------------------------------

def block_E(M=24):
    ninst = 0
    nvalid = 0
    multi = []
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G < L:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    wi, Pi, vi, r, G = arc_ints(m, d, u)
                    n = 2 * m
                    Ti = (wi << m) | wi
                    tdist = [bin(Ti ^ rot_mask(Ti, n, s)).count("1") for s in range(L)]
                    prei = (wi << d) | vi
                    RR = rotations(tuple((Pi >> (G - 1 - t)) & 1 for t in range(G)))
                    specT = spec_of(tuple((wi >> (m - 1 - t)) & 1 for t in range(m)) * 2, L)
                    ones = bin(Pi).count("1")
                    z = (1 << ones) - 1
                    limit = 1 << G
                    sols = []
                    while z < limit:
                        S = (prei << G) | z
                        ok = True
                        for s in range(1, L):
                            if bin(S ^ rot_mask(S, n, s)).count("1") != tdist[s]:
                                ok = False
                                break
                        if ok:
                            zt = tuple((z >> (G - 1 - t)) & 1 for t in range(G))
                            sols.append(zt)
                        c = z & (-z)
                        if c == 0:
                            break
                        rr = z + c
                        z = (((rr ^ z) >> 2) // c) | rr
                    for zt in sols:
                        check(zt in RR, "E: lag-valid z is a rotation m=%d L=%d d=%d" % (m, L, d))
                        check(spec_of(tuple((wi >> (m - 1 - t)) & 1 for t in range(m))
                                        + tuple((vi >> (d - 1 - t)) & 1 for t in range(d))
                                        + zt, L) == specT,
                              "E: lag-valid z spectrum-good m=%d L=%d d=%d" % (m, L, d))
                    ninst += 1
                    nvalid += len(sols)
                    if len(sols) > 1:
                        multi.append((m, L, d, u, len(sols)))
    check(ninst == 150, "E: covers 150 G>=L instances to m=24")
    check(nvalid == 156, "E: 156 lag-valid gap words to m=24")
    check(sorted(multi) == sorted([(19, 16, 2, (0, 1), 3), (21, 18, 2, (0, 1), 3),
                                   (23, 20, 2, (0, 1), 3)]),
          "E: multi-solution instances are exactly m=19,21,23 (d=2)")


# ---------------------------------------------------------------------------
# Block F: the m = 19, L = 16, d = 2 instances explained
# ---------------------------------------------------------------------------

def block_F():
    for u in [(1, 0), (0, 1)]:
        m, L, d = 19, 16, 2
        w, P, v, r = arc_data(m, d, u)
        G, h = m - d, m - L
        check(h == 2 * d - 1, "F: h = 2d-1 (TOP vacuous)")
        check(h - d + 1 == d, "F: g0 = d (empty TOP range)")
        Delta = [u[(t + r) % d] - u[t] for t in range(d)]
        zd = tuple(P[(d + t) % G] for t in range(G))
        zm = tuple(P[(t - d) % G] for t in range(G))
        check(zd != P and zm != P, "F: end-swaps nontrivial")
        T = w + w
        t11 = [n11(T, s) for s in range(L)]
        for z, nm in [(P, "P"), (zd, "rot+d"), (zm, "rot-d")]:
            S = w + v + z
            check(all(n11(S, s) == t11[s] for s in range(L)),
                  "F: %s lag-valid u=%s" % (nm, u))
            check(spec_of(S, L) == spec_of(T, L),
                  "F: %s spectrum-good u=%s" % (nm, u))
        # no other rotation is lag-valid (TOP would be the single equation
        # TOP_1 = Delta_0*Delta_1 = -1 != 0 at s = G-1 = 15... here vacuous:
        # check directly that exactly these three are valid)
        RR = rotations(P)
        valid = [z for z in anagrams(P)
                 if all(n11(w + v + z, s) == t11[s] for s in range(L))]
        check(len(valid) == 3 and set(valid) == {P, zd, zm},
              "F: exactly P, rot+-d u=%s" % (u,))
        check(all(z in RR for z in valid), "F: all rotations u=%s" % (u,))


def n11(w, s):
    m = len(w)
    return sum(1 for i in range(m) if w[i] == 1 and w[(i + s) % m] == 1)


def spec_of_tup(tup, L):
    return spec_of(tup, L)


# ---------------------------------------------------------------------------
# Block G: C2-PREF-STRONG (D_G = -ham)
# ---------------------------------------------------------------------------

def block_G(M=16):
    ninst = 0
    for m in range(4, M + 1):
        for L in range((5 * m) // 6 + 1, m + 1):
            for d in range(1, m):
                G = m - d
                if G >= L or G < 1 or m < 2 * d:
                    continue
                for u in itertools.product((0, 1), repeat=d):
                    if u != min(u[i:] + u[:i] for i in range(d)):
                        continue
                    w, P, v, r = arc_data(m, d, u)
                    T = w + w
                    nT = n11(T, G)
                    for z in anagrams(P):
                        D = n11(w + v + z, G) - nT
                        ham = sum(1 for t in range(G) if z[t] != P[t])
                        check(D == -ham, "G: D_G=-ham m=%d L=%d d=%d" % (m, L, d))
                        if D == 0:
                            check(z == P, "G: s=G forces z=P")
                    ninst += 1
    check(ninst > 0, "G: nonempty range")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    if FAILS:
        print("FAILED: %d of %d checks failed" % (FAILS, CHECKS))
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
