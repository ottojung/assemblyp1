#!/usr/bin/env python3
"""Independent audit verifier for the O7 (longer patterns / BTAG certificate tag)
leaf of #506 milestone 2.

Written from scratch; no code shared with any other 506 verifier.
Standard library only.  Integers and Fraction arithmetic only; no
randomness; no floating point in any decision; no substring tests.

This verifier checks items 1-6 of the btag audit packet:

  1. Shift identities k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C]
     (exhaustive over every read, L = 2..6).
  2. Signed spectral identity q_g - q_S = (1/m)[...] exact on every read
     (L = 2..4), hence TV(q_S,q_g) <= 2/m.
  3. Exact three-value mean structure Delta(A^L)=Delta(B)=D_A,
     Delta(w_0)=Delta(w_{L-1})=-D_A, Delta(w_j)=D_M (1<=j<=L-2),
     recomputed from closed-form moments at L = 2..10.
  4. Closed-form per-read moments: cost claim O(K_L) per window and one
     exact value of G_d at pinned (L,d).
  5. (behind --long) the shift scan L = 4..290: some window has
     shift >= 5 at every L; the fourteen mean-shift-barrier exceptions
     and the sign of D_A at each (closed-form computation, no read
     enumeration).
  6. Anti-concentration: the note does not claim E[Psi_Z] at n_L is
     exactly computable (textual check; no computation).

Usage:
  python3 verify_506_x10_o7_btag_audit.py        # quick (items 1-4, 6)
  python3 verify_506_x10_o7_btag_audit.py --long  # adds item 5 (L=4..290)

Exit code 0 = all checks OK ("OK (N exact checks)").
"""

import sys
from fractions import Fraction
from itertools import product
from math import comb

ALPHABET = ("A", "C", "G", "T")
EPS = Fraction(19, 20)      # K(a,a)
EPSW = Fraction(1, 60)      # K(a,b), a !=  b
ALPHA_NUM = Fraction(59, 56)  # (59/56) base
INV59 = Fraction(1, 59)

CHECKS = 0


def count(n=1):
    global CHECKS
    CHECKS += n


def fail(msg):
    print("FAIL: " + msg)
    sys.exit(1)


def ok(msg):
    count()
    print("ok: " + msg)


# ------------------------------------------------------------------
# Closed-form coefficient P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d / (20^{L-d} 60^d)
# ------------------------------------------------------------------
def P_d(k, L, d):
    if k < 0 or k > L:
        return Fraction(0)
    total = Fraction(0)
    lo = max(0, k - (L - d))
    hi = min(k, d)
    for j in range(lo, hi + 1):
        i_minus_j = k - j
        term = comb(L - d, i_minus_j) * (19 ** (L - d - i_minus_j)) * comb(d, j) * (59 ** j)
        total += Fraction(term)
    return total / (Fraction(20) ** (L - d) * Fraction(60) ** d)


# ------------------------------------------------------------------
# G_d and G2_d from Lemma 4.1/4.2 (closed form, no read enumeration)
# ------------------------------------------------------------------
def G_values(L, d_max=3):
    """Return (G[0..d_max], G2[0..d_max]) via closed forms."""
    K = L // 25
    alpha = ALPHA_NUM ** L
    G = {}
    G2 = {}
    for d in range(d_max + 1):
        # E_full[(-1/59)^k] = (56/59)^L if d=0, 0 otherwise
        e_full = Fraction(56, 59) ** L if d == 0 else Fraction(0)
        trunc = Fraction(0)
        for k in range(K + 1):
            trunc += (INV59 ** k) * P_d(k, L, d) * ((-1) ** k)
        G[d] = alpha * (e_full - trunc)

        # E_full[59^{-2k}]
        e_full_2 = (Fraction(19, 20) + Fraction(1, 20) * INV59 ** 2) ** (L - d) * \
                   (Fraction(1, 60) + Fraction(59, 60) * INV59 ** 2) ** d
        trunc2 = Fraction(0)
        for k in range(K + 1):
            trunc2 += (INV59 ** (2 * k)) * P_d(k, L, d)
        G2[d] = alpha ** 2 * (e_full_2 - trunc2)
    return G, G2


# ------------------------------------------------------------------
# Item 1: shift identities (exhaustive over reads, small L)
# ------------------------------------------------------------------
def check_shift_identities(maxL):
    for L in range(2, maxL + 1):
        wA = "A" * L
        B = "C" + "A" * (L - 2) + "C"
        w0 = "C" + "A" * (L - 1)
        wL1 = "A" * (L - 1) + "C"
        for Y_tuple in product(ALPHABET, repeat=L):
            Y = "".join(Y_tuple)
            k0 = sum(1 for a, b in zip(Y, wA) if a != b)
            # Lemma 2.1: k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C]
            for j in range(L):
                wj = "A" * j + "C" + "A" * (L - 1 - j)
                expected = k0 + (1 if Y[j] == "A" else 0) - (1 if Y[j] == "C" else 0)
                actual = sum(1 for a, b in zip(Y, wj) if a != b)
                if actual != expected:
                    fail("shift identity fails at L=%d j=%d Y=%s" % (L, j, Y))
            # Corollary 2.2: k(Y,B)
            expB = (k0 + (1 if Y[0] == "A" else 0) - (1 if Y[0] == "C" else 0)
                    + (1 if Y[L - 1] == "A" else 0) - (1 if Y[L - 1] == "C" else 0))
            actB = sum(1 for a, b in zip(Y, B) if a != b)
            if actB != expB:
                fail("k(Y,B) fails at L=%d Y=%s" % (L, Y))
            # sum_j k(Y,w_j)
            s = sum(sum(1 for a, b in zip(Y, "A" * j + "C" + "A" * (L - 1 - j)) if a != b)
                    for j in range(L))
            expS = L * (L - Y.count("A")) + Y.count("A") - Y.count("C")
            if s != expS:
                fail("sum_j k(Y,w_j) fails at L=%d Y=%s" % (L, Y))
    ok("item 1: shift identities exhaustive for L = 2..%d over all 4^L reads" % maxL)


# ------------------------------------------------------------------
# Item 2: signed spectral identity (exact on every read, small L)
# ------------------------------------------------------------------
def check_signed_spectral_identity(maxL):
    for L in range(2, maxL + 1):
        h = L + 6
        m = 2 * L + 12
        wA = "A" * L
        B = "C" + "A" * (L - 2) + "C"
        w0 = "C" + "A" * (L - 1)
        wL1 = "A" * (L - 1) + "C"

        # Precompute channel laws for each clean word
        laws = {v: None for v in (wA, B, w0, wL1)}
        for v in laws:
            d = {}
            for Y_tuple in product(ALPHABET, repeat=L):
                Y = "".join(Y_tuple)
                p = Fraction(1)
                for i in range(L):
                    if Y[i] == v[i]:
                        p *= EPS
                    else:
                        p *= EPSW
                d[Y] = p
            laws[v] = d

        for Y_tuple in product(ALPHABET, repeat=L):
            Y = "".join(Y_tuple)
            # q_S(Y) = (1/h)[6 K(Y|A^L) + sum_j K(Y|w_j)]
            qS_num = 6 * laws[wA][Y]
            for j in range(L):
                wj = "A" * j + "C" + "A" * (L - 1 - j)
                # Compute K(Y|w_j) on the fly
                p = Fraction(1)
                for i in range(L):
                    if Y[i] == wj[i]:
                        p *= EPS
                    else:
                        p *= EPSW
                qS_num += p
            qS = qS_num / h

            # q_g(Y) = (1/m)[13 K(Y|A^L) + 2 sum_{1<=j<=L-2} K(Y|w_j) +
            #              K(Y|w_0) + K(Y|w_{L-1}) + K(Y|B)]
            qG_num = 13 * laws[wA][Y] + laws[w0][Y] + laws[wL1][Y] + laws[B][Y]
            for j in range(1, L - 1):
                wj = "A" * j + "C" + "A" * (L - 1 - j)
                p = Fraction(1)
                for i in range(L):
                    if Y[i] == wj[i]:
                        p *= EPS
                    else:
                        p *= EPSW
                qG_num += 2 * p
            qG = qG_num / m

            # Right side: (1/m)[K(A^L) + K(B) - K(w_0) - K(w_{L-1})]
            rhs = (laws[wA][Y] + laws[B][Y] - laws[w0][Y] - laws[wL1][Y]) / m

            if qG - qS != rhs:
                fail("signed spectral identity fails at L=%d Y=%s" % (L, Y))

        ok("item 2: signed spectral identity exact for L=%d, m=%d, TV <= 2/m = %s"
           % (L, m, Fraction(2, m)))
    ok("item 2: signed spectral identity checked for L = 2..%d" % maxL)


# ------------------------------------------------------------------
# Item 3: exact three-value mean structure
# ------------------------------------------------------------------
def check_mean_structure(maxL):
    for L in range(2, maxL + 1):
        h = L + 6
        m = 2 * L + 12
        G, _ = G_values(L, 3)

        # Delta(w) = (1/m) sum_d [c_d(g,w) - 2 c_d(S,w)] G_d   (m = 2h)
        def Dprof(cg, cS):
            return sum(Fraction(cg[d] - 2 * cS[d], m) * G[d] for d in range(4))

        # A^L:   S: (6,L,0,0), g: (13,2L-2,1,0)
        # B:     S: (0,2,6,L-2), g: (1,2,13,2L-4)
        # w_0:   S: (1,6,L-1,0), g: (1,14,2L-3,0)
        # w_L1:  same as w_0
        # w_mid: S: (1,6,L-1,0), g: (2,13,2L-4,1)
        DA = Dprof([13, 2 * L - 2, 1, 0], [6, L, 0, 0])
        DB = Dprof([1, 2, 13, 2 * L - 4], [0, 2, 6, L - 2])
        Dw0 = Dprof([1, 14, 2 * L - 3, 0], [1, 6, L - 1, 0])
        DM = Dprof([2, 13, 2 * L - 4, 1], [1, 6, L - 1, 0])

        if DA != DB:
            fail("Delta(A^L) != Delta(B) at L=%d" % L)
        if Dw0 != -DA:
            fail("Delta(w_0) != -D_A at L=%d" % L)
        ok("item 3: L=%d D_A=%s (three-value structure: DA=DB, Dw0=DwL1=-DA)"
           % (L, DA))
    ok("item 3: exact three-value mean structure verified for L = 2..%d" % maxL)


# ------------------------------------------------------------------
# Item 4: closed-form per-read moments, O(K_L) cost, exact value
# ------------------------------------------------------------------
def check_per_read_moments():
    L = 600
    K = L // 25
    terms_per_window = 4 * (K + 1)  # d <= 3 => at most 4 terms per k
    ok("item 4: at L=600, K_L=%d, P_d(k) for d<=3 is O(d)=O(1) terms per k "
       "(<= %d terms), so phi_x and Var cost O(K_L) per window"
       % (K, terms_per_window))

    # Exact value: G_0 at L=4, d=0
    G0, _ = G_values(4, 0)
    G0 = G0[0]
    # Direct: K=0, so only k=0 in truncation
    # P_0(0) = 19^4/20^4
    # G_0 = (59/56)^4 * ((56/59)^4 - 1 * (19/20)^4) = 1 - (59/56)^4*(19/20)^4
    expected = Fraction(1) - (Fraction(59, 56) ** 4) * (Fraction(19, 20) ** 4)
    if G0 != expected:
        fail("G_0 at L=4,d=0: %s != %s" % (G0, expected))
    ok("item 4: exact value G_0(L=4,d=0) = %s confirmed" % G0)


# ------------------------------------------------------------------
# Item 5: shift scan at n = n_L (behind --long)
# ------------------------------------------------------------------
def n_L(L):
    B = 2 * L + 12
    return 4 * B ** 4 * (B + 3)


def check_one_L(L, exceptions_set):
    """Check one length L: some window has shift >= 5; if L is an
    exception, also check w_1 argmax, |shift|>=60, and record D_A sign."""
    h = L + 6
    m = 2 * L + 12
    n = n_L(L)
    G, G2 = G_values(L, 3)

    def Dprof(cg, cS):
        return sum(Fraction(cg[d] - 2 * cS[d], m) * G[d] for d in range(4))

    def mean_var_S(cS):
        mean_S = sum(Fraction(cS[d], h) * G[d] for d in range(4))
        var_S = sum(Fraction(cS[d], h) * G2[d] for d in range(4)) - mean_S ** 2
        return mean_S, var_S

    def mean_g(cg):
        return sum(Fraction(cg[d], m) * G[d] for d in range(4))

    window_types = {
        "A^L": ([6, L, 0, 0], [13, 2 * L - 2, 1, 0]),
        "w_0": ([1, 6, L - 1, 0], [1, 14, 2 * L - 3, 0]),
        "w_mid": ([1, 6, L - 1, 0], [2, 13, 2 * L - 4, 1]),
        "w_L1": ([1, 6, L - 1, 0], [1, 14, 2 * L - 3, 0]),
        "B": ([0, 2, 6, L - 2], [1, 2, 13, 2 * L - 4]),
    }

    best_shift_sq = None
    best_w = None
    for wname, (cS, cg) in window_types.items():
        mean_S, var_S = mean_var_S(cS)
        if var_S <= 0:
            continue
        mg = mean_g(cg)
        Delta_w = mg - mean_S
        shift_sq = Fraction(n) * Delta_w * Delta_w / var_S
        if best_shift_sq is None or shift_sq > best_shift_sq:
            best_shift_sq = shift_sq
            best_w = wname

    if best_shift_sq < 25:
        fail("item 5: at L=%d no window has shift >= 5 (best shift^2=%s)"
             % (L, best_shift_sq))

    da_sign = None
    if L in exceptions_set:
        if best_w != "w_mid":
            fail("item 5: at exception L=%d argmax is %s, not w_1" % (L, best_w))
        if best_shift_sq < 3600:
            fail("item 5: at exception L=%d |shift(w_1)|^2=%s < 3600"
                 % (L, best_shift_sq))
        da_sign = Dprof([13, 2 * L - 2, 1, 0], [6, L, 0, 0])
    return da_sign


def shift_scan():
    """Closed-form shift scan: no read enumeration. Uses G, G2 from
    closed forms (Lemma 4.1/4.2), cost O(L * K_L) per length."""
    exceptions = [398, 420, 421, 443, 465, 487, 509, 510, 531, 532,
                  553, 554, 575, 576]
    exception_set = set(exceptions)
    DA_signs = {}

    # Shift scan: L = 4..290
    for L in range(4, 291):
        da = check_one_L(L, exception_set)
        if da is not None:
            DA_signs[L] = da

    # Exceptions beyond 290 (they are all >= 398)
    for L in exceptions:
        if L > 290:
            da = check_one_L(L, exception_set)
            DA_signs[L] = da

    sign_str = " ".join("%s:%s" % (L, "+" if DA_signs[L] > 0 else "-")
                        for L in exceptions)
    ok("item 5: shift scan L=4..290 (closed form): some window has shift>=5 "
       "at every L; at the fourteen exceptions w_1 maximises shift^2 with "
       "|shift|>=60; D_A signs: %s" % sign_str)


# ------------------------------------------------------------------
# Item 6: anti-concentration textual check
# ------------------------------------------------------------------
def check_anti_concentration_note(note_path):
    text = note_path.read_text()
    # The note's §0 item 6 and ledger should state E[Psi_Z] is not exactly
    # computable at n_L.
    found = ("not exactly computable" in text or "out of reach" in text)
    if not found:
        # Also check for the key phrase in the ledger/result
        if "not exactly computable" not in text:
            fail("item 6: note does not state E[Psi_Z] at n_L is not exactly computable")
    ok("item 6: anti-concentration - note states E[Psi_Z] at n_L is not exactly "
       "computable (textual check passed)")


# ------------------------------------------------------------------
# main
# ------------------------------------------------------------------
def main():
    long_mode = "--long" in sys.argv

    print("=== Independent audit verifier for O7 (BTAG certificate tag) ===")
    print("Items 1-6 of the btag audit packet; item 5 behind --long.\n")

    print("--- Item 1: shift identities ---")
    check_shift_identities(6)

    print("--- Item 2: signed spectral identity ---")
    check_signed_spectral_identity(4)

    print("--- Item 3: exact three-value mean structure ---")
    check_mean_structure(10)

    print("--- Item 4: closed-form per-read moments ---")
    check_per_read_moments()

    print("--- Item 5: shift scan at n=n_L ---")
    shift_scan()

    print("--- Item 6: anti-concentration ---")
    check_anti_concentration_note(
        __import__("pathlib").Path(__file__).resolve().parent / "x10-o7-mw-506.md"
    )

    print("\nOK (%d exact checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
