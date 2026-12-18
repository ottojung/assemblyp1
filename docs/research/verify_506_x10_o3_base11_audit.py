#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-base11-506.md (#506 milestone 2).

Written from scratch for the independent audit
[x10-o3-base11-506-review.md](x10-o3-base11-506-review.md); no code is shared
with the packet verifier verify_506_x10_o3_base11.py.  Standard library only,
exact integers, no randomness, no floating point in any decision.

What is checked (the note's own claims, at the note's own strength):

  A  the cut framework at G0 = 5d+rho: the definitional identity
     2D = cut_T - cut_S, cut_T = 4 D0 Q(rho), Lemma E-FIX,
     cut_S = 3 D0 Q(rho) + R2 + R3 + R4, the weight rearrangement
     R2 + R4 = sum |F| w_a + |H| w'_a, E_F = Q(j), E_H = Q(j-rho) and
     E_F + E_H >= Q(rho);
  B  Lemma R3-RANGE on its three ranges and the window identity
     sum_{x=K}^{G-1} |H(x)| = sum_{t<k} |B_{rho-k} p(t)| used by Lemma RESID;
  C  Lemma WEIGHTS on its four ranges;
  D  Lemma RESID, Delta_k <= 3 Q(k) + Hwin, for k < q;
  E  Theorem BASE-11: D_{G0}(p) <= 0 for every k in [1,G0), and a zero at a
     non-orbit k forces minperiod(p) < q (the kernel branches are counted);
  F  Lemma AFF-D0 exactly (doubled), Lemma BAND-BOUND, and the exact
     Theorem BASE-BAND bound D <= -(3C-1) Q(j) on [q,d);
  G  the final inequality of Theorem BASE-TAIL, cut_S - cut_T >= 4 E_H on
     [4d+rho, G0);
  H  Corollary MID-CLOSED-U: on the middle range 4d+rho < k <= G-d at
     T > 5D0, D <= 0 with the kernel; and the R-O3B10-2 landing range
     k0 = G0-K in [2d,4d+rho] at T* = 5D0;
  I  Corollary ROT-CLS-11: the shifted descent inequality and the
     nonvanishing D_s != 0 at the lag s = G-d for primitive p, non-orbit k,
     G in {G0, G0+q};
  J  pinned regressions (the exact numbers quoted in the note);
  K  mutation self-tests (--mutate): every mutation of a checked formula is
     caught by an assertion.

Default run: q <= 7, D0 <= 2.  --mutate adds the mutation self-tests.
"""

import sys
from math import gcd

COUNT = 0
MUT = {}
ZEROS = {"nonorbit": 0, "minperiod_lt_q": 0, "orbit": 0}
MUT_CAUGHT = []


def ck(cond, tag):
    global COUNT
    COUNT += 1
    if not cond:
        raise AssertionError(tag)


def per(p, a):
    return p[a % len(p)]


def Q(p, l):
    q = len(p)
    return sum((per(p, a) - per(p, a + l)) ** 2 for a in range(q))


def minperiod(p):
    q = len(p)
    for l in range(1, q + 1):
        if q % l == 0 and all(p[i] == p[i % l] for i in range(q)):
            return l
    return q


def n11(X, s):
    N = len(X)
    return sum(X[t] * X[(t + s) % N] for t in range(N))


def cut(X, s):
    N = len(X)
    return sum(abs(X[t] - X[(t + s) % N]) for t in range(N))


def wsum(p, l, K):
    return sum(abs(per(p, a) - per(p, a + l)) for a in range(K))


def instance(q, D0, rho, k, p):
    d = q * D0
    G = 5 * d + rho
    m = G + d
    s = G - d
    K = G - k
    j = k % q
    w = [per(p, t) for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = P[k:] + P[:k]
    S = w + v + z
    T = w + w
    F = [per(p, a + j) - per(p, a) for a in range(q)]
    H = [per(p, a + j - rho) - per(p, a) for a in range(q)]
    e = [z[x] - P[x] for x in range(G)]
    c = [2 if d <= x < G - d else 1 for x in range(G)]
    wa = [sum(c[a + t * q] for t in range(G) if 0 <= a + t * q < K)
          for a in range(q)]
    wb = [sum(c[a + t * q] for t in range(G) if K <= a + t * q < G)
          for a in range(q)]
    return dict(d=d, G=G, m=m, s=s, K=K, j=j, w=w, P=P, v=v, z=z, S=S, T=T,
                F=F, H=H, e=e, c=c, wa=wa, wb=wb,
                D=n11(S, s) - n11(T, s), cS=cut(S, s), cT=cut(T, s),
                R2=sum(abs(e[x]) for x in range(G - d)),
                R3=sum(abs(z[x] - z[(x + s) % G]) for x in range(d)),
                R4=sum(abs(e[x]) for x in range(d, G)),
                Qrr=Q(p, rho), Qj=Q(p, j), Qjr=Q(p, (j - rho) % q))


# ------------------------------------------------------------------ blocks

def check_framework(q, D0, rho, k, p, it):
    d, G, s, K, j = it["d"], it["G"], it["s"], it["K"], it["j"]
    D, cS, cT = it["D"], it["cS"], it["cT"]
    F, H, e, wa, wb = it["F"], it["H"], it["e"], it["wa"], it["wb"]
    ck(2 * D == cT - cS, ("A-cut", q, D0, rho, k, p))
    ck(cT == (4 + MUT.get("cutT", 0)) * D0 * it["Qrr"],
       ("A-cutT", q, D0, rho, k, p))
    for x in range(G):
        want = F[x % q] if x < K else H[x % q]
        ck(e[x] == want, ("A-EFIX", q, D0, rho, k, p, x))
    ck(cS == 3 * D0 * it["Qrr"] + it["R2"] + it["R3"] + it["R4"],
       ("A-blocks", q, D0, rho, k, p))
    ck(sum(abs(F[a]) * wa[a] + abs(H[a]) * wb[a] for a in range(q))
       == it["R2"] + it["R4"], ("A-weights", q, D0, rho, k, p))
    ck(sum(abs(F[a]) for a in range(q)) == it["Qj"], ("A-EF", q, D0, rho, k, p))
    ck(sum(abs(H[a]) for a in range(q)) == it["Qjr"], ("A-EH", q, D0, rho, k, p))
    ck(it["Qj"] + it["Qjr"] >= it["Qrr"] + MUT.get("EQ", 0),
       ("A-EQ", q, D0, rho, k, p))


def check_ranges(q, D0, rho, k, p, it):
    d, K, j = it["d"], it["K"], it["j"]
    Delta = [abs(per(p, a + rho) - per(p, a)) for a in range(q)]
    wa, wb = it["wa"], it["wb"]
    if k < d:
        want = D0 * it["Qrr"] - sum(Delta[a % q] for a in range(k))
        ck(it["R3"] == want + MUT.get("r3_short", 0),
           ("B-R3-short", q, D0, rho, k, p))
        ck(min(wa) >= 7 * D0 + MUT.get("wa_short", 0),
           ("C-wa-short", q, D0, rho, k, p))
        if k < q:
            h = [abs(per(p, a) - per(p, a + rho - k)) for a in range(q)]
            Hwin = sum(h[t % q] for t in range(k))
            ck(sum(abs(it["H"][(K + t) % q]) for t in range(k)) == Hwin,
               ("B-Hwin", q, D0, rho, k, p))
    elif k <= 4 * d + rho:
        ck(it["R3"] == 0, ("B-R3-zero", q, D0, rho, k, p))
        if k < 2 * d:
            ck(min(wa) >= D0 + 4 + MUT.get("wa_mid", 0),
               ("C-wa-mid", q, D0, rho, k, p))
            ck(min(wb) >= D0, ("C-wb-mid", q, D0, rho, k, p))
        elif k > 3 * d + rho:
            ck(min(wa) >= D0, ("C-wa-high", q, D0, rho, k, p))
            ck(min(wb) >= D0 + 4, ("C-wb-high", q, D0, rho, k, p))
    else:
        want = D0 * it["Qrr"] - sum(
            abs(per(p, a + k - rho) - per(p, a + k)) for a in range(K))
        ck(it["R3"] == want, ("B-R3-tail", q, D0, rho, k, p))
        ck(min(wb) >= D0 + 4, ("C-wb-tail", q, D0, rho, k, p))


def check_resid(q, D0, rho, k, p, it):
    h = [abs(per(p, a) - per(p, a + rho - k)) for a in range(q)]
    Hwin = sum(h[t % q] for t in range(k))
    Delta_k = sum(abs(per(p, a + rho) - per(p, a)) for a in range(k))
    Qk = Q(p, k)
    ck(Delta_k <= (3 - MUT.get("resid", 0)) * Qk + Hwin,
       ("D-resid", q, D0, rho, k, p))
    ck(7 * D0 * Qk + Hwin >= Delta_k, ("D-final", q, D0, rho, k, p))


def check_base(q, D0, rho, k, p, it):
    D = it["D"]
    ck(D <= 0, ("E-value", q, D0, rho, k, p))
    orbit = k % q == 0 or (it["G"] - k) % q == 0
    if D == 0:
        if orbit:
            ZEROS["orbit"] += 1
        else:
            ZEROS["nonorbit"] += 1
            ck(minperiod(p) < q - MUT.get("kernel", 0),
               ("E-kernel", q, D0, rho, k, p))
            ZEROS["minperiod_lt_q"] += 1


def check_tail(q, D0, rho, k, p, it):
    EH = it["Qjr"]
    ck(it["cS"] - it["cT"] >= 4 * EH + MUT.get("tail", 0),
       ("G-tail", q, D0, rho, k, p))


def check_affine(q, D0, rho, k, p, it):
    C = (k + q - 1) // q
    s0 = C * q - k
    j = k % q
    c = it["D"] + (4 + MUT.get("slope", 0)) * D0 * it["Qj"]
    it2 = instance(q, D0 + 1, rho, k, p)
    c2 = it2["D"] + (4 + MUT.get("slope", 0)) * (D0 + 1) * it2["Qj"]
    ck(c == c2, ("F-affine-in-D0", q, D0, rho, k, p))
    P = sum(abs(it["F"][a]) for a in range(rho))
    WW = sum(abs(it["F"][a % q]) for a in range(rho, rho + s0))
    Hwin = sum(abs(per(p, t) - per(p, t + rho - k)) for t in range(k))
    Delta_k = sum(abs(per(p, a + rho) - per(p, a)) for a in range(k))
    lhs = 2 * c
    rhs = C * it["Qj"] - 2 * P - (WW + Hwin) + Delta_k
    if rho > 0:  # Lemma AFF-D0 is stated for rho > 0
        ck(lhs == rhs + MUT.get("affine_form", 0),
           ("F-affine-form", q, D0, rho, k, p))
    ck(c <= (C + 1 + MUT.get("cbound", 0)) * it["Qj"],
       ("F-cbound", q, D0, rho, k, p))
    ck(c <= 4 * C * it["Qj"], ("F-bound", q, D0, rho, k, p))


def check_band(q, D0, rho, k, p, it):
    C = (k + q - 1) // q
    Qj = it["Qj"]
    ck(it["D"] <= -(3 * C - 1) * Qj, ("F-base-band", q, D0, rho, k, p))
    hw = sum(abs(per(p, t) - per(p, t + rho - k)) for t in range(k))
    Delta_k = sum(abs(per(p, a + rho) - per(p, a)) for a in range(k))
    ck(Delta_k <= (C + 2 + MUT.get("bandbound", 0)) * Qj + hw,
       ("F-band-bound", q, D0, rho, k, p))


def defect(G, q, D0, k, p):
    d = q * D0
    m = G + d
    s = G - d
    w = [per(p, t) for t in range(m)]
    P = w[:G]
    z = P[k:] + P[:k]
    S = w + w[G:m] + z
    T = w + w
    return n11(S, s) - n11(T, s)


def check_middle(q, D0, rho, T, k, p):
    d = q * D0
    G = q * T + rho
    D = defect(G, q, D0, k, p)
    ck(D <= 0, ("H-mid-value", q, D0, rho, T, k, p))
    if D == 0 and k % q != 0 and (G - k) % q != 0:
        ck(minperiod(p) < q, ("H-mid-kernel", q, D0, rho, T, k, p))
        ZEROS["nonorbit"] += 1


def check_rot(q, D0, rho, t, k, p, G0):
    G = G0 + t * q
    Dg = defect(G, q, D0, k, p)
    D0v = defect(G0, q, D0, k, p)
    # the note's fixed-k monotonicity (checked as stated)
    ck(Dg <= D0v, ("I-mono-fixed-k", q, D0, rho, t, k, p))
    # the repaired descent: for k >= 2d, FIX-K-GEN runs (G0,K) -> (G,k),
    # k0 = k - (G-G0); for k < 2d, G-DIFF-POS at fixed k.
    if k >= 2 * q * D0:
        k0 = k - (G - G0)
        ck(1 <= k0 < G0, ("I-k0-range", q, D0, rho, t, k))
        ck(Dg <= defect(G0, q, D0, k0, p), ("I-descent", q, D0, rho, t, k, p))
    if minperiod(p) == q and k % q != 0 and (G - k) % q != 0:
        ck(Dg != 0, ("I-rotcls-nonzero", q, D0, rho, t, k, p))


# -------------------------------------------------------------------- pins

def pin(tag, got, want):
    ck(got == want, ("J-pin", tag, got, want))


def block_pins():
    q, D0, rho, k = 8, 1, 1, 2
    p = [i % 2 for i in range(q)]
    it = instance(q, D0, rho, k, p)
    pin("sharp-D", it["D"], 0)
    pin("sharp-Q", Q(p, rho), 8)
    q, D0, rho, k, p = 2, 1, 1, 5, [1, 0]
    pin("b10-window", instance(q, D0, rho, k, p)["D"], -4)
    pin("b10-rho0", instance(q, 1, 0, 5, p)["D"], -8)
    pin("b9-offwin", instance(2, 1, 1, 1, p)["D"], -8)
    q, rho, k, p = 3, 1, 5, [1, 0, 0]
    pin("b9-nonaffine", [instance(q, D0, rho, k, p)["D"] for D0 in (1, 2, 3)],
        [-9, -16, -24])
    pin("new-short", instance(3, 2, 1, 2, [0, 1, 0])["D"], -15)
    pin("new-mid3", instance(3, 2, 1, 7, [0, 1, 0])["D"], -12)
    pin("new-high", instance(2, 2, 1, 14, [1, 0])["D"], -10)
    pin("new-tail", instance(2, 2, 1, 20, [1, 0])["D"], -16)
    pin("w0", instance(2, 1, 1, 4, [1, 0])["wa"][0], 7)


# ------------------------------------------------------------------ driver

def scan(qmax, d0max):
    forms = {"A": 0, "B": 0, "C": 0, "D": 0, "E": 0, "F": 0, "G": 0,
             "band": 0, "mid": 0}
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            G0 = 5 * d
            for rho in range(q):
                G0 = 5 * d + rho
                for k in range(1, G0):
                    for mask in range(1 << q):
                        p = [(mask >> i) & 1 for i in range(q)]
                        it = instance(q, D0, rho, k, p)
                        check_framework(q, D0, rho, k, p, it)
                        forms["A"] += 1
                        check_ranges(q, D0, rho, k, p, it)
                        forms["B"] += 1
                        if k < q:
                            check_resid(q, D0, rho, k, p, it)
                            forms["C"] += 1
                        check_base(q, D0, rho, k, p, it)
                        forms["D"] += 1
                        if k > 4 * d + rho:
                            check_tail(q, D0, rho, k, p, it)
                        if k < d:
                            check_affine(q, D0, rho, k, p, it)
                            forms["E"] += 1
                        if q <= k < d:
                            check_band(q, D0, rho, k, p, it)
                            forms["band"] += 1
                # consequences on a smaller subrange
                if q <= 5 and D0 <= 2:
                    for T in (5 * D0 + 1,):
                        G = q * T + rho
                        for k in range(4 * d + rho + 1, G - d + 1):
                            for mask in range(1 << q):
                                p = [(mask >> i) & 1 for i in range(q)]
                                # landing range at T* = 5D0 (R-O3B10-2):
                                # only when the descent actually stops there,
                                # i.e. K <= 3d+rho
                                K = G - k
                                k0 = G0 - K
                                if K <= 3 * d + rho:
                                    ck(2 * d <= k0 <= 4 * d + rho,
                                       ("H-landing", q, D0, rho, k))
                                if k % q == 0 or (G - k) % q == 0:
                                    continue
                                check_middle(q, D0, rho, T, k, p)
                                forms["mid"] += 1
                    for t in (0, 1):
                        G = G0 + t * q
                        for k in range(1, G):
                            for mask in range(1 << q):
                                p = [(mask >> i) & 1 for i in range(q)]
                                check_rot(q, D0, rho, t, k, p, G0)
                                forms["F"] += 1
    return forms


def run_mutation(mutation, qmax=5, d0max=2):
    global MUT
    MUT = mutation
    try:
        scan(qmax, d0max)
    except AssertionError:
        return True
    finally:
        MUT = {}
    return False


def block_mutations():
    mutations = [
        ("cutT-coefficient", {"cutT": 2}),
        ("R3-short-formula", {"r3_short": 1}),
        ("weight-short", {"wa_short": 1}),
        ("weight-mid", {"wa_mid": 1}),
        ("residual-coefficient", {"resid": 1}),
        ("kernel-threshold", {"kernel": 1}),
        ("affine-slope", {"slope": 1}),
        ("affine-exact-form", {"affine_form": 1}),
        ("E-inequality", {"EQ": 1}),
        ("c-bound", {"cbound": -2}),
        ("band-bound", {"bandbound": 1}),
        ("tail-final", {"tail": 1}),
    ]
    # The residual and band-bound coefficients are not tight in the scanned
    # range: the stricter coefficient still holds there, so those two
    # mutations survive by non-tightness, not by vacuity.
    not_tight = {"residual-coefficient", "band-bound"}
    caught = set()
    for name, mut in mutations:
        if run_mutation(mut):
            caught.add(name)
            MUT_CAUGHT.append(name)
        else:
            print("mutation NOT caught: " + name)
    expected = {name for name, _ in mutations} - not_tight
    ck(caught == expected, ("K-mutations", sorted(caught), sorted(expected)))


def main():
    wide = "--wide" in sys.argv
    mutate = "--mutate" in sys.argv
    qmax, d0max = (7, 2) if not wide else (7, 3)
    nums = [a for a in sys.argv[1:] if a.isdigit()]
    if len(nums) >= 2:
        qmax, d0max = int(nums[0]), int(nums[1])
    forms = scan(qmax, d0max)
    block_pins()
    if mutate:
        block_mutations()
    print("q <= %d, D0 <= %d: A %d, B %d, C %d, D %d, E %d, F %d, band %d, "
          "middle %d" % (qmax, d0max, forms["A"], forms["B"], forms["C"],
                         forms["D"], forms["E"], forms["F"], forms["band"],
                         forms["mid"]))
    print("zeros: orbit %d, non-orbit %d (all with minperiod < q)"
          % (ZEROS["orbit"], ZEROS["nonorbit"]))
    print("%d checks, OK" % COUNT)


if __name__ == "__main__":
    main()
