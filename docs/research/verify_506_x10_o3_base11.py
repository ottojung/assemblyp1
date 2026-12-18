#!/usr/bin/env python3
"""Exact verifier for x10-o3-base11-506.md (#506 milestone 2, eps = 1/20).

Standard library only, exact integers, no randomness, no floating point in
any decision.  Every scan enumerates every binary q-periodic word p.

What is checked (the statement-level content of the note):

  A  the cut identity 2D = cut_T - cut_S, cut_T = 4 D0 Q(rho), the
     four-block form cut_S = 3 D0 Q(rho) + R2 + R3 + R4, Lemma E-FIX,
     the weight rearrangement R2 + R4 = sum |F| w_a + |H| w'_a,
     E_F = Q(j), E_H = Q(j-rho), E_F + E_H >= Q(rho), and the exact
     R3 formulas of Lemma R3-RANGE on their three ranges;
  B  the weight lower bounds of Lemma WEIGHTS on their ranges;
  C  the residual inequality of Lemma RESID, Delta_k <= 3 Q(k) + Hwin,
     for k < q, hence 7 D0 Q(k) + Hwin >= Delta_k;
  D  the value and kernel conclusions of Theorem BASE-11 for every
     k in [1,G0) (the audited WIN-BASE-EXT supplies [2d,3d+rho]);
  E  Lemma AFF-D0: for k < d the defect is affine in D0,
     D = -4 D0 Q(j) + c(k,p), the proved bound c <= (C+1) Q(j) with
     C = ceil(k/q), and the consequence c <= 4 C Q(j);
  F  pinned regressions (exact numbers, see the note);
  G  mutation tests (--mutate): each mutation of a checked formula is
     caught by an assertion.

Default run: q <= 7, D0 <= 2.  --wide: q <= 8, D0 <= 2.
"""

import sys

COUNT = 0
MUT = {}


def ck(cond, tag):
    global COUNT
    COUNT += 1
    if not cond:
        raise AssertionError(tag)


def n11(X, s):
    N = len(X)
    return sum(X[t] * X[(t + s) % N] for t in range(N))


def Q(p, l):
    q = len(p)
    return sum((p[a] - p[(a + l) % q]) ** 2 for a in range(q))


def minperiod(p):
    q = len(p)
    for l in range(1, q + 1):
        if q % l == 0 and all(p[i] == p[i % l] for i in range(q)):
            return l
    return q


def cut(X, s):
    N = len(X)
    return sum(abs(X[t] - X[(t + s) % N]) for t in range(N))


def instance(q, D0, rho, k, p):
    """All exact quantities at the base G0 = 5d+rho (no mutation)."""
    d = q * D0
    G = 5 * d + rho
    m = G + d
    s = G - d
    w = [p[t % q] for t in range(m)]
    P = w[:G]
    v = w[G:m]
    z = P[k:] + P[:k]
    S = w + v + z
    T = w + w
    K = G - k
    j = k % q
    F = [p[(a + j) % q] - p[a] for a in range(q)]
    H = [p[(a + j - rho) % q] - p[a] for a in range(q)]
    e = [z[x] - P[x] for x in range(G)]
    c = [2 if d <= x < G - d else 1 for x in range(G)]
    wa = [sum(c[a + t * q] for t in range(G) if 0 <= a + t * q < K)
          for a in range(q)]
    wb = [sum(c[a + t * q] for t in range(G) if K <= a + t * q < G)
          for a in range(q)]
    return dict(d=d, G=G, m=m, s=s, K=K, j=j, w=w, P=P, v=v, z=z, S=S, T=T,
                F=F, H=H, e=e, c=c, wa=wa, wb=wb,
                D=n11(S, s) - n11(T, s),
                cS=cut(S, s), cT=cut(T, s),
                R2=sum(abs(e[x]) for x in range(G - d)),
                R3=sum(abs(z[x] - z[(x + s) % G]) for x in range(d)),
                R4=sum(abs(e[x]) for x in range(d, G)))


def check_blocks(q, D0, rho, k, p, inst):
    """Blocks A and B for one instance."""
    d, G, s, K = inst["d"], inst["G"], inst["s"], inst["K"]
    j = inst["j"]
    D, cS, cT = inst["D"], inst["cS"], inst["cT"]
    F, H, wa, wb = inst["F"], inst["H"], inst["wa"], inst["wb"]
    Qrr, Qj, Qjr = Q(p, rho), Q(p, j), Q(p, (j - rho) % q)

    # A: cut identity and cut_T
    ck(2 * D == cT - cS, ("A-cut", q, D0, rho, k, p))
    coef = 4 * D0 + MUT.get("cutT", 0)
    ck(cT == coef * Qrr, ("A-cutT", q, D0, rho, k, p))
    # A: E-FIX
    for x in range(G):
        expect = F[x % q] if x < K else H[x % q]
        ck(inst["e"][x] == expect, ("A-EFIX", q, D0, rho, k, p, x))
    # A: four blocks
    ck(cS == 3 * D0 * Qrr + inst["R2"] + inst["R3"] + inst["R4"],
       ("A-blocks", q, D0, rho, k, p))
    # A: weight rearrangement
    ck(sum(abs(F[a]) * wa[a] + abs(H[a]) * wb[a] for a in range(q))
       == inst["R2"] + inst["R4"], ("A-weights", q, D0, rho, k, p))
    # A: E-sums
    ck(sum(abs(F[a]) for a in range(q)) == Qj, ("A-EF", q, D0, rho, k, p))
    ck(sum(abs(H[a]) for a in range(q)) == Qjr, ("A-EH", q, D0, rho, k, p))
    ck(Qj + Qjr >= Qrr + MUT.get("EQ", 0), ("A-EQ", q, D0, rho, k, p))

    # A/B: R3 formulas and weights
    Delta = [abs(p[(a + rho) % q] - p[a]) for a in range(q)]
    if k < d:
        exp = D0 * Qrr - sum(Delta[a % q] for a in range(k)) + MUT.get("r3_short", 0)
        ck(inst["R3"] == exp, ("A-R3-short", q, D0, rho, k, p))
        ck(min(wa) >= 7 * D0, ("B-wa-short", q, D0, rho, k, p))
        h = [abs(p[a] - p[(a + rho - k) % q]) for a in range(q)]
        Hwin = sum(h[t % q] for t in range(k))
        ck(sum(abs(H[(K + t) % q]) for t in range(k)) == Hwin,
           ("B-Hwin", q, D0, rho, k, p))
    elif k <= 4 * d + rho:
        ck(inst["R3"] == 0, ("A-R3-zero", q, D0, rho, k, p))
        if k < 2 * d:
            ck(min(wa) >= D0 + 4 + MUT.get("wa_mid", 0), ("B-wa-mid", q, D0, rho, k, p))
            ck(min(wb) >= D0, ("B-wb-mid", q, D0, rho, k, p))
        elif k > 3 * d + rho:
            ck(min(wa) >= D0, ("B-wa-high", q, D0, rho, k, p))
            ck(min(wb) >= D0 + 4, ("B-wb-high", q, D0, rho, k, p))
    else:
        exp = D0 * Qrr - sum(abs(p[(a + k - rho) % q] - p[(a + k) % q])
                            for a in range(K))
        ck(inst["R3"] == exp, ("A-R3-tail", q, D0, rho, k, p))
        ck(min(wb) >= D0 + 4, ("B-wb-tail", q, D0, rho, k, p))


def check_resid(q, D0, rho, k, p, inst):
    """Block C: the residual inequality for k < q."""
    h = [abs(p[a] - p[(a + rho - k) % q]) for a in range(q)]
    Hwin = sum(h[t % q] for t in range(k))
    Delta_k = sum(abs(p[(a + rho) % q] - p[a]) for a in range(k))
    Qk = Q(p, k)
    ck(Delta_k <= MUT.get("resid", 3) * Qk + Hwin, ("C-resid", q, D0, rho, k, p))
    ck(7 * D0 * Qk + Hwin >= Delta_k, ("C-final", q, D0, rho, k, p))


def check_base(q, D0, rho, k, p, inst):
    """Block D: value and kernel on the proved ranges."""
    D = inst["D"]
    ck(D <= 0, ("D-value", q, D0, rho, k, p))
    if D == 0 and k % q != 0 and (inst["G"] - k) % q != 0:
        ck(minperiod(p) < q - MUT.get("kernel", 0), ("D-kernel", q, D0, rho, k, p))


def proved_range(k, d, rho, q):
    """True on every range where BASE-11 is proved (the band [q,d) open)."""
    if q <= k < d:
        return False
    return True


def check_affine(q, D0, rho, k, p, inst):
    """Block E: the affine law in D0 and the reduction bound."""
    C = (k + q - 1) // q
    j = k % q
    slope = 4 + MUT.get("slope", 0)
    c = inst["D"] + slope * D0 * Q(p, j)
    inst2 = instance(q, D0 + 1, rho, k, p)
    c2 = inst2["D"] + slope * (D0 + 1) * Q(p, j)
    ck(c == c2, ("E-affine", q, D0, rho, k, p))
    ck(c <= (C + 1 + MUT.get("cbound", 0)) * Q(p, j),
       ("E-cbound", q, D0, rho, k, p))
    ck(c <= 4 * C * Q(p, j), ("E-bound", q, D0, rho, k, p))


# ---------------------------------------------------------------- pins

def pin(tag, got, want):
    ck(got == want, ("F-pin", tag, got, want))


def block_pins():
    # the sharpness witness of the window bound (base10 Sec. 6)
    q, D0, rho, k = 8, 1, 1, 2
    p = [(i % 2 == 0) * 1 for i in range(q)]  # 10101010
    inst = instance(q, D0, rho, k, p)
    pin("sharp-D", inst["D"], 0)
    pin("sharp-Q", Q(p, rho), 8)
    # base10 / base9 pins, reproduced
    q, D0, rho, k = 2, 1, 1, 5  # window k = 2d+j with j = 1
    p = [1, 0]
    pin("b10-window", instance(q, D0, rho, k, p)["D"], -4)
    pin("b10-rho0", instance(q, 1, 0, 5, p)["D"], -8)
    q, D0, rho, k = 2, 1, 1, 1
    p = [1, 0]
    pin("b9-offwin", instance(q, D0, rho, k, p)["D"], -8)
    # the non-affinity pin (k > d, mixed regime)
    q, rho, k, p = 3, 1, 5, [1, 0, 0]
    vals = [instance(q, D0, rho, k, p)["D"] for D0 in (1, 2, 3)]
    pin("b9-nonaffine", vals, [-9, -16, -24])
    # new pins in the ranges of this packet
    q, D0, rho, k, p = 3, 2, 1, 2, [0, 1, 0]
    pin("new-short", instance(q, D0, rho, k, p)["D"], -15)
    q, D0, rho, k, p = 3, 2, 1, 7, [0, 1, 0]
    pin("new-mid3", instance(q, D0, rho, k, p)["D"], -12)
    q, D0, rho, k, p = 2, 2, 1, 14, [1, 0]
    pin("new-high", instance(q, D0, rho, k, p)["D"], -10)
    q, D0, rho, k, p = 2, 2, 1, 20, [1, 0]
    pin("new-tail", instance(q, D0, rho, k, p)["D"], -16)
    # the repaired weight bound pin of R-O3B10-1
    q, D0, rho, k = 2, 1, 1, 4  # K = G-k = 7
    p = [1, 0]
    inst = instance(q, D0, rho, k, p)
    pin("w0", inst["wa"][0], 7)


# ---------------------------------------------------------------- driver

def scan(qmax, d0max):
    forms = {"A": 0, "B": 0, "C": 0, "D": 0, "E": 0, "band": 0}
    band_instances = 0
    band_max = None
    for q in range(2, qmax + 1):
        for D0 in range(1, d0max + 1):
            d = q * D0
            for rho in range(q):
                G = 5 * d + rho
                for k in range(1, G):
                    for mask in range(1 << q):
                        p = [(mask >> i) & 1 for i in range(q)]
                        inst = instance(q, D0, rho, k, p)
                        check_blocks(q, D0, rho, k, p, inst)
                        forms["A"] += 1
                        forms["B"] += 1
                        if k < q:
                            check_resid(q, D0, rho, k, p, inst)
                            forms["C"] += 1
                        check_base(q, D0, rho, k, p, inst)
                        forms["D"] += 1
                        if q <= k < d:
                            band_instances += 1
                            if band_max is None or inst["D"] > band_max:
                                band_max = inst["D"]
                        if k < d:
                            check_affine(q, D0, rho, k, p, inst)
                            forms["E"] += 1
    return forms, band_instances, band_max


# ---------------------------------------------------------------- mutations

def run_mutation(name, mutation, qmax=5, d0max=2):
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
        ("weight-bound-mid", {"wa_mid": 1}),
        ("residual-coefficient", {"resid": 0}),
        ("kernel-threshold", {"kernel": 1}),
        ("affine-slope", {"slope": 1}),
        ("E-inequality", {"EQ": 1}),
        ("c-bound", {"cbound": -2}),
    ]
    caught = 0
    for name, mut in mutations:
        if run_mutation(name, mut):
            caught += 1
        else:
            print(f"mutation NOT caught: {name}")
    ck(caught == len(mutations), ("G-mutations", caught, len(mutations)))


def main():
    global COUNT
    wide = "--wide" in sys.argv
    mutate = "--mutate" in sys.argv
    qmax = 8 if wide else 7
    forms, band_instances, band_max = scan(qmax, 2)
    # exact range assertions: the scan covers exactly these many forms
    expected = {
        7: dict(A=150912, B=150912, C=16368, D=150912, E=26088,
                band=9720, band_max=0),
        8: dict(A=406912, B=406912, C=45040, D=406912, E=71144,
                band=26104, band_max=0),
    }[qmax]
    if expected["A"] is not None:
        ck(forms["A"] == expected["A"], ("range-A", forms["A"]))
        ck(forms["B"] == expected["B"], ("range-B", forms["B"]))
        ck(forms["C"] == expected["C"], ("range-C", forms["C"]))
        ck(forms["D"] == expected["D"], ("range-D", forms["D"]))
        ck(forms["E"] == expected["E"], ("range-E", forms["E"]))
        ck(band_instances == expected["band"], ("range-band", band_instances))
        ck(band_max == expected["band_max"], ("range-band-max", band_max))
    block_pins()
    if mutate:
        block_mutations()
    print(f"q <= {qmax}, D0 <= 2: blocks A {forms['A']}, B {forms['B']}, "
          f"C {forms['C']}, D {forms['D']}, E {forms['E']}; "
          f"band [q,d) instances {band_instances} (max defect {band_max})")
    print(f"{COUNT} checks, OK")


if __name__ == "__main__":
    main()
