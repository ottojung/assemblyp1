#!/usr/bin/env python3
"""Independent verifier for the review in docs/research/lean-506-guard-q2-review.md
(#506 milestone 3, exactly epsilon = 1/20). Written by the reviewer; does not
reuse verify_506_guard_q2_var.py (integer weights instead of per-letter
Fraction products).

Exact rational arithmetic only (fractions.Fraction / integers); no randomness,
no floating point in any decision. Read law at h = L: uniform start t in
Fin L, clean window = rotation of S, each letter independently through
baseChannel(1/20) (19/20 on a match, 1/60 on a mismatch). Read weights
w(y) = sum_t prod_i (57 if match else 1) are integers with P(y) = w(y)/(L*60^L).

[A] S = AA, L = 2: E[Z*], Var(Z*) exactly; the explicit bound
    0.106 L + 0.0217 L^2 of lean-506-guard-q2-506.md Section 2.2 is refuted.
[B] Exhaustive: E[Z*] = 29L/300 and Var(Z*) <= L^2/2 for every genome,
    full DNA alphabet L = 1..5 and binary {A,C}^L L = 1..6; maxima reported;
    violations of the (false) explicit bound counted.
[C] Per-position sum_{a,b} K_i(a,b) = 931/5625 exactly (every window letter),
    against the note's claimed bound 29/300 + (29/300)^2 = 9541/90000.
[D] The variance identity display of the note's Section 2.2 evaluated exactly
    equals Var(Z*) (fixed window and uniform-start mixture) on samples.
[E] Section 1 constants sigma_a, m_{ab} exact for all S, L <= 4.
[F] Corrected bound arithmetic: 931/5625 * L + 87/4000 * L^2 <= L^2/2
    for L >= 1 (coefficient inequality).
"""

from fractions import Fraction
from itertools import product

DNA = "ACGT"
IDX = {a: i for i, a in enumerate(DNA)}


def read_weights(S, reads):
    """Integer weights w(y) = sum_t prod_i (57 if W_t[i] == y[i] else 1)."""
    L = len(S)
    dist = {}
    for t in range(L):
        W = S[t:] + S[:t]
        for y in reads:
            w = 1
            for i in range(L):
                if W[i] != y[i]:
                    break
            else:
                w = 57 ** L
                dist[y] = dist.get(y, 0) + w
                continue
            w = 1
            for i in range(L):
                w *= 57 if W[i] == y[i] else 1
            dist[y] = dist.get(y, 0) + w
    return dist


def moments(S, reads, cnts):
    L = len(S)
    dist = read_weights(S, reads)
    tot = L * 60 ** L
    assert sum(dist.values()) == tot
    mu = [Fraction(0)] * 4
    for y, w in dist.items():
        p = Fraction(w, tot)
        for a in range(4):
            mu[a] += p * cnts[y][a]
    EZ = Fraction(0)
    EZ2 = Fraction(0)
    for y, w in dist.items():
        p = Fraction(w, tot)
        z = sum((cnts[y][a] - mu[a]) ** 2 for a in range(4))
        EZ += p * z
        EZ2 += p * z * z
    return mu, EZ, EZ2 - EZ * EZ


def explicit_decimal(L):
    return Fraction(106, 1000) * L + Fraction(217, 10000) * L * L


def explicit_exact(L):
    # L*(29/300 + (29/300)^2) + 2*L^2*((29/300)^2 + (19/1200)*(29/300))
    c1 = Fraction(29, 300) + Fraction(29, 300) ** 2
    c2 = 2 * (Fraction(29, 300) ** 2 + Fraction(19, 1200) * Fraction(29, 300))
    return c1 * L + c2 * L * L


def qvec(w):
    return [Fraction(19, 20) if a == w else Fraction(1, 60) for a in DNA]


def eta_moments(w):
    q = qvec(w)
    M, KK = {}, {}
    for a in DNA:
        for b in DNA:
            m = Fraction(0)
            k = Fraction(0)
            for c in DNA:
                ea = (1 - q[IDX[a]]) if c == a else -q[IDX[a]]
                eb = (1 - q[IDX[b]]) if c == b else -q[IDX[b]]
                m += q[IDX[c]] * ea * eb
                k += q[IDX[c]] * ea * ea * eb * eb
            M[(a, b)] = m
            KK[(a, b)] = k
    return M, KK


def display(S):
    per = {w: eta_moments(w) for w in set(S)}
    tot = Fraction(0)
    for a in DNA:
        for b in DNA:
            sK = Fraction(0)
            sMi2 = Fraction(0)
            Mab = Fraction(0)
            for w in S:
                M, KK = per[w]
                sK += KK[(a, b)] - M[(a, a)] * M[(b, b)]
                sMi2 += M[(a, b)] ** 2
                Mab += M[(a, b)]
            tot += sK + 2 * Mab * Mab - 2 * sMi2
    return tot


def main():
    ok = True

    # [A] S = AA, L = 2
    reads2 = list(product(DNA, repeat=2))
    cnts2 = {y: [y.count(a) for a in DNA] for y in reads2}
    mu, EZ, Var = moments("AA", reads2, cnts2)
    print(f"[A] S=AA L=2: E[Z*]={EZ} (29L/300={Fraction(29 * 2, 300)}), "
          f"Var(Z*)={Var} (~{float(Var):.5f})")
    print(f"    explicit decimal bound={explicit_decimal(2)} "
          f"(~{float(explicit_decimal(2)):.5f}); Var<=bound: {Var <= explicit_decimal(2)}")
    print(f"    explicit exact-const bound={explicit_exact(2)} "
          f"(~{float(explicit_exact(2)):.5f}); Var<=bound: {Var <= explicit_exact(2)}")
    ok &= EZ == Fraction(29 * 2, 300)
    ok &= Var == Fraction(7859, 22500)
    ok &= not (Var <= explicit_decimal(2))
    ok &= not (Var <= explicit_exact(2))
    ok &= Var <= Fraction(4, 2)
    print(f"    [A] {'ok' if ok else 'FAIL'}")

    # [C] per-position K sum, every window letter
    claimed = Fraction(29, 300) + Fraction(29, 300) ** 2
    cok = True
    for w in DNA:
        M, KK = eta_moments(w)
        s = sum(KK[(a, b)] - M[(a, a)] * M[(b, b)] for a in DNA for b in DNA)
        print(f"[C] W_i={w}: sum_{{a,b}} K_i(a,b) = {s} (~{float(s):.5f}); "
              f"claimed <= {claimed} (~{float(claimed):.5f}): {s <= claimed}")
        cok &= s == Fraction(931, 5625)
        cok &= not (s <= claimed)
    print(f"    [C] {'ok' if cok else 'FAIL'}")
    ok &= cok

    # [D] identity display == Var(Z*) on samples (fixed window = mixture at h=L)
    dok = True
    for S in ["AA", "AAC", "ACAC", "AAAA", "ACGT", "AACGT"]:
        L = len(S)
        reads = list(product(DNA, repeat=L))
        cnts = {y: [y.count(a) for a in DNA] for y in reads}
        _, _, V = moments(S, reads, cnts)
        D = display(S)
        print(f"[D] S={S}: display={D}, Var={V}, equal: {D == V}")
        dok &= D == V
    print(f"    [D] {'ok' if dok else 'FAIL'}")
    ok &= dok

    # [E] Section 1 constants sigma_a, m_ab for all S, L <= 4
    eok = True
    for L in range(1, 5):
        for tup in product(DNA, repeat=L):
            S = "".join(tup)
            c = {a: S.count(a) for a in DNA}
            sig = {a: Fraction(59 * L, 3600) + Fraction(7 * c[a], 225) for a in DNA}
            # direct: sum over one window (rotation-invariant sums)
            for a in DNA:
                direct = sum(qvec(S[i])[IDX[a]] * (1 - qvec(S[i])[IDX[a]])
                             for i in range(L))
                eok &= direct == sig[a]
                eok &= sig[a] <= Fraction(19 * L, 400)
            eok &= sum(sig.values()) == Fraction(29 * L, 300)
            for a in DNA:
                for b in DNA:
                    if a == b:
                        continue
                    m = Fraction(L, 3600) + Fraction(7 * (c[a] + c[b]), 450)
                    direct = sum(qvec(S[i])[IDX[a]] * qvec(S[i])[IDX[b]]
                                 for i in range(L))
                    eok &= direct == m
                    eok &= m <= Fraction(19 * L, 1200)
    print(f"    [E] sigma_a/m_ab formulas exact for all S, L<=4: {eok}")
    ok &= eok

    # [B] exhaustive scans
    for L in range(1, 6):
        reads = list(product(DNA, repeat=L))
        cnts = {y: [y.count(a) for a in DNA] for y in reads}
        worst, worstS = Fraction(0), None
        meanok = bok = True
        nviol_dec = nviol_exact = 0
        for tup in product(DNA, repeat=L):
            S = "".join(tup)
            _, E2, V = moments(S, reads, cnts)
            meanok &= E2 == Fraction(29 * L, 300)
            bok &= V <= Fraction(L * L, 2)
            if V > worst:
                worst, worstS = V, S
            if V > explicit_decimal(L):
                nviol_dec += 1
            if V > explicit_exact(L):
                nviol_exact += 1
        print(f"[B] DNA L={L}: mean ok={meanok}, Var<=L^2/2 ok={bok}, "
              f"max Var={worst} (~{float(worst):.6f}) at {worstS}, "
              f"ratio~{float(worst) / L / L:.4f}; explicit-bound violations: "
              f"decimal {nviol_dec}, exact-const {nviol_exact}")
        ok &= meanok and bok
    for L in range(1, 7):
        reads = list(product(DNA, repeat=L))
        cnts = {y: [y.count(a) for a in DNA] for y in reads}
        worst, worstS = Fraction(0), None
        meanok = bok = True
        nviol_dec = nviol_exact = 0
        for tup in product("AC", repeat=L):
            S = "".join(tup)
            _, E2, V = moments(S, reads, cnts)
            meanok &= E2 == Fraction(29 * L, 300)
            bok &= V <= Fraction(L * L, 2)
            if V > worst:
                worst, worstS = V, S
            if V > explicit_decimal(L):
                nviol_dec += 1
            if V > explicit_exact(L):
                nviol_exact += 1
        print(f"[B] bin L={L}: mean ok={meanok}, Var<=L^2/2 ok={bok}, "
              f"max Var={worst} (~{float(worst):.6f}) at {worstS}; "
              f"explicit-bound violations: decimal {nviol_dec}, exact-const {nviol_exact}")
        ok &= meanok and bok

    # [F] corrected bound coefficient inequality
    cok2 = Fraction(931, 5625) <= Fraction(1913, 4000)
    for L in range(1, 200):
        cok2 &= Fraction(931, 5625) * L + Fraction(87, 4000) * L * L <= Fraction(L * L, 2)
    print(f"    [F] 931/5625 <= 1913/4000 and corrected bound <= L^2/2 (L=1..199): {cok2}")
    ok &= cok2

    print("OK: all guard-q2 review checks passed" if ok else "FAIL")
    if not ok:
        raise SystemExit("FAIL")


if __name__ == "__main__":
    main()
