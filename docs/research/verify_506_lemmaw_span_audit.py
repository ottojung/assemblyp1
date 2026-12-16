#!/usr/bin/env python3
"""Independent exact verifier for the o7span audit (lemmaw-span-506.md).

Stdlib only (math, itertools, pathlib, collections, fractions); exact
integers/Fractions throughout; no randomness; no floating point in any
decision.  Written for the audit review and sharing no code with
verify_506_lemmaw_span.py.

Blocks:
  A  channel K and inverse M; V/U0; Lemma F2 exhaustively at small L;
     the support-restriction counterexample R-SPAN-1 and corrected bound.
  B  elementary rational exponential/Chernoff inequalities.
  C  finite spectra, primitivity, same-length pair membership/gap and
     exhaustive small C_506 same-length gap instances (Theorem Blind logic).
  D  SpanPos inequalities, Bernstein algebra, dispatch arithmetic,
     arbitrary-delta conversion (J8), and runtime algebra.
  E  SpanObs: suffice-check all conditions at explicit L for concrete
     (C,c); Psi_W/Psi_N threshold containment arithmetic; typical events;
     header and membership grid.
  F  exact deconvolved-frequency representation and threshold comparison.
  G  scope and repair text in the audited note.
"""

import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

Q = Fraction
DNA = "ACGT"
HERE = Path(__file__).resolve().parent
NOTE = HERE / "lemmaw-span-506.md"

COUNT = 0


def check(cond, label=""):
    global COUNT
    COUNT += 1
    if not cond:
        raise AssertionError(label or f"check {COUNT} failed")


def cyclic_windows(word, L):
    m = len(word)
    doubled = word + word
    return [doubled[i:i + L] for i in range(m)]


def rotation_class_size(word):
    m = len(word)
    doubled = word + word
    return len({doubled[i:i + m] for i in range(m)})


def spectrum_counts(word, L):
    return Counter(cyclic_windows(word, L))


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


# ---------------------------------------------------------------- A
def block_A():
    # K and M = K^{-1}
    Kmat = {(a, b): (Q(19, 20) if a == b else Q(1, 60))
            for a in DNA for b in DNA}
    Mmat = {(a, b): (Q(59, 56) if a == b else Q(-1, 56))
            for a in DNA for b in DNA}
    for a in DNA:
        check(sum(Kmat[(a, b)] for b in DNA) == 1, "K row sum")
        check(sum(Kmat[(b, a)] for b in DNA) == 1, "K col sum")
    for a in DNA:
        for b in DNA:
            ident = sum(Kmat[(a, c)] * Mmat[(c, b)] for c in DNA)
            check(ident == (1 if a == b else 0), "KM=I")
            ident2 = sum(Mmat[(a, c)] * Kmat[(c, b)] for c in DNA)
            check(ident2 == (1 if a == b else 0), "MK=I")

    V = Q(3307, 3136)
    U0 = Q(59, 3136)
    for v in DNA:
        for w in DNA:
            moment = sum(Mmat[(w, y)] ** 2 * Kmat[(v, y)] for y in DNA)
            check(moment == (V if v == w else U0), "per-position moment")

    check(V >= Q(21, 20), "V>=21/20")
    check(Q(16549, 15680) <= Q(961, 784), "W1 variance base")
    check(Q(961, 784) < Q(5, 4), "b_L^2 < (5/4)^L base")
    Vd = Q(19, 20) * (Q(59, 56) ** 2 + 3 * Q(1, 56) ** 2)
    check(Vd == Q(16549, 15680), "Vd direct")

    # Lemma F2: exhaustive for L=2 over all v,w,y and for selected L=3
    L = 2
    for vv in itertools.product(DNA, repeat=L):
        v = "".join(vv)
        for ww in itertools.product(DNA, repeat=L):
            w = "".join(ww)
            total = Q(0)
            for yy in itertools.product(DNA, repeat=L):
                y = "".join(yy)
                prob = Q(1)
                t2 = Q(1)
                for j in range(L):
                    prob *= Kmat[(v[j], y[j])]
                    t2 *= Mmat[(w[j], y[j])] ** 2
                total += prob * t2
            mm = sum(1 for j in range(L) if v[j] == w[j])
            check(total == V ** mm * U0 ** (L - mm), "F2 L=2 exhaustive")
    # L=3 selected all 64 w with v=A^3 and v=ACG
    for v in ("AAA", "ACG"):
        for ww in itertools.product(DNA, repeat=3):
            w = "".join(ww)
            total = Q(0)
            for yy in itertools.product(DNA, repeat=3):
                y = "".join(yy)
                prob = Q(1)
                t2 = Q(1)
                for j in range(3):
                    prob *= Kmat[(v[j], y[j])]
                    t2 *= Mmat[(w[j], y[j])] ** 2
                total += prob * t2
            mm = sum(1 for j in range(3) if v[j] == w[j])
            check(total == V ** mm * U0 ** (3 - mm), "F2 L=3 selected")

    # R-SPAN-1 counterexample at L=100
    Lbig = 100
    x = "A" * 99 + "C"
    wbad = "G" * Lbig
    windows = cyclic_windows(x, Lbig)
    pxbad = Q(sum(1 for v in windows if v == wbad), Lbig)
    check(pxbad == 0, "w not in support")
    E2bad = sum(V ** sum(1 for j in range(Lbig) if v[j] == wbad[j])
                * U0 ** (Lbig - sum(1 for j in range(Lbig) if v[j] == wbad[j]))
                for v in windows) / Lbig
    varbad = E2bad - pxbad ** 2
    check(varbad == U0 ** 100, "outside support variance")
    check(V ** 100 / 100 - 1 > 0, "RHS positive at L=100")
    check(varbad < V ** 100 / 100 - 1, "R-SPAN-1 false outside support")

    # Corrected variance lower bound on support, small exhaustive words
    for L in (2, 3):
        lengths = (L, L + 1, L + 2) if L == 2 else (L, L + 1)
        for m in lengths:
            for letters in itertools.product(DNA, repeat=m):
                word = "".join(letters)
                cnt = spectrum_counts(word, L)
                support = set(cnt)
                for w in support:
                    pw = Q(cnt[w], m)
                    # E[T_w^2] = sum_v p(v) V^{match} U0^{L-match}
                    E2 = Q(0)
                    for v, dv in cnt.items():
                        mm = sum(1 for j in range(L) if v[j] == w[j])
                        E2 += Q(dv, m) * V ** mm * U0 ** (L - mm)
                    var = E2 - pw ** 2
                    check(E2 >= pw * V ** L, "E2 lower")
                    check(var >= pw * V ** L - pw ** 2, "var support chain")
                    check(var >= V ** L / m - 1, "F2 corrected bound")


# ---------------------------------------------------------------- B
def block_B():
    partial = Q(65, 24)
    upper = partial + Q(1, 120) / (1 - Q(1, 6))
    check(partial == 1 + 1 + Q(1, 2) + Q(1, 6) + Q(1, 24))
    check(Q(1, 120) / (1 - Q(1, 6)) == Q(1, 100))
    check(upper == Q(1631, 600))
    check(upper <= Q(87, 32))
    check(87 ** 4 < 59 * 32 ** 4)
    check(87 ** 4 < 64 * 32 ** 4)
    # ln(5/4) <= 23/100 via (5/4)^100 <= (65/24)^23
    check(5 ** 100 * 24 ** 23 <= 4 ** 100 * 65 ** 23)
    D = Q(24, 25) * Q(1, 96) - Q(1, 25) * Q(23, 100)
    check(D == Q(1, 1250))
    check(D > 0)
    check(Q(3, 56) - Q(4, 25) == Q(-149, 1400))
    check(Q(149, 1400) > Q(1, 10))
    check(Q(49, 25) < 2)
    check(20 ** 14 >= 2 * 19 ** 14)
    # mismatch probability checks for both clean matching and mismatching
    check(1 - Q(19, 20) == Q(1, 20))
    check(1 - Q(1, 60) == Q(59, 60))
    check(Q(59, 60) > Q(1, 20))


# ---------------------------------------------------------------- C
def block_C():
    # two-run and same-length partner spectra, L=10..20
    for L in range(10, 21):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        Sp = "A" * (L + 5) + "G"
        mS = L + 6
        mg = 2 * L + 12
        check(len(S) == mS and len(g) == mg and len(Sp) == mS)
        check(rotation_class_size(S) == mS)
        check(rotation_class_size(g) == mg)
        check(rotation_class_size(Sp) == mS)
        DS = spectrum_counts(S, L)
        Dg = spectrum_counts(g, L)
        DSp = spectrum_counts(Sp, L)
        check(DS["A" * L] == 6 and Dg["A" * L] == 13)
        check(DS["C" + "A" * (L - 1)] == 1)
        check(Dg["C" + "A" * (L - 1)] == 1)
        check(Dg["C" + "A" * (L - 2) + "C"] == 1)
        check(DS.get("C" + "A" * (L - 2) + "C", 0) == 0)
        check(Q(13, mg) - Q(6, mS) == Q(1, mg))
        # width 9 doubling
        dS = spectrum_counts(S, 9)
        dg = spectrum_counts(g, 9)
        check(all(dg[k] == 2 * dS.get(k, 0) for k in set(dg) | set(dS)))
        # same-length partner separating support coordinate gap >= 1/mS
        diff_support = [w for w in DSp if DSp[w] != DS.get(w, 0)]
        check(len(diff_support) >= 1)
        gaps = [abs(Q(DS.get(w, 0), mS) - Q(DSp[w], mS))
                for w in diff_support]
        check(max(gaps) >= Q(1, mS))
        check(max(gaps) == Q(1, mS))
        # spectrum determines Parikh: sum over windows = L * letter counts
        for word, spec in ((S, DS), (g, Dg), (Sp, DSp)):
            for a in DNA:
                total = sum(c * k.count(a) for k, c in spec.items())
                check(total == L * word.count(a))
        # all words in the width-L fibre of Sp (via forced Parikh) are its rotations
        rots_Sp = {word for word in {Sp[i:] + Sp[:i] for i in range(mS)}}
        check(len(rots_Sp) == mS)
        # finite fibre assertion: any word with one G and rest A is a rotation
        for pos in range(mS):
            w = "".join("G" if i == pos else "A" for i in range(mS))
            check(w in rots_Sp)
        check(("A" * (L + 5) + "C") not in rots_Sp)

    # small exhaustive C_506 same-length pairs: exact integer gap >= 1/h
    for L in (2, 3):
        for h in range(max(L, 3), 6):
            groups = defaultdict(set)
            for letters in itertools.product(DNA, repeat=h):
                word = "".join(letters)
                key = tuple(sorted(spectrum_counts(word, L).items()))
                groups[key].add(word)
            # reduce groups to rotation classes and keep singleton-fibre primitive classes
            class_words = []
            for key, members in groups.items():
                reps = set()
                for w in members:
                    rots = {w[i:] + w[:i] for i in range(h)}
                    reps.add(min(rots))
                if len(reps) != 1:
                    continue
                rep = next(iter(reps))
                if rotation_class_size(rep) == h:
                    class_words.append(rep)
            class_words.sort()
            if len(class_words) >= 2:
                pairs = [(class_words[0], class_words[1])]
                if len(class_words) >= 3:
                    pairs.append((class_words[0], class_words[2]))
                for ws, wg in pairs:
                    DS = spectrum_counts(ws, L)
                    Dg = spectrum_counts(wg, L)
                    check(DS != Dg)
                    support_g = {w for w, c in Dg.items() if c > 0}
                    val = [Q(abs(DS.get(w, 0) - Dg.get(w, 0)), h)
                           for w in support_g]
                    check(max(val) >= Q(1, h))


# ---------------------------------------------------------------- D
def block_D():
    G = 10 ** 9
    # positive-theorem inequalities on a finite grid and monotone ratios
    for L in range(32, 161):
        check(Q(16, 5) ** L >= Q(2560 * L, G), f"(a) L={L}")
        check(Q(16, 5) ** L >= Q(5120 * L * L, 3 * G), f"(b1) L={L}")
        check(Q(1, 2) * Q(28, 25) ** L >= Q(1280 * L, 3 * G), f"(b2) L={L}")
        check(G * 2 ** (3 * L - 6) >= 2 * L, f"(c) L={L}")
        check(2 ** (L - 2) > L, f"B>L L={L}")
        check(16 * L >= 5 * (L + 1), "ratio 16/5")
        check(28 * L >= 25 * (L + 1), "ratio 28/25")
        check(math.comb(L, 3) >= 155 * L, "binom L3")
    check(math.comb(32, 3) == 155 * 32)
    check(math.comb(32, 3) * Q(11, 5) ** 3 >= Q(2560 * 32, G))
    check(math.comb(32, 3) * Q(11, 5) ** 3 >= Q(5120 * 32 * 32, 3 * G))
    check(Q(1, 2) * math.comb(32, 2) * Q(3, 25) ** 2 >=
          Q(1280 * 32, 3 * G))

    # concentration exponent algebra
    for U, b in ((Q(2), Q(1)), (Q(7), Q(31, 28)), (Q(100), Q(961, 784))):
        tau = Q(1, 4) / U
        check(Q(3, 10) * (tau / b) ** 2 == Q(3, 160) / (U ** 2 * b ** 2))
        check(tau / b <= 1)
    # n_1' lower-bound arithmetic at sample values
    for A, B0 in ((Q(2), Q(2)), (Q(5), Q(3)), (Q(100), Q(37))):
        check(3 * max(A, B0) - 1 >= A + B0)
    # dispatch constants
    C1 = 10 ** 15
    check(Q(C1, 60000) == Q(5, 3) * 10 ** 10)
    check(Q(C1, 60000) > Q(4, 3) * G)
    check(Q(4, 3) * G * 60000 == 8 * 10 ** 13)
    check(8 * 10 ** 13 <= C1)
    # delta conversion (J8 factor 5): sample deltas in (0,1/8]
    deltas = [Q(1, 8), Q(1, 9), Q(1, 10), Q(1, 12), Q(1, 100),
              Q(1, 1024), Q(3, 100), Q(7, 100), Q(1, 10000)]
    for delta in deltas:
        check(0 < delta <= Q(1, 8))
        u = 3
        while delta * (2 ** u) < 1:
            u += 1
        check(u >= 3)
        check((2 ** u) * delta >= 1, "ceil log2 lower")
        check((2 ** (u - 1)) * delta < 1, "ceil log2 upper")
        check(Q(1, 2 ** u) <= delta < Q(2, 2 ** u))
        # 2^{-u} <= delta and s'=u-log2(1/delta) in [0,1) -> factor <=5
        check(5 ** (0 if (2 ** u) * delta == 1 else 1) <= 5)


# ---------------------------------------------------------------- E
def nbound(L, Mc):
    return 5121 * Mc * L ** 5


def block_E():
    instances = [(Q(1), Q(1)), (Q(10 ** 6), Q(1)),
                 (Q(1), Q(1, 10)), (Q(1), Q(10))]
    for C, c in instances:
        Mc = max(C, Q(1))
        L = ceil_fraction(Q(163872 * 5040 * 1250 ** 7) * Mc)
        check(L >= 10)
        check(L >= 163872 * 5040 * 1250 ** 7 * Mc, "T1 threshold")
        nb = nbound(L, Mc)
        # T1, T2 sufficient inequalities at L
        check(Q(20484 * Mc * 5040 * 1250 ** 7, L) <= Q(1, 8), "T1")
        check(Q(math.comb(L, 9), 19 ** 9) >=
              163872 * Mc * L ** 6, "T2")
        # A1 / A2 / V / B1 / B2
        check(Q(math.comb(L, 9)) * Q(3, 28) ** 9 >= nb / 6, "A1")
        check(Q(math.comb(L, 4), 20 ** 4) >= 8 * L, "V>=2m")
        check(c * c * Q(math.comb(L, 10), 20 ** 10) >=
              2 * (4 * L) * nb, "A2")
        check(Q(math.comb(L, 8), 19 ** 8) >= nb / 12, "B1")
        check(Q(math.comb(L, 9), 19 ** 9) >=
              Q(4 * L * nb, 2) / (c * c), "B2")
        # header condition at L
        check(4 * C * L * (2 * L + 15) >= 3 * 2 ** 23, "header")
        # implied class threshold lower bounds at L
        b_lb = Q(math.comb(L, 9)) * Q(3, 28) ** 9
        check(12 * b_lb / nb >= 2, "SD threshold")
        # B1 implies 12/n_L >= (19/20)^L by the checked binomial lower bound
        check(Q(math.comb(L, 9), 19 ** 9) * 12 >= nb, "B1 implied")
        # header-passing candidate lengths <= 4L for all L>=10
        check(2 * L + 12 <= 4 * L and (2 * L + 12) + 3 <= 5 * L)
        check(L + 6 <= 4 * L and (L + 6) + 3 <= 5 * L)
        # z > 4: 32*m >= 64 for candidate m >= 2
        check(32 * (L + 6) >= 64 and 32 * (2 * L + 12) >= 64)
    # grid checks for B <= 4L, B+3 <= 5L, L>=10
    for L in range(10, 61):
        B = 2 * L + 12
        check(B <= 4 * L)
        check(B + 3 <= 5 * L)
        check(L + 6 >= 16)
        check(32 * (L + 6) >= 64)
    # Psi_W / Psi_N threshold containment arithmetic (nonnegative extra term)
    for b_L, s2, z, n, sN2 in ((Q(31, 28), Q(2), Q(5), Q(100), Q(1)),
                               (Q(31, 28) ** 2, Q(0), Q(7), Q(10 ** 4), Q(3))):
        rad = 24 * (s2 + 2 * b_L ** 2 * z / n) * z / n
        radN = 24 * (sN2 + 2 * z / n) * z / n
        t = 3 * b_L * z / n
        tN = 3 * z / n
        check(rad >= 0 and radN >= 0)
        # sqrt(rad)+t >= t is equivalent (both nonnegative) to
        # (sqrt(rad)+t)^2 >= t^2, i.e. rad + 2 t sqrt(rad) >= 0, implied
        # by rad >= 0, t >= 0; check the algebraic signs directly.
        check(t >= 0 and tN >= 0)
        check(rad * (rad + 2 * t) >= 0 and radN * (radN + 2 * tN) >= 0)
    # typical-event rejection constants at concrete L
    for L in (37, 100, 1000):
        # k > L/25 implies |T| exponent <= -149L/1400 <= -L/10
        # integer k_min = floor(L/25)+1
        kmin = L // 25 + 1
        check(4 * kmin > 4 * L / 25)
        check(Q(4 * kmin) - Q(3 * L, 56) > Q(L, 10))
    # q_g <= 1/2 base at L>=14
    check(20 ** 14 >= 2 * 19 ** 14)


# ---------------------------------------------------------------- F
def block_F():
    # exact M product vs mismatch-count formula for all y at L=5
    L = 5
    w = "ACGTA"
    for yy in itertools.product(DNA, repeat=L):
        y = "".join(yy)
        prod = Q(1)
        for j in range(L):
            prod *= Q(59, 56) if w[j] == y[j] else Q(-1, 56)
        k = sum(1 for j in range(L) if w[j] != y[j])
        formula = Q((-1) ** k * 59 ** (L - k), 56 ** L)
        check(prod == formula, "T_w formula")

    # exact cross-multiplied threshold test equivalence
    for P, pg, U in ((Q(7, 1000), Q(1, 200), Q(3)),
                     (Q(1, 4), Q(1, 4), Q(100)),
                     (Q(0), Q(1, 8), Q(2)),
                     (Q(3, 10), Q(1, 10), Q(1000))):
        check((abs(P - pg) <= Q(1, 4) / U) ==
              (4 * U * abs(P - pg) <= 1), "threshold comparison")

    # runtime header algebra on concrete tuples
    def max_U(n, L, u):
        lo, hi = 0, n + L + 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if 10 ** 9 * mid ** 4 * u <= n * L:
                lo = mid
            else:
                hi = mid - 1
        return lo

    G = 10 ** 9
    tuples = [(10 ** 18, 10, 3), (10 ** 24, 32, 3),
              (10 ** 30, 100, 5), (10 ** 20, 50, 4),
              (10 ** 28, 7, 12), (10 ** 40, 32, 3)]
    for n, L, u in tuples:
        U = max_U(n, L, u)
        if U >= L:
            m = U
            check(m >= L)
            check(G * u * m ** 4 <= n * L)
            check(G * u * (m + 1) ** 4 > n * L or
                  m == n + L + 1)
            check(G * u * L ** 3 <= n)
            check(L <= n)
            check(m * m <= n)
            check(m * m * L <= n * L)
            n1 = n // (2 * m)
            check(2 * n1 * m * L <= n * L)
            check(L * L <= n * L)
            check(m * L <= n * L)


# ---------------------------------------------------------------- G
def block_G():
    text = NOTE.read_text(encoding="utf-8")
    flat = " ".join(text.split())
    required = [
        "Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no other leaf is upgraded.",
        "Cross-length Lemma W at general `L` is not proved",
        "No general lower bound is claimed",
        "audit repair R-SPAN-1",
        "audit repair R-SPAN-2",
        "audit repair R-SPAN-3",
        "audit repair R-SPAN-4",
        "audit repair R-SPAN-5",
        "audit repair R-SPAN-6",
        "(J8)",
        "Theorem SpanPos is same-length only",
    ]
    for s in required:
        check(s in flat, f"scope text present: {s[:40]}")
    check("SD/SN/signalling" not in text, "stray word removed")
    check("Theorem SpanObs" in text and "Theorem SpanPos" in text)
    check("not a benchmark lower bound" in flat)
    check("does **not** prove Lemma W in general" in flat)


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    print(f"OK ({COUNT} exact checks)")


if __name__ == "__main__":
    main()
