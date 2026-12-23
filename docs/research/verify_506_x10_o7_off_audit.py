#!/usr/bin/env python3
"""Independent audit verifier for x10-o7-off-506 (O7/E27, exactly eps=1/20).

Written from scratch for the audit `o7offaudit-20261223`; it shares no code
with verify_506_x10_o7_off.py or any other 506 verifier. Standard library
only. Exact integers and Fractions only: no floating point, no randomness,
no substring tests. It re-derives the concrete finite claims of the note:

  * the ZC parameter pins and h <= B;
  * the Hamming-ball volume V_L(r) = sum_{j<=r} C(L,j) 3^j against brute
    force on small instances (several alphabet sizes);
  * the exact small-mass boundary r=131 at C_0=1 and r=126 at C_0=10^12,
    with the integer form proved equivalent to the Fraction form;
  * Lemma 1 ((1-mu)^n >= 1-n*mu and the 3/4 consequence) on exact grids;
  * Lemma Z-1 (q_x(w) <= (19/20)^L, sum_w q_x(w) = 1, rho_g bound) by full
    enumeration over the 4-letter alphabet at L=1,2,3;
  * W_0(g) = T(g), monotonicity and the projection witness on tiny words;
  * Theorem 1's tightness by exhaustive enumeration of every W-projection
    rule on a toy sample space, deterministic and randomized.

Default run: `OK (x10-o7-off-506 audit, N checks)`.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product

ALPHA = "ACGT"
SUB = Fraction(1, 20)
STAY = 1 - SUB
SWAP = SUB / 3  # symmetric substitution over 3 other symbols

COUNT = 0


def need(name: str, condition: bool) -> None:
    global COUNT
    if not condition:
        raise AssertionError("FAILED: " + name)
    COUNT += 1
    print("  ok  " + name)


def hamming(a: str, b: str) -> int:
    return sum(1 for i in range(len(a)) if a[i] != b[i])


def windows(word: str, k: int) -> list:
    """All length-k windows of a circular word, with multiplicity."""
    doubled = word + word
    return [doubled[i : i + k] for i in range(len(word))]


def spectrum(word: str, k: int) -> dict:
    spec: dict = {}
    total = len(word)
    for w in windows(word, k):
        spec[w] = spec.get(w, Fraction(0)) + Fraction(1, total)
    return spec


def channel(source: str, target: str) -> Fraction:
    hits = sum(1 for a, b in zip(source, target) if a == b)
    return STAY**hits * SWAP ** (len(source) - hits)


def read_law(spec: dict, k: int) -> dict:
    law: dict = {}
    for src, mass in spec.items():
        for tgt in product(ALPHA, repeat=k):
            w = "".join(tgt)
            law[w] = law.get(w, Fraction(0)) + mass * channel(src, w)
    return law


def ball_volume_bruteforce(k: int, r: int, q: int = 4) -> int:
    letters = ALPHA[:q]
    centre = letters[0] * k
    return sum(
        1
        for w in product(letters, repeat=k)
        if hamming("".join(w), centre) <= r
    )


def ball_volume_formula(k: int, r: int, q: int = 4) -> int:
    total = 0
    binom = 1
    for j in range(r + 1):
        if j:
            binom = binom * (k - j + 1) // j
        total += binom * (q - 1) ** j
    return total


def zc(C0: int) -> dict:
    L = 19362
    m = 2 * L + 12
    return {"L": L, "m": m, "B": m, "n": C0 * 4 * m**4 * (m + 3), "C0": C0}


def volume(L: int, r: int, q: int = 4) -> int:
    total = 0
    binom = 1
    for j in range(r + 1):
        if j:
            binom = binom * (L - j + 1) // j
        total += binom * (q - 1) ** j
    return total


def main() -> None:
    # ---- A. ZC parameter pins -------------------------------------------
    p = zc(1)
    L, m = p["L"], p["m"]
    need("A1 L pinned to 19362", L == 19362)
    need("A2 m = 2L+12 = 38736", m == 2 * L + 12 == 38736)
    need("A3 n = C0 4 m^4 (m+3) scales linearly in C0", zc(10**12)["n"] == 10**12 * p["n"])
    need("A4 truth length h = L+6 fits B = m", L + 6 <= m)
    need("A5 B = m and m >= L", p["B"] == m and m >= L)

    # ---- B. exact small-mass boundary -----------------------------------
    pow19 = 19**L
    pow20 = 20**L

    def passes(C0: int, r: int) -> bool:
        return 4 * zc(C0)["n"] * m * volume(L, r) * pow19 <= pow20

    def boundary(C0: int, lo: int, hi: int) -> int:
        best = -1
        for r in range(lo, hi + 1):
            if passes(C0, r):
                best = r
        return best

    need("B1 C0=1 exact boundary in [120,145] is 131", boundary(1, 120, 145) == 131)
    need("B2 C0=1 r=131 passes exactly", passes(1, 131))
    need("B3 C0=1 r=132 fails exactly", not passes(1, 132))
    need("B4 C0=10^12 exact boundary in [100,140] is 126", boundary(10**12, 100, 140) == 126)
    need("B5 C0=10^12 r=10 passes exactly", passes(10**12, 10))
    need("B6 pass set is an initial segment (monotone in r)",
         all(passes(1, r) for r in range(0, 132)) and not any(passes(1, r) for r in range(132, 160)))
    need("B7 monotone in C0: 10^12 boundary <= C0=1 boundary", boundary(10**12, 0, 140) <= boundary(1, 0, 145))

    # integer form <=> Fraction form
    for C0, r in ((1, 0), (1, 131), (1, 132), (10**12, 126), (10**12, 127)):
        frac = Fraction(zc(C0)["n"] * m * volume(L, r)) * Fraction(19, 20) ** L
        need(f"B8 integer form equals Fraction form at C0={C0} r={r}",
             (frac <= Fraction(1, 4)) == passes(C0, r))

    # ---- C. ball volume against brute force -----------------------------
    for k in range(1, 5):
        for r in range(0, k + 1):
            for q in (2, 3, 4):
                need(f"C1 V_{k}({r}) q={q} equals brute force",
                     ball_volume_formula(k, r, q) == ball_volume_bruteforce(k, r, q))

    # ---- D. Lemma 1 on exact grids ---------------------------------------
    for mu in (Fraction(1, 100), Fraction(1, 7), Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)):
        for n in (1, 2, 3, 5, 10, 20):
            left = (1 - mu) ** n
            need(f"D1 (1-mu)^n >= 1-n mu at mu={mu} n={n}", left >= 1 - n * mu)
            if n * mu <= Fraction(1, 4):
                need(f"D2 (1-mu)^n >= 3/4 at mu={mu} n={n}", left >= Fraction(3, 4))

    # ---- E. Lemma Z-1 by full enumeration --------------------------------
    for k in (1, 2, 3):
        bound = Fraction(19, 20) ** k
        for x in dict.fromkeys(["A" * k, "ACGT"[:k], ("AC" * k)[:k]]):
            spec = spectrum(x, k)
            law = read_law(spec, k)
            need(f"E1 L={k} x={x}: full support 4^k and total mass 1",
                 len(law) == 4**k and sum(law.values()) == 1)
            need(f"E2 L={k} x={x}: every q_x(w) <= (19/20)^L",
                 all(v <= bound for v in law.values()))
            need(f"E3 L={k} x={x}: q_x is positive off T(x) (no collapse)",
                 all(law[w] > 0 for w in law if w not in spec))
    # rho_g <= |T(g)| (19/20)^L on a tiny instance
    g_tiny = "AC"
    spec_g = spectrum(g_tiny, 2)
    law_g = read_law(spec_g, 2)
    rho = sum(law_g[w] for w in spec_g)
    need("E4 rho_g <= |T(g)| (19/20)^L (tiny)",
         rho <= len(spec_g) * Fraction(19, 20) ** 2)

    # ---- F. W_r semantics ----------------------------------------------
    for g_word in ("AACC", "ACGT"):
        for k in (2, 3):
            support = set(windows(g_word, k))
            universe = {"".join(t) for t in product(ALPHA, repeat=k)}
            ball = {
                r: {w for w in universe if min(hamming(w, v) for v in support) <= r}
                for r in (0, 1, k)
            }
            need(f"F1 L={k} g={g_word}: W_0(g) = T(g)", ball[0] == support)
            need(f"F2 L={k} g={g_word}: T(g) < W_1(g) <= W_k(g) = universe",
                 support < ball[1] <= ball[k] == universe)
            need(f"F3 L={k} g={g_word}: |T(g)| <= |g|", len(support) <= len(g_word))
            need(f"F4 L={k} g={g_word}: W_1 is the union of the 1-balls",
                 ball[1] == {w for v in support for w in universe if hamming(w, v) <= 1})
            # W_1 counts are not a function of T(g) counts (projection
            # witness): two samples with equal T(g) counts, different W_1.
            base = sorted(support)[0]
            dev_in = next(w for w in sorted(universe) if w not in support and min(hamming(w, v) for v in support) == 1)
            dev_outs = [w for w in sorted(universe) if min(hamming(w, v) for v in support) >= 2]
            if dev_outs:
                s_a, s_b = [base, dev_in], [base, dev_outs[0]]

                def counts(sample, words):
                    return tuple(sorted((w, sample.count(w)) for w in set(sample) & words))

                need(f"F5 L={k} g={g_word}: equal T(g) counts, different W_1 counts",
                     counts(s_a, support) == counts(s_b, support)
                     and counts(s_a, ball[1]) != counts(s_b, ball[1]))
            else:
                need(f"F5 L={k} g={g_word}: W_1 is everything, no witness needed", ball[1] == universe)
    need("F6 Hamming-1 neighbours of a read: 3L = 58086 at L=19362", 3 * 19362 == 58086)

    # ---- G. Theorem 1 tightness by exhaustive rule enumeration ----------
    # Toy: L=1, truth S="A", candidate g="C", W=T(g)={C}, n=1.
    q_S = {w: channel("A", w) for w in ALPHA}
    q_g = {w: channel("C", w) for w in ALPHA}
    W = ("C",)
    pS = sum(q_S[w] for w in ALPHA if w not in W)
    pG = sum(q_g[w] for w in ALPHA if w not in W)
    need("G1 toy zero-event masses pS=59/60, pG=1/20", (pS, pG) == (Fraction(59, 60), Fraction(1, 20)))
    formula = pS * pG / (pS + pG)
    need("G2 toy minmax formula = 59/1240", formula == Fraction(59, 1240))

    grid = [Fraction(i, 12) for i in range(13)]
    levels = (Fraction(0), Fraction(1, 2), Fraction(1))
    best = None
    for a_hit in levels:
        for a_miss in levels:
            a_s = q_S["C"] * a_hit + (1 - q_S["C"]) * a_miss
            r_g = q_g["C"] * (1 - a_hit) + (1 - q_g["C"]) * (1 - a_miss)
            need(f"G3 rule (hit={a_hit},miss={a_miss}): max(A_S,R_g) >= formula",
                 max(a_s, r_g) >= formula)
            best = max(a_s, r_g) if best is None else min(best, max(a_s, r_g))
    need("G4 min over the enumerated rules is >= formula and the a0=0 rule attains pG",
         best is not None and best >= formula and best == pG)
    det_best = min(
        max(q_S["C"] * accept, q_g["C"] * (1 - accept) + (1 - q_g["C"]))
        for accept in (0, 1)
    )
    need("G5 deterministic case: min over rules of max equals min(pS,pG)",
         det_best == min(pS, pG) == pG)
    a_star = pG / (pS + pG)
    need("G6 at a0*=pG/(pS+pG) the max equals formula exactly",
         max(a_star * pS, (1 - a_star) * pG) == formula)
    need("G7 formula <= min(pS,pG)", formula <= min(pS, pG))
    for a in grid:
        need(f"G8 grid a0={a}: max(a pS,(1-a) pG) >= formula",
             max(a * pS, (1 - a) * pG) >= formula)
    need("G9 vacuous convention: pS=pG=0 gives 0",
         (lambda s, t: Fraction(0) if s + t == 0 else s * t / (s + t))(Fraction(0), Fraction(0)) == 0)
    # numeric consequence at pS, pG >= 3/4 (exact)
    for s0, t0 in ((Fraction(3, 4), Fraction(3, 4)), (Fraction(3, 4), Fraction(1)), (Fraction(4, 5), Fraction(9, 10))):
        need(f"G10 pS={s0},pG={t0}: randomized bound > 1/4",
             s0 * t0 / (s0 + t0) > Fraction(1, 4))

    print(f"OK (x10-o7-off-506 audit, {COUNT} checks)")


if __name__ == "__main__":
    main()
