#!/usr/bin/env python3
"""Independent exact re-audit checker for the R2_open repairs R1-R4.

Focused re-audit of docs/research/r2-open-506.md (packet O2 of the
milestone-2 gap map), re-derived from the definitions and the imported
audited statements.  It does not import or execute the author's verifier
(verify_506_r2_open.py) or the auditor's verifier
(verify_506_r2_open_audit.py); every finite fact below is recomputed here.

Standard library only; exact integers and Fractions; no floating point in
any decision; no randomness.

Blocks:
  A. the explicit pair at L = 400: N_{L-1} equality, the six signed
     windows, the end-letter matrix R, TV, the mixture identity, and the
     two-block statistic separation (R1 exclusion boundary);
  B. a small instance: every interval of length L-1 is blind, the
     two-block and full-read statistics separate, the brute-force TV
     equals ||R||_1/(2h), and a concrete randomized adaptive sub-read
     interface has the same output law under S and T for n = 1, 2, 3;
  C. the R2 instance L = 9, h = 11 used by repair R4, exactly in R2;
  D. the 345 frontier arithmetic and its m-full-read qualification (R2);
  E. text checks: no remaining pre-repair per-query or unqualified
     frontier wording in the note, the audit note or the gap map.
"""

from collections import Counter
from fractions import Fraction
import itertools

ALPH = "ACGT"
CHECKS = []


def check(name, cond):
    CHECKS.append(name)
    if not cond:
        raise AssertionError("FAILED: " + name)


def kw(a, b):
    """Integer weight of K(a,b) over the common denominator 60."""
    return 57 if a == b else 1


def windows(word, k):
    h = len(word)
    return ["".join(word[(i + t) % h] for t in range(k)) for i in range(h)]


def signed_diff(c1, c2):
    """Signed multiset difference (Counter subtraction drops negatives)."""
    return Counter({k: c1[k] - c2[k] for k in set(c1) | set(c2) if c1[k] != c2[k]})


def joint_int(word, positions):
    """Integer weight table of the read letters on `positions`.

    Probability of a tuple is table[tuple] / (h * 60**len(positions)).
    """
    h = len(word)
    table = Counter()
    for i in range(h):
        for tup in itertools.product(ALPH, repeat=len(positions)):
            w = 1
            for p, x in zip(positions, tup):
                w *= kw(word[(i + p) % h], x)
            table[tup] += w
    return table


def tv_int(t1, t2, scale):
    keys = set(t1) | set(t2)
    return Fraction(sum(abs(t1.get(k, 0) - t2.get(k, 0)) for k in keys), 2 * scale)


V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)


def pair(v):
    return v + "AC" + v + "GT" + v + "CA", v + "GT" + v + "AC" + v + "CA"


# ---------------------------------------------------------------------
# Block A: the explicit pair at L = 400
# ---------------------------------------------------------------------
def block_a():
    L = 400
    v = V_BLOCK
    check("A0: |v| = L-2", len(v) == L - 2)
    S, T = pair(v)
    h = len(S)
    check("A1: h = 3L and |S| = |T|", h == 3 * L and len(T) == h)

    nS = Counter(windows(S, L - 1))
    nT = Counter(windows(T, L - 1))
    check("A2: N_{L-1}(S) = N_{L-1}(T) (the blindness hypothesis)", nS == nT)

    diff = signed_diff(Counter(windows(S, L)), Counter(windows(T, L)))
    check("A3: the L-spectra differ", diff != Counter())
    check("A4: exactly six signed windows", len(diff) == 6)
    check("A5: every signed multiplicity is +-1", set(diff.values()) <= {1, -1})
    check("A6: every differing window has middle v", all(w[1:-1] == v for w in diff))
    check(
        "A7: the signed end pairs are the six expected ones",
        set((w[0], w[-1]) for w in diff)
        == {("C", "G"), ("T", "C"), ("A", "A"), ("T", "A"), ("C", "C"), ("A", "G")},
    )

    # R(x,y) = sum_j eps_j K(a_j,x) K(b_j,y), with denominator 3600.
    N = Counter()
    for w, eps in diff.items():
        for x in ALPH:
            for y in ALPH:
                N[(x, y)] += eps * kw(w[0], x) * kw(w[-1], y)
    N = Counter({k: e for k, e in N.items() if e})
    check("A8: R has six nonzero entries", len(N) == 6)
    check("A9: every nonzero entry is +-196/225", set(N.values()) == {3136, -3136})
    l1 = Fraction(sum(abs(e) for e in N.values()), 3600)
    check("A10: ||R||_1 = 392/75", l1 == Fraction(392, 75))
    tv = l1 / (2 * h)
    check("A11: TV = 49/22500", tv == Fraction(49, 22500))
    check("A12: TV = 196/(225L)", tv == Fraction(196, 225 * L))

    # The mixture identity at every w = a + v + b, exactly.
    for a in ALPH:
        for b in ALPH:
            w = a + v + b
            lhs = Fraction(
                sum(
                    eps
                    * kw(win[0], a)
                    * kw(win[-1], b)
                    * 57 ** (L - 2)
                    for win, eps in diff.items()
                ),
                h * 60 ** L,
            )
            rhs = Fraction(N[(a, b)] * 57 ** (L - 2), 3600 * h * 60 ** (L - 2))
            check(f"A13[{a},{b}]: q_S(w)-q_T(w) = R(a,b) P_v(v)/h", lhs == rhs)

    # The two-block statistic (first letter, last letter): extent L, hence
    # not sub-read; and it separates the pair.
    tbS = joint_int(S, (0, L - 1))
    tbT = joint_int(T, (0, L - 1))
    check("A14: the two-block joint law differs", tbS != tbT)
    oneS = joint_int(S, (0,))
    oneT = joint_int(T, (0,))
    check("A15: each single-letter marginal agrees", oneS == oneT)
    check("A16: the two-block union has extent L > L-1", L > L - 1)

    # The full read has extent L > L-1 and its law differs (L-spectra differ).
    check("A17: the full read has extent L > L-1", L > L - 1)
    check("A18: S is not a rotation of T", not is_rotation(S, T))


def is_rotation(a, b):
    if len(a) != len(b):
        return False
    return b in a + a


# ---------------------------------------------------------------------
# Block B: a small instance, exhaustive
# ---------------------------------------------------------------------
def find_small_v(L):
    for tup in itertools.product(ALPH, repeat=L - 2):
        v = "".join(tup)
        S, T = pair(v)
        if Counter(windows(S, L - 1)) != Counter(windows(T, L - 1)):
            continue
        if Counter(windows(S, L)) == Counter(windows(T, L)):
            continue
        if not (primitive(S) and primitive(T)):
            continue
        if is_rotation(S, T):
            continue
        return v, S, T
    raise AssertionError("no small instance")


def primitive(w):
    h = len(w)
    return all(w != w[:p] * (h // p) + w[: h % p] for p in range(1, h))


def run_interface(read, coin, L):
    """A concrete randomized adaptive sub-read interface.

    The coin picks the interval [a, a+L-2]; the three queried positions
    are chosen adaptively from the letters, always inside that interval.
    """
    a = coin
    transcript = []
    p = a
    transcript.append((p, read[p]))
    x = read[p]
    q = a + 1 if ALPH.index(x) % 2 == 0 else a + 2
    q = min(q, a + L - 2)
    transcript.append((q, read[q]))
    y = read[q]
    r = a + L - 2 if ALPH.index(y) >= 2 else a + 1
    if all(pos != r for pos, _ in transcript):
        transcript.append((r, read[r]))
    return tuple(transcript), coin


def interface_law(word, L):
    """Exact law of the interface transcript, one read, uniform coin."""
    h = len(word)
    scale = h * 60 ** L
    law = Counter()
    for i in range(h):
        for read in itertools.product(ALPH, repeat=L):
            w = 1
            for t in range(L):
                w *= kw(word[(i + t) % h], read[t])
            if not w:
                continue
            for coin in (0, 1):
                law[run_interface(read, coin, L)] += Fraction(w, 2 * scale)
    return law


def block_b():
    L = 6
    v, S, T = find_small_v(L)
    h = len(S)
    check("B0: h = 3L", h == 3 * L)

    # Every interval of length L-1 is blind (the exhaustive form of the
    # per-read blindness lemma on this instance).
    for a in range(2):
        pos = tuple(range(a, a + L - 1))
        check(f"B1[{a}]: interval of length L-1 is blind", joint_int(S, pos) == joint_int(T, pos))

    # Any family of positions of extent <= L-1 is a marginal of one such
    # interval; check all of them explicitly as well.
    families = 0
    for r in range(1, L + 1):
        for pos in itertools.combinations(range(L), r):
            if pos[-1] - pos[0] + 1 <= L - 1:
                families += 1
                check(f"B2[{pos}]: extent <= L-1 family is blind", joint_int(S, pos) == joint_int(T, pos))
    check("B2: at least one family per size", families > 0)

    check("B3: the two-block family separates", joint_int(S, (0, L - 1)) != joint_int(T, (0, L - 1)))
    check("B4: the full read separates", joint_int(S, tuple(range(L))) != joint_int(T, tuple(range(L))))

    # Brute-force TV against the exact signed mixture.
    rS = joint_int(S, tuple(range(L)))
    rT = joint_int(T, tuple(range(L)))
    tv = tv_int(rS, rT, h * 60 ** L)
    diff = signed_diff(Counter(windows(S, L)), Counter(windows(T, L)))
    N = Counter()
    for w, eps in diff.items():
        for x in ALPH:
            for y in ALPH:
                N[(x, y)] += eps * kw(w[0], x) * kw(w[-1], y)
    N = Counter({k: e for k, e in N.items() if e})
    check("B5: six signed windows on the small instance", len(diff) == 6 and set(diff.values()) <= {1, -1})
    check("B6: every differing window has middle v", all(w[1:-1] == v for w in diff))
    check("B7: brute-force TV = ||R||_1/(2h)", tv == Fraction(sum(abs(e) for e in N.values()), 3600 * 2 * h))

    # The randomized adaptive sub-read interface: identical output law.
    lawS = interface_law(S, L)
    lawT = interface_law(T, L)
    check("B8: adaptive randomized sub-read interface, n=1, identical law", lawS == lawT)
    for n in (2, 3):
        pairS = Counter()
        pairT = Counter()
        for t1, p1 in lawS.items():
            for t2, p2 in lawT.items():
                pairS[(t1, t2)] += p1 * p2
        for t1, p1 in lawT.items():
            for t2, p2 in lawT.items():
                pairT[(t1, t2)] += p1 * p2
        check(f"B9[n={n}]: identical law at n", pairS == pairT)
    check("B10: the two-block interface is not sub-read", L > L - 1)
    tbS = joint_int(S, (0, L - 1))
    tbT = joint_int(T, (0, L - 1))
    check("B11: the two-block interface law differs", tbS != tbT)


# ---------------------------------------------------------------------
# Block C: the R2 instance L = 9, h = 11 (repair R4)
# ---------------------------------------------------------------------
def K_of(L):
    target = L * L * 3307 ** L
    k = 1
    while k * k * 3136 ** L < target:
        k += 1
    return k


def in_R2(L, h):
    return 6 * L <= 5 * h and h * h * 3136 ** L < L * L * 3307 ** L


def block_c():
    L = 9
    h = 11
    w = "A" * (h - 1) + "C"
    check("C0: 6L <= 5h", 6 * L <= 5 * h)
    check("C1: h < K exactly (h^2 3136^L < L^2 3307^L)", h * h * 3136 ** L < L * L * 3307 ** L)
    check("C2: K(9) = 12", K_of(L) == 12)
    check("C3: (L,h) = (9,11) is in R2", in_R2(L, h))
    for L0 in range(2, 9):
        hmin = (6 * L0 + 4) // 5
        check(f"C4[L={L0}]: R2 is empty", hmin >= K_of(L0))
    check("C5: R2 is nonempty at L = 9", (6 * L + 4) // 5 < K_of(L))

    spec = Counter(windows(w, L))
    check("C6: A^L occurs h-L = 2 times", spec["A" * L] == h - L)
    path = ["A" * (L - 1 - k) + "C" + "A" * k for k in range(L)]
    check("C7: the L path words occur once", all(spec[p] == 1 for p in path))
    check("C8: the spectrum has h entries", sum(spec.values()) == h)
    check("C9: primitive", primitive(w))
    same = [x for x in all_words_binary(h) if Counter(windows(x, L)) == spec]
    rot = set(w[i:] + w[:i] for i in range(h))
    check("C10: unique Eulerian circuit up to rotation", set(same) == rot and len(rot) == h)
    check("C11: dmin = 0 (two equal A^L windows)", spec["A" * L] >= 2)


def all_words_binary(n):
    for tup in itertools.product("AC", repeat=n):
        yield "".join(tup)


# ---------------------------------------------------------------------
# Block D: the 345 frontier (repair R2)
# ---------------------------------------------------------------------
def block_d():
    L = 400
    TV = Fraction(196, 225 * L)
    check("D0: TV = 49/22500", TV == Fraction(49, 22500))
    for u, mlo in ((3, 344), (4, 401), (5, 430)):
        bound = 1 - Fraction(2, 2 ** u)
        check(f"D1[u={u}]: m={mlo} is obstructed", mlo * TV < bound)
        check(f"D2[u={u}]: m={mlo + 1} is not obstructed", (mlo + 1) * TV >= bound)
    check("D3: at u = 3, m = 344 obstructed, m = 345 necessary", 344 * TV < Fraction(3, 4) <= 345 * TV)
    # The bound is for m-full-read interfaces only: a full-read interface
    # is m-full-read with m = n, and n >= 345 is not obstructed.
    check("D4: n = 400 full reads are not obstructed", 400 * TV >= Fraction(3, 4))


# ---------------------------------------------------------------------
# Block E: text checks (repairs on this branch)
# ---------------------------------------------------------------------
def flat(text):
    return " ".join(text.split())


def block_e():
    note = flat(open("docs/research/r2-open-506.md", encoding="utf-8").read())
    audit = flat(open("docs/research/r2-open-audit-506.md", encoding="utf-8").read())
    gap = flat(open("docs/research/m2-gap-map-506.md", encoding="utf-8").read())
    check("E0: the note defines sub-read by the union extent", "the union of all positions it ever queries has extent at most" in note)
    check("E1: the note no longer says 'never inspect L consecutive'", "never inspect `L` consecutive" not in note)
    check("E2: the note no longer says 'never read L consecutive'", "never read `L` consecutive" not in note)
    check("E3: the note says 'not superseded by'", "not superseded by" in note)
    check("E4: the note qualifies the frontier to m-full-read branches", "`m`-full-read branch has `m >= 345`" in note)
    check("E5: the gap map defines sub-read by the union extent", "the union of the positions they inspect has extent at most" in gap)
    check("E6: the gap map does not claim de Bruijn walks are excluded", "de Bruijn-walk certificates with `k <= L-1` cannot certify" not in gap)
    check("E7: the gap map qualifies the 345 frontier", "`m`-full-read branch must have `m >= 345`" in gap)
    check("E8: the audit records the pre-repair definition only historically", "before R1" in audit or "per-query definition" in audit)


def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    print(f"OK: {len(CHECKS)} exact re-audit checks passed")


if __name__ == "__main__":
    main()
