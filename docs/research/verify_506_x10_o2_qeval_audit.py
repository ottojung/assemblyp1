#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o2-qeval-506.md (#506, O2, eps=1/20).

Written for the audit of the O2 evaluator/separation boundary note.  It shares
no code with docs/research/verify_506_x10_o2_qeval.py: the audited pair's
``V_BLOCK`` is mathematical data and is necessarily the same string (it is the
one recorded in docs/research/r2-mass-506.md Theorem 4.2), and every other
construction below is written independently.

Standard library only; every decision uses integers or ``Fraction``s; there is
no floating point in any assertion and no randomness beyond fixed-seed words.

What is checked, independently (exact arithmetic throughout):

  A  the homopolymer closed form against the definition, exhaustively on
     fresh (L,h) instances and at one L = 60 instance;
  B  the channel algebra (kernel eigenvalues) and Theorem 2.2 as stated:
     the "in particular |g| = |S|" clause is FALSE in general (exact
     counterexample ACA / ACAACA at L = 2 with equal read laws and
     proportional spectra), while the C_506 injectivity conclusion holds on
     a finite range (every proportional-spectrum class among primitive
     singleton-fibre words has a single length);
  C  letter relabelling of the homopolymer form;
  D  the periodic-with-defects evaluator identity and the exact defect
     multiplicity sum_x |D(x)| = tL, on p = 1 and p = 2 bases;
  E  the shift-ratio identity and the exact non-unit middle count h c(Y);
     the endpoint factor is a separate non-unit factor (so "exactly
     h c(Y) non-trivial multiplications" is about the middle only);
  F  the exact trie/profile cost at the audited pair, computed by an actual
     prefix-tree construction (not by the sort/LCP formula): 319746 nodes,
     depth profile, max LCP 398, h(L+1) = 481200;
  G  the A-family TV/chi-square formulas against exhaustive enumeration at
     small L (position law by convolution, not the multinomial form), and
     at L = 400 the exact displayed quantities E|U|, TV, M and the uniform
     constant; the packet verifier's L = 400 chi-square divides by h1*h2
     instead of h1*h2^2 (its own small-L check uses h1*h2^2), so the correct
     chi2 is 4.8155...e-7 and the correct pinned C is 4538.85..., not 9.44;
     the printed decimal of v is 53.1836..., not the note's 53.1837...;
  H  mutations of the note's formulas are caught (wrong h, wrong
     multiplicity, wrong defect letter);
  I  black-box mutations of the packet verifier are caught (its pinned
     check count and two pinned finite values).

The total number of checks is pinned at the end.
"""

import random
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, gcd
from pathlib import Path

sys.set_int_max_str_digits(100000)

COUNT = 0


def expect(condition, label):
    global COUNT
    COUNT += 1
    if not condition:
        raise AssertionError(label)


ALPH = "ACGT"
MATCH = Fraction(19, 20)
MISS = Fraction(1, 60)

# The audited pair's block (r2-mass-506.md Theorem 4.2; data, 398 letters).
V_BLOCK = (
    "GCTTATTAGCAGGTACAGATTCGCGTACATAGGCTTTGAGCGGACCCGTTGGGCCTTAGGGCTAGCTAACACGC"
    "GGACTCTCGACATCGTCTCAGGTGTAGTGCCGTTCCGTGTTTGTACACGTGAGGTTGCGCTGGGGCTAGAGCTA"
    "TGTCTCCATGTGACCACGTAGCTGGTGTGATTTTCGCAGAGGAACTACAGCTTGCAGAGGGTTCGCGCCCAACT"
    "TCGCGAGGGTTCCCTTAAGTGACCGATCACGCGCTAACTCGTGTTGGTGCGTCCTCAATTGCACCCCTGATACC"
    "GTTAGACATAAATCACCTCCAGCTTTACGTGAAGACGTCTACGATAATGGGCAAGACTCACAGTCTTGCACAC"
    "GATGGGGCTCCGAAATAGCTCAAAGTTAC"
)


def kern(a, b):
    return MATCH if a == b else MISS


def cyclic_windows(word, k):
    h = len(word)
    return ["".join(word[(s + i) % h] for i in range(k)) for s in range(h)]


def window_product(window, read):
    value = Fraction(1)
    for a, b in zip(window, read):
        value *= kern(a, b)
    return value


def q_from_definition(genome, read):
    h = len(genome)
    return sum((window_product(w, read) for w in cyclic_windows(genome, len(read))), Fraction(0)) / h


def q_homopolymer(h, L, read):
    n_a = read.count("A")
    tail = Fraction(n_a, 57) + 57 * read.count("C") + read.count("G") + read.count("T")
    return MATCH ** n_a * MISS ** (L - n_a) * (Fraction(h - L) + tail) / h


def q_relabelled(h, L, x, z, read):
    n_x = read.count(x)
    n_z = read.count(z)
    tail = Fraction(n_x, 57) + 57 * n_z + (L - n_x - n_z)
    return MATCH ** n_x * MISS ** (L - n_x) * (Fraction(h - L) + tail) / h


def primitive(word):
    h = len(word)
    return all(word != word[:p] * (h // p) for p in range(1, h) if h % p == 0)


def spectrum_counts(word, L):
    return Counter(cyclic_windows(word, L))


def normalised(counts, keys):
    values = [counts[k] for k in keys]
    g = 0
    for value in values:
        g = gcd(g, value)
    return tuple(v // g for v in values)


def all_reads(L):
    return ["".join(t) for t in product(ALPH, repeat=L)]


# ------------------------------------------------------------------ A
def block_a():
    for (L, h) in [(2, 4), (3, 4), (4, 7), (5, 7), (2, 5)]:
        g = "A" * (h - 1) + "C"
        bad = [y for y in all_reads(L) if q_from_definition(g, y) != q_homopolymer(h, L, y)]
        expect(not bad, "A closed form mismatch at L=%d h=%d: %r" % (L, h, bad[:1]))
    L, h = 60, 75
    g = "A" * (h - 1) + "C"
    read = "".join(random.Random(12345).choices(ALPH, k=L))
    expect(q_from_definition(g, read) == q_homopolymer(h, L, read), "A closed form at L=60")


# ------------------------------------------------------------------ B
def block_b():
    expect(MATCH + 3 * MISS == 1, "kernel eigenvalue on constants")
    expect(MATCH - MISS == Fraction(14, 15), "kernel eigenvalue on the sum-zero space")

    # Theorem 2.2(3): the "in particular |g| = |S|" clause is false in general.
    L = 2
    short, long = "ACA", "ACAACA"
    expect(len(short) != len(long), "counterexample lengths")
    cs, cl = spectrum_counts(short, L), spectrum_counts(long, L)
    expect(cl == Counter({k: 2 * v for k, v in cs.items()}), "counterexample spectra are proportional, not equal")
    expect(all(q_from_definition(short, y) == q_from_definition(long, y) for y in all_reads(L)),
           "counterexample read laws must agree")

    # Theorem 2.2(4) on a finite range: no proportional-spectrum class of
    # primitive singleton-fibre words has two different lengths.
    for L in (2, 3):
        keys = sorted("".join(t) for t in product(ALPH, repeat=L))
        for h in range(L, 8 if L == 2 else 7):
            words = ["".join(t) for t in product(ALPH, repeat=h)]
            groups = {}
            for w in words:
                groups.setdefault(tuple(sorted(spectrum_counts(w, L).items())), []).append(w)
            good = [w for w in words
                    if primitive(w)
                    and set(groups[tuple(sorted(spectrum_counts(w, L).items()))])
                    == {w[i:] + w[:i] for i in range(h)}]
            expect(bool(good), "C_506-like range is nonempty at L=%d h=%d" % (L, h))
            by_class = {}
            for w in good:
                by_class.setdefault(normalised(spectrum_counts(w, L), keys), set()).add(w)
            expect(all(len({len(w) for w in ws}) == 1 for ws in by_class.values()),
                   "cross-length proportional class among C_506-like words at L=%d h=%d" % (L, h))
            # non-vacuity: the ACA / ACAACA class does span two lengths overall.
            if L == 2 and h == 6:
                expect(normalised(spectrum_counts(long, L), keys)
                       == normalised(spectrum_counts(short, L), keys),
                       "non-vacuity of the proportional class")


# ------------------------------------------------------------------ C
def block_c():
    for (L, h, x, z) in [(3, 4, "G", "T"), (2, 5, "C", "A")]:
        g = x * (h - 1) + z
        bad = [y for y in all_reads(L) if q_from_definition(g, y) != q_relabelled(h, L, x, z, y)]
        expect(not bad, "relabelling mismatch at L=%d x=%s z=%s: %r" % (L, x, z, bad[:1]))


# ------------------------------------------------------------------ D
def grouped_defect_value(base, g, read):
    h, L, p = len(g), len(read), len(base)
    phi = []
    for r in range(p):
        value = Fraction(1)
        for i in range(L):
            value *= kern(base[(r + i) % p], read[i])
        phi.append(value)
    defects = [d for d in range(h) if g[d] != base[d % p]]
    total = Fraction(0)
    ops = 0
    for x in range(h):
        active = [d for d in defects if (d - x) % h < L]
        ops += len(active)
        value = Fraction(1)
        for d in active:
            pos = (d - x) % h
            value *= kern(g[d], read[pos]) / kern(base[d % p], read[pos])
        total += phi[x % p] * value
    return total / h, ops


def block_d():
    # Valid instances: the period divides h (the hypothesis used silently by
    # the proof, (x+i) mod h == (x+i) mod p).
    instances = [
        ("A", "AACAAGA", 4),
        ("A", "AACAAAGA", 4),
        ("A", "AACAAGGA", 5),
        ("AC", "ACACACAC", 4),
        ("ACG", "ACGTCGAAG", 3),
    ]
    for (base, g, L) in instances:
        h = len(g)
        expect(h % len(base) == 0, "valid instance has p | h")
        t = sum(1 for d in range(h) if g[d] != base[d % len(base)])
        bad = []
        op_values = set()
        for y in all_reads(L):
            value, ops = grouped_defect_value(base, g, y)
            op_values.add(ops)
            if value != q_from_definition(g, y):
                bad.append(y)
        expect(not bad, "defect evaluator mismatch at %s: %r" % (g, bad[:1]))
        expect(op_values == {t * L}, "defect multiplicity sum is not tL at %s: %r" % (g, op_values))
    # Witness: with p not dividing h the proof's base identity fails, so the
    # stated theorem needs the hypothesis p | h.  (The tL count is unaffected.)
    base, h, L = "AC", 9, 4
    g = [base[d % 2] for d in range(h)]
    for d, ch in ((1, "G"), (4, "T"), (7, "A")):
        g[d] = ch
    g = "".join(g)
    t = sum(1 for d in range(h) if g[d] != base[d % len(base)])
    bad = [y for y in all_reads(L) if grouped_defect_value(base, g, y)[0] != q_from_definition(g, y)]
    expect(bool(bad), "p not dividing h: the base identity must fail")
    expect({grouped_defect_value(base, g, y)[1] for y in all_reads(L)} == {t * L},
           "p not dividing h: the tL count still holds")


# ------------------------------------------------------------------ E
def block_e():
    L, h = 12, 17
    g = "".join(random.Random(7).choices(ALPH, k=h))
    windows = cyclic_windows(g, L)
    reads = ["A" * L, "ACGTACGTACGT", "".join(random.Random(99).choices(ALPH, k=L)), windows[3]]
    for y in reads:
        c = sum(1 for j in range(1, L) if y[j - 1] != y[j])
        nonunit = 0
        ok = True
        for x in range(h):
            lhs = window_product(windows[(x + 1) % h], y) / window_product(windows[x], y)
            rhs = kern(g[(x + L) % h], y[L - 1]) / kern(g[x], y[0])
            for j in range(1, L):
                rhs *= kern(g[(x + j) % h], y[j - 1]) / kern(g[(x + j) % h], y[j])
                if y[j - 1] != y[j]:
                    nonunit += 1
            ok = ok and lhs == rhs
        expect(ok, "shift ratio identity fails")
        expect(nonunit == h * c, "non-unit middle count is not h c(Y)")
    # The endpoint factor is separate: with a constant read c(Y) = 0 but the
    # endpoint ratio K(g_{x+L},a)/K(g_x,a) is non-unit whenever exactly one of
    # the two letters is a.
    constant = "A" * L
    endpoint_nonunit = sum(1 for x in range(h)
                           if kern(g[(x + L) % h], "A") / kern(g[x], "A") != 1)
    expect(endpoint_nonunit > 0, "endpoint non-unit witness")
    expect(sum(1 for j in range(1, L) if constant[j - 1] != constant[j]) == 0,
           "constant read has c = 0")


# ------------------------------------------------------------------ F
def block_f():
    L = 400
    S = V_BLOCK + "AC" + V_BLOCK + "GT" + V_BLOCK + "CA"
    h = len(S)
    expect(h == 1200, "pair length")
    expect(len(V_BLOCK) == 398, "block length")
    windows = cyclic_windows(S, L)
    expect(len(set(windows)) == h, "all L-windows distinct at the pair")

    root = {}
    depth_count = Counter({0: 1})
    nodes = 1
    for w in windows:
        node = root
        depth = 0
        for ch in w:
            depth += 1
            nxt = node.get(ch)
            if nxt is None:
                nxt = {}
                node[ch] = nxt
                nodes += 1
                depth_count[depth] += 1
            node = nxt
    expect(nodes == 319746, "independent trie node count")
    expect(sum(depth_count[d] for d in range(L + 1)) == nodes, "depth profile sums to the trie")
    expect([depth_count[d] for d in range(1, 5)] == [4, 16, 64, 204], "small-depth profile")
    expect(depth_count[L] == h, "depth L is the full window set")
    expect(h * (L + 1) == 481200, "pinned h(L+1)")

    ordered = sorted(windows)
    lcps = []
    for a, b in zip(ordered, ordered[1:]):
        k = 0
        while k < L and a[k] == b[k]:
            k += 1
        lcps.append(k)
    expect(max(lcps) == 398, "pinned max LCP")
    expect(1 + h * L - sum(lcps) == nodes, "sort/LCP identity agrees with the trie")


# ------------------------------------------------------------------ G
def position_law(L):
    dist = {0: Fraction(1)}
    for _ in range(L):
        nxt = {}
        for u, weight in dist.items():
            for du, p in ((-1, Fraction(19, 20)), (57, Fraction(1, 60)), (0, Fraction(2, 60))):
                nxt[u + du] = nxt.get(u + du, Fraction(0)) + weight * p
        dist = nxt
    return dist


def block_g():
    for (L, h1, h2) in [(3, 4, 5), (4, 6, 8), (2, 3, 5)]:
        reads = all_reads(L)
        q1 = {y: q_homopolymer(h1, L, y) for y in reads}
        q2 = {y: q_homopolymer(h2, L, y) for y in reads}
        tv = sum(abs(q1[y] - q2[y]) for y in reads) / 2
        chi = sum(q1[y] * (q2[y] / q1[y] - 1) ** 2 for y in reads)
        dist = position_law(L)
        eabs = sum(w * abs(u) for u, w in dist.items())
        echi = sum(w * Fraction(56 * u, 57) ** 2 / (h1 + Fraction(56 * u, 57)) for u, w in dist.items())
        expect(tv == Fraction(abs(h2 - h1), 2 * h1 * h2) * Fraction(56, 57) * eabs,
               "TV formula at L=%d" % L)
        expect(chi == Fraction(h2 - h1) ** 2 / (h1 * h2 * h2) * echi, "chi2 formula at L=%d" % L)

    L, h1, h2 = 400, 480, 481
    fact = factorial(L)
    weights = {}
    for a in range(L + 1):
        for c in range(L + 1 - a):
            u = 57 * c - a
            w = fact // (factorial(a) * factorial(c) * factorial(L - a - c)) * 57 ** a * 2 ** (L - a - c)
            weights[u] = weights.get(u, 0) + w
    den = 60 ** L
    expect(sum(weights.values()) == den, "U weights sum to the denominator")
    expect(sum(w * u for u, w in weights.items()) == 0, "E U = 0 exactly")
    v = Fraction(863968, 16245)
    eu2 = sum(w * u * u for u, w in weights.items())
    expect(Fraction(eu2, den) * Fraction(3136, 3249) == v * L, "E delta^2 = v L exactly")
    eabs = sum((Fraction(w, den) * abs(u) for u, w in weights.items()), Fraction(0))
    expect(eabs.numerator * 10 ** 4 // eabs.denominator == 1189618, "E|U| digits 118.9618...")
    tv = Fraction(1, 2 * h1 * h2) * Fraction(56, 57) * eabs
    expect(tv.numerator * 10 ** 9 // tv.denominator == 253107, "TV digits 2.53107e-4")
    # E[(56u/57)^2/(h1 + 56u/57)] = (1/den) sum_u W(u) (56u)^2/(57(57 h1 + 56u)),
    # accumulated with small denominators (the naive per-term Fraction is slow).
    echi = sum((Fraction(w * (56 * u) ** 2, 57 * (57 * h1 + 56 * u))
                for u, w in weights.items()), Fraction(0)) / den
    expect(echi >= v * L / (h1 + 56 * L), "E delta^2/(h+delta) >= vL/(h+56L)")
    chi2 = echi / (h1 * h2 * h2)  # (h2-h1)^2 = 1
    expect(chi2.numerator * 10 ** 9 // chi2.denominator == 481, "corrected chi2 digits 4.8155...e-7")
    chi2_recorded = echi / (h1 * h2)
    expect(chi2_recorded == h2 * chi2, "the packet's L=400 chi2 is h' times the exact value")
    M = max(abs(Fraction(56 * u, 57)) / (h2 * (h1 + Fraction(56 * u, 57))) for u in weights)
    expect(M.numerator * 10 ** 8 // M.denominator == 938904, "M digits 0.00938904")
    expect(M <= Fraction(56 * L, h1 - L), "M <= 56L/(h-L)")
    expect(v.numerator * 10 ** 4 // v.denominator == 531836, "v is 53.1836..., not 53.1837...")

    ln2 = Fraction(6931471805599453, 10 ** 16)  # upper bound on ln 2
    Nlb = Fraction(1, 52500) * h2 ** 4 * 3 / L
    c_ratio = 3 * ln2 / (chi2 / (4 * (2 + M))) / Nlb
    expect(c_ratio.numerator * 100 // c_ratio.denominator == 453885, "corrected C digits 4538.85...")
    c_recorded = 3 * ln2 / (chi2_recorded / (4 * (2 + M))) / Nlb
    expect(c_recorded.numerator * 100 // c_recorded.denominator == 943, "the note's C is 9.43...")
    big = ln2 * 4 * (2 + 280) * (1 + 56 * Fraction(5, 6)) / (v * Fraction(1, 52500))
    expect(Fraction(3) * big < Fraction(123, 100) * 10 ** 8, "uniform constant with u/t <= 3")
    expect(Fraction(10, 3) * big < Fraction(123, 100) * 10 ** 8, "uniform constant with the verifier's u/t")


# ------------------------------------------------------------------ H
def block_h():
    L, h = 4, 6
    g = "A" * (h - 1) + "C"
    reads = all_reads(L)
    expect(any(q_homopolymer(h + 1, L, y) != q_from_definition(g, y) for y in reads),
           "wrong h must change the value")
    wrong = lambda y: MATCH ** y.count("A") * MISS ** (L - y.count("A")) * (
        Fraction(h - L + 1) + Fraction(y.count("A"), 57) + 57 * y.count("C")
        + y.count("G") + y.count("T")) / h
    expect(any(wrong(y) != q_from_definition(g, y) for y in reads),
           "wrong multiplicity must change the value")
    mutated = "AACAAAG"  # one defect letter changed from AACAAGA
    expect(any(grouped_defect_value("A", "AACAAGA", y)[0] != grouped_defect_value("A", mutated, y)[0]
               for y in reads), "defect mutation must change the value")


# ------------------------------------------------------------------ I
def block_i():
    script = Path(__file__).resolve().parent / "verify_506_x10_o2_qeval.py"
    source = script.read_text(encoding="utf-8")
    mutations = [
        ("PINNED = 387", "PINNED = 388"),
        ("trie == 319746", "trie == 319745"),
        ("D[0] == 1 and D[1] == 4", "D[0] == 1 and D[1] == 5"),
    ]
    tmp = Path(tempfile.mkdtemp(prefix="qeval-audit-", dir="/tmp/opencode" if Path("/tmp/opencode").is_dir() else None))
    for index, (old, new) in enumerate(mutations):
        expect(source.count(old) == 1, "mutation site present exactly once: %r" % old)
        path = tmp / ("mut_%d.py" % index)
        path.write_text(source.replace(old, new), encoding="utf-8")
        result = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=600)
        expect(result.returncode != 0, "packet verifier mutation not caught: %r" % old)


# ------------------------------------------------------------------ main
def main():
    block_a()
    block_b()
    block_c()
    block_d()
    block_e()
    block_f()
    block_g()
    block_h()
    block_i()
    PINNED = 101
    if COUNT != PINNED:
        raise AssertionError("pinned check count mismatch: %d != %d" % (COUNT, PINNED))
    print("OK: %d exact audit checks passed" % COUNT)


if __name__ == "__main__":
    main()
