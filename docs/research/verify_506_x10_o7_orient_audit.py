#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-orient-506.md.

Written from scratch for the independent audit `o7orientaudit-20261223`; it
shares no code with ``verify_506_x10_o7_orient.py`` (or with any other 506
verifier).  Standard library only; integers and ``fractions.Fraction`` only:
no floating point in any decision, no randomness, no substring tests.

It independently checks the concrete finite claims of the target note:

  [A] antipodal symmetry at even h with L = h/2 + 1: n_ab = n_ba at
      distance h/2, the ordered endpoint-pair multiset of x equals that of
      reverse(x), the noisy ordered endpoint marginal is symmetric, is the
      same for x and reverse(x), and equals the closed form
      (h*c^2 + c*dm*(cnt_a+cnt_b) + dm^2*n_ab)/h with c = 1/60,
      dm = 14/15; exhaustive at h = 4, 6 for the multiset and at h = 4 for
      the noisy marginal (h = 6 sampled); at h = 6, L = h/2 + 2 the
      symmetry fails for an explicit word.
  [B] in-class instances (h, L) = (6, 4), (8, 5): the L-window fibre of
      x = A^{h-2}CG is exactly its rotation class, x is primitive,
      reverse(x) is not a rotation, the endpoint marginals coincide while
      the full read laws differ (so Theorem 3 is an endpoint statement);
      at h = L every fibre is a rotation class.
  [C] ZC pair at L = 2, 3, 4: the exact tensor form of D = q_S - q_g, its
      invariance under read reversal, sum D = 0, zero mean for
      antisymmetrised features, symmetric endpoint marginals, and
      P_S = P_g + delta on the endpoints.
  [D] second-order interaction identity at L = 2, 3 for several x and
      kernels: E_x - E_rev = 2*sum q*q*f_a exactly; jointly
      reversal-invariant kernels (collision, Hamming histogram, reverse
      pair) are blind; an endpoint-based antisymmetric kernel has zero ZC
      mean difference.
  [E] the pinned collision second-moment gaps P2(S) - P2(g) at L = 2..5.
  [F] the Proposition 5 chain at L = 19362: P_g(C,C), p, a, z >= 102/100,
      n*p*(z-1)^2/(2z) >= 10^14 at n = 4m^4(m+3), n >= 128*L^5,
      L^5 >= 2287500 and 32*2^-100 = 2^-95.
  [G] Theorem 1(a) full-law equality on an exhaustive small sample space,
      and Theorem 1(b)'s exact mean identity for non-invariant features.
  [H] the audit counterexample to the unqualified W_r(g) sentence: at
      L = 2, g = ACG, r = 1 the W_1 counts determine the sample, so the
      endpoint statistic *is* a W_1(g)-projection.

Peak memory is a few tens of MB; the default run is well under a minute.
"""

import sys
from collections import Counter
from fractions import Fraction
from itertools import product

SYMBOLS = ("A", "C", "G", "T")
P_SAME = Fraction(19, 20)
P_DIFF = Fraction(1, 60)
SHIFT = P_SAME - P_DIFF  # 14/15, the coefficient of the indicator in K
CHANNEL = {(a, b): (P_SAME if a == b else P_DIFF) for a in SYMBOLS for b in SYMBOLS}

TOTAL = 0
BROKEN = []


def ok(condition, label):
    global TOTAL
    TOTAL += 1
    if not condition:
        BROKEN.append(label)


def all_words(length):
    return product(SYMBOLS, repeat=length)


def mirror(read):
    return tuple(reversed(read))


def cyclic_windows(word, width):
    """Multiset (Counter) of length-`width` cyclic windows of `word`."""
    span = len(word)
    return Counter(tuple(word[(start + step) % span] for step in range(width))
                   for start in range(span))


def window_signature(word, width):
    """Hashable sorted form of the cyclic window multiset."""
    return tuple(sorted(cyclic_windows(word, width).items()))


def read_distribution(word, width):
    """The noisy read law q_word on Sigma^width, exactly, with its total mass."""
    windows = cyclic_windows(word, width)
    span = len(word)
    dist = {}
    for read in all_words(width):
        weight = Fraction(0)
        for window, multiplicity in windows.items():
            term = Fraction(multiplicity, span)
            for position in range(width):
                term *= CHANNEL[(read[position], window[position])]
            weight += term
        dist[read] = weight
    return dist, sum(dist.values())


def endpoint_distribution(dist):
    """Marginal law of (read[0], read[-1]) under a read distribution."""
    marginal = Counter()
    for read, weight in dist.items():
        marginal[(read[0], read[-1])] += weight
    return marginal


def is_symmetric(marginal):
    return all(marginal[(u, v)] == marginal[(v, u)] for u in SYMBOLS for v in SYMBOLS)


def letter_counts(word):
    return Counter(word)


def antipodal_counts(word):
    half = len(word) // 2
    return Counter((word[index], word[(index + half) % len(word)])
                   for index in range(len(word)))


def rotations(word):
    return {word[start:] + word[:start] for start in range(len(word))}


def primitive(word):
    span = len(word)
    for period in range(1, span):
        if span % period == 0 and all(word[i] == word[i % period] for i in range(span)):
            return False
    return True


def zc_pair(width):
    truth = tuple("A" * (width + 5) + "C")
    candidate = tuple("A" * (width + 12) + "C" + "A" * (width - 2) + "C")
    return truth, candidate


def mean_of_pair_kernel(dist, kernel):
    """E[f(Y, Z)] for independent Y, Z with law `dist`."""
    reads = list(dist)
    return sum(dist[y] * dist[z] * kernel(y, z) for y in reads for z in reads)


def hamming(left, right):
    return sum(1 for a, b in zip(left, right) if a != b)


# ---------------------------------------------------------------------------
# [A] antipodal symmetry
# ---------------------------------------------------------------------------

def block_A():
    for span in (4, 6):
        half = span // 2
        width = half + 1
        for word in all_words(span):
            pairs = antipodal_counts(word)
            ok(all(pairs[(u, v)] == pairs[(v, u)] for u in SYMBOLS for v in SYMBOLS),
               "A pair symmetry h=%d %r" % (span, word))
            ok(pairs == antipodal_counts(mirror(word)),
               "A reversed endpoint multiset h=%d %r" % (span, word))
        step = 1 if span == 4 else 89
        for index, word in enumerate(all_words(span)):
            if index % step:
                continue
            dist, mass = read_distribution(word, width)
            ok(mass == 1, "A read law normalised h=%d %r" % (span, word))
            marginal = endpoint_distribution(dist)
            ok(is_symmetric(marginal),
               "A noisy marginal symmetric h=%d %r" % (span, word))
            reversed_marginal = endpoint_distribution(read_distribution(mirror(word), width)[0])
            ok(reversed_marginal == marginal,
               "A noisy marginal equal for x and rev x h=%d %r" % (span, word))
            counts = letter_counts(word)
            pairs = antipodal_counts(word)
            for u in SYMBOLS:
                for v in SYMBOLS:
                    closed = (Fraction(span) * P_DIFF * P_DIFF
                              + P_DIFF * SHIFT * (counts[u] + counts[v])
                              + SHIFT * SHIFT * pairs[(u, v)]) / span
                    ok(marginal[(u, v)] == closed,
                       "A closed form h=%d %r %s%s" % (span, word, u, v))
    # the symmetry is specific to the antipodal distance: at h = 6, L = 5
    # (distance 4) an explicit word has an asymmetric ordered marginal
    word = tuple("AAACCG")
    width = 5
    dist, _ = read_distribution(word, width)
    marginal = endpoint_distribution(dist)
    ok(any(marginal[(u, v)] != marginal[(v, u)] for u in SYMBOLS for v in SYMBOLS),
       "A sensitivity: L = h/2 + 2 breaks the marginal symmetry")


# ---------------------------------------------------------------------------
# [B] in-class instances
# ---------------------------------------------------------------------------

def block_B():
    for span, width in ((6, 4), (8, 5)):
        groups = {}
        for word in all_words(span):
            groups.setdefault(window_signature(word, width), []).append(word)
        target = tuple("A" * (span - 2) + "CG")
        fibre = groups[window_signature(target, width)]
        ok(len(fibre) == span, "B fibre size h=%d L=%d" % (span, width))
        ok(set(fibre) == rotations(target), "B fibre is the rotation class h=%d" % span)
        ok(primitive(target), "B primitive h=%d" % span)
        ok(mirror(target) not in rotations(target), "B reverse not a rotation h=%d" % span)
        law, _ = read_distribution(target, width)
        law_rev, _ = read_distribution(mirror(target), width)
        ok(endpoint_distribution(law) == endpoint_distribution(law_rev),
           "B endpoint marginal equal h=%d" % span)
        ok(law != law_rev, "B full read laws differ h=%d" % span)
    for width in (4, 5):
        groups = {}
        for word in all_words(width):
            groups.setdefault(window_signature(word, width), []).append(word)
        ok(all(set(fibre) == rotations(fibre[0]) for fibre in groups.values()),
           "B h = L fibres are rotation classes L=%d" % width)


# ---------------------------------------------------------------------------
# [C] ZC pair identities
# ---------------------------------------------------------------------------

def block_C():
    for width in (2, 3, 4):
        truth, candidate = zc_pair(width)
        span = len(truth)
        law_truth, mass_truth = read_distribution(truth, width)
        law_cand, mass_cand = read_distribution(candidate, width)
        ok(mass_truth == 1 and mass_cand == 1, "C read laws normalised L=%d" % width)
        diff = {read: law_truth[read] - law_cand[read] for read in law_truth}
        ok(sum(diff.values()) == 0, "C sum D = 0 L=%d" % width)
        ok(all(diff[read] == diff[mirror(read)] for read in diff),
           "C D reversal invariant L=%d" % width)
        scale = Fraction(98, 225 * span)
        for read in law_truth:
            middle = Fraction(1)
            for position in range(1, width - 1):
                middle *= CHANNEL[(read[position], "A")]
            left = (1 if read[0] == "C" else 0) - (1 if read[0] == "A" else 0)
            right = (1 if read[-1] == "A" else 0) - (1 if read[-1] == "C" else 0)
            ok(diff[read] == scale * middle * left * right,
               "C tensor form L=%d read=%r" % (width, read))
        raw_features = (
            lambda r: Fraction(1 if r[0] == "A" else 0),
            lambda r: Fraction(r.count("C")),
            lambda r: Fraction(1 if (r[0] == "G" and r[-1] == "T") else 0),
        )
        for feature in raw_features:
            odd = lambda r: feature(r) - feature(mirror(r))
            ok(all(odd(mirror(r)) == -odd(r) for r in diff),
               "C feature antisymmetric L=%d" % width)
            ok(sum(diff[r] * odd(r) for r in diff) == 0,
               "C antisymmetric mean zero L=%d" % width)
        marginal_cand = endpoint_distribution(law_cand)
        marginal_truth = endpoint_distribution(law_truth)
        ok(is_symmetric(marginal_cand), "C P_g symmetric L=%d" % width)
        ok(is_symmetric(marginal_truth), "C P_S symmetric L=%d" % width)
        for u in SYMBOLS:
            for v in SYMBOLS:
                delta = (scale * ((1 if u == "C" else 0) - (1 if u == "A" else 0))
                         * ((1 if v == "A" else 0) - (1 if v == "C" else 0)))
                ok(marginal_truth[(u, v)] == marginal_cand[(u, v)] + delta,
                   "C P_S = P_g + delta L=%d %s%s" % (width, u, v))
        ok(marginal_truth[("C", "C")] == marginal_cand[("C", "C")] - Fraction(98, 225 * span),
           "C P_S(C,C) gap L=%d" % width)


# ---------------------------------------------------------------------------
# [D] read-read interactions
# ---------------------------------------------------------------------------

def block_D():
    kernels = {
        "collision": lambda y, z: Fraction(1 if y == z else 0),
        "hamming1": lambda y, z: Fraction(1 if hamming(y, z) == 1 else 0),
        "reversepair": lambda y, z: Fraction(1 if y == mirror(z) else 0),
        "nonblind": lambda y, z: Fraction((1 if y[0] == "A" else 0)
                                         * (1 if z[-1] == "G" else 0)),
    }
    for width in (2, 3):
        for text in ("ACAG", "AACC", "GATTAC"):
            word = tuple(text)
            if len(word) < width:
                continue
            law, _ = read_distribution(word, width)
            law_rev, _ = read_distribution(mirror(word), width)
            for name, kernel in kernels.items():
                symmetric = lambda y, z: (kernel(y, z) + kernel(z, y)) / 2
                odd = lambda y, z: (kernel(y, z) - kernel(mirror(y), mirror(z))) / 2
                left = mean_of_pair_kernel(law, symmetric) - mean_of_pair_kernel(law_rev, symmetric)
                right = 2 * mean_of_pair_kernel(law, odd)
                ok(left == right, "D mean identity L=%d x=%s %s" % (width, text, name))
            for name in ("collision", "hamming1", "reversepair"):
                kernel = kernels[name]
                ok(mean_of_pair_kernel(law, kernel) == mean_of_pair_kernel(law_rev, kernel),
                   "D blind kernel L=%d x=%s %s" % (width, text, name))
    for width in (2, 3, 4):
        truth, candidate = zc_pair(width)
        law_truth, _ = read_distribution(truth, width)
        law_cand, _ = read_distribution(candidate, width)
        kernel = lambda y, z: (Fraction((1 if y[0] == "A" else 0) * (1 if z[-1] == "C" else 0))
                               - Fraction((1 if y[-1] == "A" else 0) * (1 if z[0] == "C" else 0)))
        if width <= 3:
            ok(all(kernel(mirror(y), mirror(z)) == -kernel(y, z)
                   for y in law_truth for z in law_truth),
               "D endpoint kernel antisymmetric L=%d" % width)
        ok(mean_of_pair_kernel(law_truth, kernel) == mean_of_pair_kernel(law_cand, kernel),
           "D ZC endpoint antisymmetric mean blind L=%d" % width)


# ---------------------------------------------------------------------------
# [E] collision second-moment gaps at ZC
# ---------------------------------------------------------------------------

def block_E():
    pins = {
        2: Fraction(-2401, 40500),
        3: Fraction(-39318776, 922640625),
        4: Fraction(-2682716533, 85429687500),
        5: Fraction(-61010816986, 2584248046875),
    }
    for width in sorted(pins):
        truth, candidate = zc_pair(width)
        law_truth, _ = read_distribution(truth, width)
        law_cand, _ = read_distribution(candidate, width)
        second_truth = sum(weight * weight for weight in law_truth.values())
        second_cand = sum(weight * weight for weight in law_cand.values())
        ok(second_truth - second_cand == pins[width], "E P2 gap pinned L=%d" % width)
        ok(second_truth < second_cand, "E P2(S) < P2(g) L=%d" % width)


# ---------------------------------------------------------------------------
# [F] Proposition 5 chain at L = 19362
# ---------------------------------------------------------------------------

def block_F():
    width = 19362
    span = width + 6
    length = 2 * width + 12
    cell = (Fraction(length - 3, length) * P_DIFF * P_DIFF
            + Fraction(2, length) * P_DIFF * P_SAME
            + Fraction(1, length) * P_SAME * P_SAME)
    ok(cell == Fraction(877, 2905200), "F P_g(C,C) exact")
    gap = Fraction(98, 225 * span)
    ok(cell - gap == Fraction(487, 1743120), "F p exact")
    ok(P_SAME * cell == Fraction(16663, 58104000), "F a exact")
    p = cell - gap
    a = P_SAME * cell
    ok(a > p, "F a > p")
    ok(p > 0, "F p > 0")
    z = a / p
    ok(z == Fraction(49989, 48700), "F z exact")
    ok(z >= Fraction(102, 100), "F z >= 102/100")
    n = 4 * length ** 4 * (length + 3)
    ok(n * p * (z - 1) ** 2 / (2 * z) >= 10 ** 14, "F exponent >= 10^14")
    ok(n >= 128 * width ** 5, "F n >= 128 L^5")
    ok(width ** 5 >= 2287500, "F L^5 >= 2287500")
    ok(32 * Fraction(1, 2 ** 100) == Fraction(1, 2 ** 95), "F 32*2^-100 = 2^-95")


# ---------------------------------------------------------------------------
# [G] Theorem 1(a) full-law equality and Theorem 1(b) mean identity
# ---------------------------------------------------------------------------

def block_G():
    # (a) exhaustive for n = 2 reads at L = 2 on x = AC and x' = CA
    width = 2
    word = tuple("AC")
    law, _ = read_distribution(word, width)
    law_rev, _ = read_distribution(mirror(word), width)
    invariant = lambda sample: tuple(sorted(min(r, mirror(r)) for r in sample))
    law_under_x = Counter()
    law_under_rev = Counter()
    for sample in product(all_words(width), repeat=2):
        weight = law[sample[0]] * law[sample[1]]
        law_under_x[invariant(sample)] += weight
        weight = law_rev[sample[0]] * law_rev[sample[1]]
        law_under_rev[invariant(sample)] += weight
    ok(law_under_x == law_under_rev, "G reversal-invariant law equal")
    # (b) exact mean identity for non-invariant features at L = 3, x = ACG
    width = 3
    word = tuple("ACG")
    law, _ = read_distribution(word, width)
    law_rev, _ = read_distribution(mirror(word), width)
    reads = 7
    features = (
        lambda r: Fraction(1 if r[0] == "A" else 0),
        lambda r: Fraction(r.count("G")),
        lambda r: Fraction(1 if r == tuple("ACG") else 0),
    )
    for feature in features:
        left = reads * (sum(law[r] * feature(r) for r in law)
                        - sum(law_rev[r] * feature(r) for r in law_rev))
        right = reads * sum(law[r] * (feature(r) - feature(mirror(r))) for r in law)
        ok(left == right, "G mean identity")


# ---------------------------------------------------------------------------
# [H] counterexample to the unqualified W_r(g) sentence
# ---------------------------------------------------------------------------

def block_H():
    width = 2
    candidate = tuple("ACG")
    support = set(cyclic_windows(candidate, width))
    ball = {word for word in all_words(width)
            if min(hamming(word, window) for window in support) <= 1}
    ok(len(ball) == 4 ** width - 1, "H W_1(g) has all but one word")
    ok(tuple("TT") not in ball, "H TT is the only excluded word")
    vectors = {}
    for read in all_words(width):
        vector = tuple(1 if read == word else 0 for word in sorted(ball))
        vectors[read] = vector
    ok(len(set(vectors.values())) == 4 ** width,
       "H W_1 count vectors separate every read")
    # hence the TT count is n minus the others and every statistic is a
    # W_1(g)-projection, including the endpoint statistic (here the read)
    ok(sum(vectors[tuple("TT")]) == 0, "H TT has the zero count vector")


def main(argv):
    del argv
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_H()
    if BROKEN:
        print("FAIL (x10-o7-orient-506 audit):")
        for label in BROKEN[:20]:
            print("  " + label)
        return 1
    print("OK (x10-o7-orient-506 audit, %d checks)" % TOTAL)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
