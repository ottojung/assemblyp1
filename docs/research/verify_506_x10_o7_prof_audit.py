#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o7-prof-506.md (#506, M2, O7).

Written from scratch for the audit
[x10-o7-prof-506-review.md](x10-o7-prof-506-review.md).  No code is shared with
the audited verifier verify_506_x10_o7_prof.py or with any other 506
verifier: the necklace generator (Duval roots repeated to length h), the
order-3 refinement (bit-parallel pattern counts folded into a 64-bit
fingerprint, exact profile verification afterwards), the square-root
brackets and the note parser below are independent implementations.

Standard library only; integers and fractions.Fraction only; no randomness;
no floating point in any decision.

Blocks:
  [1] channel and read law
  [2] clean/noisy total variation and the Prof-1 bounds
  [3] Hellinger/product chain and the L = 32 certificate
  [4] span boundary (Prof-3)
  [5] order-2 family (the A-boundary block twins)
  [6] order-4 census over binary necklaces (h <= 20; --long adds 21, 22)
  [7] exact parsing of the note's pinned values
  [8] scope, labels and the gap-map entry
  [9] mutations, including statement-level ones
"""

import argparse
import itertools
import math
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

CHECKS = 0
FAILURES = []
SECTION = ["?"]


def require(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        FAILURES.append("[%s] %s" % (SECTION[0], label))
    return bool(condition)


def begin(name):
    SECTION[0] = name


def report(name, start):
    print("%-3s %-58s %6d checks" % (name, "", CHECKS - start), flush=True)


LETTERS = "ACGT"
HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o7-prof-506.md"
GAPMAP = HERE / "m2-gap-map-506.md"


# ---------------------------------------------------------------------------
# basic objects
# ---------------------------------------------------------------------------

def channel():
    return {a: {b: (Fraction(19, 20) if a == b else Fraction(1, 60))
                for b in LETTERS} for a in LETTERS}


def inverse_channel():
    """K^{-1} = (15/14) I - (1/56) J, derived from K = (14/15) I + (1/60) J."""
    return {a: {b: (Fraction(15, 14) - Fraction(1, 56) if a == b
                 else -Fraction(1, 56)) for b in LETTERS} for a in LETTERS}


def compose_inverse(K, M):
    for a in LETTERS:
        for b in LETTERS:
            require(sum(K[a][c] * M[c][b] for c in LETTERS)
                    == (1 if a == b else 0), "K M = I at %s,%s" % (a, b))


def inverse_column_sums(M):
    for b in LETTERS:
        require(sum(abs(M[a][b]) for a in LETTERS) == Fraction(31, 28),
                "column l1 norm of M at %s is 31/28" % b)


def emit(K, clean):
    """Law of the noisy read given one clean window, as a dict."""
    law = {"": Fraction(1)}
    for letter in clean:
        nxt = defaultdict(Fraction)
        for prefix, mass in law.items():
            for out, cond in K[letter].items():
                nxt[prefix + out] += mass * cond
        law = nxt
    return dict(law)


def read_law(K, word, L):
    h = len(word)
    acc = defaultdict(Fraction)
    for start in range(h):
        window = "".join(word[(start + k) % h] for k in range(L))
        for out, mass in emit(K, window).items():
            acc[out] += mass / h
    return dict(acc)


def push_through_channel(K, clean_law, L):
    """K^{tensor L} applied to a clean L-window law."""
    acc = defaultdict(Fraction)
    for window, mass in clean_law.items():
        for out, cond in emit(K, window).items():
            acc[out] += mass * cond
    return dict(acc)


def cyclic(word, r):
    h = len(word)
    return ["".join(word[(i + k) % h] for k in range(r)) for i in range(h)]


def multiset(word, r):
    return Counter(cyclic(word, r))


def counts_at(word, shape):
    h = len(word)
    return Counter(tuple(word[(i + j) % h] for j in shape) for i in range(h))


def tv(p, q):
    return sum(abs(p.get(k, Fraction(0)) - q.get(k, Fraction(0)))
               for k in set(p) | set(q)) / 2


def clean_law(word, L):
    h = len(word)
    return {w: Fraction(c, h) for w, c in multiset(word, L).items()}


# ---------------------------------------------------------------------------
# [1] channel and read law
# ---------------------------------------------------------------------------

def block_channel():
    begin("1")
    start = CHECKS
    K = channel()
    for a in LETTERS:
        require(sum(K[a].values()) == 1, "K row %s sums to one" % a)
        require(all(v >= 0 for v in K[a].values()), "K row %s nonnegative" % a)
    M = inverse_channel()
    compose_inverse(K, M)
    inverse_column_sums(M)
    for L in (2, 3):
        for h in range(L, 6):
            for letters in itertools.product(LETTERS, repeat=h):
                w = "".join(letters)
                law = read_law(K, w, L)
                require(sum(law.values()) == 1, "read law normalised %s L=%d" % (w, L))
                require(all(p >= 0 for p in law.values()), "read law nonnegative %s" % w)
                require(len(law) == 4 ** L, "read law has full support %s L=%d" % (w, L))
    report("[1]", start)


# ---------------------------------------------------------------------------
# [2] clean/noisy TV and the Prof-1 bounds
# ---------------------------------------------------------------------------

PAIRS = [
    ("AACACC", "AACCAC", 4),
    ("AAAC", "AACACC", 4),
    ("AACC", "ACAC", 2),
]


def block_tv(K):
    begin("2")
    start = CHECKS
    noisy_values = {}
    for S, g, L in PAIRS:
        h, m = len(S), len(g)
        pS, pg = clean_law(S, L), clean_law(g, L)
        qS, qg = read_law(K, S, L), read_law(K, g, L)
        # the read law is the channel applied to the clean window law
        require(push_through_channel(K, pS, L) == qS,
                "q_S = K^L p_S for %s L=%d" % (S, L))
        require(push_through_channel(K, pg, L) == qg,
                "q_g = K^L p_g for %s L=%d" % (g, L))
        clean = tv(pS, pg)
        noisy = tv(qS, qg)
        b = Fraction(31, 28) ** L
        if h == m:
            if multiset(S, L) != multiset(g, L):
                require(clean >= Fraction(1, h), "clean TV >= 1/h %s/%s" % (S, g))
                require(noisy >= Fraction(1, h * b),
                        "noisy TV >= 1/(h b_L) %s/%s" % (S, g))
        else:
            require(noisy > 0, "cross-length pair separated %s/%s" % (S, g))
            require(noisy >= Fraction(1, math.lcm(h, m) * b),
                    "noisy TV >= 1/(lcm b_L) %s/%s" % (S, g))
        noisy_values[(S, g, L)] = noisy
    require(noisy_values[("AACACC", "AACCAC", 4)] == Fraction(85064, 151875),
            "audited L=4 noisy TV 85064/151875 reproduced")
    report("[2]", start)


# ---------------------------------------------------------------------------
# [3] Hellinger, product laws, L = 32 certificate
# ---------------------------------------------------------------------------

def bc_bracket(p, q, scale=10 ** 24):
    """Rigorous lo <= sum sqrt(pq) <= hi for rational p, q."""
    lo = Fraction(0)
    hi = Fraction(0)
    for key in set(p) | set(q):
        a, b = p.get(key, Fraction(0)), q.get(key, Fraction(0))
        if a == 0 or b == 0:
            continue
        prod = a * b
        root = math.isqrt((prod.numerator * scale * scale) // prod.denominator)
        lo += Fraction(root, scale)
        hi += Fraction(root + 1, scale)
    return lo, hi


def product_law(p, n):
    law = {(): Fraction(1)}
    for _ in range(n):
        nxt = defaultdict(Fraction)
        for prefix, mass in law.items():
            for symbol, prob in p.items():
                nxt[prefix + (symbol,)] += mass * prob
        law = nxt
    return {"".join(k): v for k, v in law.items()}


def sqrt_sum(p, q):
    """Exact sum of sqrt(pq) when every product is a rational square."""
    total = Fraction(0)
    for key in set(p) | set(q):
        prod = p.get(key, Fraction(0)) * q.get(key, Fraction(0))
        if prod == 0:
            continue
        rn, rd = math.isqrt(prod.numerator), math.isqrt(prod.denominator)
        require(rn * rn == prod.numerator and rd * rd == prod.denominator,
                "Bhattacharyya term %s is a rational square" % (prod,))
        total += Fraction(rn, rd)
    return total


def block_hellinger(K):
    begin("3")
    start = CHECKS
    S, g, L = "AACACC", "AACCAC", 4
    h = len(S)
    b = Fraction(31, 28) ** L
    qS, qg = read_law(K, S, L), read_law(K, g, L)
    d = tv(qS, qg)
    lo, hi = bc_bracket(qS, qg)
    require(lo <= hi, "Bhattacharyya bracket ordered")
    h2_lo, h2_hi = 2 - 2 * hi, 2 - 2 * lo
    require(h2_lo <= h2_hi, "H^2 bracket ordered")
    require(d * d <= h2_lo, "TV^2 <= H^2 certified")
    require(hi <= 1 - Fraction(1, 2 * h * h * b * b),
            "BC <= 1 - 1/(2 h^2 b_L^2) certified")
    for n in (10, 100, 1000):
        require(1 - hi ** n >= 1 - (1 - Fraction(1, 2 * h * h * b * b)) ** n,
                "TV_n chain at n=%d" % n)
        require(0 <= 2 - 2 * hi ** n <= 2, "H_n^2 in [0,2] at n=%d" % n)
    # product identity on a toy pair whose Bhattacharyya terms are rational squares
    p = {"a": Fraction(1, 4), "b": Fraction(1, 4), "c": Fraction(1, 2)}
    q = {"a": Fraction(1, 4), "d": Fraction(3, 4)}
    bc = sqrt_sum(p, q)
    require(bc == Fraction(1, 4), "toy BC is 1/4")
    for n in (1, 2, 3):
        pn, qn = product_law(p, n), product_law(q, n)
        bc_n = sqrt_sum(pn, qn)
        require(bc_n == bc ** n, "BC_n = BC^n at n=%d" % n)
        require(tv(pn, qn) == 1 - bc_n, "TV_n = 1 - BC^n on the toy at n=%d" % n)
    # the L = 32 certificate and sharpness at L = 31
    def certificate(L):
        return (Fraction(1, 60000) * 3 * 2 ** (2 * L - 4)
                / (2 * L * Fraction(31, 28) ** (2 * L)))
    require(certificate(32) >= 10 ** 9, "L=32 certificate >= 10^9")
    require(certificate(31) < 10 ** 9, "L=31 certificate < 10^9 (threshold sharp)")
    require(4 * 28 * 28 * 32 > 31 * 31 * 33, "certificate ratio increases at L=32")
    require(all(2175 * L > 961 for L in range(32, 200)), "ratio > 1 for every L >= 32")
    require(Fraction(1, 1 + 10 ** 9) <= Fraction(1, 10 ** 9),
            "exp(-10^9) <= 10^{-9}")
    report("[3]", start)


# ---------------------------------------------------------------------------
# [4b] aggregates determined by profiles (Prof-2)
# ---------------------------------------------------------------------------

def block_aggregate(K):
    begin("4b")
    start = CHECKS
    S, g, L = "AACACC", "AACCAC", 4
    for size in (1, 2):
        for shape in itertools.combinations(range(L), size):
            require(counts_at(S, shape) == counts_at(g, shape),
                    "order-2 profile agrees at %s" % (shape,))
    require(len(set(cyclic(S, L - 1))) == 6 and len(set(cyclic(g, L - 1))) == 6,
            "both words in C_506(4) by Lemma Simple")
    qS, qg = read_law(K, S, L), read_law(K, g, L)
    require(tv(qS, qg) == Fraction(85064, 151875),
            "full read TV at L=4 is 85064/151875")

    def dimer_law(q):
        acc = defaultdict(Fraction)
        for read, mass in q.items():
            key = tuple(sorted(Counter(read[t:t + 2]
                                       for t in range(L - 1)).items()))
            acc[key] += mass
        return dict(acc)

    mS, mg = dimer_law(qS), dimer_law(qg)
    require(tv(mS, mg) == Fraction(43904, 151875),
            "M_2 law TV at L=4 is 43904/151875 (not 2-determined)")
    mean_S = defaultdict(Fraction)
    mean_g = defaultdict(Fraction)
    for key, mass in mS.items():
        for dimer, count in key:
            mean_S[dimer] += mass * count
    for key, mass in mg.items():
        for dimer, count in key:
            mean_g[dimer] += mass * count
    require(dict(mean_S) == dict(mean_g), "M_2 mean vector agrees (k r = 2 <= R)")
    union = set(range(0, 2)) | set(range(1, 3))
    require(len(union) == 3 == 1 + 2 * (2 - 1),
            "union of two order-2 shapes is 1 + q(r-1) = 3")
    require(1 + 2 * (2 - 1) > 2,
            "1 + q(r-1) <= R fails at R = 2, so Span-R does not cover M_2")
    report("[4b]", start)


# ---------------------------------------------------------------------------
# [5] span boundary (Prof-3)
# ---------------------------------------------------------------------------

DEBRUIJN_A = "AAACACAACCCCACCA"
DEBRUIJN_B = "AAAACAACCACACCCC"


def span_shapes(R):
    """Every shape of size <= R inside [0,R-1] (span <= R-1 up to translation)."""
    for size in range(1, R + 1):
        for rest in itertools.combinations(range(1, R), size - 1):
            yield (0,) + rest


def block_span(K):
    begin("4")
    start = CHECKS
    # (b) the h = 10 witness: equal 4-mer multiset, span-4 shape differs
    S10, g10 = "AAAAACAAAC", "AAAACAAAAC"
    require(multiset(S10, 4) == multiset(g10, 4), "h=10 pair has equal D_4")
    require(counts_at(S10, (0, 4)) != counts_at(g10, (0, 4)),
            "h=10 pair differs at span-4 shape {0,4}")
    # (a) on the same pair: every span <= 3 shape agrees
    for shape in span_shapes(4):
        require(counts_at(S10, shape) == counts_at(g10, shape),
                "h=10 span<=3 shape %s agrees" % (shape,))
    # (c) the h = 16 de Bruijn pair at L = 5
    h, L = 16, 5
    require(len(DEBRUIJN_A) == h and len(DEBRUIJN_B) == h, "de Bruijn words have length 16")
    D4a, D4b = multiset(DEBRUIJN_A, 4), multiset(DEBRUIJN_B, 4)
    require(D4a == D4b, "de Bruijn pair has equal 4-mer multiset")
    require(len(D4a) == h and set(D4a.values()) == {1}, "every 4-mer exactly once")
    for shape in span_shapes(4):
        require(counts_at(DEBRUIJN_A, shape) == counts_at(DEBRUIJN_B, shape),
                "de Bruijn span<=3 shape %s agrees" % (shape,))
    require(len(set(cyclic(DEBRUIJN_A, 4))) == 16
            and len(set(cyclic(DEBRUIJN_B, 4))) == 16,
            "16 pairwise distinct 4-windows each (Lemma Simple at L=5)")
    require(counts_at(DEBRUIJN_A, (0, 5)) != counts_at(DEBRUIJN_B, (0, 5)),
            "de Bruijn pair differs at {0,5}")
    A5, B5 = set(cyclic(DEBRUIJN_A, 5)), set(cyclic(DEBRUIJN_B, 5))
    require(len(A5) == 16 and len(B5) == 16, "16 distinct 5-windows each")
    require(len(A5 & B5) == 8, "5-window supports meet in exactly 8")
    require(A5 != B5, "5-window supports differ")
    clean = tv({w: Fraction(1, 16) for w in A5}, {w: Fraction(1, 16) for w in B5})
    require(clean == Fraction(1, 2), "clean window TV at L=5 is 1/2")
    noisy = tv(read_law(K, DEBRUIJN_A, L), read_law(K, DEBRUIJN_B, L))
    require(noisy == Fraction(20923, 50625), "noisy read TV at L=5 is 20923/50625")
    b5 = Fraction(31, 28) ** 5
    require(noisy >= Fraction(1, 2) / b5, "noisy TV >= clean TV / b_5")
    require(Fraction(8605184, 28629151) == Fraction(1, 2) / b5,
            "note's (1/2)/b_5 = 8605184/28629151")
    report("[4]", start)


# ---------------------------------------------------------------------------
# [5] order-2 family
# ---------------------------------------------------------------------------

def block_family():
    begin("5")
    start = CHECKS
    for h in range(6, 201):
        S = "A" * (h - 4) + "CACC"
        g = "A" * (h - 4) + "CCAC"
        require(counts_at(S, (0,)) == counts_at(g, (0,)),
                "order-2 family unigram at h=%d" % h)
        twin = all(counts_at(S, (0, d)) == counts_at(g, (0, d))
                   for d in range(1, h))
        require(twin, "order-2 family twin at h=%d" % h)
        require(len(set(cyclic(S, h))) == h and len(set(cyclic(g, h))) == h,
                "family words primitive at h=%d" % h)
        require(multiset(S, h) != multiset(g, h),
                "family h-spectra differ at h=%d" % h)
    # the range starts sharply: at h = 5 the two words are rotations
    S5, g5 = "ACACC", "ACCAC"
    require(multiset(S5, 5) == multiset(g5, 5), "h=5 family words are rotations")
    report("[5]", start)


# ---------------------------------------------------------------------------
# [6] order-4 census over binary necklaces
# ---------------------------------------------------------------------------

M64 = (1 << 64) - 1


def lyndon_roots(n):
    seq = [0]
    while seq:
        length = len(seq)
        if n % length == 0:
            yield tuple(seq)
        extended = list(seq)
        while len(extended) < n:
            extended.append(extended[len(extended) - length])
        while extended and extended[-1] == 1:
            extended.pop()
        if extended:
            extended[-1] = 1
        seq = extended


def necklaces(h):
    """Every binary necklace of length h once, as a bit mask of length h."""
    out = []
    for root in lyndon_roots(h):
        d = len(root)
        mask = 0
        for i in range(h):
            if root[i % d]:
                mask |= 1 << i
        out.append(mask)
    return out


def rotate(mask, d, h):
    return ((mask << d) | (mask >> (h - d))) & ((1 << h) - 1)


def order2_key(mask, h):
    full = (1 << h) - 1
    key = []
    for d in range(1, h):
        r = rotate(mask, d, h)
        key.append(((mask & r).bit_count(), (mask & (full ^ r)).bit_count(),
                    ((full ^ mask) & r).bit_count(),
                    ((full ^ mask) & (full ^ r)).bit_count()))
    return tuple(key)


def order2_fingerprint(mask, h):
    full = (1 << h) - 1
    acc = 1469598103934665603
    for d in range(1, h):
        r = rotate(mask, d, h)
        for value in ((mask & r).bit_count(), (mask & (full ^ r)).bit_count(),
                      ((full ^ mask) & r).bit_count(),
                      ((full ^ mask) & (full ^ r)).bit_count()):
            acc = ((acc ^ value) * 1099511628211) & M64
    return acc


def profile_key(mask, h, order):
    out = []
    for size in range(1, order + 1):
        for rest in itertools.combinations(range(1, h), size - 1):
            shape = (0,) + rest
            counts = {}
            for t in range(h):
                pattern = 0
                for j in shape:
                    if (mask >> ((t + j) % h)) & 1:
                        pattern |= 1 << j
                counts[pattern] = counts.get(pattern, 0) + 1
            out.append(tuple(sorted(counts.items())))
    return tuple(out)


def order3_fingerprint(mask, h):
    full = (1 << h) - 1
    acc = 0x9E3779B97F4A7C15
    for d1 in range(1, h):
        r1 = rotate(mask, d1, h)
        n1 = full ^ r1
        for d2 in range(d1 + 1, h):
            r2 = rotate(mask, d2, h)
            n2 = full ^ r2
            nm = full ^ mask
            packed = ((mask & r1 & r2).bit_count()
                      | (mask & r1 & n2).bit_count() << 5
                      | (mask & n1 & r2).bit_count() << 10
                      | (mask & n1 & n2).bit_count() << 15
                      | (nm & r1 & r2).bit_count() << 20
                      | (nm & r1 & n2).bit_count() << 25
                      | (nm & n1 & r2).bit_count() << 30
                      | (nm & n1 & n2).bit_count() << 35)
            acc = ((acc ^ packed) * 1099511628211) & M64
    return acc


def census(h):
    """Exact: order-4 twin pairs and order-3 pair count over length-h necklaces."""
    words = necklaces(h)
    buckets = defaultdict(list)
    for mask in words:
        buckets[order2_fingerprint(mask, h)].append(mask)
    key_cache = {}

    def key(mask):
        if mask not in key_cache:
            key_cache[mask] = order2_key(mask, h)
        return key_cache[mask]

    order2_pairs = []
    for bucket in buckets.values():
        if len(bucket) < 2:
            continue
        for i in range(len(bucket)):
            for j in range(i + 1, len(bucket)):
                if key(bucket[i]) == key(bucket[j]):
                    order2_pairs.append((bucket[i], bucket[j]))
    involved = sorted({w for pair in order2_pairs for w in pair})
    o3fp = {w: order3_fingerprint(w, h) for w in involved}
    candidates = defaultdict(list)
    for a, b in order2_pairs:
        if o3fp[a] == o3fp[b]:
            candidates[o3fp[a]].append((a, b))
    order3_pairs = []
    for group in candidates.values():
        members = sorted({w for pair in group for w in pair})
        for i in range(len(members)):
            for j in range(i + 1, len(members)):
                if profile_key(members[i], h, 3) == profile_key(members[j], h, 3):
                    order3_pairs.append((members[i], members[j]))
    order4_pairs = []
    for a, b in order3_pairs:
        if profile_key(a, h, 4) == profile_key(b, h, 4):
            order4_pairs.append((a, b))
    return {"h": h, "words": len(words), "o2eq": len(order2_pairs),
            "o3": len(order3_pairs), "o4": len(order4_pairs)}


# Independently recomputed order-3 pair counts (audit runs).
ORDER3_PINS = {h: 0 for h in range(2, 12)}
ORDER3_PINS.update({12: 1, 13: 0, 14: 1, 15: 0, 16: 4, 17: 0, 18: 7,
                    19: 0, 20: 18, 21: 0, 22: 31})


def block_census(long):
    begin("6")
    start = CHECKS
    top = 22 if long else 20
    for h in range(2, top + 1):
        result = census(h)
        print("    h=%2d necklaces=%6d order2-pairs=%6d order3-pairs=%3d order4-pairs=%d"
              % (h, result["words"], result["o2eq"], result["o3"], result["o4"]),
              flush=True)
        require(result["o4"] == 0, "no order-4 twin among binary necklaces h=%d" % h)
        require(result["o3"] == ORDER3_PINS[h],
                "order-3 pair count %d at h=%d" % (ORDER3_PINS[h], h))
    report("[6]", start)


# ---------------------------------------------------------------------------
# [7] exact parsing of the note
# ---------------------------------------------------------------------------

def note_text():
    return NOTE.read_text(encoding="utf-8")


def parse_pins(text):
    """Every pinned value of the note, parsed exactly; raises on any mismatch."""
    def fail(what):
        raise AssertionError("pin mismatch: " + what)

    cb = re.findall(r"c_B > (\d+)/(\d+)", text)
    if not cb or any(Fraction(int(a), int(b)) != Fraction(1, 60000) for a, b in cb):
        fail("c_B > 1/60000")
    bl = re.findall(r"b_L = \((\d+)/(\d+)\)\^L", text)
    if not bl or any(Fraction(int(a), int(b)) != Fraction(31, 28) for a, b in bl):
        fail("b_L = (31/28)^L")
    neg = re.findall(r"10\^\{-(\d+)\}", text)
    if not neg or any(e != "9" for e in neg):
        fail("10^{-9} tokens")
    for token in text.split():
        if re.search(r"10\^\{-\d", token) and token.strip("`.,;:()[]") != "10^{-9}":
            fail("token containing 10^{-<digits> is not 10^{-9}: %r" % token)
    tvq = re.findall(r"TV\(q_S,q_g\) = (\d+)/(\d+)", text)
    if not tvq or any(Fraction(int(a), int(b)) != Fraction(20923, 50625) for a, b in tvq):
        fail("TV(q_S,q_g) = 20923/50625")
    if "8605184/28629151" not in text:
        fail("(1/2)/b_5 = 8605184/28629151")
    displays = re.findall(r"S = ([ACGT ]+?) ,\s+g = ([ACGT ]+?)(?:\.|\n)", text)
    if len(displays) != 2:
        fail("two de Bruijn displays, found %d" % len(displays))
    shown = {(a.replace(" ", ""), b.replace(" ", "")) for a, b in displays}
    if shown != {(DEBRUIJN_A, DEBRUIJN_B)}:
        fail("de Bruijn displays %r" % (shown,))
    for phrase in ("h <= 22", "h <= 20", "6 <= h <= 200", "L = 32"):
        if phrase not in text:
            fail("range pin %r" % phrase)
    eps = re.findall(r"epsilon = (\d+)/(\d+)", text)
    if not eps or any(Fraction(int(a), int(b)) != Fraction(1, 20) for a, b in eps):
        fail("epsilon = 1/20")
    return {"c_B": cb, "b_L": bl, "neg": neg, "tvq": tvq}


def block_parsing():
    begin("7")
    start = CHECKS
    pins = parse_pins(note_text())
    require(pins["c_B"][0] == ("1", "60000"), "c_B parsed")
    require(pins["b_L"][0] == ("31", "28"), "b_L parsed")
    require(all(e == "9" for e in pins["neg"]), "every 10^{-k} pin is 10^{-9}")
    require(all(Fraction(int(a), int(b)) == Fraction(20923, 50625)
                for a, b in pins["tvq"]), "every TV(q_S,q_g) pin is 20923/50625")
    report("[7]", start)


# ---------------------------------------------------------------------------
# [8] scope, labels, gap map
# ---------------------------------------------------------------------------

def entry_fields(text, eid):
    lines = text.splitlines()
    fields = {}
    inside = False
    for line in lines:
        if re.match(r"^ENTRY %s\s*$" % eid, line):
            inside = True
            continue
        if inside:
            if not line.strip() or line.startswith("ENTRY "):
                if fields:
                    return fields
                continue
            m = re.match(r"^(NODE|LABEL|NOTE|STATUS|AUDIT|AUDIT-STATUS):\s*(.*)$", line)
            if m:
                fields[m.group(1)] = m.group(2).strip()
    return fields


def block_scope(long):
    begin("8")
    start = CHECKS
    text = note_text()
    eps = re.findall(r"epsilon = (\d+)/(\d+)", text)
    require(eps and all(Fraction(int(a), int(b)) == Fraction(1, 20) for a, b in eps),
            "exactly epsilon = 1/20")
    require("O7 stays **OPEN**" in text, "O7 stays OPEN")
    require("O7 remains **OPEN**" in text, "O7 remains OPEN")
    require("E27 keeps its label" in text, "E27 keeps its label")
    require("no milestone completion is claimed" in text, "no milestone completion")
    require("does not claim milestone 2" in text, "does not claim milestone 2")
    require("5 <= L <= 31" in text, "5 <= L <= 31 kept separate")
    for forbidden in ("axiom", "sorry", "admit"):
        require(re.search(r"\b%s\b" % forbidden, text) is None,
                "no token %s" % forbidden)
    map_text = GAPMAP.read_text(encoding="utf-8")
    e27 = entry_fields(map_text, "E27")
    require(e27.get("LABEL") == "OPEN", "gap-map E27 label is OPEN")
    require("[OPEN] (E27)" in map_text, "gap-map tree keeps E27 OPEN")
    paragraph_start = map_text.find("**Aggregated spectrum at the FO-R pair:")
    require(paragraph_start >= 0, "o7prof paragraph present in the O7 entry")
    paragraph_end = map_text.find("\n\n", paragraph_start)
    paragraph = map_text[paragraph_start:paragraph_end]
    require("unaudited" in paragraph, "o7prof paragraph labelled unaudited")
    require("O7 remains **OPEN**; E27 keeps its label." in paragraph,
            "o7prof paragraph keeps O7 OPEN and E27's label")
    require("CLOSED" not in paragraph and "PROVED-AUDITED" not in paragraph,
            "o7prof paragraph upgrades no label")
    report("[8]", start)


# ---------------------------------------------------------------------------
# [9] mutations
# ---------------------------------------------------------------------------

def block_mutations(K):
    begin("9")
    start = CHECKS
    text = note_text()

    def pin_mutation(old, new, label):
        mutated = text.replace(old, new)
        require(mutated != text, "mutation %s changes the text" % label)
        try:
            parse_pins(mutated)
        except AssertionError:
            require(True, "mutation %s detected" % label)
        else:
            require(False, "mutation %s survives the parser" % label)

    pin_mutation("20923/50625", "20923/50626", "wrong noisy TV")
    pin_mutation("(31/28)^L", "(31/29)^L", "wrong b_L")
    pin_mutation("c_B > 1/60000", "c_B > 1/60001", "wrong c_B")
    pin_mutation("h <= 22", "h <= 23", "census range overclaim")
    pin_mutation("10^{-9}", "10^{-8}", "wrong negative power")
    pin_mutation("6 <= h <= 200", "6 <= h <= 201", "family range overclaim")
    pin_mutation("epsilon = 1/20", "epsilon = 1/10", "wrong noise rate")
    pin_mutation("S = AAACACAACCCCACCA ,      g = AAAACAACCACACCCC",
                 "S = AAACACAACCCCACCA ,      g = AAAACAACCACACCCA",
                 "corrupted de Bruijn display")
    # substring trap: a token that contains 10^{- but is not 10^{-9}
    trap = text + "\n210^{-9}\n"
    require(trap != text, "substring trap inserted")
    try:
        parse_pins(trap)
    except AssertionError:
        require(True, "substring trap detected")
    else:
        require(False, "substring trap survives the parser")

    # mathematical mutations: each decision must flip when one input changes
    require(multiset(DEBRUIJN_A, 4) == multiset(DEBRUIJN_B, 4), "D4 equal")
    corrupted = DEBRUIJN_B[:-1] + ("A" if DEBRUIJN_B[-1] != "A" else "C")
    require(multiset(DEBRUIJN_A, 4) != multiset(corrupted, 4),
            "D4 mutation flips")
    S10, g10 = "AAAAACAAAC", "AAAACAAAAC"
    require(counts_at(S10, (0, 4)) != counts_at(g10, (0, 4)), "{0,4} differs")
    require(counts_at(S10, (0, 3)) == counts_at(g10, (0, 3)),
            "span-3 shape agrees (mutation anchor)")
    h = 10
    S = "A" * (h - 4) + "CACC"
    g = "A" * (h - 4) + "CCAC"
    require(all(counts_at(S, (0, d)) == counts_at(g, (0, d)) for d in range(1, h)),
            "family twin holds")
    bad = "A" * (h - 4) + "CCAA"
    require(not all(counts_at(S, (0, d)) == counts_at(bad, (0, d)) for d in range(1, h)),
            "family mutation flips")
    b5 = Fraction(31, 28) ** 5
    noisy = Fraction(20923, 50625)
    require(noisy >= Fraction(1, 2) / b5, "noisy TV bound holds with b_5")
    require(not noisy >= Fraction(1, 2) / (Fraction(28, 31) ** 5),
            "noisy TV bound flips with (28/31)^5")
    require(certificate_32() >= 10 ** 9, "certificate at L=32")
    require(certificate_32() / Fraction(3136 * 32, 961 * 33) < 10 ** 9,
            "certificate at L=31 flips")
    report("[9]", start)


def certificate_32():
    return (Fraction(1, 60000) * 3 * 2 ** (2 * 32 - 4)
            / (2 * 32 * Fraction(31, 28) ** (2 * 32)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--long", action="store_true",
                        help="census h = 21, 22 as well")
    parser.add_argument("--quick", action="store_true",
                        help="skip the census and the family (development only)")
    args = parser.parse_args()
    K = channel()
    block_channel()
    block_tv(K)
    block_hellinger(K)
    block_aggregate(K)
    block_span(K)
    if not args.quick:
        block_family()
        block_census(args.long)
    block_parsing()
    block_scope(args.long)
    block_mutations(K)
    print()
    if FAILURES:
        for failure in FAILURES:
            print("FAIL: " + failure)
        print("FAILED (%d checks, %d failures)" % (CHECKS, len(FAILURES)))
        return 1
    print("OK (%d exact checks)" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
