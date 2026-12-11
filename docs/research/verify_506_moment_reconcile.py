#!/usr/bin/env python3
"""Independent bounded verification for the session-46 reconciliation of
the session-45 moment-deck and rare-heavy discovery notes (#506, exactly 5%).

This script does not import either session-45 verifier. It re-derives the
facts that the reconciliation report keeps, including the audit corrections:

  * m-sequence (h=127): period, two-level autocorrelation, singleton
    length-L spectrum for 5h<6L at L=106 via the de Bruijn cycle, the
    pattern-count rank law (never 1 or 2; exactly 3 or 4 at full rank),
    the rank-4 offset example {0,1,7,2,3}, and the consecutive 6-offset
    unique marker;
  * two-defect S_d: primitive and singleton in the near-full band for
    h=8,10,12,14 and every d<h/2;
  * F2 (h=L, two C's): singleton at h=L=10,d=3 and h=L=12,d=5;
  * the finite necklace collision census and representative reversal pairs;
  * the window-multiplicity bound under the distinct-neighbor condition;
  * the conditional count-one pattern score's mean and variance bound;
  * exact-oracle lower-bound bookkeeping: |D(T)| is at most 30 signed
    distances but at most 15 in the half-range [1,(h-1)/2];
  * the corrected sample constant and the F3 regime boundary.

Standard library only. Exits nonzero on any failed assertion.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
import random

FAIL = []


def check(name, cond, detail=""):
    tag = "ok" if cond else "FAIL"
    print(f"[{tag}] {name}" + (f": {detail}" if detail else ""))
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- GF(2^7)
POLY = 0b10001001  # x^7 + x^3 + 1


def gf_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x80:
            a ^= POLY
    return r & 0x7F


def gf_pow(a, e):
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a)
        a = gf_mul(a, a)
        e >>= 1
    return r


def gf_trace(a):
    t = 0
    for _ in range(7):
        t ^= a
        a = gf_mul(a, a)
    return t & 1


ALPHA = 2
assert gf_pow(ALPHA, 127) == 1 and all(gf_pow(ALPHA, e) != 1 for e in range(1, 127))
H = 127
SEQ = [gf_trace(gf_pow(ALPHA, x)) for x in range(H)]

print("== m-sequence h=127 ==")
rotations = {tuple(SEQ[i:] + SEQ[:i]) for i in range(H)}
check("period is 127", len(rotations) == H, f"{len(rotations)} rotations")
agree = {d: sum(SEQ[x] == SEQ[(x + d) % H] for x in range(H)) for d in range(1, H)}
check("two-level autocorrelation", set(agree.values()) == {63},
      f"nonzero-shift agreements {sorted(set(agree.values()))}")

L0 = 106  # smallest L with 5*127 < 6*L
mers = [tuple(SEQ[(x + j) % H] for j in range(L0 - 1)) for x in range(H)]
check("all 105-mers at distinct starts are distinct", len(set(mers)) == H)
nxt = {mers[x]: mers[(x + 1) % H] for x in range(H)}
indeg = Counter(nxt.values())
check("de Bruijn graph is one directed cycle",
      all(v == 1 for v in indeg.values()) and len(indeg) == H,
      f"{len(indeg)} vertices, out-degree 1, max in-degree {max(indeg.values())}")
seen, v, cycle = set(), mers[0], 0
while v not in seen:
    seen.add(v)
    v = nxt[v]
    cycle += 1
check("de Bruijn permutation is a single 127-cycle", cycle == H and len(seen) == H)


# --------------------------------------------------- pattern counts / rank
def counts(T):
    return Counter(tuple(SEQ[(x + t) % H] for t in T) for x in range(H))


def rank_offsets(T):
    vecs = [gf_pow(ALPHA, t) for t in T]
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return len(basis)


print("\n== m-sequence pattern-count law ==")
# The audit prose states 1 + alpha + alpha^7 = 0; the actual dependency is
# 1 + alpha^3 + alpha^7 = 0 (the rank-4 claim and counts are correct).
check("1 + alpha^3 + alpha^7 = 0", 1 ^ gf_pow(ALPHA, 3) ^ gf_pow(ALPHA, 7) == 0)
check("1 + alpha + alpha^7 != 0 (audit prose slip)", 1 ^ ALPHA ^ gf_pow(ALPHA, 7) != 0)
T4 = (0, 1, 7, 2, 3)
c4 = counts(T4)
check("rank-4 example {0,1,7,2,3} has rank 4", rank_offsets(T4) == 4)
check("rank-4 example counts are {7,8}", set(c4.values()) == {7, 8}, f"{sorted(set(c4.values()))}")
check("rank-4 example zero-pattern count is 7", c4[(0,) * 5] == 7)

ap = counts((0, 1, 2, 3, 4))
check("AP 5-offset counts are {3,4}", set(ap.values()) == {3, 4})
check("AP 5 offsets have rank 5", rank_offsets((0, 1, 2, 3, 4)) == 5)

rng = random.Random(46)
bad_law = 0
for _ in range(300):
    T = tuple(sorted(rng.sample(range(H), 5)))
    r = rank_offsets(T)
    c = counts(T)
    if r <= 5:
        if c[(0,) * 5] != 2 ** (7 - r) - 1:
            bad_law += 1
        if any(n != 2 ** (7 - r) for p, n in c.items() if p != (0,) * 5):
            bad_law += 1
    if min(c.values()) < 3:
        bad_law += 1
check("300 random 5-offset sets obey the fibre law and count>=3", bad_law == 0)

c6 = counts(tuple(range(6)))
check("consecutive 6-offset zero pattern is unique", c6[(0,) * 6] == 1 and min(c6.values()) == 1)


# ------------------------------------------- two-defect S_d promise family
def windows(s, L):
    h = len(s)
    return [(s + s)[i:i + L] for i in range(h)]


def rotmin(s):
    return min(s[i:] + s[:i] for i in range(len(s)))


def primitive(s):
    h = len(s)
    return all(s != s[i:] + s[:i] for i in range(1, h))


def fibre_two_c(s, L):
    """Rotation classes of binary words with the same number of C's and the
    same length-L spectrum. Letter counts force the binary two-C class for
    a two-C truth, so this covers the DNA fibre up to the audited count
    argument."""
    h = len(s)
    target = Counter(windows(s, L))
    out = set()
    for pos in combinations(range(h), 2):
        t = ["A"] * h
        for p in pos:
            t[p] = "C"
        t = "".join(t)
        if Counter(windows(t, L)) == target:
            out.add(rotmin(t))
    return out


print("\n== two-defect S_d ==")
for hh in (8, 10, 12, 14):
    LL = next(l for l in range(2, hh + 1) if 5 * hh < 6 * l)
    ok_prim = ok_sing = True
    for d in range(1, (hh - 1) // 2 + 1):
        s = ["A"] * hh
        s[0] = s[d] = "C"
        s = "".join(s)
        ok_prim &= primitive(s)
        fb = fibre_two_c(s, LL)
        ok_sing &= len(fb) == 1 and rotmin(s) in fb
    check(f"S_d primitive and singleton, h={hh}, L={LL}, all d", ok_prim and ok_sing)


# --------------------------------------------------------------- F2 h = L
print("\n== F2 (h=L, two C's) ==")
for LL, d in ((10, 3), (12, 5)):
    s = ["A"] * LL
    s[0] = s[d] = "C"
    s = "".join(s)
    fb = fibre_two_c(s, LL)
    check(f"F2 singleton h=L={LL}, d={d}", primitive(s) and len(fb) == 1 and rotmin(s) in fb,
          str(sorted(fb)))


# ------------------------------------------------- finite collision census
def bits(s):
    return [1 if c == "B" else 0 for c in s]


def sig_pair(b):
    hh = len(b)
    out = []
    for dd in range(hh):
        c = [0] * 4
        for x in range(hh):
            c[b[x] * 2 + b[(x + dd) % hh]] += 1
        out.extend(c)
    return tuple(out)


def sig_tline(b):
    hh = len(b)
    out = []
    for dd in range(hh):
        c = [0] * 8
        for x in range(hh):
            c[b[x] + 2 * b[(x + 1) % hh] + 4 * b[(x + dd) % hh]] += 1
        out.extend(c)
    return tuple(out)


def sig_split3(b):
    hh = len(b)
    out = []
    for dd in range(hh):
        c = [0] * 64
        for x in range(hh):
            u = b[x] + 2 * b[(x + 1) % hh] + 4 * b[(x + 2) % hh]
            v = b[(x + dd) % hh] + 2 * b[(x + dd + 1) % hh] + 4 * b[(x + dd + 2) % hh]
            c[u * 8 + v] += 1
        out.extend(c)
    return tuple(out)


def sig_fullsplit(b):
    hh = len(b)
    out = []
    for k in range(1, 6):
        kk = 6 - k
        for dd in range(hh):
            c = [0] * 64
            for x in range(hh):
                A = sum(b[(x + j) % hh] << j for j in range(k))
                B = sum(b[(x + dd + j) % hh] << j for j in range(kk))
                c[A * (1 << kk) + B] += 1
            out.extend(c)
    return tuple(out)


def collision_groups(words, signature):
    groups = defaultdict(list)
    for word in words:
        groups[signature(bits(word))].append(word)
    return [group for group in groups.values() if len(group) > 1]


print("\n== binary necklace collision census ==")
for h, expected in {
    12: (352, 335, 125, 13, 2, 0, 13),
    14: (1182, 1161, 435, 37, 4, 0, 37),
    16: (4116, 4080, 1574, 118, 14, 0, 118),
    18: (14602, 14532, 5579, 321, 49, 2, 319),
}.items():
    words = map("".join, product("AB", repeat=h))
    necklaces = [word for word in words if word == rotmin(word)]
    primitive_words = {word for word in necklaces if primitive(word)}
    L = 5 * h // 6 + 1
    shared_spectra = collision_groups(necklaces, lambda b: tuple(sorted(windows(bytes(b), L))))
    check(f"all primitive necklaces at h={h}, L={L} have singleton spectra",
          all(primitive_words.isdisjoint(group) for group in shared_spectra))

    pair_groups = collision_groups(necklaces, sig_pair)
    # A finer signature only needs to be evaluated within a group that
    # already collides on the coarser one. FullSplit contains the 3+3 split.
    line_groups = [group for bucket in pair_groups for group in collision_groups(bucket, sig_tline)]
    split_groups = [group for bucket in pair_groups for group in collision_groups(bucket, sig_split3)]
    full_groups = [group for bucket in split_groups for group in collision_groups(bucket, sig_fullsplit)]
    primitive_line = sum(len(primitive_words.intersection(group)) > 1 for group in line_groups)
    row = (len(necklaces), len(primitive_words), len(pair_groups), len(line_groups),
           len(split_groups), len(full_groups), primitive_line)
    check(f"necklace census at h={h}", row == expected, str(row))


def gaps(s):
    pos = [i for i, c in enumerate(s) if c == "B"]
    return tuple((pos[(i + 1) % len(pos)] - pos[i]) % len(s) for i in range(len(pos)))


def reversal_up_to_rotation(x, y):
    rev = x[::-1]
    return any(rev[i:] + rev[:i] == y for i in range(len(rev)))


print("\n== representative collision pairs ==")
for fam, sig, x, y in (
    ("P+Tline h=12", lambda b: (sig_pair(b), sig_tline(b)), "AAAAAABAABAB", "AAAAAABABAAB"),
    ("P+Split3 h=12", lambda b: (sig_pair(b), sig_split3(b)), "AAAABAAABAAB", "AAAABAABAAAB"),
    ("FullSplit h=18", sig_fullsplit, "AAAAAABAAAAABAAAAB", "AAAAAABAAAABAAAAAB"),
):
    bx, by = bits(x), bits(y)
    check(f"{fam} collides", sig(bx) == sig(by))
    check(f"{fam} is a reversal pair up to rotation", reversal_up_to_rotation(x, y),
          f"gaps {gaps(x)} vs {gaps(y)}")


# ------------------------------------- exact-oracle lower-bound bookkeeping
print("\n== exact-oracle lower-bound bookkeeping ==")
T6 = (0, 3, 11, 40, 77, 101)
signed = {(T6[i] - T6[j]) % H for i in range(6) for j in range(6) if i != j}
half = {d for d in signed if 1 <= d <= (H - 1) // 2}
check("signed pair distances <= 30", len(signed) <= 30, f"{len(signed)}")
check("half-range pair distances <= 15", len(half) <= 15, f"{len(half)}: {sorted(half)}")

bad_pairs = 0
for _ in range(200):
    T = tuple(sorted(rng.sample(range(H), 6)))
    for i in range(6):
        for j in range(i + 1, 6):
            delta = (T[i] - T[j]) % H
            if not ((1 <= delta <= (H - 1) // 2) ^ (1 <= (H - delta) <= (H - 1) // 2)):
                bad_pairs += 1
check("exactly one of +-delta lies in the half-range", bad_pairs == 0)


# ----------------------------------------------------- constants / regimes
print("\n== constants and regimes ==")
const = 1028 * 6 / 5
check("anchor work constant is 1.2336e3 <= 1.234e3", 1233 < const <= 1234, f"{const}")

# F3 formula 1+L+d is stated for d < L/2; the L=10,h=100,d=9 example is outside.
def distinct_windows(s, L):
    h = len(s)
    return len({(s + s)[i:i + L] for i in range(h)})


def f3(L, h, d):
    s = ["A"] * h
    s[0] = s[d] = "C"
    return "".join(s)


for L, h, d in ((4, 10, 1), (5, 12, 2), (6, 14, 2), (10, 100, 4)):
    check(f"F3 in-regime distinct = 1+L+d at L={L},h={h},d={d}",
          d < L / 2 and h >= L + d and distinct_windows(f3(L, h, d), L) == 1 + L + d)
L, h, d = 10, 100, 9
check("F3 out-of-regime example does not match 1+L+d",
      not (d < L / 2) and distinct_windows(f3(L, h, d), L) != 1 + L + d,
      f"distinct {distinct_windows(f3(L, h, d), L)} vs formula {1 + L + d}")


def check_multiplicity_bound():
    cases = 0
    for alphabet, max_length in (("AB", 11), ("ABC", 7)):
        for h in range(2, max_length + 1):
            words = map("".join, product(alphabet, repeat=h))
            for word in words:
                if word != rotmin(word) or not primitive(word):
                    continue
                for L in range(2, h + 1):
                    spectrum = Counter(windows(word, L))
                    largest_multiplicity = max(spectrum.values())
                    distances = [
                        [sum(a != b for a, b in zip(x, y)) for y in spectrum]
                        for x in spectrum
                    ]
                    for radius in range(1, L + 2):
                        Q = max(sum(distance < radius for distance in row) for row in distances)
                        if largest_multiplicity * min(L, radius) > Q * h:
                            return False, f"word={word}, L={L}, radius={radius}, Q={Q}"
                        cases += 1
    return True, f"{cases} word, length, radius cases"


print("\n== distinct-neighbor multiplicity bound ==")
holds, detail = check_multiplicity_bound()
check("multiplicity inequality on primitive necklaces", holds, detail)

word = "ABABA"
w = word[:3]
p = 2
first_mismatch = next(i for i in range(len(word) + p) if word[i % len(word)] != w[i % p])
check("first template mismatch may occur after wrapping",
      (word + word)[p:p + len(w)] == w and first_mismatch == len(word))


print("\n== supplied count-one pattern ==")
# The pair of A's at lag 2 occurs once in this circle.
circle = "ABABBB"
for L in (3, 5, 6):
    placements = L - 2
    first_moments = []
    second_moments = []
    for clean in windows(circle, L):
        mean_numerator = second_numerator = 0
        for noisy in product("ABCD", repeat=L):
            weight = prod(57 if actual == observed else 1
                          for actual, observed in zip(clean, noisy))
            scores = [59 if observed == "A" else -1 for observed in noisy]
            numerator = sum(scores[i] * scores[i + 2] for i in range(placements))
            mean_numerator += weight * numerator
            second_numerator += weight * numerator ** 2
        first_moments.append(Fraction(mean_numerator, 60 ** L * 56 ** 2))
        second_moments.append(Fraction(second_numerator, 60 ** L * 56 ** 4))
    expected_matches = [sum(read[i] == read[i + 2] == "A" for i in range(placements))
                        for read in windows(circle, L)]
    mean = sum(first_moments) / len(circle)
    variance = sum(second_moments) / len(circle) - mean ** 2
    check(f"count-one pattern score marginals and variance at L={L}",
          first_moments == expected_matches
          and mean == Fraction(placements, len(circle))
          and variance <= 3 * placements * Fraction(59, 56) ** 4 + 1)

print()
if FAIL:
    print("FAILED:", FAIL)
    raise SystemExit(1)
print("OK: all reconciliation checks passed")
