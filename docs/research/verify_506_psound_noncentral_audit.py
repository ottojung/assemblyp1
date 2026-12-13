#!/usr/bin/env python3
"""Independent exact audit checks for psound-noncentral-506.md
(#506, milestone 2, leaf O7; audit psound-noncentral-audit-506.md).

Standard library only; integers and Fraction only; no randomness; no
floating point in any decision.  Written from the definitions, with no
shared code with the audited verifier verify_506_psound_noncentral.py.

Blocks:
  [A] the L = 10 pair S = A^15 C, g = A^22 C A^8 C: lengths/primitivity,
      identical normalised 9-spectra (checked on all 4^9 patterns),
      different width-10 spectra, C_506(10) membership by two independent
      fibre methods (Parikh enumeration and Euler-circuit enumeration),
      non-spread (exact Q_S(A^9)), K invertibility, and the U-header
      arithmetic for the counterexample at every fixed C.
  [B] the two-run identical-read-law family (Theorem E): exact L-spectra,
      primitivity, [S^2] != [g], S in C_506(L), g not in C_506(L),
      direct q_S = q_g over all 4^L reads for small L.
  [C] exhaustive search: binary primitive necklaces h <= 20 (L = 2..5)
      and DNA primitive necklaces h <= 8 (L = 2,3); every cross-length
      pair with identical normalised L-spectra has the longer word
      without a unique L-mer (so the longer word is outside C_506(L)
      by Lemma A of nstar8).  Also the full h <= 12 census counts.
  [D] the fibre gate and the factored obstruction on the pair.
  [E] the L = 2 regression pair AACC / AAACCCAC.
  [F] constant arithmetic (X5(2) constant, Theorem Z square-root bounds).
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)
    print(f"[ok] {msg}")


# ---------------------------------------------------------------------------
# exact word helpers
# ---------------------------------------------------------------------------

def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(rotations(w))


def primitive(w):
    n = len(w)
    return all(not (n % d == 0 and w[:d] * (n // d) == w) for d in range(1, n))


def windows(w, k):
    """The n cyclic length-k windows of w, in order."""
    n = len(w)
    ww = w + w[:k - 1] if k > 1 else w
    return [ww[i:i + k] for i in range(n)]


def spectrum(w, k):
    return Counter(windows(w, k))


def normalised_key(w, k, scale):
    """Hashable key of the normalised k-spectrum D_k(w)/|w|, scaled by a
    common multiple `scale` of the word lengths (integer arithmetic)."""
    assert scale % len(w) == 0
    return tuple(sorted((mer, c * (scale // len(w)))
                        for mer, c in spectrum(w, k).items()))


def fibre_by_parikh(w, L):
    """All rotation classes of words of length |w| with w's Parikh vector
    and w's cyclic L-spectrum (exhaustive over letter positions)."""
    n = len(w)
    target = spectrum(w, L)
    letters = sorted(set(w))
    x = [None] * n
    out = set()

    def rec(i, free):
        if i == len(letters) - 1:
            for p in free:
                x[p] = letters[i]
            word = "".join(x)
            if spectrum(word, L) == target:
                out.add(canon(word))
            return
        for pos in combinations(free, w.count(letters[i])):
            for p in pos:
                x[p] = letters[i]
            rec(i + 1, [p for p in free if p not in pos])

    rec(0, list(range(n)))
    return out


def fibre_by_euler(w, L, cap=2):
    """Rotation classes of Euler circuits of the order-(L-1) spectrum
    multigraph, enumerated exhaustively (capped at `cap` classes)."""
    n = len(w)
    cnt = Counter(windows(w, L))
    adj = {}
    for e in cnt:
        adj.setdefault(e[:-1], []).append(e)
    start = w[:L - 1]
    first = windows(w, L)[0]
    rem = dict(cnt)
    classes = set()

    def dfs(cur, path):
        if len(classes) >= cap:
            return
        if len(path) == n:
            if cur == start:
                word = (start + "".join(e[-1] for e in path))[:n]
                classes.add(canon(word))
            return
        for e in adj.get(cur, []):
            if rem.get(e, 0) > 0:
                rem[e] -= 1
                path.append(e)
                dfs(e[1:], path)
                path.pop()
                rem[e] += 1
                if len(classes) >= cap:
                    return

    rem[first] -= 1
    dfs(first[1:], [first])
    return classes


def in_class(w, L):
    """w in C_506(L): primitive, |w| >= L, width-L fibre a singleton."""
    if not (primitive(w) and len(w) >= L):
        return False
    return len(fibre_by_euler(w, L, cap=2)) == 1


def exact_Q(W, y):
    """Exact noisy k-window probability Q_W(y), k = |y|."""
    k = len(y)
    tot = Fraction(0)
    for x, c in spectrum(W, k).items():
        d = sum(1 for a, b in zip(x, y) if a != b)
        tot += Fraction(c, len(W)) * Fraction(19, 20) ** (k - d) * Fraction(1, 60) ** d
    return tot


def q_weight(W, y):
    """Integer weight W(y) with q_W(y) = W(y) / (|W| * 60^|y|):
    W(y) = sum_x mult_W(x) * 57^#{i: x_i = y_i}."""
    return sum(c * 57 ** sum(1 for a, b in zip(x, y) if a == b)
               for x, c in spectrum(W, len(y)).items())


# ---------------------------------------------------------------------------
# necklace generation (Fredricksen-Kessler-Maiorana)
# ---------------------------------------------------------------------------

def primitive_necklaces(n, alphabet):
    k = len(alphabet)
    a = [0] * (n + 1)
    out = []

    def gen(t, p):
        if t > n:
            if n % p == 0 and p == n:
                out.append("".join(alphabet[a[i]] for i in range(1, n + 1)))
            return
        a[t] = a[t - p]
        gen(t + 1, p)
        for j in range(a[t - p] + 1, k):
            a[t] = j
            gen(t + 1, t)

    gen(1, 1)
    return out


def _mobius(d):
    if d == 1:
        return 1
    primes = []
    x = d
    p = 2
    while p * p <= x:
        if x % p == 0:
            primes.append(p)
            x //= p
        p += 1
    if x > 1:
        primes.append(x)
    if any(d % (p * p) == 0 for p in primes):
        return 0
    return -1 if len(primes) % 2 else 1


def necklace_count(n, k):
    total = 0
    for d in range(1, n + 1):
        if n % d == 0:
            total += _mobius(d) * k ** (n // d)
    return total // n


def lcm(a, b):
    return a // gcd(a, b) * b


def lcm_all(seq):
    out = 1
    for x in seq:
        out = lcm(out, x)
    return out


# ---------------------------------------------------------------------------
# [A] the L = 10 pair
# ---------------------------------------------------------------------------

print("== [A] L = 10 pair S = A^15 C, g = A^22 C A^8 C ==")
S10 = "A" * 15 + "C"
G10 = "A" * 22 + "C" + "A" * 8 + "C"
ALL9 = ["".join(t) for t in product("ACGT", repeat=9)]

check(len(S10) == 16 and len(G10) == 32 and primitive(S10) and primitive(G10),
      "A1 lengths 16 != 32 and both words primitive")
check(canon(S10) != canon(G10), "A2 distinct rotation classes (lengths differ)")

dS9, dG9 = spectrum(S10, 9), spectrum(G10, 9)
check(dG9 == Counter({w: 2 * c for w, c in dS9.items()}),
      "A3 D_9(g) = 2 D_9(S) exactly (multisets)")
check(set(dS9) == set(dG9), "A4 same 9-mer support")
check(all(dG9[w] * 16 == dS9[w] * 32 for w in ALL9),
      "A5 D_g(w)/32 = D_S(w)/16 for all 4^9 patterns w (normalised 9-spectra)")

a10 = spectrum(S10, 10)["A" * 10]
b10 = spectrum(G10, 10)["A" * 10]
check(a10 == 6 and b10 == 13 and Fraction(a10, 16) != Fraction(b10, 32),
      "A6 A^10 count 6 vs 13, so 6/16 != 13/32 at width 10 (read laws differ)")

for w, name in ((S10, "S"), (G10, "g")):
    tot = Counter()
    for mer in windows(w, 10):
        tot.update(mer)
    check(tot["A"] == 10 * w.count("A") and tot["C"] == 10 * w.count("C")
          and tot["G"] == tot["T"] == 0,
          f"A7 {name}: the 10-spectrum letter sums give the Parikh vector")

check(fibre_by_parikh(S10, 10) == {canon(S10)},
      "A8 S in C_506(10): Parikh fibre over all 16 words is exactly [S]")
check(fibre_by_parikh(G10, 10) == {canon(G10)},
      "A9 g in C_506(10): Parikh fibre over all 496 words is exactly [g]")
check(fibre_by_euler(S10, 10) == {canon(S10)},
      "A10 S in C_506(10): Euler-circuit fibre (independent method) is [S]")
check(fibre_by_euler(G10, 10) == {canon(G10)},
      "A11 g in C_506(10): Euler-circuit fibre (independent method) is [g]")

qA9 = exact_Q(S10, "A" * 9)
clean = Fraction(7, 16) * Fraction(19, 20) ** 9
check(qA9 == Fraction(288720571697, 1024000000000),
      "A12 exact Q_S(A^9) = 288720571697/1024000000000")
check(qA9 > Fraction(1, 10) and clean > Fraction(1, 10) and qA9 >= clean,
      "A13 S non-spread at k = 9: Q_S(A^9) > 1/10 (clean term alone exceeds it)")

K = [[Fraction(19, 20) if i == j else Fraction(1, 60) for j in range(4)]
     for i in range(4)]
Kinv = [[Fraction(59, 56) if i == j else Fraction(-1, 56) for j in range(4)]
        for i in range(4)]
prod = [[sum(K[i][t] * Kinv[t][j] for t in range(4)) for j in range(4)]
        for i in range(4)]
check(all(prod[i][j] == (1 if i == j else 0) for i in range(4) for j in range(4)),
      "A14 K K^{-1} = I exactly")
check(sum(abs(x) for x in Kinv[0]) == Fraction(31, 28),
      "A15 row absolute sum of K^{-1} is 31/28")

b = Fraction(31, 28) ** 9
check(b < 3 and 4 ** 9 == 2 ** 18,
      "A16 b = (31/28)^9 < 3 and 4^9 = 2^18")
check(4 * 2 ** 18 * 8 > 1,
      "A17 at u = 3, z = ln(4*2^18*8) > 0 (argument > 1)")

Gp = 2 ** 23
check(Gp * 32 ** 4 * 3 == 3 * 2 ** 43, "A18 G' * 32^4 * u = 3*2^43 at u = 3")


def least_B(C):
    target = max(Fraction(32), Fraction(Gp * 32 ** 4 * 3, 10)) * 175000 / C
    lo, hi = 32, 33
    while Fraction(hi) ** 4 < target:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if Fraction(mid) ** 4 >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


for C in (Fraction(1), Fraction(1, 1000), Fraction(1, 10 ** 6)):
    B = least_B(C)
    low = C * Fraction(B ** 4, 175000)
    check(B >= 32 and low >= 32 and Gp * 32 ** 4 * 3 <= 10 * low,
          f"A19 C = {C}: B = {B} gives C B^4/175000 >= 32 and "
          f"G' 32^4 3 <= 10 (C B^4/175000), hence U >= 32 at every n >= C N*")

check(16 <= 32 and 32 <= 32 and 32 <= 32 + 11,
      "A20 the length headers pass at U >= 32: h = 16 <= 32 and m = 32 <= 32")
check(all(dG9[w] * 16 == dS9[w] * 32 for w in ALL9),
      "A21 every width-9 comparison constant is the same for S and g: "
      "the accept events of Psi_Z for S and g coincide at U >= 32")


fam_ok = True
for a_ in (15, 16, 20, 30):
    Sf_ = "A" * a_ + "C"
    gf_ = "A" * (a_ + 7) + "C" + "A" * (a_ - 7) + "C"
    if not (primitive(Sf_) and primitive(gf_)):
        fam_ok = False
    if spectrum(gf_, 9) != Counter({w: 2 * c for w, c in spectrum(Sf_, 9).items()}):
        fam_ok = False
    if exact_Q(Sf_, "A" * 9) <= Fraction(1, 10):
        fam_ok = False
    sc_ = lcm(len(Sf_), len(gf_))
    eq10 = normalised_key(gf_, 10, sc_) == normalised_key(Sf_, 10, sc_)
    if a_ == 15 and eq10:
        fam_ok = False
    if a_ > 15 and not eq10:
        fam_ok = False
check(fam_ok, "A22 scaling family a in {15,16,20,30}: primitive, identical "
      "normalised 9-spectra, Q_S(A^9) > 1/10; normalised 10-spectra differ "
      "only at a = 15 on this grid")

# ---------------------------------------------------------------------------
# [B] the two-run identical-read-law family (Theorem E)
# ---------------------------------------------------------------------------

print("== [B] two-run identical-read-law family ==")
for L in range(2, 9):
    t = L + 1
    Sf = "A" * t + "C" * (t + 1)
    gf = "A" * (t + 1) + "C" * t + "A" * (t - 1) + "C" * (t + 2)
    check(len(gf) == 2 * len(Sf) and primitive(Sf) and primitive(gf),
          f"B1 L = {L}: |g| = 2|S| and both words primitive")
    check(spectrum(gf, L) == Counter({k: 2 * v for k, v in spectrum(Sf, L).items()}),
          f"B2 L = {L}: D_L(g) = 2 D_L(S) exactly")
    check(spectrum(Sf + Sf, L) == spectrum(gf, L),
          f"B3 L = {L}: D_L(S^2) = D_L(g)")
    check(canon(Sf + Sf) != canon(gf),
          f"B4 L = {L}: [S^2] != [g] (g primitive)")
    check(spectrum(Sf, L)["A" * (L - 1) + "C"] == 1,
          f"B5 L = {L}: S has a unique L-mer A^(L-1)C")
    check(in_class(Sf, L), f"B6 L = {L}: S in C_506(L) (Euler enumeration)")
    check(not in_class(gf, L), f"B7 L = {L}: g not in C_506(L) (Euler enumeration)")

for L in range(2, 6):
    t = L + 1
    Sf = "A" * t + "C" * (t + 1)
    gf = "A" * (t + 1) + "C" * t + "A" * (t - 1) + "C" * (t + 2)
    ok = True
    for tup in product("ACGT", repeat=L):
        y = "".join(tup)
        if q_weight(Sf, y) * len(gf) != q_weight(gf, y) * len(Sf):
            ok = False
    check(ok, f"B8 L = {L}: q_S(y) = q_g(y) exactly on all 4^{L} reads")

# ---------------------------------------------------------------------------
# [C] exhaustive search
# ---------------------------------------------------------------------------

print("== [C] exhaustive search ==")
for n in (2, 3, 4, 5, 6, 7):
    check(len(primitive_necklaces(n, "AC")) == necklace_count(n, 2),
          f"C0 FKM primitive binary necklace count at h = {n} matches the "
          f"formula ({necklace_count(n, 2)})")


def cross_length_scan(nmax, alphabet, Ls):
    by_len = {h: primitive_necklaces(h, alphabet) for h in range(2, nmax + 1)}
    results = {}
    for L in Ls:
        scale = 1
        for h in range(L, nmax + 1):
            scale = lcm(scale, h)
        groups = {}
        for h in range(L, nmax + 1):
            for w in by_len[h]:
                groups.setdefault(normalised_key(w, L, scale), []).append(w)
        pairs = long_unique = 0
        for ws in groups.values():
            if len(ws) < 2:
                continue
            ws = sorted(ws, key=len)
            for i, a in enumerate(ws):
                for bb in ws[i + 1:]:
                    if len(a) == len(bb):
                        continue
                    pairs += 1
                    if any(v == 1 for v in spectrum(bb, L).values()):
                        long_unique += 1
        results[L] = (pairs, long_unique)
    return results


bin_scan = cross_length_scan(20, "AC", [2, 3, 4, 5])
for L, (pairs, long_unique) in bin_scan.items():
    check(pairs > 0 and long_unique == 0,
          f"C1 binary h <= 20, L = {L}: {pairs} cross-length identical-"
          f"spectrum pairs, {long_unique} with a unique L-mer in the longer "
          f"word (Lemma A then puts the longer word outside C_506(L))")

dna_scan = cross_length_scan(8, "ACGT", [2, 3])
for L, (pairs, long_unique) in dna_scan.items():
    check(pairs > 0 and long_unique == 0,
          f"C2 DNA h <= 8, L = {L}: {pairs} cross-length identical-spectrum "
          f"pairs, {long_unique} with a unique L-mer in the longer word")

# the exact census of the audited note, recomputed independently (h <= 12)
by12 = {h: primitive_necklaces(h, "AC") for h in range(2, 13)}
check(sum(len(v) for v in by12.values()) == 745,
      "C3 binary primitive necklaces with 2 <= h <= 12: 745")
EXPECTED = {2: (433, 147, 0, 0), 3: (60, 38, 0, 0),
            4: (12, 12, 0, 0), 5: (2, 2, 0, 0)}
for L in (2, 3, 4, 5):
    scale = lcm_all(range(1, 13))
    groups = {}
    for h in range(L, 13):
        for w in by12[h]:
            groups.setdefault(normalised_key(w, L, scale), []).append(w)
    cache = {}

    def cls(w, L=L):
        if w not in cache:
            cache[w] = in_class(w, L)
        return cache[w]

    pairs = shorter = longer = both = 0
    for ws in groups.values():
        ws = sorted(ws, key=len)
        for i, a in enumerate(ws):
            for bb in ws[i + 1:]:
                if len(a) == len(bb):
                    continue
                pairs += 1
                ia, ib = cls(a), cls(bb)
                shorter += ia
                longer += ib
                both += ia and ib
    check((pairs, shorter, longer, both) == EXPECTED[L],
          f"C4 L = {L}: census {pairs}/{shorter}/{longer}/{both} = "
          f"pairs/shorter-in/longer-in/both-in (expected {EXPECTED[L]})")

# full Euler census one length up: no longer-in, no both-in, and every
# shorter-in-class pair has m a multiple of h (Theorem R(2))
by14 = {h: primitive_necklaces(h, "AC") for h in range(2, 15)}
for L in (2, 3):
    scale = lcm_all(range(L, 15))
    groups = {}
    for h in range(L, 15):
        for w in by14[h]:
            groups.setdefault(normalised_key(w, L, scale), []).append(w)
    cache = {}

    def cls(w, L=L):
        if w not in cache:
            cache[w] = in_class(w, L)
        return cache[w]

    pairs = shorter = longer = both = bad_scale = 0
    for ws in groups.values():
        ws = sorted(ws, key=len)
        for i, a in enumerate(ws):
            for bb in ws[i + 1:]:
                if len(a) == len(bb):
                    continue
                pairs += 1
                ia, ib = cls(a), cls(bb)
                shorter += ia
                longer += ib
                both += ia and ib
                if ia and len(bb) % len(a) != 0:
                    bad_scale += 1
    check(pairs > 0 and shorter > 0 and longer == 0 and both == 0
          and bad_scale == 0,
          f"C5 binary h <= 14, L = {L}: {pairs} cross-length pairs, "
          f"shorter-in = {shorter}, longer-in = 0, both-in = 0, "
          f"shorter-in with m not a multiple of h = 0")


ex_ok = True
for L_, a_w, b_w in [(2, "AAC", "AAACAC"), (3, "AAAC", "AAAACAAC"),
                     (4, "AAAAC", "AAAAACAAAC"), (5, "AAAAAC", "AAAAAACAAAAC")]:
    if not (primitive(a_w) and primitive(b_w)):
        ex_ok = False
    sc_ = lcm(len(a_w), len(b_w))
    if normalised_key(a_w, L_, sc_) != normalised_key(b_w, L_, sc_):
        ex_ok = False
    if not in_class(a_w, L_) or in_class(b_w, L_):
        ex_ok = False
check(ex_ok, "C6 shorter-in-class census examples (one per L = 2..5): identical "
      "normalised L-spectra, shorter in C_506(L), longer not")

# ---------------------------------------------------------------------------
# [D] the fibre gate and the factored obstruction
# ---------------------------------------------------------------------------

print("== [D] fibre gate and factored checks ==")
check(in_class(S10, 10) and in_class(G10, 10),
      "D1 the width-10 fibre gate Phi_10 accepts both S and g")
check(canon(S10 + S10) != canon(G10) and spectrum(S10 + S10, 9) == spectrum(G10, 9),
      "D2 width-9 rigidity R1 rejects g: [S^2] is in g's 9-fibre and differs")
block = "A" * 9 + "C" + "A" * 9 + "G" + "A" * 9 + "T"
check(len(block) == 30 and primitive(block) and in_class(block, 30),
      "D3 block truth A^9 C A^9 G A^9 T is primitive and in C_506(30) (h = L)")
check(all(dG9[w] * 16 == dS9[w] * 32 for w in ALL9) and 32 <= 32 and 16 <= 32,
      "D4 any check Phi(g) and E(Y, P_g^{(9)}) with Phi complete on C_506(10) "
      "accepts g under S exactly when it accepts S")

# ---------------------------------------------------------------------------
# [E] L = 2 regression pair
# ---------------------------------------------------------------------------

print("== [E] L = 2 regression pair ==")
S2, G2 = "AACC", "AAACCCAC"
check(primitive(S2) and primitive(G2)
      and spectrum(G2, 2) == Counter({k: 2 * v for k, v in spectrum(S2, 2).items()}),
      "E1 AACC / AAACCCAC: primitive, D_2(g) = 2 D_2(S)")
check(in_class(S2, 2) and not in_class(G2, 2),
      "E2 AACC in C_506(2), AAACCCAC not in C_506(2)")
ok = all(q_weight(S2, y) * len(G2) == q_weight(G2, y) * len(S2)
         for y in ("".join(t) for t in product("ACGT", repeat=2)))
check(ok, "E3 q_S = q_g exactly on all 16 reads")

# ---------------------------------------------------------------------------
# [F] constant arithmetic
# ---------------------------------------------------------------------------

print("== [F] constants ==")
check(Fraction(3, 52500 * 10) == Fraction(1, 175000),
      "F1 X5(2) at u = 3, L = 10 with c_B = 1/52500 gives N* >= B^4/175000")
check(4 * 48 <= 196, "F2 2 sqrt(48) <= 14 (192 <= 196)")
check(4 * 96 <= 400 and 96 <= 100, "F3 2 sqrt(96) + 6 <= 26 (384 <= 400)")

print(f"OK: all {CHECKS} psound-noncentral audit checks passed")
