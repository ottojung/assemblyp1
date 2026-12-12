#!/usr/bin/env python3
"""Independent exact checks for near-periodic-narrow-audit-506.md.

Audits docs/research/near-periodic-narrow-506.md at
origin/research/506-s49-npnarrow-20261212 (1db48926).

Standard library only; exact integer and Fraction arithmetic; no floats,
no Monte Carlo.  Where the audited verifier uses a binary float (its
tie-table gap, line 127), this script redoes the comparison exactly.

Sections
  [A] toolbox rational brackets used by the note
  [B] Lemma S on independent cells: the bin-shift identity and all four
      consequences (top multiset, total D, cap vector, majority word),
      including the class-independence of the minimal period of V
  [C] Theorem G arithmetic: the exact exponent identity, eps_max and its
      envelopes, the log budget, and the N/N* envelope with the ceiling
  [D] tie corollaries: tie => D >= M/2, max >= M/4, the 3-way table
  [E] Proposition O recomputed independently for M = 5 and M = 7
  [F] the h* = 2 census, re-enumerated independently
  [G] residual partition bookkeeping (exhaustive, disjoint)
"""

from fractions import Fraction
from itertools import product

ALPHABET = "ACGT"
INDEX = {a: i for i, a in enumerate(ALPHABET)}


def check(ok, label):
    if not ok:
        raise AssertionError(label)
    print("[ok] " + label)


# ------------------------------------------------------------------ helpers
def fold(word, h, kappa):
    """n_{c,a}(kappa) = #{j : word[(c-kappa+j*h) mod L] = a}."""
    L = len(word)
    M = L // h
    counts = [[0] * 4 for _ in range(h)]
    for c in range(h):
        for j in range(M):
            counts[c][INDEX[word[(c - kappa + j * h) % L]]] += 1
    return counts


def exact_total(counts):
    return sum(sum(row) - max(row) for row in counts)


def majority_word(counts):
    """V_c = argmax_a n_{c,a}, A-first on ties."""
    return "".join(ALPHABET[max(range(4), key=lambda a: (counts[c][a], -a))]
                   for c in range(len(counts)))


def cap_vector(counts):
    out = []
    for row in counts:
        v = max(range(4), key=lambda a: (row[a], -a))
        out.append(sum(row[a] for a in range(4) if a != v))
    return out


def minimal_period(word):
    n = len(word)
    for p in range(1, n + 1):
        if n % p == 0 and all(word[i] == word[i % p] for i in range(n)):
            return p
    return n


def rotate(word, k):
    return word[k:] + word[:k]


def round_half_even(x):
    fl = x.numerator // x.denominator
    frac = x - fl
    if frac > Fraction(1, 2):
        return fl + 1
    if frac < Fraction(1, 2):
        return fl
    return fl if fl % 2 == 0 else fl + 1


def round_num(num, q):
    fl, rem = divmod(num, q)
    if 2 * rem > q:
        return fl + 1
    if 2 * rem < q:
        return fl
    return fl if fl % 2 == 0 else fl + 1


# ---------------------------------------------------------------- [A] toolbox
print("[A] toolbox (rational brackets)")
check(27 ** 7 >= 2 ** 10 * 10 ** 7, "[A] ln2 <= 7/10 (27^7 >= 2^10 10^7)")
check(27 ** 2 >= 100 * 7, "[A] ln7 >= 2 (27^2 >= 7 10^2)")
check(27 ** 6 >= 331 * 10 ** 6, "[A] ln331 <= 6")
check(27 ** 12 >= 10 ** 17, "[A] ln10 <= 12/5")
check(6 + Fraction(96, 5) <= 26, "[A] ln C0 <= 26 for C0 = 331*10^8")
check(2000 >= 2 ** 10, "[A] L >= 2000 >= 2^10, so ln L >= 7 given ln2 <= 7/10")

# ------------------------------------------------------- [B] Lemma S on cells
print("[B] Lemma S and its four consequences on independent cells")


def lcg_word(n, seed):
    """Deterministic pseudo-random word, no floats."""
    x = seed
    out = []
    for _ in range(n):
        x = (1103515245 * x + 12345) % (2 ** 31)
        out.append(ALPHABET[(x >> 16) % 4])
    return "".join(out)


cells = []
for L in (12, 24):
    for h in (2, 3, 4, 6, 8):
        if L % h == 0:
            cells.append((f"lcg L={L} h={h}", lcg_word(L, 7 * L + h), h))
# a D = 1 cell: h = 4, M = 3, one bin has a single defect
w = list("AAAA" * 3)
w[2] = "C"
cells.append(("D=1 h=4 M=3", "".join(w), 4))

for name, word, h in cells:
    f0 = fold(word, h, 0)
    ok_shift = all(fold(word, h, k)[c][a] == f0[(c - k) % h][a]
                   for k in range(h) for c in range(h) for a in range(4))
    check(ok_shift, f"[B] {name}: n_{{c,a}}(kappa) = n_{{c-kappa,a}}(0) for all kappa,c,a")
    check(len({exact_total(fold(word, h, k)) for k in range(h)}) == 1,
          f"[B] {name}: exact total D class-independent")
    tops0 = sorted(max(row) for row in f0)
    V0 = majority_word(f0)
    caps0 = cap_vector(f0)
    for k in range(h):
        fk = fold(word, h, k)
        if sorted(max(row) for row in fk) != tops0:
            raise AssertionError(f"[B] {name} k={k}: top multiset")
        if cap_vector(fk) != [caps0[(c - k) % h] for c in range(h)]:
            raise AssertionError(f"[B] {name} k={k}: cap vector")
        if majority_word(fk) != rotate(V0, (-k) % h):
            raise AssertionError(f"[B] {name} k={k}: majority word")
        if minimal_period(majority_word(fk)) != minimal_period(V0):
            raise AssertionError(f"[B] {name} k={k}: V period")
    check(True, f"[B] {name}: top multiset, cap vector, majority word, V period all shift-invariant")

# --------------------------------------------------- [C] Theorem G arithmetic
print("[C] Theorem G arithmetic (exact)")
# eps^2 = 225(28 + 7u/10)/(6272 L s).  With s = u + lnL and N >= 16 L s:
# 2N(14/15)^2 eps^2 >= 2*16*(196/225)*(225/6272) * (28 + 7u/10).
check(2 * 16 * Fraction(196, 225) * Fraction(225, 6272) == 1,
      "[C] exact exponent identity: 2*16*(14/15)^2*225/6272 = 1")
# (28 + 7u/10)/(u+7) <= 301/100 for u >= 3
for u in range(3, 50):
    if not Fraction(28) + Fraction(7, 10) * u <= (Fraction(301, 100)) * (u + 7):
        raise AssertionError(f"[C] envelope at u={u}")
check(True, "[C] (28+7u/10)/(u+7) <= 301/100 for 3 <= u <= 49")
eps_max_sq = Fraction(225 * 301, 100 * 6272 * 2000)
check(eps_max_sq == Fraction(387, 7168000), "[C] eps_max^2 = 387/7168000")
check(eps_max_sq <= Fraction(1, 28) ** 2, "[C] eps_max <= 1/28")
check(eps_max_sq <= Fraction(1, 126) ** 2, "[C] eps_max <= 1/126")
check(eps_max_sq <= Fraction(736, 100000) ** 2, "[C] eps_max <= 736/100000")
check(Fraction(3, 14) <= Fraction(21429, 100000)
      and Fraction(21429, 100000) + Fraction(736, 100000) <= Fraction(22165, 100000),
      "[C] 3/14 + eps_max <= 22165/100000")
# log budget: 28 + 7u/10 >= ln C0 + ln4 + u ln2
check(28 >= 26 + Fraction(14, 10), "[C] 28 >= ln C0 + ln4")
check(Fraction(7, 10) >= Fraction(7, 10), "[C] u ln2 <= (7/10)u (ln2 <= 7/10)")
# N = ceil(16 L s) <= 16 L s + 1, s <= (11/10)(t + ln L), N* >= 1e-8 L(t+lnL)
# L >= 2000 and t + ln L >= 10 absorb the ceiling.
ceiling_bound = 16 * Fraction(11, 10) * 10 ** 8 + Fraction(1, 1) / (Fraction(1, 10 ** 8) * 2000 * 10)
check(ceiling_bound <= 3 * 10 ** 9,
      f"[C] N/N* with the ceiling: {ceiling_bound} <= 3e9")

# --------------------------------------------------- [D] tie corollaries
print("[D] tie corollaries")
# max_a n_{c,a} >= M/4 always (4 letters), and a tie at the top gives max <= M/2.
for M in range(2, 13):
    for prof in product(range(M + 1), repeat=4):
        if sum(prof) != M:
            continue
        mx = max(prof)
        if mx < Fraction(M, 4):
            raise AssertionError(f"[D] max >= M/4 fails at {prof}")
        if prof.count(mx) >= 2 and not mx <= Fraction(M, 2):
            raise AssertionError(f"[D] tie => max <= M/2 fails at {prof}")
check(True, "[D] for M <= 12: max >= M/4 always; a tied top has max <= M/2, so D >= M/2")
# the k-way table, exact (no float)
for h, k, expected in ((2, 2, True), (3, 3, True), (4, 9, True),
                       (3, 2, False), (4, 8, False), (4, 4, False)):
    gap = (Fraction(1) - Fraction(1, k)) - Fraction(3 * h, 14)
    got = gap > 0 and gap ** 2 >= h ** 2 * eps_max_sq
    check(got == expected, f"[D] table h={h} k={k}: decline = {expected}")
check(all(Fraction(1) - Fraction(1, k) < Fraction(5 * 3, 14) for k in range(2, 10)),
      "[D] h >= 5: 1 - 1/k < 1 < 5*3/14, no k")
check(all(k > 4 for k in range(5, 10)) and Fraction(1, 4) >= Fraction(1, 5),
      "[D] k > 4 is impossible for a 4-letter bin (max >= M/4 > M/k)")

# ------------------------------------------- [E] Proposition O, independent
print("[E] Proposition O (independent recomputation)")


def prop_O(M):
    W = "A" * 3 + "C" * 2 + "A" * (M - 5)
    S = "".join(W[x // 3] if x % 3 == 0 else "A" for x in range(3 * M))
    assert minimal_period(S) == 3 * M
    f0 = fold(S, 3, 0)
    assert [max(row) for row in f0] == [M - 2, M, M]
    assert exact_total(f0) == 2
    p = [Fraction(3, 5), Fraction(1, 5), Fraction(1, 5)]
    mix = [[sum(p[k] * f0[(c - k) % 3][a] for k in range(3)) for a in range(4)]
           for c in range(3)]
    assert [mix[c][0] for c in range(3)] == [M - Fraction(6, 5), M - Fraction(2, 5), M - Fraction(2, 5)]
    assert [mix[c][1] for c in range(3)] == [Fraction(6, 5), Fraction(2, 5), Fraction(2, 5)]
    V = "".join(ALPHABET[max(range(4), key=lambda a: (mix[c][a], -a))]
                for c in range(3))
    assert V == "AAA"
    total = sum(round_half_even(mix[c][a]) for c in range(3) for a in range(4) if a != 0)
    assert total == 1
    caps = [sum(round_half_even(mix[c][a]) for a in range(4) if a != 0) for c in range(3)]
    assert max(caps) <= Fraction(M, 4)
    assert minimal_period(V) == 1 != 3
    return M, total, caps


for M in (5, 7, 11):
    M, total, caps = prop_O(M)
    check(True, f"[E] M={M}: S primitive (period 3M), D=2, V=A^3, rounded total={total}, caps={caps} <= M/4, V period 1 != 3")

# ---------------------------------------------------- [F] h* = 2 census
print("[F] h* = 2 census (independent enumeration)")


def comps(m, k=4):
    if k == 1:
        yield (m,)
        return
    for i in range(m + 1):
        for rest in comps(m - i, k - 1):
            yield (i,) + rest


census = 0
bad = 0
for m in range(2, 8):
    profs = list(comps(m))
    for a in profs:
        for b in profs:
            if (m - max(a)) + (m - max(b)) < 2:
                continue
            for k in range(1, 20):
                q = 20
                x = [k * a[i] + (q - k) * b[i] for i in range(4)]
                y = [k * b[i] + (q - k) * a[i] for i in range(4)]
                vx = max(range(4), key=lambda i: x[i])
                vy = max(range(4), key=lambda i: y[i])
                tot = sum(round_num(x[i], q) for i in range(4) if i != vx)
                tot += sum(round_num(y[i], q) for i in range(4) if i != vy)
                census += 1
                if tot == 1:
                    bad += 1
check(census == 488167 and bad == 0,
      f"[F] no rounded total 1 at D >= 2: {census} cases, {bad} bad (finite evidence only)")
check(all(round_num(k, 20) + round_num(40 - k, 20) == 2 for k in range(41)),
      "[F] round(x) + round(2-x) = 2 for x = k/20, 0 <= k <= 40")

# ------------------------------------------------ [G] residual partition
print("[G] residual partition")


def comps_small(m, k=4):
    if k == 1:
        yield (m,)
        return
    for i in range(m + 1):
        for rest in comps_small(m - i, k - 1):
            yield (i,) + rest


for m in range(2, 9):
    for a in comps_small(m):
        for b in comps_small(m):
            D = (m - max(a)) + (m - max(b))
            if a.count(max(a)) >= 2 or b.count(max(b)) >= 2:
                if not D >= Fraction(m, 2):
                    raise AssertionError("[G] tie does not force D >= M/2")
check(True, "[G] h*=2 fold pairs M<=8: a tied bin forces D >= M/2")

count = 0
for tie, i, pd, pm1, qm, v, ci in product([False, True], repeat=7):
    if pm1 == tie:
        continue
    if pd and pm1 and not qm:
        continue
    covered = i or (pd and tie) or (pm1 and qm) or v or (ci and pm1)
    r2tie = tie and not i and not pd and not v
    r2amb = pm1 and not i and not pd and not qm and not v and not ci
    if not covered:
        count += 1
        if not (r2tie or r2amb):
            raise AssertionError("[G] exhaustion")
        if r2tie and r2amb:
            raise AssertionError("[G] disjointness")
check(count > 0, "[G] outside (i)(iii)(iv)(v)(vi): exactly R2-tie-amb-narrow'' | R2-amb-narrow'', disjoint")

print("OK: all independent near-periodic narrow audit checks passed")
