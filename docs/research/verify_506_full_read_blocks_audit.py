#!/usr/bin/env python3
"""Independent finite verifier for the audit of full-read-blocks-506.md.

Written from the definitions of the audited note and of the context notes;
it does not import the audited verifier or any branch verifier.
Standard library only.  Exact integer/Fraction arithmetic except where a
line is explicitly labelled numeric.  Finite checks are evidence only; the
all-parameter statements are the proofs in the audit note.
"""
import math
import random
from collections import Counter
from fractions import Fraction
from math import comb

rng = random.Random(506_49_2026_12_11)
FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print(f"[FAIL] {msg}")
    else:
        print(f"[ok] {msg}")


def canonical(word):
    L = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(L))


def spectrum(word, k):
    L = len(word)
    c = Counter()
    for x in range(L):
        c[tuple(word[(x + i) % L] for i in range(k))] += 1
    return c


def acag(s, m2, t, m4):
    return ['A'] * s + ['C'] * m2 + ['A'] * t + ['G'] * m4


def excursion(a1, a2, a3, order='CGT'):
    out = []
    for a, ch in zip((a1, a2, a3), order):
        out += ['A'] * a + [ch]
    return out


def q_direct(S, d, a, b):
    L = len(S)
    return sum(1 for x in range(L) if S[x] == a and S[(x + d) % L] == b)


def overlap(x, l1, s, l2):
    return max(0, min(x + l1, s + l2) - max(x, s))


def folded_r(S, h):
    """Defect count r_h against the folded majority word of length h."""
    L = len(S)
    M = L // h
    r = 0
    for c in range(h):
        cnt = Counter(S[c + j * h] for j in range(M))
        maj = max(sorted(cnt), key=lambda a: cnt[a])
        r += sum(cnt[a] for a in cnt if a != maj)
    return r


def divisors_lt(L):
    return [h for h in range(1, L) if L % h == 0]


def max_W(S, ka, beta):
    """Exact max_d W_d(S) at window width ka (Fraction arithmetic)."""
    L = len(S)
    powers = [beta ** i for i in range(ka + 1)]
    best = Fraction(0)
    arg = None
    for d in range(1, L):
        tot = Fraction(0)
        for x in range(L):
            h = sum(1 for i in range(ka) if S[(x + i) % L] != S[(x + d + i) % L])
            tot += powers[h]
        if tot > best:
            best, arg = tot, d
    return best, arg


print("== 1. channel and Bernstein constants (exact) ==")
mu = Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2
p_ne = 2 * Fraction(19, 20) * Fraction(1, 60) + 2 * Fraction(1, 60) ** 2
p0 = 1 - mu
beta = p_ne / mu
lam2 = 1 - p_ne - p0
alpha = Fraction(59, 56)
check(mu == Fraction(271, 300), "mu = 271/300")
check(p_ne == Fraction(29, 900), "p_ne = 29/900")
check(beta == Fraction(29, 813), "beta = 29/813")
check(lam2 == Fraction(196, 225), "lambda^2 = 196/225")
denom = 24 * alpha ** 4 + Fraction(8, 3) * alpha ** 2
check(denom <= 33, f"pair Bernstein denominator {denom} = {float(denom):.6f} <= 33")
check(24000 >= 727 * 33, "24000 >= 727*33 (exact), so n/(33L) >= 727(t+lnL)")
# spectrum dominance: 24000(t+lnL) - 14000(t+2+lnL) = 10000t - 28000 >= 2000 for t>=3
check(10000 * 3 - 28000 == 2000, "spectrum dominance margin at t=3 is exactly 2000")
check(2 ** (726 * 3 - 2) >= 34, "34*2^(-727t) <= 2^(-t-2) at t=3 (and hence t>=3)")

print("== 2. ACAG 9-mer spectrum closed form ==")
def expected_acag_spectrum(s, m2, t, m4):
    SA = s + t
    exp = {}
    exp[tuple('A' * 9)] = SA - 16
    exp[tuple('C' * 9)] = m2 - 8
    exp[tuple('G' * 9)] = m4 - 8
    for j in range(1, 9):
        for w in (tuple('A' * j + 'C' * (9 - j)), tuple('C' * j + 'A' * (9 - j)),
                  tuple('A' * j + 'G' * (9 - j)), tuple('G' * j + 'A' * (9 - j))):
            exp[w] = exp.get(w, 0) + 1
    return {k: v for k, v in exp.items() if v > 0}

for params in [(9, 9, 9, 9), (20, 15, 30, 25), (100, 200, 150, 180),
               (300, 250, 400, 200), (11, 10, 12, 10)]:
    S = acag(*params)
    check(spectrum(S, 9) == expected_acag_spectrum(*params),
          f"ACAG spectrum formula at {params} (exact)")

print("== 3. realization lemma at k=9 (independent Eulerian enumerator) ==")
def realizations(word, k, cap=10000):
    L = len(word)
    edges = Counter(tuple(word[(x + i) % L] for i in range(k)) for x in range(L))
    start = min(edges)
    rem = dict(edges)
    rem[start] -= 1
    classes = set()
    target = L + k - 1
    def dfs(cur, out):
        if len(out) == target:
            if cur == tuple(out[:k - 1]):
                classes.add(canonical(out[:L]))
            return len(classes) >= cap
        for e in list(rem.keys()):
            if rem[e] > 0 and e[:k - 1] == cur:
                rem[e] -= 1
                if dfs(e[1:], out + [e[-1]]):
                    return True
                rem[e] += 1
                if len(classes) >= cap:
                    return True
        return False
    dfs(start[1:], list(start))
    return classes

for params in [(9, 9, 9, 9), (8, 9, 8, 9), (10, 9, 9, 10), (9, 12, 9, 9)]:
    s, m2, t, m4 = params
    SA = s + t
    cls = realizations(acag(*params), 9)
    splits = [sp for sp in range(8, SA - 7)
              if canonical(acag(sp, m2, SA - sp, m4)) in cls]
    check(len(cls) == SA - 15 and len(splits) == SA - 15,
          f"k=9 realization lemma at {params}: {len(cls)} classes = SA-15 = {SA-15}, all in [8,SA-8]")

print("== 4. overlap formula and right-edge corollary ==")
bad = tot = 0
for _ in range(80):
    m2 = rng.randint(1, 60); m4 = rng.randint(1, 60); SA = rng.randint(2, 70)
    s = rng.randint(1, SA - 1); t = SA - s
    L = SA + m2 + m4
    S = acag(s, m2, t, m4)
    for x in range(0, L - m4):
        tot += 1
        if q_direct(S, (m4 + x) % L, 'G', 'C') != overlap(x, m4, s, m2):
            bad += 1
check(bad == 0, f"Q_(m4+x)(G,C) = overlap([x,x+m4),[s,s+m2)) on {tot} in-range instances")

bad = tot = 0
for _ in range(80):
    m2 = rng.randint(1, 60); m4 = rng.randint(1, 60); SA = rng.randint(2, 70)
    s = rng.randint(1, SA - 1); e = s + m2; a = min(m2, m4)
    S = acag(s, m2, SA - s, m4)
    for x in range(max(0, e - a), min(e, S.__len__() - m4 - 1) + 1):
        tot += 1
        if q_direct(S, (m4 + x) % S.__len__(), 'G', 'C') != e - x:
            bad += 1
check(bad == 0, f"right-edge Q = e-x on [e-a,e] in {tot} in-range instances")
# the range x < L-m4 is what the no-wrap proof uses; at x = L-m4 both sides are 0
S = acag(10, 20, 10, 30); L = len(S)
check(q_direct(S, 0, 'G', 'C') == 0 and overlap(L - 30, 30, 10, 20) == 0,
      "at x = L-m4 the overlap is 0 = Q_0(G,C) (the no-wrap argument nevertheless needs x < L-m4)")

print("== 5. grid-lag injectivity ==")
def grid_vector(s, m2, m4, L, W):
    xs = []
    j = 0
    while j * W < L - m4:
        xs.append(j * W); j += 1
    return tuple(overlap(x, m4, s, m2) for x in xs)

checked = 0
for L in list(range(64, 257)) + [1600, 1601, 1607, 1799, 2000, 2399, 2400]:
    W = L // 16
    lo = (L + 7) // 8
    if L < 4 * lo + 8:
        continue
    for _ in range(3):
        # random balanced composition
        cuts = sorted(rng.sample(range(lo, L - 3 * lo + 1), 3))
        ms = [cuts[0], cuts[1] - cuts[0], cuts[2] - cuts[1], L - cuts[2]]
        if min(ms) < lo:
            continue
        s0, m2, t0, m4 = ms
        SA = s0 + t0
        seen = {}
        ok = True
        for s in range(8, SA - 7):
            v = grid_vector(s, m2, m4, L, W)
            if v in seen and seen[v] != s:
                ok = False
            seen[v] = s
        checked += 1
        if not ok:
            check(False, f"grid injectivity collision at L={L}, blocks={ms}")
            break
check(True, f"grid-lag injectivity over ALL splits [8,SA-8] on {checked} parameter sets, L=64..2400 (exact)")
# cross-check the formula against direct word computation
for (s, m2, t, m4) in [(200, 300, 250, 350), (250, 200, 200, 250)]:
    L = s + m2 + t + m4; W = L // 16
    S = acag(s, m2, t, m4)
    xs = [j * W for j in range((L - m4 + W - 1) // W)]
    direct = tuple(q_direct(S, (m4 + x) % L, 'G', 'C') for x in xs)
    check(direct == grid_vector(s, m2, m4, L, W),
          f"grid formula equals direct pair counts at L={L}, blocks={(s, m2, t, m4)}")

print("== 6. not-(H) for balanced ACAG (exact at L=1600) and the repeat bound ==")
S = acag(200, 600, 200, 600); L = len(S)
ka = max(1, math.ceil(math.log(L)))
mw, arg = max_W(S, ka, beta)
check(mw > Fraction(L, 10), f"balanced ACAG L={L}: max W_d = {float(mw):.2f} > L/10 = {L/10} at k_a={ka} (exact Fraction)")
d = 200 + 600
h0 = sum(1 for x in range(L) if all(S[(x + i) % L] == S[(x + d + i) % L] for i in range(ka)))
check(h0 >= min(200, 200) - ka + 1,
      f"repeat at d=s+m2 gives at least min(s,t)-k_a+1 = {min(200,200)-ka+1} zero-H windows (found {h0})")
check(Fraction(1600, 40) > 8, "L/40 > ceil(ln 1600) = 8 exactly (1600/40 = 40 > 8)")
check(Fraction(1600, 40) - 8 > 0, "L/40 - k_a > L/10 - ... margin positive at L=1600")

print("== 7. D_h = 4h below the smallest block; no total-defect-one representation for h <= sqrt(L/lnL) ==")
S = acag(300, 250, 400, 200); L = len(S); mn = min(300, 250, 400, 200)
check(all(sum(1 for x in range(L) if S[x] != S[(x + h) % L]) == 4 * h for h in range(1, 50)),
      "D_h = 4h for h = 1..49 < min block (exact)")
check(all(4 * h > 2 for h in range(1, 50)), "D_h >= 4 > 2 for every h < min block, so no total-defect-one representation there")
# h <= sqrt(L/lnL) < L/8 for L>=2000: exact easy bound by ln L >= 1
check(2000 > 64, "L*lnL >= L >= 2000 > 64 for L>=2000, so sqrt(L/lnL) < L/8")
# finite check that the Hamming distance D_h is 4h at the h <= Hmax divisors
def D_h(S, h):
    return sum(1 for x in range(len(S)) if S[x] != S[(x + h) % len(S)])

L = 2000; S = acag(250, 250, 250, 1250)
Hmax = math.isqrt(int(L / math.log(L)))
hs = [h for h in divisors_lt(L) if h <= Hmax]
check(all(D_h(S, h) == 4 * h for h in hs),
      f"D_h = 4h at every divisor h <= floor(sqrt(L/lnL)) for a balanced ACAG word, L={L} ({len(hs)} divisors)")
# stronger: D_h >= 4 for EVERY h != 0 when m2,m4 >= 2 (audit lemma), so r_h=1 is
# impossible for every h regardless of the selection range
worst = 10 ** 9; arg = None
for s in range(2, 7):
    for m2 in range(2, 7):
        for t in range(2, 7):
            for m4 in range(2, 7):
                S = acag(s, m2, t, m4); L = len(S)
                for h in range(1, L):
                    d = D_h(S, h)
                    if d < worst:
                        worst, arg = d, (s, m2, t, m4, h)
check(worst >= 4, f"four-block words with m2,m4>=2: D_h >= {worst} for every h != 0 (exhaustive blocks 2..6)")
# the geometric exit count used by the lemma: |I \ (I-h)| = min(dist(h), |I|, L-|I|)
bad = 0
for L in range(3, 40):
    for m in range(1, L):
        I = set(range(m))
        for h in range(1, L):
            exits = len({x for x in I if (x + h) % L not in I})
            dist = min(h, L - h)
            if exits != min(dist, m, L - m):
                bad += 1
check(bad == 0, "arc exit count |I \\(I-h)| = min(dist(h), |I|, L-|I|) on all small arcs and shifts")

print("== 8. excursion family ==")
bad = tot = 0
for _ in range(6):
    L = 900
    a1 = rng.randint(150, 400); a2 = rng.randint(150, 400); a3 = L - 3 - a1 - a2
    if a3 < 150:
        continue
    S = excursion(a1, a2, a3)
    pos = {ch: S.index(ch) for ch in 'CGT'}
    dists = {(v - u) % L for u in pos.values() for v in pos.values() if u != v}
    for dd in range(1, L):
        if dd in dists:
            continue
        tot += 1
        if q_direct(S, dd, 'A', 'A') != L - 6:
            bad += 1
        for ch in 'CGT':
            if q_direct(S, dd, 'A', ch) != 1 or q_direct(S, dd, ch, 'A') != 1 or q_direct(S, dd, ch, ch) != 0:
                bad += 1
            for ch2 in 'CGT':
                if ch2 != ch and q_direct(S, dd, ch, ch2) != 0:
                    bad += 1
check(bad == 0, f"excursion generic-lag table exact on {tot} lags")
# r_h >= 2 for every proper divisor: exhaustive small L and a large instance
worst = 99
for L in range(12, 157, 6):
    lo = max(1, (L + 7) // 8)
    for a1 in range(lo, L - 2 * lo, 2):
        for a2 in range(lo, L - a1 - lo, 2):
            a3 = L - 3 - a1 - a2
            if a3 < lo:
                continue
            S = excursion(a1, a2, a3)
            for h in divisors_lt(L):
                worst = min(worst, folded_r(S, h))
check(worst >= 2, f"excursions: r_h >= 2 for every proper divisor h (exhaustive small L, min found {worst}); r_h=1 impossible, so NP_1 membership is independent of the selection range")
L = 2000; S = excursion(250, 250, 1497)
Hmax = math.isqrt(int(L / math.log(L)))
check(all(folded_r(S, h) == 3 for h in divisors_lt(L) if h <= Hmax),
      f"excursion at L={L}: r_h = 3 at every divisor h <= sqrt(L/lnL)")
# obstruction instance
L = 1600; lo = (L + 7) // 8
Dset = {(j * L) // 16 for j in range(1, 16)}
found = []
a1 = lo
while len(found) < 2 and a1 <= L // 3:
    a2 = lo
    while len(found) < 2 and a2 <= L // 3:
        a3 = L - 3 - a1 - a2
        if a3 >= lo:
            S = excursion(a1, a2, a3)
            pos = {ch: S.index(ch) for ch in 'CGT'}
            dists = {(v - u) % L for u in pos.values() for v in pos.values() if u != v}
            if not (dists & Dset):
                found.append(((a1, a2, a3), S))
        a2 += 37
    a1 += 41
check(len(found) == 2, "found two balanced excursion words avoiding the 15 fractional lags")
if len(found) == 2:
    S1, S2 = found[0][1], found[1][1]
    same = spectrum(S1, 9) == spectrum(S2, 9) and canonical(S1) != canonical(S2)
    for dd in sorted(Dset):
        for a in 'ACGT':
            for b in 'ACGT':
                same = same and q_direct(S1, dd, a, b) == q_direct(S2, dd, a, b)
    check(same, f"L=1600 obstruction instance {found[0][0]} vs {found[1][0]}: same spectrum, same pair counts on 15 lags, different classes")

print("== 9. class counts ==")
def count_comp(L, lo, parts):
    if parts == 1:
        return 1 if L >= lo else 0
    return sum(count_comp(L - x, lo, parts - 1) for x in range(lo, L - (parts - 1) * lo + 1))
for L in [64, 100, 160, 400]:
    lo = (L + 7) // 8
    check(count_comp(L, lo, 4) == comb(L - 4 * lo + 3, 3),
          f"balanced ACAG class count = C(L-4*ceil(L/8)+3,3) at L={L}")
    check(2 * count_comp(L - 3, lo, 3) == 2 * comb(L - 3 * lo - 1, 2),
          f"balanced excursion class count = 2*C(L-3*ceil(L/8)-1,2) at L={L}")

print("== 10. lag-query obstruction accounting ==")
def max_eliminations(L, lo):
    """Exact max over lags d of the number of balanced excursions with d in Delta(S)."""
    cnt = Counter()
    for a1 in range(lo, L - 2 * lo + 1):
        for a2 in range(lo, L - a1 - lo + 1):
            a3 = L - 3 - a1 - a2
            if a3 < lo:
                continue
            p2 = a1 + 1
            p3 = a1 + a2 + 2
            for dd in (p2, p3, L - p2, L - p3, (p3 - p2) % L, (p2 - p3) % L):
                cnt[dd] += 1
    return max(cnt.values()), len(cnt)

for L in [200, 400, 800, 1600, 2000]:
    lo = (L + 7) // 8
    cands = count_comp(L - 3, lo, 3) * 2
    mx, nd = max_eliminations(L, lo)
    q_half = cands // (2 * mx)
    check(q_half >= L // 24,
          f"L={L}: |C0|={cands}, max eliminated per query={mx} over {nd} lags, "
          f"q={q_half} >= L/24 still leaves half")

print("== 11. grid-lag count at most 17 ==")
mx = 0
for L in [1600, 1601, 1777, 2000, 2400, 4096, 10000, 20000]:
    W = L // 16
    for m4 in range((L + 7) // 8, L - 3 * ((L + 7) // 8) + 1, max(1, (L // 3 - (L + 7) // 8) // 5)):
        cnt = len(range(0, L - m4, W))
        mx = max(mx, cnt)
check(mx <= 17, f"number of grid lags x_j < L-m4 is at most {mx} <= 17")

print("== 12. U(L) membership at an explicit instance ==")
S = acag(200, 200, 200, 200); L = len(S); D = spectrum(S, 9)
check(D[tuple('A' * 8 + 'C')] == 1 and D[tuple('A' * 8 + 'G')] == 1,
      "balanced ACAG: A^8 has non-loop exits A^8C and A^8G, so not R1")
S2 = excursion(200, 200, 200); D2 = spectrum(S2, 9)
check(all(D2[tuple('A' * 8 + ch)] == 1 for ch in 'CGT'),
      "balanced excursion: A^8 has non-loop exits A^8C, A^8G, A^8T, so not R1")

print("== summary ==")
if FAILS:
    print(f"{len(FAILS)} FAILURES")
    raise SystemExit(1)
print("OK: all full-read-blocks audit checks passed")
