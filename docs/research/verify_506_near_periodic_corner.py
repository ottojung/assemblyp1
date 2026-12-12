#!/usr/bin/env python3
"""Exact finite verifier for the near-periodic corner note (#506, milestone 2).

B = L slice, h = L, exactly epsilon = 1/20. Standard library only;
exact integer and Fraction arithmetic throughout (no Monte Carlo, no floats).

Checks:
  [A] toolbox rational brackets (e, ln2, ln2000, ln331, ln10, lnC0, sqrt7 bound)
  [B] the three exhibit words: folds, M_T, Delta*, P-M1 status, primitivity,
      Hdiv, lag-disagreement strict minimum at 2 (realisability half),
      global f* and the (H-GAP) gap sign (case (i) fails)
  [C] seed-template half of realisability: fold of (AC)^1000 is (A,C), minimal
      period 2
  [D] exact folded totals D (wrong-q, >= 2) for the three exhibits
  [E] Lemma M (max-mean decline) numbers for the sym and tamb exhibits:
      maxmu + 45/2 < 750, gamma, Hoeffding budget base + slopes
  [F] Theorem E (R2-tie-conc) general budget: envelope constant, base, slopes
  [G] consensus sample-scale fit N <= 3e9 N* at B = L
  [H] H_V exclusion (length-based) and four-block/excursion exclusion
      (cyclic runs > 4, no T) for the exhibit truths
"""
from fractions import Fraction as F

L = 2000
M = 1000
HDIV = [1, 2, 4, 5, 8, 10, 16]
C0 = 331 * 10**8
PASS = []


def ok(tag, msg):
    PASS.append((tag, msg))
    print(f"[ok] [{tag}] {msg}")


# ---------------------------------------------------------------- builders
def build_sym():
    S = [''] * L
    for x in range(0, 1500, 2):
        S[x] = 'A'
    for x in range(1500, 2000, 2):
        S[x] = 'C'
    for x in range(1, 500, 2):
        S[x] = 'C'
    for x in range(501, 2000, 2):
        S[x] = 'A'
    return ''.join(S)


def build_tamb():
    S = [''] * L
    for x in range(0, 1000, 2):
        S[x] = 'A'
    for x in range(1000, 2000, 2):
        S[x] = 'G'
    for x in range(1, 1500, 2):
        S[x] = 'A'
    for x in range(1501, 2000, 2):
        S[x] = 'C'
    return ''.join(S)


def build_tie():
    S = [''] * L
    for x in range(0, 1000, 2):
        S[x] = 'A'
    for x in range(1000, 2000, 2):
        S[x] = 'C'
    for x in range(1, 2000, 2):
        S[x] = 'A'
    return ''.join(S)


def build_rem():
    # high-fold R2-amb remainder: E=O as multisets (A^900 C^100), shifted blocks
    # evens: 0..1798 A (900), 1800..1998 C (100); odds: 1..199 C (100), 201..1999 A (900)
    S = [''] * L
    for x in range(0, 1800, 2):
        S[x] = 'A'
    for x in range(1800, 2000, 2):
        S[x] = 'C'
    for x in range(1, 200, 2):
        S[x] = 'C'
    for x in range(201, 2000, 2):
        S[x] = 'A'
    return ''.join(S)


def ev_odd(S):
    return [S[x] for x in range(0, L, 2)], [S[x] for x in range(1, L, 2)]


def counts(v):
    d = {'A': 0, 'C': 0, 'G': 0, 'T': 0}
    for a in v:
        d[a] += 1
    assert sum(d.values()) == M
    return d


def is_primitive(S):
    n = len(S)
    for d in range(1, n):
        if n % d == 0 and S[:d] * (n // d) == S:
            return False
    return True


def ndis(S, h):
    return sum(1 for x in range(L) if S[x] != S[(x + h) % L])


def divs(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def runs_cyclic(S):
    r = 1
    for i in range(1, len(S)):
        if S[i] != S[i - 1]:
            r += 1
    if S[0] == S[-1]:
        # first and last runs merge (S[0] run and S[-1] run are one)
        r -= 1
    return r


# ---------------------------------------------------------------- [A]
assert (27 ** 7) >= (2 ** 10) * (10 ** 7)  # ln2 <= 7/10
ok("A", "ln2<=7/10: 27^7 >= 2^10*10^7")
assert (27 ** 8) >= 2000 * (10 ** 8)  # ln2000 <= 8
ok("A", "ln2000<=8: 27^8 >= 2000*10^8")
assert (27 ** 6) >= 331 * (10 ** 6)  # ln331 <= 6
ok("A", "ln331<=6: 27^6 >= 331*10^6")
assert (27 ** 12) >= 10 ** 17  # ln10 <= 12/5
ok("A", "ln10<=12/5: 27^12 >= 10^17")
assert F(6) + 8 * F(12, 5) <= 26  # lnC0 <= 26
ok("A", "lnC0<=26: 6+96/5=25.2<=26")
assert 10 ** 6 <= (378 ** 2) * 7  # 1/(2sqrt7) < 189/1000
ok("A", "1/(2sqrt7)<189/1000: 10^6<=378^2*7")
assert (45 * 45) >= 4 * 500  # eta_CS=45/2 covers sqrt(h*M/4), h*=2, M=1000
ok("A", "eta_CS=45/2: 45^2>=2000 covers sqrt(500)")

# ---------------------------------------------------------------- [B]
CELLS = {'sym': build_sym(), 'tamb': build_tamb(), 'tie': build_tie(), 'rem': build_rem()}
FOLDS = {}
for name, S in CELLS.items():
    assert len(S) == L and set(S) <= set('ACGT')
    E, O = ev_odd(S)
    e, o = counts(E), counts(O)
    m0 = e['A'] + o['C']
    m1 = e['C'] + o['A']
    FOLDS[name] = (e, o, m0, m1)
    assert is_primitive(S), name
    ok("B", f"{name} primitive (brute force over proper divisors)")
    got = sorted([d for d in divs(L) if d < L and d <= 16])
    assert got == HDIV, got  # imported Hdiv at L=2000 (decline note Cor 3.2)
    assert 4 * 8 <= L  # 2<=Hmax: 4<=L/lnL since lnL<=8 ([A])
    nd = {h: ndis(S, h) for h in HDIV}
    assert nd[2] < min(v for h, v in nd.items() if h != 2), (name, nd)
    ok("B", f"{name} lag disagreements {nd}: strict min at h*=2 (selection realisability)")
    top = max(max(e.values()), max(o.values()))
    fstar = F(top, M)
    assert (M * F(3, 4) - top - F(M, 60)) < 0, name  # M(3/4-f*-1/60)<0 -> g<0
    ok("B", f"{name} f*={fstar}, M(3/4-f*-1/60)={M * F(3,4) - top - F(M,60)}<0: case (i) fails")

e_s, o_s, m0_s, m1_s = FOLDS['sym']
assert (m0_s, m1_s) == (1000, 1000)
assert min(e_s['A'] - e_s['C'], o_s['A'] - o_s['C']) > 0  # unique majorities
ok("B", "sym M_T=(1000,1000) Delta*=0, unique A-majorities (P-M1 holds): R2-amb cell")
e_t, o_t, m0_t, m1_t = FOLDS['tamb']
assert (m0_t, m1_t) == (750, 750)
assert e_t['A'] == e_t['G'] == 500 and e_t['A'] >= max(e_t['C'], e_t['T'])
ok("B", "tamb M_T=(750,750) Delta*=0, bin0 tied A/G (P-M1 fails): R2-tie-amb cell")
e_c, o_c, m0_c, m1_c = FOLDS['tie']
assert (m0_c, m1_c) == (500, 1500)
assert m1_c - m0_c == 1000 and (m1_c - m0_c) ** 2 >= 100000  # (P-Delta*) with ln2000<=8
assert o_c['A'] == 1000 and e_c['A'] == e_c['C'] == 500
ok("B", "tie M_T=(500,1500) u*=1 Delta*=1000 (premise holds), bin1 tied: R2-tie-conc cell")
e_r, o_r, m0_r, m1_r = FOLDS['rem']
assert (m0_r, m1_r) == (1000, 1000)
assert min(e_r['A'] - e_r['C'], o_r['A'] - o_r['C']) > 0  # unique majorities
assert max(e_r['A'], o_r['A']) == 900  # high fold: Lemma M inapplicable
ok("B", "rem M_T=(1000,1000) Delta*=0, unique A-majorities 900/100, (P-M1) holds: R2-amb remainder cell")

# ---------------------------------------------------------------- [C]
T = ['A' if i % 2 == 0 else 'C' for i in range(L)]  # (AC)^1000
TE, TO = [T[x] for x in range(0, L, 2)], [T[x] for x in range(1, L, 2)]
assert counts(TE) == {'A': 1000, 'C': 0, 'G': 0, 'T': 0}
assert counts(TO) == {'A': 0, 'C': 1000, 'G': 0, 'T': 0}
ok("C", "seed word (AC)^1000 folds to template (A,C) of minimal period 2 (seed realisability)")

# ---------------------------------------------------------------- [D]
# exact folded totals at u* (any maximiser; Delta*=0 cells: use class 0)
D = {}
D['sym'] = (M - e_s['A']) + (M - o_s['A'])
D['tamb'] = (M - e_t['A']) + (M - o_t['A'])
D['tie'] = (M - o_c['A']) + (M - e_c['A'])  # u*=1: bin0=odds, bin1=evens
D['rem'] = (M - e_r['A']) + (M - o_r['A'])
for name in CELLS:
    assert D[name] >= 2, name
    ok("D", f"{name} exact folded total at u* = {D[name]} >= 2 (wrong q; decline is correct)")


def mu(n):
    return F(M, 60) + F(14, 15) * n


# ---------------------------------------------------------------- [E] Lemma M exhibits (sym, tamb)
ETA = F(45, 2)  # CS noise bound sqrt(h*M/4), h*=2 (checked in [A])
for name in ('sym', 'tamb'):
    e, o, _, _ = FOLDS[name]
    worst = None
    for c, fold0, fold1 in ((0, e, o), (1, o, e)):
        for a in 'ACGT':
            tot = max(mu(fold0[a]), mu(fold1[a])) + ETA
            assert tot < 750, (name, c, a, tot)
            if worst is None or tot > worst[0]:
                worst = (tot, c, a)
    gamma = F(750) - worst[0]
    assert gamma == F(65, 6), (name, gamma)  # 750-(2150/3+45/2)=65/6
    ok("E", f"{name} Lemma-M gate: worst slot bin{worst[1]} {worst[2]} mean<={worst[0]}<750, gamma={gamma}")
    # Hoeffding budget: E_top = 2*N*gamma^2/M^2, N>=16*L*(u+7); base u=3, slope
    base = 2 * 16 * L * 10 * gamma * gamma / (M * M)
    assert base >= F(59, 2), (name, base)  # 0.7*3+26+7/5 = 59/2
    slope = 2 * 16 * L * gamma * gamma / (M * M)
    assert slope >= F(7, 10), (name, slope)
    ok("E", f"{name} budget: base {base}>=59/2, u-slope {slope}>=7/10 (covers all u>=3 at L=2000)")

# remainder cell: Lemma M must NOT apply (max-mean above gate in some slot)
e, o = FOLDS['rem'][0], FOLDS['rem'][1]
assert max(mu(e['A']), mu(o['A'])) + ETA >= 750
ok("E", "rem max-mean 856.7+22.5 above gate: Lemma M inapplicable (honest remainder)")

# ---------------------------------------------------------------- [F] Theorem E general budget
# gamma/M >= 3/4-29/60-1/100-189/1000 = 203/3000 (uses [A] sqrt7 bracket, M>=1)
gfrac = F(3, 4) - F(29, 60) - F(1, 100) - F(189, 1000)
assert gfrac == F(203, 3000), gfrac
baseE = 2 * 16 * L * 10 * gfrac * gfrac
assert baseE >= F(59, 2), baseE
slopeE = 2 * 16 * L * gfrac * gfrac
assert slopeE >= F(7, 10), slopeE
ok("F", f"Theorem-E budget: gamma/M>={gfrac}, base {baseE}>=59/2, u-slope {slopeE}>=7/10")
# L-monotonicity at fixed u: E_top = 32*L*(u+7)*gfrac^2 increases in L
assert 32 * (3 + 7) * gfrac * gfrac > 0
ok("F", "Theorem-E E_top increases in L (coefficient >0) and the gamma envelope is L-uniform via lnL>=7")

# ---------------------------------------------------------------- [G] sample-scale fit N <= 3e9 N*
# N <= 16*L*s+1, s = u+lnL <= t+1+lnL <= (4/3)(t+lnL); N* >= 1e-8*L*(t+lnL)
C = 3 * 10**9
# (64/3)*1e8 + 16667 <= 3e9, where 16667 covers the +1 via N*>=6e-5
assert F(64, 3) * 10**8 + 16667 <= C
ok("G", f"consensus scale fits N<={C} N* at B=L (exact envelope)")

# ---------------------------------------------------------------- [H] no proved-complete coverage for the exhibit truths
# H_V = ((H) cap R1 cap {L>=100}) u {L<=9}: h=L=2000 is in neither R1 (L<h<6L/5
# is empty for h=L) nor {L<=9}.
assert not (L < L < 6 * L / 5) and not (L <= 9)
ok("H", "exhibit truths (h=L=2000) lie outside H_V (needs R1 or L<=9)")
for name, S in CELLS.items():
    assert 'T' not in S  # three-marker excursion family needs T
    assert runs_cyclic(S) > 4  # four-block rotations have <= 4 cyclic runs
    ok("H", f"{name}: no T-letter (outside excursion family), {runs_cyclic(S)} cyclic runs (>4, outside four-block family)")

print("OK: all near-periodic corner checks passed")
