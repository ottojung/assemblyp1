#!/usr/bin/env python3
"""Independent exact verifier for the audit of the near-periodic corner note.

#506 milestone 2, B = L slice, h = L, exactly epsilon = 1/20.
Standard library only; exact integer and Fraction arithmetic; no Monte Carlo.
It imports neither the audited verifier nor any other shipped verifier.

Checks:
  [A] toolbox brackets and ln C0 <= 26
  [B] the four exhibit words (sym, tamb, tie, rem): construction as advertised,
      primitivity by distinct rotations (not by divisor brute force), folds,
      M_T, u*, Delta*, (P-M1), global f*, exact folded total D
  [C] the front-end value on a clean read: inverse-channel per-position
      contributions -87/784 (agree) and 813/784 (disagree), and
      Z_h(S) = (900 n_dis(h) - 87 L)/784; strict minimum of n_dis at h = 2
  [D] Lemma M: worst slot 4435/6, gamma_max = 65/6 (equality, so the note's
      gamma needs to be strictly smaller), a strict gamma = 10 with its budget
  [E] the audited Lemma-M budget at gamma = 65/6 (base 676/9, slope 338/45)
  [F] Theorem E budget: gamma/M = 203/3000, base 659344/225, slope 329672/1125
  [F2] Theorem E proof step: on the tie cell max_kappa mu(bin 1, A) = 950
      exceeds 29M/60 + M/100 = 1480/3, so the displayed invocation of
      Lemma N (which bounds by max_kappa mu) does not give the needed line;
      the needed line E mu_sel <= mu(u*) + M/100 still holds
  [G] consensus scale N <= 3e9 N* at B = L
  [H] H_V exclusion at B = L, four-block exclusion (cyclic runs), excursion
      exclusion (no T letter)
"""
from fractions import Fraction as F

L = 2000
M = 1000
HDIV = [1, 2, 4, 5, 8, 10, 16]
C0 = 331 * 10 ** 8
LETTERS = 'ACGT'
PASS = []


def ok(tag, msg):
    PASS.append((tag, msg))
    print(f"[ok] [{tag}] {msg}")


# ------------------------------------------------------------------ words
def word(kind):
    """Build the exhibit by explicit position predicates (independent code)."""
    S = []
    for x in range(L):
        even = (x % 2 == 0)
        if kind == 'sym':
            ch = ('A' if x < 1500 else 'C') if even else ('C' if x < 500 else 'A')
        elif kind == 'tamb':
            ch = ('A' if x < 1000 else 'G') if even else ('A' if x < 1500 else 'C')
        elif kind == 'tie':
            ch = ('A' if x < 1000 else 'C') if even else 'A'
        elif kind == 'rem':
            ch = ('A' if x < 1800 else 'C') if even else ('C' if x < 200 else 'A')
        else:
            raise ValueError(kind)
        S.append(ch)
    return ''.join(S)


def primitive_by_rotations(S):
    """A circular word is primitive iff its L rotations are distinct."""
    rotations = {S[i:] + S[:i] for i in range(len(S))}
    return len(rotations) == len(S)


def fold(S, kappa, h=2):
    """n_{c,a}(kappa) = #{j : S_{c-kappa+jh} = a}; c = (x+kappa) mod h."""
    bins = [dict.fromkeys(LETTERS, 0) for _ in range(h)]
    for x, ch in enumerate(S):
        bins[(x + kappa) % h][ch] += 1
    return bins


def m_of_t(S, T, kappa):
    return sum(1 for y in range(len(S)) if S[y] == T[(y + kappa) % len(T)])


def ndis(S, h):
    return sum(1 for x in range(len(S)) if S[x] != S[(x + h) % len(S)])


def runs_cyclic(S):
    # number of maximal runs on the cycle
    return sum(1 for i in range(len(S)) if S[i] != S[i - 1])


# ---------------------------------------------------------------- [A]
assert (27 ** 7) >= (2 ** 10) * (10 ** 7)          # ln 2 <= 7/10
assert (27 ** 8) >= 2000 * (10 ** 8)               # ln 2000 <= 8
assert (27 ** 6) >= 331 * (10 ** 6)                # ln 331 <= 6
assert (27 ** 12) >= 10 ** 17                      # ln 10 <= 12/5
assert F(6) + 8 * F(12, 5) <= 26                   # ln C0 <= 26
assert 10 ** 6 <= (378 ** 2) * 7                   # 1/(2 sqrt 7) < 189/1000
ok('A', 'ln2<=7/10, ln2000<=8, ln331<=6, ln10<=12/5, lnC0<=26, 1/(2sqrt7)<189/1000')

# ---------------------------------------------------------------- [B]
CELLS = {k: word(k) for k in ('sym', 'tamb', 'tie', 'rem')}
FOLDS = {}
for name, S in CELLS.items():
    assert len(S) == L and set(S) <= set(LETTERS)
    assert primitive_by_rotations(S), name       # independent primitivity test
    f0, f1 = fold(S, 0), fold(S, 1)
    FOLDS[name] = (f0, f1)
    ok('B', f'{name}: primitive (all {L} rotations distinct)')

T = 'AC'
MARGIN = {name: [m_of_t(S, T, k) for k in (0, 1)] for name, S in CELLS.items()}
for name, mt in MARGIN.items():
    u = max(range(2), key=lambda k: mt[k])
    tied = mt.count(max(mt)) > 1
    delta = 0 if tied else min(mt[u] - mt[(u + s) % 2] for s in (1,))
    top = max(max(FOLDS[name][k][c].values()) for k in (0, 1) for c in range(2))
    fstar = F(top, M)
    D = sum(M - max(FOLDS[name][u][c].values()) for c in range(2))
    ok('B', f'{name}: M_T={tuple(mt)}, u*={u}, Delta*={delta}, global f*={fstar}, D(u*)={D}')

# advertised properties
f0, f1 = FOLDS['sym']
assert (MARGIN['sym'][0], MARGIN['sym'][1]) == (1000, 1000)
assert min(f0[0]['A'] - f0[0]['C'], f0[1]['A'] - f0[1]['C']) > 0
ok('B', 'sym M_T=(1000,1000), Delta*=0, unique A-majorities: R2-amb cell')

f0, f1 = FOLDS['tamb']
assert (MARGIN['tamb'][0], MARGIN['tamb'][1]) == (750, 750)
assert f0[0]['A'] == f0[0]['G'] == 500
ok('B', 'tamb M_T=(750,750), Delta*=0, bin0 tied A/G: R2-tie-amb cell')

f0, f1 = FOLDS['tie']
assert (MARGIN['tie'][0], MARGIN['tie'][1]) == (500, 1500)
assert (1500 - 500) ** 2 >= 25 * L * 8 // 4
assert f1[1]['A'] == f1[1]['C'] == 500 and f1[0]['A'] == 1000
ok('B', 'tie M_T=(500,1500), u*=1, Delta*=1000 (premise holds), bin1 tied: R2-tie-conc cell')

f0, f1 = FOLDS['rem']
assert (MARGIN['rem'][0], MARGIN['rem'][1]) == (1000, 1000)
assert min(f0[0]['A'] - f0[0]['C'], f0[1]['A'] - f0[1]['C']) > 0
assert max(f0[0]['A'], f0[1]['A']) == 900
ok('B', 'rem M_T=(1000,1000), Delta*=0, unique A-majorities 900/100: R2-amb remainder cell')

# ---------------------------------------------------------------- [C]
# inverse channel M_ch = K^{-1}: diagonal 59/56, off-diagonal -1/56
MCH = {(a, b): (F(59, 56) if a == b else F(-1, 56)) for a in LETTERS for b in LETTERS}


def position_value(c, d):
    return sum(MCH[(a, c)] * MCH[(b, d)]
               for a in LETTERS for b in LETTERS if a != b)


assert position_value('A', 'A') == F(-87, 784)
assert position_value('A', 'C') == F(813, 784)
ok('C', 'inverse-channel per position: agree -87/784, disagree 813/784')

NDIS = {}
for name, S in CELLS.items():
    nd = {h: ndis(S, h) for h in HDIV}
    NDIS[name] = nd
    assert nd[2] == min(nd.values()) and list(nd.values()).count(nd[2]) == 1
    Z2 = sum(position_value(S[x], S[(x + 2) % L]) for x in range(L))
    assert Z2 == F(900 * nd[2] - 87 * L, 784)
    ok('C', f'{name}: n_dis={nd}, strict min at 2; Z_2(S)=(900 n_dis-87L)/784')

# ---------------------------------------------------------------- [D]
ETA = F(45, 2)  # sqrt(h* M/4) at h*=2, M=1000: sqrt(500) < 45/2


def mu(n):
    return F(M, 60) + F(14, 15) * n


worst = max(mu(FOLDS['sym'][k][c][a]) + ETA
            for k in (0, 1) for c in range(2) for a in LETTERS)
assert worst == F(4435, 6)
gamma_max = F(750) - worst
assert gamma_max == F(65, 6)
ok('D', f'Lemma M worst mean+eta={worst}, gamma_max={gamma_max} (note uses gamma=65/6, equality not strict)')
gamma = F(10)  # strictly below gamma_max
assert worst < 750 - gamma
base = 2 * 16 * L * 10 * gamma * gamma / (M * M)
slope = 2 * 16 * L * gamma * gamma / (M * M)
assert base >= F(59, 2) and slope >= F(7, 10)
ok('D', f'strict gamma=10: base {base}>=59/2, slope {slope}>=7/10')

# ---------------------------------------------------------------- [E]
gamma = F(65, 6)
base = 2 * 16 * L * 10 * gamma * gamma / (M * M)
slope = 2 * 16 * L * gamma * gamma / (M * M)
assert base == F(676, 9) and slope == F(338, 45)
assert base >= F(59, 2) and slope >= F(7, 10)
ok('E', f'audited Lemma-M budget at gamma=65/6: base {base}>=59/2, slope {slope}>=7/10')

# ---------------------------------------------------------------- [F]
gfrac = F(3, 4) - F(29, 60) - F(1, 100) - F(189, 1000)
assert gfrac == F(203, 3000)
baseE = 2 * 16 * L * 10 * gfrac * gfrac
slopeE = 2 * 16 * L * gfrac * gfrac
assert baseE == F(659344, 225) and slopeE == F(329672, 1125)
assert baseE >= F(59, 2) and slopeE >= F(7, 10)
ok('F', f'Theorem E: gamma/M={gfrac}, base {baseE}>=59/2, slope {slopeE}>=7/10')

# ---------------------------------------------------------------- [F2]
# The tie cell at u*=1: bin 1 is tied A/C at u*, but under class 0 it is
# unanimous A.  Lemma N bounds by max_kappa mu, which is 950 there.
maxmu_tie = max(mu(FOLDS['tie'][k][1]['A']) for k in (0, 1))
mu_ustar = mu(FOLDS['tie'][1][1]['A'])  # u*=1, bin 1
assert maxmu_tie == 950
assert F(29 * M, 60) + F(M, 100) == F(1480, 3)
assert maxmu_tie > F(1480, 3)
assert mu_ustar + F(M, 100) == F(1480, 3)
ok('F2', f'max_kappa mu(bin1,A)={maxmu_tie} > 29M/60+M/100={F(1480,3)}; mu(u*)+M/100={F(1480,3)}')

# ---------------------------------------------------------------- [G]
C = 3 * 10 ** 9
# N <= 16 L s + 1, s <= t+1+ln L, N* >= 1e-8 L (t+ln L), t+ln L >= 10
ratio = 16 * 10 ** 8 * (1 + F(1, 10)) + 5000
assert ratio <= C
assert F(64, 3) * 10 ** 8 + 16667 <= C   # the audited note's weaker assertion
ok('G', f'N/N* <= {ratio} <= {C} at B=L')

# ---------------------------------------------------------------- [H]
assert not (L < L < 6 * L // 5) and not (L <= 9)  # H_V at B=L needs R1 or L<=9
for name, S in CELLS.items():
    assert 'T' not in S                       # excursion family needs a T marker
    assert runs_cyclic(S) > 4                # four-block words have <= 4 runs
ok('H', 'exhibit truths outside H_V; outside four-block (runs>4) and excursion (no T)')

print('OK: all near-periodic corner audit checks passed')
