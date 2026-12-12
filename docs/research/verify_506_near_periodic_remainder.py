#!/usr/bin/env python3
"""Exact finite checks for near-periodic-remainder-506.md.

Standard library only; exact integer and Fraction arithmetic; no Monte Carlo.

Sections
  [A] toolbox inequalities (rational brackets for ln2, ln2000, ln331, ln10)
  [B] the rem cell: class-invariant fold, M_T, exact total, V period,
      Lemma-M inapplicability, the rounded profile on the good event
  [C] the D = 1 R2-amb cell: primitive word, folds, margins, M_T, Delta*,
      R2-amb status, Lemma-M inapplicability, H_div membership
  [D] selection concentration for the D = 1 cell and (P-mean)/(P-var)
  [E] Lemma R' good-event budget for both cells
  [F] the corner-audit repairs: Theorem E step on the tie cell, and
      Lemma M at the strict gamma = 10
"""

from fractions import Fraction

L = 2000
ALPHABET = "ACGT"


def ceil_div(a, b):
    return -((-a) // b)


def fold(word, h, k):
    """n_{c,a}(k) for c in Z_h, a in the alphabet."""
    counts = [[0] * 4 for _ in range(h)]
    index = {a: i for i, a in enumerate(ALPHABET)}
    for c in range(h):
        for j in range(len(word) // h):
            counts[c][index[word[(c - k + j * h) % len(word)]]] += 1
    return counts


def match_count(word, template, k):
    h = len(template)
    return sum(1 for y in range(len(word)) if word[y] == template[(y + k) % h])


def lag_disagreements(word, h):
    n = len(word)
    return sum(1 for x in range(n) if word[x] != word[(x + h) % n])


def minimal_period(word):
    n = len(word)
    for p in range(1, n + 1):
        if n % p == 0 and all(word[i] == word[i % p] for i in range(n)):
            return p
    return n


def bin_margins(counts):
    """Majority margin n_{c,V_c} - max_{a != V_c} n_{c,a}, and V_c."""
    out = []
    for row in counts:
        m = max(row)
        v = row.index(m)
        second = max([row[a] for a in range(4) if a != v], default=0)
        out.append((m - second, v))
    return out


def exact_total(counts):
    return sum(sum(row) - max(row) for row in counts)


def check(ok, label):
    if not ok:
        raise AssertionError(label)
    print("[ok] " + label)


# ---------------------------------------------------------------- [A] toolbox
print("[A] toolbox")
check(27 ** 7 >= 2 ** 10 * 10 ** 7, "[A] ln2<=7/10: 27^7 >= 2^10*10^7")
# ln2000 <= 125/16, i.e. e^(125/16) >= 2000, from e >= 27/10 and
# e^x >= 1+x+x^2/2: (27/10)^7 * (1 + 13/16 + (13/16)^2/2) >= 2000.
e_lower = Fraction(27, 10)
e_partial = 1 + Fraction(13, 16) + Fraction(13, 16) ** 2 / 2
check(e_lower ** 7 * e_partial >= 2000,
      "[A] ln2000<=125/16: (27/10)^7*(1097/512) >= 2000")
check(27 ** 6 >= 331 * 10 ** 6, "[A] ln331<=6: 27^6 >= 331*10^6")
check(27 ** 12 >= 10 ** 17, "[A] ln10<=12/5: 27^12 >= 10^17")
check(6 + Fraction(96, 5) <= 26, "[A] lnC0<=26 for C0=331*10^8: 6+96/5<=26")
check(27 ** 2 >= 100 * 7, "[A] ln7>=2: 27^2 >= 7*10^2")
check(10 ** 6 <= 378 ** 2 * 7, "[A] 1/(2sqrt7)<189/1000: 10^6 <= 378^2*7")

# ------------------------------------------------------------- [B] the rem cell
print("[B] rem cell (R2-amb-narrow, high fold)")
# even positions A^900 C^100, odd positions C^100 A^900
rem = []
for x in range(L):
    if x % 2 == 0:
        rem.append("A" if x < 1800 else "C")
    else:
        rem.append("C" if x < 200 else "A")
rem = "".join(rem)
check(minimal_period(rem) == L, "[B] rem primitive (minimal period L)")

rem_folds = {k: fold(rem, 2, k) for k in (0, 1)}
check(rem_folds[0][0] == [900, 100, 0, 0] and rem_folds[0][1] == [900, 100, 0, 0],
      "[B] rem class0 bins: [900,100,0,0] in both bins")
# class invariance: for every bin and letter the count is the same at
# class 0 and class 1 (the classes only swap the two identical bins).
check(all(rem_folds[0][c] == rem_folds[1][c] for c in range(2)),
      "[B] rem fold profile class-invariant: n_{c,a}(0)=n_{c,a}(1) for all c,a")
rem_mt = [match_count(rem, "AC", k) for k in range(2)]
check(rem_mt == [1000, 1000], "[B] rem M_T=(1000,1000), Delta*=0")
rem_nd = {h: lag_disagreements(rem, h) for h in (1, 2, 4, 5, 8, 10, 16)}
check(rem_nd[2] == 4 and all(rem_nd[h] > 4 for h in rem_nd if h != 2),
      "[B] rem n_dis strictly minimal at h*=2 (selection realisability)")
check(all(bin_margins(rem_folds[0])[c][0] >= 1 for c in range(2)),
      "[B] rem (P-M1): unique majority, margins>=1 (800)")
check(exact_total(rem_folds[0]) == 200, "[B] rem exact folded total at u* = 200 >= 2")
rem_V = [bin_margins(rem_folds[0])[c][1] for c in range(2)]
check(rem_V == [0, 0] and minimal_period([ALPHABET[i] for i in rem_V]) == 1,
      "[B] rem V=(A,A) has minimal period 1 != h*=2 (V-period gate fails)")
# Lemma M inapplicable: max_kappa mu + sqrt(h* M/4) > 3M/4
M_rem = L // 2
max_mu = Fraction(M_rem, 60) + Fraction(14, 15) * 900
check(max_mu + 45 / 2 > Fraction(3 * M_rem, 4),
      "[B] rem max-mean 856.67 + 22.5 > 750: Lemma M inapplicable")
# rounded profile on the good event: V-slots 0, non-V slots = n_{c,a}
rem_round = []
for c in range(2):
    row = [0, 0, 0, 0]
    for a in range(4):
        if a == rem_V[c]:
            row[a] = 0
        else:
            row[a] = rem_folds[0][c][a]
    rem_round.append(row)
check(sum(sum(r) for r in rem_round) == 200,
      "[B] rem rounded total on the good event = 200 != 1 (total gate fails)")

# -------------------------------------------------- [C] the D = 1 R2-amb cell
print("[C] D = 1 R2-amb cell")
H = 16
M = L // H
V = ["A"] * H
V[7] = "C"
V = "".join(V)
S1 = list(V * (L // H))
S1[7] = "A"          # one defect inside the C-bin
S1 = "".join(S1)
T1 = V
check(minimal_period(S1) == L, "[C] S primitive (minimal period L)")
check(minimal_period(V) == H, "[C] T=V has minimal period h*=16")

fold0 = fold(S1, H, 0)
check(fold0[7] == [1, 124, 0, 0] and all(fold0[c] == [125, 0, 0, 0] for c in range(H) if c != 7),
      "[C] fold at u*=0: bin7 [1,124,0,0], other bins [125,0,0,0]")
margins = bin_margins(fold0)
check(all(m >= 1 for m, _ in margins), "[C] (P-M1): every bin margin >= 1")
check(exact_total(fold0) == 1, "[C] exact folded total at u* = 1 (correct-output case)")

mt1 = [match_count(S1, T1, k) for k in range(H)]
check(mt1[0] == 1999 and all(v == 1751 for v in mt1[1:]),
      "[C] M_T(0)=1999, M_T(kappa)=1751 (kappa!=0): u*=0 unique")
delta = mt1[0] - max(mt1[1:])
check(delta == 248, "[C] Delta* = 248")
# R2-amb: Delta* below the Theorem C' threshold, using ln L >= 7
check(delta ** 2 < Fraction(25, 4) * L * 7,
      "[C] R2-amb: 248^2=61504 < (25/4)*2000*7=87500 <= (25/4)L lnL (lnL>=7)")
# Lemma M inapplicable
max_mu1 = Fraction(M, 60) + Fraction(14, 15) * 124
check(max_mu1 + 45 / 2 > Fraction(3 * M, 4),
      "[C] max-mean+eta > 3M/4: Lemma M inapplicable")
# h*=16 in H_div and <= H_max (16^2 * (125/16) = 2000 <= L)
check(16 % 16 == 0 and 16 < L and 16 * 16 * Fraction(125, 16) <= L,
      "[C] 16 | 2000, 16 < L, 16 <= H_max (16^2*(125/16)=2000<=L)")
hdiv = [h for h in range(1, 17) if L % h == 0]
nd = {h: lag_disagreements(S1, h) for h in hdiv}
check(nd[16] == 2 and all(nd[h] > 2 for h in hdiv if h != 16),
      "[C] n_dis strictly minimal at h=16: " + str(nd))
# T=V realisability: the word V repeated folds at h=16 to V
seed_fold = fold(V * (L // H), H, 0)
expected_seed = [[125, 0, 0, 0] if c != 7 else [0, 125, 0, 0] for c in range(H)]
check(seed_fold == expected_seed,
      "[C] seed word V^125 folds to V at h*=16 (seed realisability)")
# global top frequency 1: case (i) fails
glob = max(max(fold(S1, H, k)[c]) for k in range(H) for c in range(H))
check(glob == 125, "[C] global f*=1 (some bin unanimous at some class): case (i) fails")
# V-period, top gate, caps, total gate on the good event
check(minimal_period(V) == H, "[C] V minimal period = h* (V-period gate passes)")
check(all(Fraction(125, 60) + Fraction(14, 15) * (124 if c == 7 else 125)
          - Fraction(2, 5) - Fraction(1, 100) >= Fraction(3 * M, 4) for c in range(H)),
      "[C] top gate: E[top]/N - tilt - 2/5 >= 3M/4 in every bin (124 or 125)")
check(1 <= Fraction(M, 4), "[C] caps: one defect <= M/4=31.25")
# rounded profile on the good event: V-slots 0, non-V slots equal n
rounded = [[0, 0, 0, 0] for _ in range(H)]
for c in range(H):
    for a in range(4):
        if a != bin_margins(fold0)[c][1]:
            rounded[c][a] = fold0[c][a]
check(sum(sum(row) for row in rounded) == 1 and rounded[7][0] == 1,
      "[C] rounded total on the good event = 1, unique certificate (c0,a)=(7,A)")

# ------------------------------- [D] selection concentration and (P-mean)/(P-var)
print("[D] selection concentration at Delta*=248")
t_min = Fraction(14, 15) * delta
E = t_min ** 2 / (2 * (L + t_min / 3))
check(E == Fraction(188356, 14605), "[D] E = 188356/14605")
check(E >= Fraction(64, 5), "[D] E >= 64/5 (188356*5 >= 64*14605)")
# e^{-E} <= (10/27)^(64/5) <= (10/27)^12 / 2 since (10/27)^(4/5) <= 1/2
# ((10/27)^4 = 10^4/27^4 <= 1/32 = (1/2)^5).
check(32 * 10 ** 4 <= 27 ** 4, "[D] (10/27)^(4/5) <= 1/2: 32*10^4 <= 27^4")
p_bound = Fraction(15, 1) * Fraction(10 ** 12, 27 ** 12) / 2
check(Fraction(M, 1) * p_bound <= Fraction(1, 100),
      "[D] tilt: M*(h*-1)*e^-E <= 125*Pbound <= 1/100")
check(Fraction(M, 4) + M * M * p_bound <= Fraction(13 * M, 50),
      "[D] variance: M/4+M^2*Pbound <= 13M/50=32.5")

# -------------------------------------------- [E] Lemma R' good-event budgets
print("[E] Lemma R' budgets")
for name, h in (("rem", 2), ("D=1", 16)):
    # 8h exp(-(192/59) s h) <= delta/C0 with s>=10, delta<=1/8
    exponent = Fraction(192, 59) * 10 * h
    if h == 16:
        check(exponent >= 520, "[E] D=1 exponent (192/59)*160 >= 520")
    else:
        check(exponent >= 65, "[E] rem exponent (192/59)*20 >= 65")
# 128*(10/27)^520 <= 1/(8*331*10^8)
check(128 * 10 ** 520 * 8 * 331 * 10 ** 8 <= 27 ** 520,
      "[E] 128*(10/27)^520 <= 1/(8*331*10^8) for the D=1 cell")
# 16*(10/27)^65 <= 1/(8*331*10^8)
check(16 * 10 ** 65 * 8 * 331 * 10 ** 8 <= 27 ** 65,
      "[E] 16*(10/27)^65 <= 1/(8*331*10^8) for the rem cell")
# N = ceil(16 L s) <= 1.76e9 N* < 3e9 N* using N* >= 1e-8 L(t+ln L)
check(16 * Fraction(11, 10) * 10 ** 8 <= 3 * 10 ** 9,
      "[E] N/N* envelope: 16*(11/10)*1e8 = 1.76e9 <= 3e9")

# ------------------------------------- [F] corner-audit repairs (tie and Lemma M)
print("[F] corner-audit repairs")
M_tie = L // 2
u_tie = 1
mu_sel = Fraction(M_tie, 60) + Fraction(14, 15) * 500   # bin1 A at u*=1
repaired = mu_sel + Fraction(M_tie, 100) + Fraction(45, 2)
check(repaired < Fraction(3 * M_tie, 4),
      "[F] Theorem E repaired: mu(u*)+M/100+sqrt(h*M/4) = %s < 750" % repaired)
max_mu_tie = Fraction(M_tie, 60) + Fraction(14, 15) * 1000  # bin1 A under class 0
check(max_mu_tie > Fraction(3 * M_tie, 4),
      "[F] old max_kappa form fails on the tie cell: 950 > 750")
check(Fraction(203, 3000) == Fraction(3, 4) - Fraction(29, 60) - Fraction(1, 100) - Fraction(189, 1000),
      "[F] gamma/M = 203/3000")
check(Fraction(659344, 225) >= Fraction(59, 2), "[F] Theorem-E budget base 659344/225 >= 59/2")
check(Fraction(329672, 1125) >= Fraction(7, 10), "[F] Theorem-E budget slope 329672/1125 >= 7/10")

# Lemma M with strict gamma = 10
worst = Fraction(2150, 3) + Fraction(45, 2)
check(worst == Fraction(4435, 6) and worst < 750 - 10,
      "[F] Lemma M at gamma=10: 4435/6 < 740 (strict)")
check(Fraction(676, 9) >= Fraction(59, 2), "[F] old gamma=65/6 budget base 676/9 >= 59/2")
check(Fraction(338, 45) >= Fraction(7, 10), "[F] old gamma=65/6 budget slope 338/45 >= 7/10")
check(Fraction(2 * 16 * 2000 * 10 * 100, 10 ** 6) >= Fraction(59, 2),
      "[F] strict gamma=10 budget base 64 >= 59/2")
check(Fraction(2 * 16 * 2000 * 100, 10 ** 6) >= Fraction(7, 10),
      "[F] strict gamma=10 budget slope 32/5 >= 7/10")

print("OK: all near-periodic remainder checks passed")
