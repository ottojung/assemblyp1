#!/usr/bin/env python3
"""Independent exact checks for near-periodic-remainder-audit-506.md.

Written from the definitions and the audited note's displayed formulas.
It imports neither the audited verifier nor any other shipped verifier.

Standard library only; exact integer and Fraction arithmetic (no float
literals, no Monte Carlo).

Sections
  [A] toolbox inequalities used by the audit
  [B] Theorem E: the tie cell, mu_sel chain, repaired bound, old max form
  [C] Lemma M at the strict gamma = 10 (sym/tamb) and its budget
  [D] the rem cell: class-invariant fold, M_T, margins, total, V period,
      Lemma-M inapplicability, N/N* envelope
  [E] the D = 1 R2-amb cell: primitivity, folds, margins, M_T, Delta*,
      R2-amb status, H_div membership, seed realisability, E and P_0
  [F] Theorem D''' partition: exhaustive boolean split and exact remainder
"""

from fractions import Fraction

L = 2000
ALPHABET = "ACGT"
INDEX = {a: i for i, a in enumerate(ALPHABET)}


def fold(word, h, k):
    """n_{c,a}(k) for c in Z_h, a in the alphabet."""
    counts = [[0] * 4 for _ in range(h)]
    n = len(word)
    for c in range(h):
        for j in range(n // h):
            counts[c][INDEX[word[(c - k + j * h) % n]]] += 1
    return counts


def match_count(word, template, k):
    h = len(template)
    return sum(1 for y in range(len(word)) if word[y] == template[(y + k) % h])


def lag_disagreements(word, h):
    n = len(word)
    return sum(1 for x in range(n) if word[x] != word[(x + h) % n])


def minimal_period_circular(word):
    """Minimal period of a circular word: it suffices to test divisors."""
    n = len(word)
    for p in range(1, n + 1):
        if n % p == 0 and all(word[i] == word[i % p] for i in range(n)):
            return p
    return n


def bin_margins(counts):
    """(majority margin, majority letter) per bin; A-first on ties."""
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
check(27 ** 7 >= 2 ** 10 * 10 ** 7, "[A] ln2<=7/10")
check((Fraction(27, 10)) ** 7 * (1 + Fraction(13, 16) + Fraction(13, 16) ** 2 / 2) >= 2000,
      "[A] ln2000<=125/16")
check(27 ** 6 >= 331 * 10 ** 6, "[A] ln331<=6")
check(27 ** 12 >= 10 ** 17, "[A] ln10<=12/5")
check(6 + Fraction(96, 5) <= 26, "[A] lnC0<=26 for C0=331*10^8")
check(27 ** 2 >= 100 * 7, "[A] ln7>=2")
check(10 ** 6 <= 378 ** 2 * 7, "[A] 1/(2sqrt7)<189/1000")
check(45 ** 2 >= 4 * 500, "[A] eta_CS=45/2 covers sqrt(500)")

# ------------------------------------------- [B] Theorem E on the tie cell
print("[B] Theorem E tie cell")
tie = []
for x in range(L):
    if x % 2 == 0:
        tie.append("A" if x < 1000 else "C")
    else:
        tie.append("A")
tie = "".join(tie)
check(minimal_period_circular(tie) == L, "[B] tie primitive")
tie_folds = {k: fold(tie, 2, k) for k in (0, 1)}
mt = [match_count(tie, "AC", k) for k in range(2)]
check(mt == [500, 1500], "[B] tie M_T=(500,1500), u*=1, Delta*=1000")
check(mt[1] - mt[0] == 1000 and 1000 ** 2 >= 25 * L * 8 // 4,
      "[B] tie (P-Delta*) from ln2000<=8")
check(bin_margins(tie_folds[1])[1][0] == 0, "[B] tie bin1 tied at u*=1")
mu_sel = Fraction(1000, 60) + Fraction(14, 15) * 500
repaired = mu_sel + Fraction(1000, 100) + Fraction(45, 2)
check(repaired == Fraction(3095, 6) and repaired < 750,
      "[B] repaired chain mu_sel+M/100+sqrt(h*M/4) <= 3095/6 < 750")
max_mu = Fraction(1000, 60) + Fraction(14, 15) * 1000
check(max_mu == 950 and max_mu > 750,
      "[B] old max_kappa form fails on the tie cell: 950 > 750")
check(sum(sum(row) - max(row) for row in tie_folds[1]) == 500,
      "[B] tie D(u*)=500 >= 2")

# ------------------------------------- [C] Lemma M at the strict gamma = 10
print("[C] Lemma M strictness")
sym = []
for x in range(L):
    if x % 2 == 0:
        sym.append("A" if x < 1500 else "C")
    else:
        sym.append("C" if x < 500 else "A")
sym = "".join(sym)
tamb = []
for x in range(L):
    if x % 2 == 0:
        tamb.append("A" if x < 1000 else "G")
    else:
        tamb.append("A" if x < 1500 else "C")
tamb = "".join(tamb)
for name, word in (("sym", sym), ("tamb", tamb)):
    folds = {k: fold(word, 2, k) for k in (0, 1)}
    worst = max(Fraction(1000, 60) + Fraction(14, 15) * max(folds[k][c])
                for k in (0, 1) for c in range(2))
    check(worst == Fraction(2150, 3), f"[C] {name}: worst max_kappa mu = 2150/3")
    check(worst + Fraction(45, 2) == Fraction(4435, 6) < 740,
          f"[C] {name}: 4435/6 < 750-10 (strict at gamma=10)")
    check(worst + Fraction(45, 2) == 750 - Fraction(65, 6),
          f"[C] {name}: the old gamma=65/6 is equality")
# budget with gamma=10, N >= 16Ls, s >= u+7
base = Fraction(2 * 16 * 2000 * 10 * 100, 10 ** 6)
slope = Fraction(2 * 16 * 2000 * 100, 10 ** 6)
check(base == 64 and base >= 59 / 2, "[C] strict budget base 64 >= 59/2")
check(slope == Fraction(32, 5) and slope >= Fraction(7, 10),
      "[C] strict budget slope 32/5 >= 7/10")
check(Fraction(7, 10) * 3 + 26 + 2 * Fraction(7, 10) == Fraction(59, 2),
      "[C] right side at u=3 is at most 59/2 (ln4<=2 ln2<=14/10)")
check(Fraction(203, 3000) == Fraction(3, 4) - Fraction(29, 60)
      - Fraction(1, 100) - Fraction(189, 1000), "[C] gamma/M = 203/3000")

# ------------------------------------------------------- [D] the rem cell
print("[D] rem cell")
rem = []
for x in range(L):
    if x % 2 == 0:
        rem.append("A" if x < 1800 else "C")
    else:
        rem.append("C" if x < 200 else "A")
rem = "".join(rem)
check(minimal_period_circular(rem) == L, "[D] rem primitive")
rem_folds = {k: fold(rem, 2, k) for k in (0, 1)}
check(rem_folds[0] == [[900, 100, 0, 0], [900, 100, 0, 0]],
      "[D] rem class0 both bins [900,100,0,0]")
check(rem_folds[1] == rem_folds[0],
      "[D] rem fold profile class-invariant n_{c,a}(0)=n_{c,a}(1)")
rem_mt = [match_count(rem, "AC", k) for k in range(2)]
check(rem_mt == [1000, 1000], "[D] rem M_T=(1000,1000), Delta*=0")
margins = bin_margins(rem_folds[0])
check(all(m >= 1 for m, _ in margins), "[D] rem (P-M1), margins 800")
check(exact_total(rem_folds[0]) == 200, "[D] rem exact total at u* = 200 >= 2")
V = [ALPHABET[v] for _, v in margins]
check(V == ["A", "A"] and minimal_period_circular("".join(V)) == 1 != 2,
      "[D] rem V=(A,A) has minimal period 1 != h*=2")
M = 1000
max_mu = Fraction(M, 60) + Fraction(14, 15) * 900
check(max_mu + Fraction(45, 2) > Fraction(3 * M, 4),
      "[D] rem max-mean 2560/3 + 45/2 > 750: Lemma M inapplicable")
check(Fraction(M, 4) <= Fraction(13 * M, 50), "[D] rem (P-var) M/4 <= 13M/50")
check(16 * Fraction(11, 10) * 10 ** 8 + 5000 <= 3 * 10 ** 9,
      "[D] N/N* <= 1.76e9+5000 <= 3e9 at B=L")

# -------------------------------------------------- [E] the D = 1 cell
print("[E] D = 1 R2-amb cell")
H = 16
M = L // H
V = ["A"] * H
V[7] = "C"
V = "".join(V)
S1 = list(V * (L // H))
S1[7] = "A"
S1 = "".join(S1)
T1 = V
check(minimal_period_circular(S1) == L, "[E] S primitive (minimal period L)")
check(minimal_period_circular(V) == H, "[E] T=V minimal period h*=16")
f0 = fold(S1, H, 0)
check(f0[7] == [1, 124, 0, 0] and all(f0[c] == [125, 0, 0, 0] for c in range(H) if c != 7),
      "[E] fold at u*=0: bin7 [1,124,0,0], others [125,0,0,0]")
marg = bin_margins(f0)
check(all(m >= 1 for m, _ in marg), "[E] (P-M1): every margin >= 1")
check(exact_total(f0) == 1, "[E] exact total at u* = 1")
mt1 = [match_count(S1, T1, k) for k in range(H)]
check(mt1[0] == 1999 and all(v == 1751 for v in mt1[1:]),
      "[E] M_T(0)=1999, M_T(kappa!=0)=1751: u*=0 unique")
delta = mt1[0] - max(mt1[1:])
check(delta == 248, "[E] Delta* = 248")
check(delta ** 2 < Fraction(25, 4) * L * 7,
      "[E] R2-amb: 248^2=61504 < 87500=(25/4)L*7 <= (25/4)L lnL")
max_mu1 = Fraction(M, 60) + Fraction(14, 15) * 124
check(max_mu1 + Fraction(45, 2) > Fraction(3 * M, 4),
      "[E] max-mean+eta > 3M/4: Lemma M inapplicable")
check(16 % 16 == 0 and 16 < L and 16 * 16 * Fraction(125, 16) <= L,
      "[E] 16 | 2000, 16 < L, 16 <= H_max")
hdiv = [h for h in range(1, 17) if L % h == 0]
nd = {h: lag_disagreements(S1, h) for h in hdiv}
check(nd[16] == 2 and all(nd[h] > 2 for h in hdiv if h != 16),
      "[E] n_dis strictly minimal at h=16: " + str(nd))
seed = fold(V * (L // H), H, 0)
check(seed == [[125, 0, 0, 0] if c != 7 else [0, 125, 0, 0] for c in range(H)],
      "[E] seed word V^125 folds to V at h*=16")
glob = max(max(fold(S1, H, k)[c]) for k in range(H) for c in range(H))
check(glob == 125, "[E] global f*=1: case (i) fails")
t_min = Fraction(14, 15) * delta
E = t_min ** 2 / (2 * (L + t_min / 3))
check(E == Fraction(188356, 14605), "[E] E = 188356/14605")
check(E >= Fraction(64, 5), "[E] E >= 64/5")
check(32 * 10 ** 4 <= 27 ** 4, "[E] (10/27)^(4/5) <= 1/2")
p0 = Fraction(15, 2) * Fraction(10 ** 12, 27 ** 12)
check(Fraction(M * (H - 1), 1) * (Fraction(10, 27) ** 12 / 2) <= Fraction(1, 100),
      "[E] M(h*-1)e^-E <= 125*P0 <= 1/100")
check(Fraction(M, 4) + M * M * p0 <= Fraction(13 * M, 50),
      "[E] M/4 + M^2 P0 <= 13M/50 = 32.5")
check(128 * 10 ** 520 * 8 * 331 * 10 ** 8 <= 27 ** 520,
      "[E] Lemma R' budget 8h*e^{-(192/59)sh*} <= delta/C0")
check(16 * 10 ** 65 * 8 * 331 * 10 ** 8 <= 27 ** 65,
      "[E] rem Lemma R' budget")

# ------------------------------- [F] Theorem D''' partition (boolean check)
print("[F] Theorem D''' partition")
residual = []
for mask in range(1 << 8):
    (i, ii, pm1, tie, pdel, qm, v, ci) = [(mask >> b) & 1 for b in range(8)]
    if tie == pm1:
        continue          # a bin is tied exactly when (P-M1) fails
    if pdel and pm1 and not qm:
        continue          # fix-note Lemma 4.1' implication
    iii = pm1 and qm
    iv = tie and pdel
    vi = ci and pm1
    if ii:
        continue          # h*=1 handled by (ii)
    covered = i or iii or iv or v or vi
    if pdel and not covered:
        raise AssertionError("pdel outside the cases")
    if not covered:
        r_tie = tie and not pm1
        r_amb = pm1 and not qm and not ci
        if not (r_tie or r_amb) or (r_tie and r_amb):
            raise AssertionError("remainder not exactly the two classes")
        residual.append((r_tie, r_amb, bool(pm1), bool(tie)))
check(len(residual) > 0, "[F] exhaustive split: complement = R2-tie-amb-narrow'' | R2-amb-narrow''")
check(all((a or b) and not (a and b) for a, b, _, _ in residual),
      "[F] the two residual classes are disjoint on every consistent assignment")
check(all((not pm1 and tie) for a, b, pm1, tie in residual if a)
      and all((pm1 and not tie) for a, b, pm1, tie in residual if b),
      "[F] tie class has (P-M1) failing; amb class has (P-M1) holding")

print("OK: all near-periodic remainder audit checks passed")
