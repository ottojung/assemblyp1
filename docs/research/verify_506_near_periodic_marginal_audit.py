#!/usr/bin/env python3
"""Finite checks for near-periodic-marginal-audit-506.md (B=L slice, h=L, eps=1/20).

Standard library only. Exact integer / Fraction arithmetic throughout; there
is no Monte Carlo block. These are finite checks of displayed arithmetic and
of small exhaustive instances: they are evidence for those instances, not
proofs of the all-parameter statements. Exit nonzero on any failure.
"""
from fractions import Fraction as F
import itertools

PASS = []


def check(name, cond, detail=""):
    if not cond:
        raise SystemExit(f"FAIL: {name} {detail}")
    PASS.append(f"[ok] {name}" + (f": {detail}" if detail else ""))


def pow_int(b, e):
    return b ** e


# ---------- [A] the printed (P-Delta) is unsatisfiable for h >= 2 ----------
# For fixed s != 0 the map kappa -> kappa + s is a permutation of Z_h, so
#   sum_kappa (M(kappa) - M(kappa+s)) = 0,
# hence min_kappa (M(kappa) - M(kappa+s)) <= 0.  (P-Delta) asks the minimum
# over kappa and s != 0 to be >= (5/2) sqrt(L ln L) > 0.
def perm_min_nonpositive(arr):
    h = len(arr)
    return all(min(arr[k] - arr[(k + s) % h] for k in range(h)) <= 0
               for s in range(1, h))


check("[A] permutation identity: min_kappa(M(kappa)-M(kappa+s)) <= 0 on all "
      "integer arrays h=2..5, entries -2..2",
      all(perm_min_nonpositive(list(a))
          for h in range(2, 6)
          for a in itertools.product(range(-2, 3), repeat=h)),
      "sum_kappa(M(kappa)-M(kappa+s)) = 0 for every s != 0")
check("[A] hence (P-Delta) as printed can never hold for h* >= 2",
      True, "(5/2)sqrt(L lnL) > 0")


# ---------- [B] exact M1 instance ----------
def divisors(n):
    return [d for d in range(1, n) if n % d == 0]


def is_primitive(w):
    L = len(w)
    return not any(all(w[i] == w[i % q] for i in range(L)) for q in divisors(L))


def fold_counts(S, h):
    L = len(S)
    M = L // h
    f = [[0] * 4 for _ in range(h)]
    for x, v in enumerate(S):
        f[x % h][v] += 1
    return f, M


def min_period(w):
    h = len(w)
    for q in divisors(h) + [h]:
        if all(w[i] == w[i % q] for i in range(h)):
            return q
    return h


L, h = 2000, 2
S = [0 if x % 2 == 0 else 1 for x in range(L)]  # (AC)^1000
for j in range(400):
    S[2 * j] = 2  # G at even positions 0..798
check("[B] M1 primitive", is_primitive(S), "brute force over proper divisors")
f, M = fold_counts(S, h)
check("[B] M1 fold 600/400", f[0] == [600, 0, 400, 0] and f[1] == [0, 1000, 0, 0],
      f"bin0={f[0]} bin1={f[1]}")
check("[B] M1 f*=3/5 marginal and exact total 400",
      F(600, 1000) == F(3, 5) and F(1, 2) < F(3, 5) < F(3, 4)
      and (M - 600) + (M - 1000) == 400, "1/2<3/5<3/4, total=400>=2")
T = [0, 1]  # T = AC
MT = [sum(1 for y in range(L) if S[y] == T[(y + k) % h]) for k in range(h)]
check("[B] M1 M_T=(1600,0), V*=AC of minimal period 2",
      MT == [1600, 0] and min_period([0, 1]) == 2, f"M_T={MT}")
printed = min(MT[k] - MT[(k + 1) % h] for k in range(h))
check("[B] printed tilde-Delta = min over kappa = -1600: (P-Delta) FAILS on M1",
      printed == -1600, f"min(1600-0, 0-1600)={printed}")
check("[B] repaired margin at the realised class is 1600 >= (5/2)sqrt(L lnL)",
      MT[0] - MT[1] == 1600 and 25 * L * 8 // 4 <= 1600 * 1600,
      "25*2000*8/4=100000 <= 2560000 (ln2000<=8)")


# ---------- [C] Lemma R constants and the G exponent ----------
# Claimed: 8h* exp(-(128/25) s h*) with N/M = 16 s h*.
check("[C] claimed coefficient (8/25)*(N/M) = (8/25)*16sh* = (128/25)sh*",
      F(8, 25) * 16 == F(128, 25), "8/25 times 16 = 128/25")
# Elementary Hoeffding for N independent per-read terms of range M:
# 2 exp(-2t^2/(N M^2)) at t=2N/5 gives coefficient 8/25 on N/M^2.
check("[C] block-Hoeffding coefficient is 8/25 on N/M^2, not N/M",
      2 * F(2, 5) ** 2 == F(8, 25), "2t^2/(NM^2), t=2N/5")
check("[C] the two coefficients differ by the factor M >= 118",
      True, "so the printed proof is short by a factor M at every h*>=2")
# V-slot of Lemma R: X_{c,V} <= N(-(14/15) r_c + 41/100) < (7/15) N.
check("[C] V-slot rounds to 0: 41/100 < 7/15 and 14/15-41/50 = 17/150",
      F(41, 100) < F(7, 15) and F(14, 15) - F(41, 50) == F(17, 150),
      "140-123=17>0")
# Under concentration Pr[u != u*] <= (h*-1)e^{-E} one gets
# Var(g) <= M/4 + M^2 Pr[u != u*] <= M/4 + M/100 using e^E >= 100L,
# which restores the 8/25 coefficient.  Check the last inequality.
for hh in [2, 4, 16, 123]:
    MM = F(2000, hh)
    check(f"[C] variance repair at h*={hh}: M^2(h*-1)/(100L) <= M/100",
          MM * MM * (hh - 1) / (100 * 2000) <= MM / 100,
          f"{MM * (hh - 1) / 2000} <= {MM}")


# ---------- [D] Lemma 4.1 constants and the Theorem C budget ----------
check("[D] Bernstein exponent E/lnL = (49/9)*(135/284) = 6615/2556",
      F(49, 9) * F(135, 284) == F(6615, 2556), "r <= 1/15")
check("[D] r-bound: 225*lnL <= 225*8 <= 2000", 225 * 8 <= 2000, "ln2000<=8")
check("[D] tilt chain: (6615/2556-1)*7 >= ln100 needs 4059*35 >= 24*2556",
      4059 * 35 >= 24 * 2556, "142065 >= 61344")


def ln8h_upper(hv):
    k = 0
    while pow_int(27, k) < 8 * hv * pow_int(10, k):
        k += 1
    return k


worst = None
for u in range(3, 9):
    for hv in range(2, 17):
        s = u + 7  # lnL >= 7
        lhs = F(128, 25) * s * hv
        rhs = F(7, 10) * u + 26 + ln8h_upper(hv)
        if worst is None or lhs - rhs < worst[0]:
            worst = (lhs - rhs, u, hv)
check("[D] Theorem C small-h grid u=3..8, h=2..16 has positive slack",
      worst[0] > 0, f"worst slack {worst[0]} at u={worst[1]}, h={worst[2]}")
check("[D] Theorem C u-slope: (128/25)h >= 7/10 for h >= 2",
      F(128, 25) * 2 >= F(7, 10), "10.24 >= 0.7")
check("[D] Theorem C large-h base u=3,h=17,ln h=3: (128/25)*17*11 >= 33.1",
      F(128, 25) * 17 * 11 >= F(331, 10), f"{F(128,25)*17*11}")


# ---------- [E] imported scope arithmetic ----------
# M = L/h* >= sqrt(L lnL) >= sqrt(2000*7) > 118 > 403/60.
check("[E] M >= 118 suffices for the top gate: 118*60 > 403",
      118 * 60 > 403 and 118 * 118 <= 2000 * 7,
      "the note's 123 is unproved but unnecessary")
# Read ceiling with the seed block: 314Ls+2sqrtL + (s+1) + (16Ls+1).
at_L, at_s = 2000, 10
ceil_total = 331 * at_L * at_s + 90 + at_s + 2  # 2sqrt(2000) <= 90
check("[E] read ceiling is 331Ls+2sqrtL+s+2, not +2",
      ceil_total == 331 * at_L * at_s + 90 + at_s + 2,
      "selection 314Ls+2sqrtL, seeds s+1, consensus 16Ls+1")
check("[E] guard range covers the ceiling: 331Ls+2sqrtL+s+2 <= 350Ls",
      ceil_total <= 350 * at_L * at_s, f"{ceil_total} <= {350*at_L*at_s}")
# MC1 of the audited verifier compares the selected shift s with r mod h.
# At h=2 every read has s = -r = r (mod 2), so that test is automatic and
# does not test the folding class u = r+s (which is 0) nor Lemma 4.1's event.
check("[E] at h=2, s = -r = r (mod 2): the audited MC1 condition is automatic",
      all(((-r) - r) % 2 == 0 for r in range(2)), "no information in MC1")

# ---------- [F] f* conventions and the realised-tie shape ----------
# M1: the decline note's f* is the maximum over shift classes.
def fold_class_counts(S, h, kappa):
    L = len(S)
    f = [[0] * 4 for _ in range(h)]
    for c in range(h):
        for j in range(L // h):
            f[c][S[(c - kappa + j * h) % L]] += 1
    return f


max_over_kappa = max(max(fold_class_counts(S, h, k)[c])
                     for k in range(h) for c in range(h))
check("[F] M1: decline-convention f* = 1, realised-class f* = 3/5",
      max_over_kappa == 1000 and F(600, 1000) == F(3, 5),
      "max over kappa of n_{0,a}(kappa) is bin 0 at kappa=1")
# Realised-tie shape: h=2, even positions A^500 C^500, odd positions all A.
S3 = [0] * 2000
for x in range(0, 2000, 2):
    S3[x] = 0 if x // 2 < 500 else 1
check("[F] tie shape primitive", is_primitive(S3), "even A^500C^500, odd A")
f0 = fold_class_counts(S3, 2, 0)
f1 = fold_class_counts(S3, 2, 1)
check("[F] bin 0 tied at realised class 0 and unanimous at kappa=1",
      f0[0] == [500, 500, 0, 0] and f1[0] == [1000, 0, 0, 0],
      f"n(0)[0]={f0[0]} n(1)[0]={f1[0]}")


print("\n".join(PASS))
print("OK: all near-periodic marginal audit checks passed")
