#!/usr/bin/env python3
"""Exact verifier for x10-o4-grow-506.md (gap-map leaf O4, eps = 1/20).

Standard library only; exact integer/Fraction arithmetic; no
randomness; no floating point in any decision.  Transcendental
bounds used (all elementary, proved in the note):
  e^{-x} <= 1/(1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720)   (x >= 0)
  e^{-x} >= 1-x+x^2/2-x^3/6                              (x >= 0)
  e^{x}  >= 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720        (x >= 0)
  2/3 < ln 2 < 7/10,  157/50 < pi < 22/7,  e >= 27/10.

Blocks:
 [A] variance/mgf/tilting constants, rate, q_d bound (integer
     power comparisons), final K = 6*10^6;
 [B] fourth-moment algebra, Paley prefactor, Fourier central
     integral (Taylor), tail integral (Riemann bound);
 [C] scaled present-set decision logic (completeness on class
     words, exhaustive soundness over A* words at small L) and
     the literal D = 2000 obstruction instance;
 [D] literal H_d members at L = 20000;
 [E] note-text and gap-map status checks.
"""
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
fails = []
nchecks = 0


def chk(cond, msg):
    global nchecks
    nchecks += 1
    if cond:
        print(f"  ok: {msg}")
    else:
        fails.append(msg)
        print(f"  FAIL: {msg}")


def F(a, b=1):
    return Fraction(a, b)


# ---------- [A] constants ----------
print("[A] variance / mgf / tilting / gate constants")
alpha = F(1, 60)
beta = F(14, 15)
chk(alpha * alpha * (1 - alpha * alpha) == F(3599, 12960000),
    "alpha^2(1-alpha^2) = 3599/12960000")

# numerator >= y/3700 (untilted) and >= y/4000 (tilted), y >= 15000
for y in (15000, 20000, 30000, 100000, 1000000):
    num = (y - 2) * F(3599, 12960000) - 2 * y * F(1, 12960000) \
        - 2 * (2 * F(361, 24000) + 2 * F(361, 1440000))
    chk(num >= F(y, 3700), f"untilted numerator >= y/3700 at y={y}")
    numt = (y - 2) * F(3599, 12960000) - 2 * y * F(1, 12960000) \
        - F(69, 1000)
    chk(numt >= F(y, 4000), f"tilted numerator >= y/4000 at y={y}")
chk(F(3597, 12960000) > F(1, 3700), "coeff gap (monotonicity in y)")

# mgf coefficient <= 1/2000
Kmgf = F(1, 2700) + F(338, 675 * 20000) \
    + F(361, 200) ** 2 * F(16, 9 * 8 * 20000)
chk(Kmgf <= F(1, 2000), f"mgf K = {float(Kmgf):.3e} <= 1/2000")

# rate <= 95/L: (98/225)^2 * 500 <= 95
chk(F(98, 225) ** 2 * 500 <= 95, "rate sup <= 95/L")

# tilting: 15000*28/225 >= 4000*98/225
chk(15000 * F(28, 225) >= F(400000, 225), "tilt shift at theta=2000")

# final K: 20000*7*50/(6*4*49) <= 6*10^6
chk(F(20000 * 7 * 50, 6 * 4 * 49) <= 6000000, "K <= 6*10^6")

# q_d <= 1/50, case L <= 10^400: 1313^3600 >= 700000*1000^3600*10^400
chk(pow(1313, 3600) >= 700000 * pow(1000, 3600) * 10 ** 400,
    "q bound case L<=10^400 (integer powers)")
# q_d <= 1/50, case L > 10^400: 27^807 >= 1340000*10^807
chk(pow(27, 807) >= 1340000 * 10 ** 807,
    "q bound case L>10^400 (integer powers)")
# sqrt(c0 u) <= 7 for L <= 10^400 (u <= 9360, c0=1/250)
chk(F(9360, 250) <= 49, "c0*u <= 49 in case 1")
# derivative sign: 0.01/(3.8+0.01x) <= 0.878 for x >= 920
chk(F(1, 100) / F(138, 10) <= F(878, 1000), "q decreasing in L (case 2)")
# ln 10 bounds via Taylor: 2.3 < ln 10 < 2.4
def exp_partial(x, n):
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, n + 1):
        term *= x / k
        s += term
    return s


def exp_neg_lower(x, n):
    # e^{-x} >= partial_n - x^{n+1}/(n+1)!  (Lagrange remainder, e^{-xi}<=1)
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, n + 1):
        term *= -x / k
        s += term
    rem = x ** (n + 1)
    fact = 1
    for k in range(1, n + 2):
        fact *= k
    return s - rem / fact


chk(exp_neg_lower(F(23, 10), 10) > F(1, 10), "e^-2.3 > 1/10 (ln10 > 2.3)")
chk(exp_partial(F(12, 5), 10) > 10, "e^2.4 > 10 (ln10 < 2.4)")

# ---------- [B] moment algebra / Fourier ----------
print("[B] fourth moments, Paley, Fourier central/tail")


def sigvar_bound(y):
    """Upper bound sum of variances (counts) at y=L-d."""
    return F(y, 3600) + F(12, 100)


def e4_bound(y):
    s = sigvar_bound(y)
    return s + 3 * s * s + F(1, 5)


for y in (15000, 20000, 100000):
    e4 = e4_bound(y)
    chk(e4 * 4000 ** 2 <= 6 * y * y, f"E4 ratio <= 6 at y={y} (E4={float(e4):.1f})")
    # cond third-moment ratio <= 3.6: E4^3 * 4000^6 * 625 <= 18^4 * y^6
    chk(625 * e4 ** 3 * 4000 ** 6 <= 18 ** 4 * y ** 6,
        f"cond third ratio <= 3.6 at y={y}")
chk(e4_bound(15000) <= 75, "E4 <= 75 at y=15000")
# cube root bound: (154/100)^3 >= 18/5
chk(F(154, 100) ** 3 >= F(18, 5), "3.6^(1/3) <= 1.54")
# range/sigma <= 0.95: (1805/1000)*64/122 <= 95/100
chk(F(1805, 1000) * 64 <= F(95, 100) * 122, "range/sigma <= 0.95")
# rho <= 16: (1.54+0.95)^3 <= 16
chk(F(249, 100) ** 3 <= 16, "rho <= 16 sigma^3")
# unconditional fourth <= 136 sigma^4: 8*(400/27 + 21/10) <= 136
chk(8 * (F(400, 27) + F(21, 10)) <= 136,
    "unconditional fourth ratio <= 136")
# Paley prefactor >= 0.04: (1/1000)*3000/71 >= 4/100
chk(F(1, 1000) * 3000 >= F(4, 100) * 71, "Paley prefactor >= 0.04")
# removed set: per-read Var <= 0.35, per-read fourth <= 5
chk(F(1, 4) + 6 * F(19, 1200) <= F(35, 100), "Var_R per read <= 0.35")
e4c0 = F(282, 1000) + 3 * F(282, 1000) ** 2
e4c1 = F(64, 1000) + 3 * F(64, 1000) ** 2
chk(8 * (e4c0 + e4c1) <= 5, "per-read removed fourth <= 5")
# t^2 Var_R/2 <= 0.192: (7/10)*(41/150) <= 192/1000
chk(F(7, 10) * F(41, 150) <= F(192, 1000), "t^2 Var_R/2 <= 0.192")
# Gaussian central integral (Taylor to s^8) = 2332/945
gsum = Fraction(0)
for k in range(5):
    # int_{-2}^2 (-1)^k s^{2k} / (2^k k!) ds
    term = Fraction(2 * 2 ** (2 * k + 1), 2 * k + 1) / (2 ** k)
    fact = 1
    for j in range(1, k + 1):
        fact *= j
    gsum += ((-1) ** k) * term / fact
chk(gsum == F(2332, 945), f"Gaussian Taylor integral = 2332/945 (got {gsum})")
chk(gsum * F(7, 44) >= F(392, 1000), "central integral/(2pi) >= 0.392")
# tail integral bound via Riemann (200 intervals) + tail beyond 4
def exp_neg_upper(x):
    # 1/(partial sum of e^x to x^6) >= e^{-x}
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, 7):
        term *= x / k
        s += term
    return 1 / s


NINT = 200
a0 = F(1371, 1000)
b0 = F(4)
w = (b0 - a0) / NINT
riemann = Fraction(0)
for k in range(NINT):
    sk = a0 + k * w
    riemann += w * exp_neg_upper(sk * sk / 2)
tail4 = exp_neg_upper(F(8)) / 4
chk(riemann + tail4 <= F(23, 100),
    f"tail integral <= 0.23 (Riemann={float(riemann + tail4):.4f})")
# central net >= 1/2000/sqrt(LR) coefficient check:
# (0.3926 - 32/189) * 0.648 * 0.93 * 51 * 13/15 - tail >= 1/2000
central = (F(2332, 945) * F(7, 44) - F(32, 189)) * F(648, 1000) \
    * F(93, 100) * 51
tailc = 76 * F(23, 100) * F(50, 157)
chk((central - tailc) * F(13, 15) >= F(1, 2000),
    "atom prefactor >= 1/2000 (Fourier case)")
# Paley interval condition: (1539/20)^2 * 20000 >= 466^3
chk(F(1539, 20) ** 2 * 20000 >= 466 ** 3, "Paley interval range R<=466")

# ---------- [C] scaled decision logic ----------
print("[C] scaled present-set logic (evidence only)")


def present_sets(word, B):
    """Literal N_d present sets over [1,B] for the four A/R pairs."""
    L = len(word)
    pos = {}
    for i, ch in enumerate(word):
        pos.setdefault(ch, []).append(i)
    out = {}
    for a, c in (("T", "C"), ("C", "G"), ("T", "G"), ("G", "C")):
        s = set()
        for p in pos.get(a, []):
            for q in pos.get(c, []):
                d = (q - p) % L
                if 1 <= d <= B:
                    s.add(d)
        out[(a, c)] = s
    return out


def logic(word, B):
    """Type A/R decision from literal present sets (scaled PAIRW)."""
    L = len(word)
    tc = present_sets(word, B)
    cand = []
    if len(tc[("T", "C")]) == 1 and len(tc[("C", "G")]) == 1:
        a1 = next(iter(tc[("T", "C")]))
        a2 = next(iter(tc[("C", "G")]))
        if a1 + a2 < L:
            cand.append(("A", a1, a2))
    if len(tc[("T", "G")]) == 1 and len(tc[("G", "C")]) == 1:
        r1 = next(iter(tc[("T", "G")]))
        r2 = next(iter(tc[("G", "C")]))
        if r1 + r2 < L:
            cand.append(("R", r1, r2))
    return cand


def mkword(L, pc, pg):
    w = ["A"] * L
    w[0] = "T"
    w[pc % L] = "C"
    w[pg % L] = "G"
    return "".join(w)


# completeness on scaled class: gaps (a1,a2) <= B at L=90, B=24
Lsc, Bsc = 90, 24
bad = 0
for a1 in range(1, Bsc + 1):
    for a2 in range(1, Bsc + 1):
        if a1 + a2 >= Lsc:
            continue
        w = mkword(Lsc, a1, a1 + a2)
        c = logic(w, Bsc)
        if c != [("A", a1, a2)]:
            bad += 1
        w2 = mkword(Lsc, a1 + a2, a1)  # T,G,C order: G at a1, C at a1+a2
        c2 = logic(w2, Bsc)
        if c2 != [("R", a1, a2)]:
            bad += 1
chk(bad == 0, "scaled completeness (L=90,B=24): exactly the right candidate")

# exhaustive soundness at L=18, B=6: every defined candidate is correct
Ls, Bs = 18, 6
bad = 0
defined = 0
for pc in range(1, Ls):
    for pg in range(1, Ls):
        if pg == pc:
            continue
        w = mkword(Ls, pc, pg)
        c = logic(w, Bs)
        if c:
            defined += 1
            typ, x1, x2 = c[0]
            if typ == "A":
                ok = (pc == x1) and ((pg - pc) % Ls == x2)
            else:
                ok = (pg == x1) and ((pc - pg) % Ls == x2)
            if not ok or len(c) != 1:
                bad += 1
chk(bad == 0 and defined > 0,
    f"scaled exhaustive soundness (L=18,B=6): {defined} defined, 0 wrong")

# literal obstruction instance: gaps (2001,1,2000) defeats bound 2000
Lo = 4002
wo = mkword(Lo, 2001, 2002)
po = present_sets(wo, 2000)
chk(po[("T", "C")] == set() and po[("T", "G")] == set()
    and po[("C", "G")] == {1},
    "obstruction (2001,1,2000): (T,C),(T,G) empty over [1,2000]")

# ---------- [D] literal members at L = 20000 ----------
print("[D] literal H_d members at L=20000")
for d in (1, 2, 5000):
    w = mkword(20000, d, d + 1)
    from collections import Counter
    cnt = Counter(w)
    pr = present_sets(w, 5000)
    chk(cnt == {"A": 19997, "T": 1, "C": 1, "G": 1}
        and pr[("T", "C")] == {d} and pr[("C", "G")] == {1},
        f"H_{d} at L=20000: A* multiplicities, primitive (unique T), "
        f"(T,C)={{{d}}}, (C,G)={{1}} over [1,5000]")

# ---------- [E] text / gap-map ----------
print("[E] note-text and gap-map checks")
note = (HERE / "x10-o4-grow-506.md").read_text()
for tok in ("GROW-IMP", "kind DS", "C = 2^4149", "O4 stays **OPEN**",
            "unaudited", "## Ledger", "PAIRWG2", "6*10^6"):
    chk(tok in note, f"note contains token {tok!r}")
gap = (HERE / "m2-gap-map-506.md").read_text()
pos = gap.find("x10-o4-grow-506.md")
chk(pos >= 0 and "**O4 stays OPEN.**" in gap[pos:pos + 4000],
    "gap-map O4 entry cites this note and retains OPEN")

print(f"\n{nchecks - len(fails)}/{nchecks} checks passed")
if fails:
    print("FAILURES:")
    for f in fails:
        print(" -", f)
    sys.exit(1)
print("OK")
