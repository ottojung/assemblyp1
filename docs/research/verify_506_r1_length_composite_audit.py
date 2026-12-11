#!/usr/bin/env python3
"""Independent finite verifier for docs/research/r1-length-composite-audit-506.md (#506).

Standard library only; exact integer/Fraction arithmetic.  It imports neither
the audited verifier (verify_506_r1_length_composite.py) nor any other shipped
verifier.  ln 2 is bracketed by the all-positive atanh series and e by its
factorial series with explicit geometric tails.

Finite checks are evidence for the finite instances and constant inequalities
they name; the universal statements are the arguments in the audit note.
"""

from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


# ============================================================ e and ln 2
# e = sum 1/k!.  Partial sum through k=5 is a lower bound; the tail from k=6
# is at most (1/6!)/(1-1/7).
e_part = sum(Fraction(1, f) for f in (1, 1, 2, 6, 24, 120))
e_lo = e_part
e_hi = e_part + Fraction(1, 720) * Fraction(7, 6)
check(e_lo >= Fraction(27, 10), "e >= 27/10")
check(e_hi <= Fraction(28, 10), "e <= 28/10")

# ln 2 = 2 sum_{k>=0} (1/3)^{2k+1}/(2k+1), all terms positive.
ln2_lo = 2 * sum(Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1) for k in range(12))
ln2_hi = ln2_lo + 2 * Fraction(1, 3) ** 25 / 25 * Fraction(9, 8)
check(ln2_lo >= Fraction(693, 1000), "ln2 >= 0.693")
check(ln2_hi <= Fraction(7, 10), "ln2 <= 0.7")

# c_B: v5 = 45472/855, 684/855 = 4/5, so (ln2)/(684 v5) >= 1/52500 iff
# ln2 >= 45472/65625.
check(Fraction(684, 855) == Fraction(4, 5), "684/855 = 4/5")
check(ln2_lo >= Fraction(45472, 65625), "c_B = (ln2)/(684 v5) >= 1/52500")

# ============================================================ A: R1 and guards
for L in range(400, 1201):
    # R1 is the integer interval [L+1, ceil(6L/5)-1].
    check(6 * L > 5 * L, f"6L/5 > L at L={L}")
    check(L + 1 < Fraction(6 * L, 5), f"L+1 < 6L/5 at L={L}")
    check(-((-6 * L) // 5) - 1 >= L + 1, f"ceil(6L/5)-1 >= L+1 at L={L}")
    # h = L boundary: the minimal guarded candidate J = L+1 is strictly
    # longer than h, and J cannot divide h in the all-good case.
    check(L + 1 > L, f"J=L+1 > h=L at L={L}")
    check(L % (L + 1) != 0, f"(L+1) does not divide L at L={L}")
check((6 * 400) // 5 == 480, "6*400/5 = 480")
check(480 - 1 == 479, "R1 at L=400 is h=401..479")
check(-((-6 * 401) // 5) == 482, "ceil(6*401/5) = 482")
check(482 - 1 >= 402, "R1 at L=401 is h=402..481")
check(6 * 401 - 5 * 481 > 0, "481 < 6*401/5")

# ============================================================ B: caps / constants
C0 = 10 ** 8
cB = Fraction(1, 52500)
check(C0 * cB / 1000 == Fraction(40, 21), "C0*c_B/1000 = 40/21")
check(Fraction(40, 21) >= 1, "40/21 >= 1")
check(4096 * 52500 == 215040000, "c_q = 4096/c_B = 215040000")
for u in range(3, 301):
    check(u + 1 <= Fraction(4 * u, 3), f"(u+1) <= 4u/3 at u={u}")
    check(3072 * (u + 1) <= 4096 * u, f"3072(u+1) <= 4096u at u={u}")
    check(192 * (u + 1) <= 256 * u, f"192(u+1) <= 256u at u={u}")
    check(1536 * (u + 1) >= 1000 * u, f"1536(u+1) >= 1000u at u={u}")
check(3072 * 4 == 4096 * 3, "3072(u+1) = 4096u at u=3 (equality)")
check(192 * 4 == 256 * 3, "192(u+1) = 256u at u=3 (equality)")
check(1536 * 400 ** 3 * 4 >= 1, "ceil absorber: 1536 B^4 (u+1)/L >= 1 at B=L=400, u=3")

# ============================================================ C: Kguard
V = Fraction(3307, 3136)
check(Fraction(1027, 1000) ** 2 >= V, "sqrt(V) <= 1027/1000")
check(1027 ** 25 <= 2 * 1000 ** 25, "(1027/1000)^25 <= 2")
check(400 * 2 ** 16 + 400 <= 4 * 400 * 2 ** 17,
      "J <= Kguard implies J <= 4L 2^{L/25+1} at L=400")

# ============================================================ D: gap thresholds
check(Fraction(4650, 49) <= 400, "4650/49 <= 400")
P = Fraction(7, 50) * 400
check(P <= 400, "P = 7L/50 <= L at L=400")
check(P * (P + 1) / 2 >= 400, "P(P+1)/2 >= L at P=7L/50, L=400")
check(Fraction(25, 3) < 400, "25/3 < 400 (nearest-window uniqueness)")
check(Fraction(50, 3) < 400, "50/3 < 400 (increment step)")
check(Fraction(13, 50) * 400 - 1 > Fraction(7, 50) * 400, "13L/50-1 > 7L/50 at L=400")
check(Fraction(7, 25) * 400 + 1 < Fraction(2, 5) * 400 - 1, "7L/25+1 < 2L/5-1 at L=400")
check(Fraction(2, 7) - Fraction(1, 50) - Fraction(1, 1000) == Fraction(1853, 7000),
      "gap coefficient = 1853/7000")
check(Fraction(1853, 7000) >= Fraction(1, 4), "1853/7000 >= 1/4")
check(144 <= 400, "|S| >= 144 at L >= 400")

# eps_L endpoint and monotonicity: 4L^2 2^{-(69/1000)L+11/5} <= 1/50,
# ratio ((L+1)/L)^2 2^{-31/500} <= 1 (31/500 <= 69/1000).
check(200 * 400 ** 2 <= 2 ** 25, "200 L^2 <= 2^25 at L=400")
check(25 <= Fraction(127, 5), "25 <= 127/5 (eps_L endpoint)")
check(401 ** 1000 <= 2 ** 31 * 400 ** 1000, "eps_L monotone ratio at L=400")

# TV endpoint and monotonicity: (800/7)L^2 2^{-(19/75)L+2} <= 1/1000.
check(Fraction(800, 7) * 400 ** 2 * 4 * 1000 <= 2 ** 37, "TV coefficient at L=400")
check(37 <= Fraction(19 * 400, 75), "37 <= 19*400/75")
check(401 ** 150 <= 2 ** 19 * 400 ** 150, "TV monotone ratio at L=400")

# range of e(v_x) <= J L 2^{-L/3} <= 1/100.
check(100 * 4 * 400 ** 2 <= 2 ** 26, "range endpoint numerator")
check(26 <= Fraction(22 * 400, 75) - 1, "26 <= (22/75)L - 1 at L=400")

# ============================================================ E: per-window mgf
type11 = Fraction(19, 20) * Fraction(10, 27) + Fraction(14, 5) / 60 + Fraction(1, 30)
check(2 ** 6 * type11 ** 5 <= 1, "type-11 factor <= 2^{-6/5}")
type10 = Fraction(19, 20) * Fraction(14, 5) + Fraction(10, 27) / 60 + Fraction(1, 30)
check(type10 <= Fraction(27, 10), "type-10 factor <= 27/10")
check(27 ** 20 <= 10 ** 20 * 2 ** 29, "27/10 <= 2^{29/20}")
type01 = Fraction(19, 20) + (Fraction(14, 5) + Fraction(10, 27)) / 60 + Fraction(1, 60)
check(type01 <= Fraction(51, 50), "type-01 factor <= 51/50")
check(51 ** 25 <= 50 ** 25 * 2, "51/50 <= 2^{1/25}")
check(Fraction(81, 1250) < Fraction(693, 3000), "plain Hoeffding exponent 81/1250 is short")
check(Fraction(11, 75) * 400 >= Fraction(6, 5), "mgf repair: (11/75)L >= 6/5 at L=400")

# replacement worst case: 6/5 + 29/20 > 6/5 + 1/25
check(Fraction(29, 20) > Fraction(1, 25), "type-10 coefficient dominates type-01")

# ============================================================ F: m' chain
X = Fraction(192)  # X = 192 B^4/L at its smallest relevant value
check(8 * X - 1 >= 4 * X, "8X-1 >= 4X at X=1")
check(2 * X - Fraction(1, 2) >= X, "floor(n_b/2) >= X from n_b >= 4X")
check(37 ** 4 <= 192 * 10 ** 4, "192^{1/4} >= 37/10")
check(7 * 1 - 1 >= 5 * 1, "7X'-1 >= 5X' at X'=1")
check(3 ** 3 * 160000 <= 250 ** 3, "(3/250)^{3/4} <= 1/20")
check(5 >= 100 * Fraction(1, 20), "5X' >= 100 (X'/20)")
for u in range(3, 101):
    for NA in (1, 2, 10, 100, 1000, 10 ** 6):
        check(2 * (u + 1) * (NA + 1) <= 12 * u * NA, f"n <= 12u N_A at u={u}, N_A={NA}")
check(Fraction(25, 100) <= Fraction(1, 4), "tau^2 = 25L/m' <= 1/(4L) at m'=100L^2")

# ============================================================ G: budgets
check(Fraction(27, 10) ** 8 >= 512, "e^8 >= 512")
check(Fraction(27, 10) ** 25 >= 22 ** 8, "e^{25/8} >= 22")
check(Fraction(98, 100) ** 2 * Fraction(25, 3) >= 8, "(0.98)^2*25/3 >= 8")
check(Fraction(1, 22) + Fraction(1, 256) <= Fraction(1, 20), "1/22+1/256 <= 1/20")
check(Fraction(1, 48) + Fraction(3, 256) <= Fraction(1, 24), "1/48+3/256 <= 1/24")
check(100 >= 76, "D(1/2||1/20) >= ln2 iff 100 >= 76")
check(144 >= 92, "D(1/2||1/24) >= ln2 iff 144 >= 92")
check(2 * (400 + 1 + Fraction(400, 2000)) + Fraction(2, 3) * 400 / 40 <= 3 * 400,
      "Bernstein denominator <= 3L at L=400")

# ============================================================ H: integer forms / work
for L in range(2, 51):
    for d in range(0, 2 * L + 2):
        check((5 * d >= 2 * L - 5) == (d >= Fraction(2 * L, 5) - 1),
              f"WinSep integer form at L={L}, d={d}")
for L in range(400, 801):
    for u in (3, 4, 10):
        for n in (L, 1000 * L, 10 ** 6):
            check(L <= 1000 * u * n, f"L <= 1000un at L={L}, u={u}, n={n}")
            check(Fraction(n * L, 1000 * u) <= n * n,
                  f"Bcap^4 <= nL/(1000u) <= n^2 at L={L}, u={u}, n={n}")
for nb in range(2, 60):
    for U in range(2, 40):
        for J in range(1, U + 1):
            mb = nb // U
            check(mb * J <= nb, f"m'J <= n_b at n_b={nb}, U={U}, J={J}")

# ============================================================ I: m-sequence instances at L=424
def m_sequence(q=9):
    """Period 2^q-1 binary m-sequence of x^q + x^{q-5} + 1 (q=9: x^9+x^4+1)."""
    reg = [1] + [0] * (q - 1)
    out = []
    for _ in range(2 ** q - 1):
        out.append(reg[0])
        fb = reg[0] ^ reg[q - 5]
        reg = reg[1:] + [fb]
    return out


def windows(bits, L):
    n = len(bits)
    v = 0
    for i in range(L):
        v = (v << 1) | bits[i % n]
    mask = (1 << L) - 1
    out = [v]
    for z in range(1, n):
        v = ((v << 1) & mask) | bits[(z + L - 1) % n]
        out.append(v)
    return out


def primitive(word):
    n = len(word)
    return all(word != word[s:] + word[:s] for s in range(1, n))


def deltas(Sbits, Wg, L):
    return [min((w ^ v).bit_count() for v in Wg) for w in windows(Sbits, L)]


bits = m_sequence(9)
h = len(bits)
L = 424
G = 0
for b in bits:
    G = (G << 1) | b
Ds = []
for s in range(1, h):
    rot = ((G << s) | (G >> (h - s))) & ((1 << h) - 1)
    Ds.append((G ^ rot).bit_count())
check(set(Ds) == {256}, "m-sequence D_s = 256 exactly")
check(min(Ds) - (h - L) >= Fraction(2 * L, 5) - 1, "WinSep at (h,L) = (511,424) by sandwich")
Wg = windows(bits, L)

# h = L < J.
Sb = bits[:L]
d = deltas(Sb, Wg, L)
check(primitive("".join("AC"[b] for b in Sb)), "h=L instance primitive")
check(sum(d) >= L, "h=L: sum delta_z >= L")

# h = J, S not a rotation of g.
Sb = [b ^ (1 if i == 0 else 0) for i, b in enumerate(bits)]
d = deltas(Sb, Wg, L)
check(primitive("".join("AC"[b] for b in Sb)), "h=J instance primitive")
check(sum(d) >= L, "h=J: sum delta_z >= L")

# h = 2J > J, one defect: the tight all-good case.
Sb = [b ^ (1 if i == 0 else 0) for i, b in enumerate(bits * 2)]
d = deltas(Sb, Wg, L)
check(primitive("".join("AC"[b] for b in Sb)), "h=2J instance primitive")
check(max(d) < Fraction(7 * L, 50), "h=2J one-defect: all delta_z < 7L/50")
check(sum(d) == L, "h=2J one-defect: sum delta_z = L (tight)")
check(Fraction(sum(d), len(Sb)) >= Fraction(L, 4 * len(Sb)), "h=2J: delta-bar >= L/(4h)")

# h = 2J > J, many defects: the bad case.
Sb = [b ^ (1 if i % 3 == 0 else 0) for i, b in enumerate(bits * 2)]
d = deltas(Sb, Wg, L)
Pm = max(d)
check(primitive("".join("AC"[b] for b in Sb)), "bad instance primitive")
check(50 * Pm >= 7 * L, "bad instance: P >= 7L/50")
check(sum(d) >= Pm * (Pm + 1) // 2, "bad instance: sum delta_z >= P(P+1)/2")
check(Pm * (Pm + 1) // 2 >= L, "bad instance: P(P+1)/2 >= L")

# The L >= 400 restriction is essential: at L = 2 the analogue of
# Lemma 5.1(iii) fails for g = AAC (WinSep is vacuous at L = 2) and the
# primitive truth S = AC: delta_z = 0 for both windows, so sum = 0 < L.
def ham(a, b):
    return sum(x != y for x, y in zip(a, b))


g2 = "AAC"
S2 = "AC"
Wg2 = ["".join(g2[(x + i) % len(g2)] for i in range(2)) for x in range(len(g2))]
d2 = [min(ham("".join(S2[(z + i) % len(S2)] for i in range(2)), v) for v in Wg2)
      for z in range(len(S2))]
check(len(S2) == 2 and d2 == [0, 0] and sum(d2) < 2,
      "the L=2 analogue of Lemma 5.1(iii) fails (why L >= 400 is assumed)")

# ============================================================ J: R1 nonemptiness constants (context)
check(Fraction(49, 800) / Fraction(6, 5) == Fraction(49, 960), "band-edge exponent")
check(400 < 512, "400 < 512")
check(2 * 9 * ln2_hi < Fraction(49 * 400, 960), "2 ln 400 < 49*400/960")

print(f"r1-length-composite-audit checks passed ({CHECKS} checks)")
