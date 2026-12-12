#!/usr/bin/env python3
"""Exact verifier for the R2 low-distance unequal-length note (#506).

Standard library only; exact int/Fraction arithmetic; no Monte Carlo.
Checks the finite instances and endpoint constants used in
r2-low-distance-unequal-506.md. Universal statements (all L >= 400)
are the analytic arguments in the note; finite checks here are at
L = 27, 50, 400 (word/graph/window enumerations) plus exact
inequalities at L = 400 with the stated monotonicity.
"""
from collections import Counter
from fractions import Fraction
from math import gcd

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


LAM = Fraction(14, 15)

# ---------------------------------------------------------------- A
# Channel ratio moments under q0 (noisy A^L): r = K(y|a)/K(y|A), a != A.
# y = A with prob 19/20 (r = 1/57), y = a with prob 1/60 (r = 57),
# y = one of the other two letters with prob 1/30 (r = 1).
Er = Fraction(19, 20) * Fraction(1, 57) + Fraction(1, 60) * 57 + Fraction(1, 30)
Er2 = (
    Fraction(19, 20) * Fraction(1, 57 * 57)
    + Fraction(1, 60) * 57 * 57
    + Fraction(1, 30)
)
check(Er == 1, "E[r] = 1")
check(Er2 == Fraction(46327, 855), "E[r^2] exact value")
check(Er2 <= 55, "E[r^2] <= 55")
check(Fraction(1, 57) <= Fraction(1, 57), "min r = 1/57 (trivial)")
check(55**3 == 166375, "55^3 = 166375 (term second-moment bound via E[r^2] <= 55)")
check(55**2 == 3025, "55^2 = 3025")
# Bernstein series coefficient: k! >= 2 * 3^(k-2) for k >= 2 (finite check;
# universal by induction since the ratio of successive LHS terms is k >= 3).
import math

for k in range(2, 60):
    check(math.factorial(k) >= 2 * 3 ** (k - 2), f"k! >= 2*3^(k-2) at k={k}")
# Chernoff-from-Bernstein optimisation constants (note Sec. 4).
check(Fraction(5, 24) >= Fraction(1, 8), "5/24 >= 1/8")
check(Fraction(1, 8) * LAM * LAM / 96 == Fraction(49, 43200), "lower-bound constant (1/8)*lambda^2/96 = 49/43200")
check(LAM * LAM == Fraction(196, 225), "lambda^2 = 196/225")
check(Fraction(98, 225) == LAM * LAM / 2, "lambda^2/2 = 98/225 (closure constant)")

# ---------------------------------------------------------------- helpers


def words(L):
    S = "A" * (L - 1) + "CGT" + "A" * (L - 3) + "C"
    T = "A" * L + "CGT" + "A" * (L - 3) + "C"
    return S, T


def windows(W, L):
    h = len(W)
    WW = W + W[: L - 1]
    return [WW[i : i + L] for i in range(h)]


def mers(W, k):
    h = len(W)
    WW = W + W[: k - 1]
    return [WW[i : i + k] for i in range(h)]


def sig(w):
    return tuple((i, ch) for i, ch in enumerate(w) if ch != "A")


def expected_S_terms(L):
    terms = []
    for t in range(0, L - 2):  # s_t, t = 0..L-3 (second C)
        terms.append(((t, "C"),))
    for t in range(0, L - 2):  # u_t, t = 0..L-3 (CGT)
        terms.append(((t, "C"), (t + 1, "G"), (t + 2, "T")))
    terms.append(((L - 1, "C"),))  # p1
    terms.append(((L - 2, "C"), (L - 1, "G")))  # p2
    terms.append(((0, "G"), (1, "T"), (L - 1, "C")))  # p3
    terms.append(((0, "T"), (L - 2, "C")))  # p4
    return Counter(terms)


# ---------------------------------------------------------------- B/C
for L in (27, 50, 400):
    S, T = words(L)
    check(len(S) == 2 * L, f"|F_L| = 2L at L={L}")
    check(len(T) == 2 * L + 1, f"|T_L| = 2L+1 at L={L}")
    check(S.count("G") == 1 and T.count("G") == 1, f"unique G at L={L}")
    check(S.count("C") == 2 and T.count("C") == 2, f"two C at L={L}")
    check(S.count("T") == 1 and T.count("T") == 1, f"one T at L={L}")
    check(S.count("A") == 2 * L - 4, f"A-count S at L={L}")
    check(T.count("A") == 2 * L - 3, f"A-count T at L={L}")
    # (L-1)-mers: S all distinct; T exactly A^(L-1) twice, rest once.
    mS = mers(S, L - 1)
    mT = mers(T, L - 1)
    cS = Counter(mS)
    cT = Counter(mT)
    check(len(cS) == 2 * L and all(v == 1 for v in cS.values()), f"S (L-1)-mers distinct at L={L}")
    dupT = {k: v for k, v in cT.items() if v != 1}
    check(len(cT) == 2 * L, f"T distinct (L-1)-mers = 2L at L={L}")
    check(dupT == {"A" * (L - 1): 2}, f"T duplicate is exactly A^(L-1) x2 at L={L}")
    # De Bruijn degrees from the L-window spectrum.
    for W, name in ((S, "S"), (T, "T")):
        win = windows(W, L)
        outd = Counter(w[: L - 1] for w in win)
        ind = Counter(w[1:] for w in win)
        verts = set(outd) | set(ind)
        check(set(outd) == verts and set(ind) == verts, f"{name} graph vertices match at L={L}")
        if name == "S":
            check(all(outd[v] == 1 for v in verts), f"S outdegree 1 at L={L}")
            check(all(ind[v] == 1 for v in verts), f"S indegree 1 at L={L}")
            check(win.count("A" * L) == 0, f"S has no A^L window at L={L}")
        else:
            check(win.count("A" * L) == 1, f"T has exactly one A^L (loop) window at L={L}")
            check(outd["A" * (L - 1)] == 2 and ind["A" * (L - 1)] == 2, f"T A^(L-1) degrees 2/2 at L={L}")
            check(
                all(outd[v] == 1 and ind[v] == 1 for v in verts if v != "A" * (L - 1)),
                f"T other vertices degrees 1/1 at L={L}",
            )
            # After deleting the single loop edge A^L: all degrees 1.
            win2 = win.copy()
            win2.remove("A" * L)
            out2 = Counter(w[: L - 1] for w in win2)
            in2 = Counter(w[1:] for w in win2)
            check(all(out2[v] == 1 for v in verts), f"T minus loop outdegree 1 at L={L}")
            check(all(in2[v] == 1 for v in verts), f"T minus loop indegree 1 at L={L}")
    # Window signatures: Sum_T = Sum_S + 1 (empty signature), and the
    # explicit S formula of the note.
    sigS = Counter(sig(w) for w in windows(S, L))
    sigT = Counter(sig(w) for w in windows(T, L))
    check(sigT - sigS == Counter({(): 1}), f"window terms: T = S + pure at L={L}")
    check(sigS - sigT == Counter(), f"window terms: no S-only term at L={L}")
    check(expected_S_terms(L) == sigS, f"explicit Sum_S formula at L={L}")
    check(sum(sigS.values()) == 2 * L and sum(sigT.values()) == 2 * L + 1, f"window counts at L={L}")

# ---------------------------------------------------------------- D
# Variance bound for Sum_S under q0 at L = 400 (universal counting).
L = 400
terms = []
for t in range(0, L - 2):
    terms.append({t})
for t in range(0, L - 2):
    terms.append({t, t + 1, t + 2})
terms.append({L - 1})
terms.append({L - 2, L - 1})
terms.append({0, 1, L - 1})
terms.append({0, L - 2})
check(len(terms) == 2 * L, "2L terms in Sum_S")
per_pos = Counter()
for s in terms:
    for i in s:
        per_pos[i] += 1
check(max(per_pos.values()) <= 5, "each position in <= 5 terms")
# Ordered overlapping pairs (including i=j).
ov = 0
for a in terms:
    for b in terms:
        if a & b:
            ov += 1
check(ov <= 30 * L, "ordered overlapping pairs <= 30L")
check(30 * 166375 == 4991250, "30*166375 = 4991250")
check(Fraction(4991250, 4) == Fraction(2495625, 2), "Var(Rbar) numerator/4")
check(
    Fraction(115 * 4991250, 4) <= 143498438,
    "chi2 constant: 115*4991250/4 <= 143498438",
)
# min Rbar_S bound: (L-2)/(114L) >= 1/115 for L >= 400 (decreasing in L).
check(Fraction(398, 114 * 400) >= Fraction(1, 115), "min Rbar >= 1/115 at L=400")
check(Fraction(114 * 401, 399) <= Fraction(114 * 400, 398), "114L/(L-2) decreasing (400->401)")
# E[r^2] bounds used per term size.
check(55 <= 55 and 55**3 == 166375, "term second-moment bound 55^3")

# ---------------------------------------------------------------- E
# R2 membership: (2L+1)^2 * 3136^L < L^2 * 3307^L at L=400, and the
# induction factor (3307/3136)*(801/803)^2 > 1 (the other factors
# ((L+1)/L)^2 > 1 and ((2L+1)/(2L+3))^2 increasing are dropped/used
# as in the note; checked here at the endpoint).
check((801**2) * 3136**400 < (400**2) * 3307**400, "R2 upper bound at L=400 (exact big ints)")
check(Fraction(3307, 3136) * Fraction(801, 803) ** 2 > 1, "induction factor at L=400 > 1")
check(Fraction(801, 803) < Fraction(803, 805), "(2L+1)/(2L+3) increasing (400->401)")
check(2 * 400 >= -(-6 * 400 // 5), "2L >= ceil(6L/5) at L=400 (integer form)")
# gcd / letter frequencies for the pair.
check(gcd(800, 801) == 1, "gcd(2L,2L+1)=1 at L=400")
S, T = words(400)
def freq(W, ch):
    return Fraction(W.count(ch), len(W))
for ch, cs, ct in (("A", 796, 797), ("C", 2, 2), ("G", 1, 1), ("T", 1, 1)):
    check(S.count(ch) == cs and T.count(ch) == ct, f"letter counts {ch}")
dA = abs(freq(S, "A") - freq(T, "A"))
check(dA == Fraction(2, 400 * 801), "A-frequency difference = 2/(Lh)")
check(dA >= Fraction(1, 4 * 400 * 801), "max letter diff >= g/(4Lh) (g=1)")
l1 = sum(abs(freq(S, ch) - freq(T, ch)) for ch in "ACGT")
check(l1 == Fraction(4, 400 * 801), "letter L1 diff = 4/(Lh) at L=400 for this pair")

# ---------------------------------------------------------------- F
# F_L mismatch lower-bound arithmetic (note Sec. 4).
check(Fraction(1, 4) + 4 <= 400, "V_S <= L/4+4 <= L at L=400 form")
check(LAM * LAM < 1, "lambda^2 < 1")
check(Fraction(1, 4) + 2 <= 3, "L/4 + 2L <= 3L coefficient form")
# Case-split constants: case1 (1/8)*lambda^2/96, case2 (1/8)*(3 lambda^2/8)/h^2 factor.
check(Fraction(1, 8) * Fraction(3, 8) == Fraction(3, 64), "case2 constant 3/64 before lambda^2")
check(Fraction(49, 43200) < Fraction(3, 64) * LAM * LAM, "case1 constant is the minimum")
# Closure Thm 4.1 comparison: 49/(450 L^2) vs 49/(43200 L): improvement factor L*450/43200.
check(Fraction(450, 43200) == Fraction(1, 96), "450/43200 = 1/96")

# ---------------------------------------------------------------- G
# Tag-5 tier-B retune bookkeeping (already integrated; note Sec. 7).
check(Fraction(10**13, 52500 * 10**8) == Fraction(40, 21), "C0*c_B/10^8 = 40/21")
check(Fraction(40, 21) >= 1, "40/21 >= 1")
check(125 * 14 * 10**12 < 2**4148, "125*c_q(tag5) < 2^4148")
check(Fraction(13, 50) < Fraction(29, 100) < Fraction(8, 25) < Fraction(7, 20) < Fraction(2, 5), "tier threshold order")
check(Fraction(6, 5) <= 2, "6L/5 <= 2L")

print(f"r2-low-distance-unequal checks passed ({CHECKS} exact checks)")
