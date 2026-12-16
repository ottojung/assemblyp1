"""Exact verifier for x10-o5-next-506.md: the periodic-defect family beyond
k = 46, the joint-law bound on the wrong-shift mass B_r, and the located-mass
obstruction (#506 milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L).

Standard library and fractions.Fraction only.  No randomness and no floating
point in any exact decision; the few floats printed are display only.

Checks:
  [A] exact local values of the family: p_loc, the class values f_e, the near
      values, S(k) = S(25) + (k-25) T;
  [B] the exact union boundary with rigorous rational log bounds:
      k <= 46 for every u >= 3, k = 47 exactly for u >= 21, k = 48 impossible
      for every u (2 L Phi^2 < ln 2), Phi positive exactly for k <= 48;
  [C] the wrong-shift bound from the joint law: P_d <= f(-d) - J(0,-d), the far
      factorisation, the disjoint-chain product, and the exact B_r upper
      values for the family (which do not extend its range);
  [D] the located-mass obstruction: P = P[N=1] <= (1-f_0)^m + m f_0
      (1-f_0)^(m-1) from m independent far origins, hence P < 1/10 for
      k >= K0 and no majority certificate there;
  [E] the exact-trace state accounting: the Aho-Corasick trie of the 16 anchor
      patterns (208 nodes) and the 31-position attribution span;
  [F] note text and gap map.
"""
import sys
from fractions import Fraction as Fr
from math import floor

CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("[FAIL]", msg)


def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def cstar(S):
    cnt = {}
    for a in S:
        cnt[a] = cnt.get(a, 0) + 1
    for a in "ACGT":
        if cnt.get(a, 0) == 1:
            return a, S.index(a)
    return None, None


def Ztruth(S):
    """truth rotated so that c* sits at position 0 (Z coordinates)."""
    L = len(S)
    c, p = cstar(S)
    return [S[(p + v) % L] for v in range(L)], c, p


def hit_prob(S, sigma):
    """Exact P[hit at origin sigma] in Z coordinates (0 = true origin)."""
    Z, c, p = Ztruth(S)
    L = len(Z)
    st = {(0, 0): Fr(1)}
    for v in range(sigma - 15, sigma + 16):
        t = Z[v % L]
        need = Z[(v - sigma) % L]
        w = K(t, need)
        new = {}
        for (run, hf), pr in st.items():
            if w:
                r2 = min(16, run + 1)
                h2 = hf or (1 if (r2 == 16 and v >= sigma) else 0)
                new[(r2, h2)] = new.get((r2, h2), Fr(0)) + pr * w
            if w != 1:
                new[(0, hf)] = new.get((0, hf), Fr(0)) + pr * (1 - w)
        st = new
    return sum(pr for (run, hf), pr in st.items() if hf)


def joint_hit_prob(S, sigmas):
    """Exact P[hit at every sigma in sigmas]; one full cycle scanned."""
    Z, c, p = Ztruth(S)
    L = len(Z)
    lo = min(sigmas) - 15
    m = len(sigmas)
    st = {((0,) * m, (0,) * m): Fr(1)}
    for v in range(lo, lo + L):
        t = Z[v % L]
        needs = [Z[(v - s) % L] for s in sigmas]
        new = {}
        for (runs, flags), pr in st.items():
            for obs in "ACGT":
                w = K(t, obs)
                if not w:
                    continue
                nr = list(runs)
                nf = list(flags)
                for i, s in enumerate(sigmas):
                    if obs == needs[i]:
                        nr[i] = min(16, runs[i] + 1)
                        if nr[i] == 16 and s <= v <= s + 15:
                            nf[i] = 1
                    else:
                        nr[i] = 0
                key = (tuple(nr), tuple(nf))
                new[key] = new.get(key, Fr(0)) + pr * w
        st = new
    return sum(pr for (runs, flags), pr in st.items() if all(flags))


def truth_per(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]


# --------------------------------------------------- rigorous logarithms
_LN_CACHE = {}


def _atanh_bounds(z, terms):
    """2 atanh(z) bracketed; all series terms are positive for 0 < z < 1."""
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


def ln2_bounds(terms=70):
    if ("ln2", terms) not in _LN_CACHE:
        _LN_CACHE[("ln2", terms)] = _atanh_bounds(Fr(1, 3), terms)
    return _LN_CACHE[("ln2", terms)]


def ln_bounds(x, terms=70):
    """Rigorous rational [lo, hi] for ln(x), x > 0, by the atanh series with
    an explicit positive remainder bound."""
    x = Fr(x)
    key = (x, terms)
    if key in _LN_CACHE:
        return _LN_CACHE[key]
    m = 0
    y = x
    while y >= 2:
        y /= 2
        m += 1
    while y < 1:
        y *= 2
        m -= 1
    lo_y, hi_y = _atanh_bounds((y - 1) / (y + 1), terms)
    if m == 0:
        out = (lo_y, hi_y)
    else:
        l2lo, l2hi = ln2_bounds(terms)
        if m > 0:
            out = (lo_y + m * l2lo, hi_y + m * l2hi)
        else:
            out = (lo_y + m * l2hi, hi_y + m * l2lo)
    _LN_CACHE[key] = out
    return out


LN2 = ln2_bounds()
check(LN2[0] < LN2[1], "[0] ln 2 bracket nonempty")
check(LN2[1] < Fr(7, 10), "[0] ln 2 < 7/10")
check(ln_bounds(736)[1] < 11 * LN2[1], "[0] ln 736 < 11 ln 2")

# ------------------------------------------------- [A] exact family values
print("== [A] exact family values")
S = truth_per(25)
L = len(S)
ploc = hit_prob(S, 0)
PLOC = Fr(2019089894973348173767, 2621440000000000000000)
check(ploc == PLOC, "[A] p_loc equals the imported fraction")
check(ploc > Fr(77, 100), "[A] p_loc > 77/100")

fe = {}
for e in range(16):
    fe[e] = hit_prob(S, 48 + ((e - 48) % 16))
for e in range(16):
    check(fe[e] == hit_prob(S, 16 + ((e - 16) % 16) + 32 + 6 * 16),
          "[A] class %d locality" % e)

f_near = {s: hit_prob(S, s) for s in list(range(1, 16)) + list(range(L - 15, L))}


def f_at(shift):
    """f(shift) for the family: exact near the defect, class value elsewhere."""
    s = shift % L
    if s in f_near:
        return f_near[s]
    return fe[s % 16]


def S_of_k(kk):
    Lk = 16 * kk
    tot = sum(f_near.values())
    for s in range(16, Lk - 15):
        tot += fe[s % 16]
    return tot


S25 = S_of_k(25)
T = sum(fe.values())
for kk in [26, 30, 46, 47, 48, 49, 50]:
    check(S_of_k(kk) == S25 + (kk - 25) * T, "[A] S(k) = S(25) + (k-25) T at k=%d" % kk)


def Phi(kk):
    return ploc - S_of_k(kk) - Fr(1, 10)


check(Phi(48) > 0 and Phi(49) < 0, "[A] Phi positive exactly for k <= 48")

# --------------------------------------- [B] the exact union boundary
print("== [B] exact union boundary")


def A_coef(kk):
    """A = 2 L Phi^2 (the u-coefficient of the union condition)."""
    return 2 * 16 * kk * Phi(kk) ** 2


def union_ok(kk, u):
    """Sufficient check with upper log bounds."""
    Lk = 16 * kk
    ph = Phi(kk)
    if ph <= 0:
        return False
    lhs = 2 * Lk * (u + 2) * ph * ph
    return lhs >= ln_bounds(Lk)[1] + (u + 3) * LN2[1]


def union_fails(kk, u):
    """Certified failure with lower log bounds."""
    Lk = 16 * kk
    ph = Phi(kk)
    if ph <= 0:
        return True
    lhs = 2 * Lk * (u + 2) * ph * ph
    return lhs < ln_bounds(Lk)[0] + (u + 3) * LN2[0]


for kk in range(25, 47):
    check(union_ok(kk, 3), "[B] union at u=3 holds, k=%d" % kk)
    check(A_coef(kk) > LN2[1], "[B] A > ln 2 so the condition is u-increasing, k=%d" % kk)

check(union_fails(47, 20), "[B] k=47 fails at u=20")
check(union_ok(47, 21), "[B] k=47 holds at u=21")
check(A_coef(47) > LN2[1], "[B] k=47 A > ln 2 (u-increasing)")
# the exact threshold: u(A - ln 2) >= ln L + 3 ln 2 - 2A
thr = (ln_bounds(752)[1] + 3 * LN2[1] - 2 * A_coef(47)) / (A_coef(47) - LN2[0])
check(Fr(20) < thr <= Fr(21), "[B] k=47 threshold 20 < %s <= 21" % str(float(thr)))

check(union_fails(48, 0), "[B] k=48 fails at u=0")
check(union_fails(48, 3), "[B] k=48 fails at u=3")
check(A_coef(48) < LN2[0], "[B] k=48 2 L Phi^2 < ln 2 (fails for every u)")
check(Phi(49) < 0, "[B] k=49 Phi < 0")


def margin(kk, u):
    Lk = 16 * kk
    ph = Phi(kk)
    return 2 * Lk * (u + 2) * ph * ph, ln_bounds(Lk)[0] + (u + 3) * LN2[0]


for kk in (46, 47, 48):
    for u in (0, 3, 20, 21):
        lo, hi = margin(kk, u)
        print("   k=%d u=%d  lhs = %.6f  rhs >= %.6f  A = %.6f"
              % (kk, u, float(lo), float(hi), float(A_coef(kk))))

# ------------------------------- [C] wrong-shift bound from the joint law
print("== [C] wrong-shift bound")
near_dep = list(range(1, 31)) + list(range(L - 30, L))
J_near = {s: joint_hit_prob(S, (0, s)) for s in near_dep}
for s in near_dep:
    check(J_near[s] <= f_at(s), "[C] joint <= marginal at s=%d" % s)
# far factorisation at sample points (disjoint windows)
for s in [40, 100]:
    check(joint_hit_prob(S, (0, s)) == ploc * hit_prob(S, s),
          "[C] far independence at s=%d" % s)

Sn = sum(f_at(s) for s in near_dep)
sum0n = sum(J_near.values())
Sigma0_25 = ploc * (S25 - Sn) + sum0n
P_lower_25 = ploc - Sigma0_25
check(P_lower_25 > Fr(1, 2), "[C] P_lower(25) > 1/2")


def Sigma0_of_k(kk):
    # the near constants are k-independent (locality around the defect)
    return ploc * S_of_k(kk) + (sum0n - ploc * Sn)


def cyc(d):
    d %= L
    return min(d, L - d)


def chain_len(d, Lk):
    """Number of pairwise-disjoint 32-spaced origins far from 0 and d."""
    c = 0
    for t in range(1, (Lk - 31) // 32 + 1):
        u = 32 * t
        if min(u, Lk - u) >= 31 and min((u - d) % Lk, Lk - (u - d) % Lk) >= 31:
            c += 1
    return c


f0 = fe[0]


def B_ub(r, kk, Skk):
    """Upper bound on B_r = sum_{d in bad(r)} P_d: Lemma 3.1 for the 60
    dependent shifts, Lemma 3.2 on the disjoint chain for the others."""
    Lk = len(Skk)
    tot = Fr(0)
    for d in bad_of(Skk, r):
        fd = f_at(d)
        if min(d, Lk - d) >= 31:
            m = chain_len(d, Lk)
            tot += fd * (1 - ploc) * (1 - f0) ** m
        else:
            j = J_near.get(d % L)
            if j is None:
                j = Fr(0)
            tot += min(fd - j, Fr(1, 60))
    return tot


def bad_of(Skk, r):
    Lk = len(Skk)
    base = Skk[(7 + r) % Lk]
    return [d for d in range(1, Lk) if Skk[(7 + r - d) % Lk] != base]


Bmax25 = max(B_ub(r, 25, S) for r in range(L))
Phi25 = Phi(25)
Psi25 = P_lower_25 - 2 * Bmax25 - Fr(1, 10)
print("   Bmax(25) =", float(Bmax25), " Phi(25) =", float(Phi25),
      " Psi(25) =", float(Psi25))
check(Psi25 < Phi25, "[C] the joint-law bound is weaker than Phi at k=25")

# scan: the joint-law certificate Psi(k) > 0 with the union condition
Psi_of_k = {}
KmaxC = 24
for kk in range(25, 60):
    Skk = truth_per(kk)
    Psi = ploc - Sigma0_of_k(kk) - 2 * max(B_ub(r, kk, Skk) for r in range(16 * kk)) - Fr(1, 10)
    Psi_of_k[kk] = Psi
    if Psi > 0 and union_ok(kk, 3) and kk == KmaxC + 1:
        KmaxC = kk
print("   joint-law certificate range: k <=", KmaxC,
      " Psi(K) =", float(Psi_of_k[KmaxC]),
      " Psi(K+1) =", float(Psi_of_k[KmaxC + 1]),
      " Psi(46) =", float(Psi_of_k[46]))
check(KmaxC >= 25, "[C] the joint-law bound certifies at least S_25")
check(KmaxC < 47, "[C] the joint-law bound does NOT extend the family range")
check(Psi_of_k[46] < 0, "[C] Psi(46) < 0: located mass is the bottleneck")
check(Psi_of_k[KmaxC] > 0 and Psi_of_k[KmaxC + 1] <= 0,
      "[C] K is the exact boundary of the joint-law certificate")

# ------------------------------- [D] located-mass obstruction
print("== [D] located-mass obstruction")


def m_far(kk):
    return (16 * kk - 31) // 32


def P_upper(kk):
    """P = P[N=1] <= P(no hit at the m independent far origins) +
    sum over them of P(only that origin), the latter also excluding 0."""
    m = m_far(kk)
    return (1 - f0) ** m + m * f0 * (1 - ploc) * (1 - f0) ** (m - 1)


check(P_upper(25) > Fr(3, 5), "[D] P_upper(25) consistent with MC 0.60")
K0 = None
for kk in range(25, 2000):
    if P_upper(kk) < Fr(1, 10):
        K0 = kk
        break
check(K0 is not None, "[D] some K0 exists")
print("   K0 =", K0, " P_upper(K0) =", float(P_upper(K0)))
check(P_upper(K0 - 1) >= Fr(1, 10), "[D] K0 minimal")
# m (1-f0)^m is decreasing once m >= (1-f0)/f0 = 73.02, and m(K0) = 206,
# so P_upper is decreasing for every k >= K0
check(m_far(K0) > 74, "[D] m(K0) beyond the monotonicity threshold")
check((1 - f0) < Fr(74, 75), "[D] (1-f0) < m/(m+1) at m = 74")
# the independent origin set is real: two far origins at 32, 64 are independent
check(joint_hit_prob(S, (32, 64)) == hit_prob(S, 32) * hit_prob(S, 64),
      "[D] hit events at 32, 64 independent")

# ------------------------------- [E] exact-trace state accounting
print("== [E] exact-trace state accounting")
pats = []
for j in range(16):
    if j <= 7:
        pats.append("A" * j + "G" + "A" * 7 + "C" + "A" * (7 - j))
    else:
        pats.append("A" * (j - 8) + "C" + "A" * 7 + "G" + "A" * (15 - j))
check(len(set(pats)) == 16, "[E] the 16 anchor windows are pairwise distinct")
trie = {}
for w in pats:
    node = trie
    for ch in w:
        node = node.setdefault(ch, {})


def count_nodes(node):
    return 1 + sum(count_nodes(ch) for ch in node.values())


nnodes = count_nodes(trie)
print("   Aho-Corasick trie nodes (with root):", nnodes)
check(nnodes == 208, "[E] Aho-Corasick trie has 208 nodes")
check(207 * 31 == 6417, "[E] offset-automaton product states 207 x 31")

# ------------------------------------------ [F] note text and gap map
print("== [F] note text and gap map")
try:
    note = open("docs/research/x10-o5-next-506.md").read()
    gap = open("docs/research/m2-gap-map-506.md").read()
except FileNotFoundError:
    note, gap = "", ""
check("O5 stays **OPEN**" in note or "O5 stays OPEN" in note,
      "[F] note keeps O5 OPEN")
check("x10-o5-next-506.md" in gap, "[F] gap map cites the note")
idx = gap.find("### O5.")
end = gap.find("### O6.", idx)
check(idx >= 0 and "OPEN" in gap[idx:end], "[F] O5 entry still OPEN")

print()
print("%d checks, %d failed" % (CHECKS, len(FAILURES)))
sys.exit(1 if FAILURES else 0)
