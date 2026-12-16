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
      values for the family (which do not extend its range).  Repaired
      2026-12-16: near joints are computed cyclically (signed offsets), the
      reflection symmetry J(0,s) = J(0,L-s) is checked exactly, and the union
      condition is imposed at Psi, not Phi (certified range 25..40);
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
    """Exact P[hit at every sigma in sigmas] (repaired 2026-12-16).

    Each sigma is mapped to a signed representative relative to sigmas[0]
    (cyclic offset in (-L/2, L/2]), and the run DP is run over the finite
    integer interval [min-15, max+15] covering every relevant window, with
    truth letters Z[v % L].  The previous version scanned lo..lo+L-1 with
    flags s <= v <= s+15 and lost every window wrapping past the scan end
    (e.g. sigma = L-1 needed positions up to L+14); the reflection check
    J(0, s) == J(0, L-s) in block [C] detects that loss."""
    Z, c, p = Ztruth(S)
    L = len(Z)
    base = sigmas[0]
    reps = []
    for s in sigmas:
        delta = ((s - base + L // 2) % L) - L // 2
        reps.append(base + delta)
    lo = min(reps) - 15
    hi = max(reps) + 15
    m = len(sigmas)
    st = {((0,) * m, (0,) * m): Fr(1)}
    for v in range(lo, hi + 1):
        t = Z[v % L]
        needs = [Z[(v - s) % L] for s in reps]
        new = {}
        for (runs, flags), pr in st.items():
            for obs in "ACGT":
                w = K(t, obs)
                if not w:
                    continue
                nr = list(runs)
                nf = list(flags)
                for i, s in enumerate(reps):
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
near_signed = list(range(-30, 0)) + list(range(1, 31))
J_signed = {t: joint_hit_prob(S, (0, t % L)) for t in near_signed}
f_signed = {t: hit_prob(S, t % L) for t in near_signed}
for t in near_signed:
    check(J_signed[t] <= f_signed[t], "[C] joint <= marginal at signed t=%d" % t)
for s in range(1, 31):
    check(J_signed[s] == J_signed[-s],
          "[C] reflection J(0,%d) = J(0,L-%d) exactly" % (s, s))
    check(f_signed[s] == f_signed[-s],
          "[C] reflection f(%d) = f(L-%d) exactly" % (s, s))
# near values are k-independent by locality (windows lie within +-45 of the
# defect); spot-checked at k=26, including wrapped (negative) offsets
S26 = truth_per(26)
for t in (1, 8, 16, 30, -1, -8, -16, -30):
    check(joint_hit_prob(S26, (0, t % len(S26))) == J_signed[t],
          "[C] near joint k-independent at signed t=%d" % t)
    check(hit_prob(S26, t % len(S26)) == f_signed[t],
          "[C] near f k-independent at signed t=%d" % t)
# far class values are k-independent by 16-periodicity away from the defect
for kk in (26, 40):
    Skk = truth_per(kk)
    for d in (48, 100, 16 * kk - 48):
        check(hit_prob(Skk, d) == fe[d % 16],
              "[C] far f class value at k=%d d=%d" % (kk, d))
# far factorisation at sample points (disjoint windows)
for s in [40, 100]:
    check(joint_hit_prob(S, (0, s)) == ploc * hit_prob(S, s),
          "[C] far independence at s=%d" % s)

Sn = sum(f_signed.values())
sum0n = sum(J_signed.values())
Cconst = sum0n - ploc * Sn
Sigma0_25 = ploc * (S25 - Sn) + sum0n
P_lower_25 = ploc - Sigma0_25
check(P_lower_25 > Fr(1, 2), "[C] P_lower(25) > 1/2")
check(Fr(357136, 10 ** 9) < Cconst < Fr(357137, 10 ** 9),
      "[C] C = sum0n - p_loc Sn = 0.000357136...")
check(Fr(2593923, 10 ** 7) < Sigma0_25 < Fr(2593924, 10 ** 7),
      "[C] Sigma0(25) = 0.259392...")
check(Fr(5108293, 10 ** 7) < P_lower_25 < Fr(5108294, 10 ** 7),
      "[C] P_lower(25) = 0.510829...")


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


_BOUND_CACHE = {}


def bound_profile(kk):
    """bound[d] = Lemma 3.1/3.2 upper bound on P_d at length 16k (repaired:
    signed near offsets, so wrapped shifts use J(0,-t), not J_near[d % 400]
    of the k=25 scan; far shifts use the class value fe[d % 16])."""
    if kk in _BOUND_CACHE:
        return _BOUND_CACHE[kk]
    Lk = 16 * kk
    bound = [Fr(0)] * Lk
    for d in range(1, Lk):
        if min(d, Lk - d) >= 31:
            bound[d] = fe[d % 16] * (1 - ploc) * (1 - f0) ** chain_len(d, Lk)
        else:
            t = d if d <= 30 else d - Lk
            bound[d] = min(f_signed[t] - J_signed[t], Fr(1, 60))
    _BOUND_CACHE[kk] = bound
    return bound


def B_ub(r, kk, Skk):
    """Upper bound on B_r = sum_{d in bad(r)} P_d: Lemma 3.1 for the 60
    dependent shifts, Lemma 3.2 on the disjoint chain for the others."""
    bound = bound_profile(kk)
    return sum(bound[d] for d in bad_of(Skk, r))


def bad_of(Skk, r):
    Lk = len(Skk)
    base = Skk[(7 + r) % Lk]
    return [d for d in range(1, Lk) if Skk[(7 + r - d) % Lk] != base]


Bmax25 = max(B_ub(r, 25, S) for r in range(L))
check(Bmax25 == sum(bound_profile(25)[1:]),
      "[C] Bmax(25) attained at r=0 (unique G: bad(0) = all d != 0)")
check(Fr(68331, 10 ** 6) < Bmax25 < Fr(68332, 10 ** 6),
      "[C] Bmax(25) = 0.068331...")
Phi25 = Phi(25)
Psi25 = P_lower_25 - 2 * Bmax25 - Fr(1, 10)
print("   Bmax(25) =", float(Bmax25), " Phi(25) =", float(Phi25),
      " Psi(25) =", float(Psi25))
check(Psi25 < Phi25, "[C] the joint-law bound is weaker than Phi at k=25")
check(Fr(27416, 100000) < Psi25 < Fr(27417, 100000),
      "[C] Psi(25) = 0.27416...")


def union_ok_psi(kk, u, psi):
    """Union condition imposed at Psi (repaired: the previous scan imposed
    it at Phi via union_ok, extending the range spuriously to 42)."""
    if psi <= 0:
        return False
    Lk = 16 * kk
    lhs = 2 * Lk * (u + 2) * psi * psi
    return lhs >= ln_bounds(Lk)[1] + (u + 3) * LN2[1]


# scan: the joint-law certificate Psi(k) > 0 with the union condition at Psi.
# Bmax(kk) = B_ub(0) = sum of bound_profile(kk)[1:], since bad(0) is every
# d != 0 (the G at p is unique) and every bad(r) is a subset of {d != 0};
# the brute-force maximum over r is checked at kk = 25 above and kk = 26.
check(max(B_ub(r, 26, truth_per(26)) for r in range(16 * 26))
      == sum(bound_profile(26)[1:]),
      "[C] Bmax(26) attained at r=0")
Psi_of_k = {}
KmaxC = 24
for kk in range(25, 60):
    Psi = ploc - Sigma0_of_k(kk) - 2 * sum(bound_profile(kk)[1:]) - Fr(1, 10)
    Psi_of_k[kk] = Psi
    if Psi > 0 and union_ok_psi(kk, 3, Psi) and kk == KmaxC + 1:
        KmaxC = kk
print("   joint-law certificate range (union at Psi): k <=", KmaxC,
      " Psi(K) =", float(Psi_of_k[KmaxC]),
      " Psi(K+1) =", float(Psi_of_k[KmaxC + 1]),
      " Psi(46) =", float(Psi_of_k[46]))
check(KmaxC == 40,
      "[C] repaired joint-law certificate covers exactly 25..40 for every u >= 3")
check(Psi_of_k[40] > 0 and union_ok_psi(40, 3, Psi_of_k[40]),
      "[C] union condition at Psi holds at k=40, u=3")
check(Psi_of_k[41] > 0 and not union_ok_psi(41, 3, Psi_of_k[41]),
      "[C] Psi(41) > 0 but the union condition at Psi fails at u=3")
check(Fr(4916, 100000) < Psi_of_k[40] < Fr(4917, 100000),
      "[C] Psi(40) = 0.04916...")
check(Fr(3334, 100000) < Psi_of_k[41] < Fr(3335, 100000),
      "[C] Psi(41) = 0.03334...")
check(Psi_of_k[43] > 0 and Psi_of_k[44] < 0,
      "[C] Psi > 0 exactly through k=43")
check(Psi_of_k[46] < 0, "[C] Psi(46) < 0: located mass is the bottleneck")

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
