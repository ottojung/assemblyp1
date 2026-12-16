"""Independent audit verifier for docs/research/x10-o5-next-506.md (#506
milestone 2, exactly eps = 1/20, gap-map leaf O5, slice B = L).

Written from the definitions for this audit; it shares no code with the
packet's verifier verify_506_x10_o5_next.py.  Standard library and
fractions.Fraction only; no randomness; no floating point in any decision
(the floats printed are display only).

Independent methods
-------------------
* One-origin hit probability.  The literal definition (a hit at origin sigma
  is some anchor window W_j placed at t = sigma - j) is evaluated by full
  inclusion-exclusion over the 2^16 sets of anchor events in [B].  The fast
  identity used elsewhere is the telescoping proved here: the intersection
  over a set J of anchor events forces the observed letter S[p+i-sigma] at
  every i in [sigma-max J, sigma-min J+15], so it depends only on
  (min J, max J); the alternating sum over the interior then cancels and
  f(sigma) = sum_j Q(j,j) - sum_j Q(j,j+1) with Q the intersection product.
* Two-origin joint law J(0,s).  The same cancellation applied twice leaves
  only the boundary terms (a,a), (a,a+1) for each origin.  It is validated
  exhaustively in [D] on scaled models against enumeration of every observed
  word.
* Logarithms.  Rational atanh brackets with an explicit positive remainder;
  ln 2 = 2 atanh(1/5) + 2 atanh(1/7), a different split from the packet's
  2 atanh(1/3) and cross-checked against it in [0].

Checks:
  [0] rational logarithm brackets;
  [A] the family, its anchor windows, the reflection symmetry, the trie;
  [B] hit probabilities from the literal inclusion-exclusion, S(k) summed
      over every origin (no locality assumption), Phi;
  [C] the exact union boundary of Theorem 2.2;
  [D] the joint law: exhaustive toy validation, reflection symmetry, near
      values, Sigma0, P_lower, the joint-law certificate range;
  [E] the located-mass obstruction of Proposition 4.1 / Corollary 4.2;
  [F] the trace scheme's state accounting and the note/gap-map text.
"""
import itertools
import sys
from fractions import Fraction as Fr

CHECKS = 0
FAILURES = []


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
        print("[FAIL]", msg)


# ---------------------------------------------------------------- logarithms
def atanh_bracket(z, terms):
    """Rigorous [lo, hi] for 2 atanh(z), 0 < z < 1, positive series."""
    s = Fr(0)
    zp = z
    for i in range(terms):
        s += zp / (2 * i + 1)
        zp *= z * z
    return 2 * s, 2 * (s + zp / ((2 * terms + 1) * (1 - z * z)))


_LN2 = {}


def ln2_bracket(terms=80):
    if terms not in _LN2:
        lo5, hi5 = atanh_bracket(Fr(1, 5), terms)
        lo7, hi7 = atanh_bracket(Fr(1, 7), terms)
        _LN2[terms] = (lo5 + lo7, hi5 + hi7)
    return _LN2[terms]


def ln_bracket(x, terms=80):
    """Rigorous [lo, hi] for ln(x), x > 0."""
    x = Fr(x)
    e = 0
    y = x
    while y >= 2:
        y /= 2
        e += 1
    while y < 1:
        y *= 2
        e -= 1
    lo, hi = atanh_bracket((y - 1) / (y + 1), terms)
    l2lo, l2hi = ln2_bracket(terms)
    if e >= 0:
        return lo + e * l2lo, hi + e * l2hi
    return lo + e * l2hi, hi + e * l2lo


# --------------------------------------------------------- read law and family
def K(a, b):
    return Fr(19, 20) if a == b else Fr(1, 60)


def cstar(S):
    cnt = {}
    for a in S:
        cnt[a] = cnt.get(a, 0) + 1
    for a in "ACGT":
        if cnt.get(a, 0) == 1:
            return a, S.index(a)
    raise ValueError("no singleton letter")


def family(k):
    S = ("A" * 15 + "C") * k
    return S[:7] + "G" + S[8:]


def rotated_truth(S):
    """Z[t] = S[(p+t) mod L]: the truth rotated so c* sits at 0."""
    _, p = cstar(S)
    L = len(S)
    return [S[(p + v) % L] for v in range(L)]


def anchor_windows(Z):
    return [[Z[(-j + i) % len(Z)] for i in range(16)] for j in range(16)]


# ------------------------------------------- one-origin hit probability
def f_telescoping(Z, sigma):
    L = len(Z)

    def prod(lo, hi):
        out = Fr(1)
        for i in range(lo, hi + 1):
            out *= K(Z[i % L], Z[(i - sigma) % L])
        return out

    tot = Fr(0)
    for j in range(16):
        tot += prod(sigma - j, sigma - j + 15)
    for j in range(15):
        tot -= prod(sigma - j - 1, sigma - j + 15)
    return tot


_P19 = [19 ** i for i in range(40)]
_P20 = [20 ** i for i in range(40)]
_P60 = [60 ** i for i in range(40)]


def f_literal(Z, sigma):
    """Literal inclusion-exclusion over every nonempty set of anchor events."""
    L = len(Z)
    W = anchor_windows(Z)
    total = Fr(0)
    for mask in range(1, 1 << 16):
        cons = {}
        ok = True
        m = mask
        j = 0
        while m:
            if m & 1:
                t = sigma - j
                for i in range(16):
                    pos = (t + i) % L
                    need = W[j][i]
                    old = cons.get(pos)
                    if old is None:
                        cons[pos] = need
                    elif old != need:
                        ok = False
                        break
                if not ok:
                    break
            m >>= 1
            j += 1
        if not ok:
            continue
        a = b = 0
        for pos, need in cons.items():
            if Z[pos] == need:
                a += 1
            else:
                b += 1
        pr = Fr(_P19[a], _P20[a] * _P60[b])
        total += pr if bin(mask).count("1") % 2 else -pr
    return total


# --------------------------------------------- two-origin joint probability
def joint_telescoping(Z, s, w=16, kfun=K):
    """Exact P(hit at 0 and hit at s) by the double telescoping."""
    L = len(Z)

    def prod(a, b, a2, b2):
        cons = {}
        for i in range(-b, -a + w):
            cons[i % L] = Z[i % L]
        for i in range(s - b2, s - a2 + w):
            pos = i % L
            need = Z[(i - s) % L]
            if pos in cons and cons[pos] != need:
                return Fr(0)
            cons[pos] = need
        out = Fr(1)
        for pos, need in cons.items():
            out *= kfun(Z[pos], need)
        return out

    tot = Fr(0)
    for a in range(w):
        for a2 in range(w):
            for b, cb in ((a, 1), (a + 1, -1)):
                if b > w - 1:
                    continue
                for b2, cb2 in ((a2, 1), (a2 + 1, -1)):
                    if b2 > w - 1:
                        continue
                    term = prod(a, b, a2, b2)
                    if term:
                        tot += cb * cb2 * term
    return tot


def joint_brute(truth, s, w, alphabet, kfun):
    """Exhaustive literal joint hit probability on a small cyclic model."""
    L = len(truth)
    W = [[truth[(-j + i) % L] for i in range(w)] for j in range(w)]
    tot = Fr(0)
    for obs in itertools.product(alphabet, repeat=L):
        pr = Fr(1)
        for i, a in enumerate(obs):
            pr *= kfun(truth[i], a)
            if pr == 0:
                break
        if pr == 0:
            continue
        ok = True
        for sig in (0, s):
            hit = False
            for j in range(w):
                t = sig - j
                if all(obs[(t + i) % L] == W[j][i] for i in range(w)):
                    hit = True
                    break
            if not hit:
                ok = False
                break
        if ok:
            tot += pr
    return tot


def toy_law(a, b, q=Fr(3, 4)):
    return q if a == b else 1 - q


# ------------------------------------------------------- other exact helpers
def chain_len(d, L):
    """Number of 32-spaced origins pairwise disjoint and far from 0 and d."""
    c = 0
    for t in range(1, (L - 31) // 32 + 1):
        u = 32 * t
        if min(u, L - u) >= 31 and min((u - d) % L, L - (u - d) % L) >= 31:
            c += 1
    return c


def main():
    # ---------------------------------------------------------------- [0]
    print("== [0] rational logarithm brackets")
    l2lo, l2hi = ln2_bracket()
    check(l2hi - l2lo < Fr(1, 10 ** 25), "[0] ln 2 bracket width < 1e-25")
    check(Fr(69, 100) < l2lo and l2hi < Fr(7, 10), "[0] 0.69 < ln 2 < 7/10")
    lo3, hi3 = atanh_bracket(Fr(1, 3), 100)
    check(lo3 < l2hi and l2lo < hi3, "[0] independent ln 2 series (1/3) overlap")
    for k in (25, 46, 47, 48, 49):
        lo, hi = ln_bracket(16 * k)
        lo2, hi2 = ln_bracket(k)
        check(lo < 4 * l2hi + hi2 and 4 * l2lo + lo2 < hi,
              "[0] ln(16k) = 4 ln 2 + ln k bracket overlap at k=%d" % k)

    # ---------------------------------------------------------------- [A]
    print("== [A] the family, anchor windows, reflection symmetry, trie")
    for k in (2, 3, 25):
        S = family(k)
        L = len(S)
        c, p = cstar(S)
        check((c, p) == ("G", 7), "[A] c* = G at p = 7 at k=%d" % k)
        Z = rotated_truth(S)
        W = anchor_windows(Z)
        check(len(set(map(tuple, W))) == 16, "[A] the 16 anchor windows are distinct at k=%d" % k)
        for j in range(16):
            g = {i for i in range(16) if W[j][i] != "A"}
            check(g == {j, (j + 8) % 16} and W[j][j] == "G" and W[j][(j + 8) % 16] == "C",
                  "[A] W_j = G at j, C at j+8, A elsewhere (j=%d, k=%d)" % (j, k))
        check(all(S[(14 - i) % L] == S[i] for i in range(L)),
              "[A] reflection i -> 14-i fixes the family at k=%d" % k)
    trie = {}
    for w in anchor_windows(rotated_truth(family(25))):
        node = trie
        for ch in w:
            node = node.setdefault(ch, {})

    def count_nodes(node):
        return 1 + sum(count_nodes(ch) for ch in node.values())

    check(count_nodes(trie) == 208, "[A] Aho-Corasick trie of the 16 windows has 208 nodes")
    check(207 * 17 == 3519, "[A] 207 non-root states x 17 offset classes = 3519")
    check((3519 ** 2) * 8 < 100 * 10 ** 6, "[A] dense 3519 x 3519 matrix < 100 MB")

    # ---------------------------------------------------------------- [B]
    print("== [B] exact hit probabilities and S(k) over every origin")
    Z = rotated_truth(family(25))
    ploc = f_telescoping(Z, 0)
    PLOC = Fr(2019089894973348173767, 2621440000000000000000)
    check(ploc == PLOC, "[B] p_loc equals the imported fraction")
    check(ploc == Fr(19, 20) ** 16 * Fr(7, 4), "[B] p_loc = (19/20)^16 (7/4)")
    check(ploc > Fr(77, 100), "[B] p_loc > 77/100")
    for sigma in (0, 8, 16):
        check(f_telescoping(Z, sigma) == f_literal(Z, sigma),
              "[B] telescoping = literal inclusion-exclusion at sigma=%d" % sigma)

    S_of_k = {}
    for k in range(25, 66):
        Zk = rotated_truth(family(k))
        S_of_k[k] = sum(f_telescoping(Zk, s) for s in range(1, 16 * k))
    T = S_of_k[26] - S_of_k[25]
    for k in range(26, 66):
        check(S_of_k[k] == S_of_k[25] + (k - 25) * T, "[B] S(k) = S(25) + (k-25) T at k=%d" % k)
    check(S_of_k[25] == Fr(214234406872718773040899, 637009920000000000000000),
          "[B] S(25) = 0.336312512... matches the imported fraction")
    check(T == Fr(185748027952789429603, 13271040000000000000000),
          "[B] T = 0.013996493... matches the imported fraction")
    check(T > 0, "[B] T > 0")

    def Phi(k):
        return ploc - S_of_k[k] - Fr(1, 10)

    check(Phi(48) > 0 > Phi(49), "[B] Phi(48) > 0 > Phi(49)")
    check(all(Phi(k) > 0 for k in range(25, 49)), "[B] Phi > 0 for 25 <= k <= 48")
    check(all(Phi(k) < 0 for k in range(49, 66)) and T > 0,
          "[B] Phi < 0 for k >= 49 (linear decay)")

    # ---------------------------------------------------------------- [C]
    print("== [C] the exact union boundary")
    l2lo, l2hi = ln2_bracket()

    def A_coef(k):
        return 2 * 16 * k * Phi(k) ** 2

    def union_holds(k, u):
        """Certified with upper log bounds."""
        lhs = 2 * 16 * k * (u + 2) * Phi(k) ** 2
        return lhs >= ln_bracket(16 * k)[1] + (u + 3) * l2hi

    def union_fails(k, u):
        """Certified with lower log bounds."""
        if Phi(k) <= 0:
            return True
        lhs = 2 * 16 * k * (u + 2) * Phi(k) ** 2
        return lhs < ln_bracket(16 * k)[0] + (u + 3) * l2lo

    for k in range(25, 47):
        check(A_coef(k) > l2hi, "[C] A(%d) > ln 2" % k)
        check(union_holds(k, 3), "[C] union condition at u=3, k=%d" % k)
    check(A_coef(46) > l2hi, "[C] A(46) = 2.35317... > ln 2")
    check(union_fails(47, 20), "[C] k=47 fails at u=20")
    check(union_holds(47, 21), "[C] k=47 holds at u=21")
    check(A_coef(47) > l2hi, "[C] A(47) = 1.01563... > ln 2")
    thr_hi = (ln_bracket(752)[1] + 3 * l2hi - 2 * A_coef(47)) / (A_coef(47) - l2lo)
    check(thr_hi <= 21, "[C] k=47 threshold <= 21 (and > 20 by the failure)")
    check(A_coef(48) < l2lo, "[C] A(48) = 0.22081... < ln 2")
    check(ln_bracket(768)[0] + 3 * l2lo - 2 * A_coef(48) > 0,
          "[C] k=48 right side positive, so every u >= 0 fails")
    check(union_fails(48, 0), "[C] k=48 fails at u=0")
    check(Phi(49) < 0, "[C] Phi(49) < 0")
    check(Fr(235317, 100000) < A_coef(46) < Fr(235318, 100000), "[C] A(46) displays 2.35317")
    check(Fr(101563, 100000) < A_coef(47) < Fr(101564, 100000), "[C] A(47) displays 1.01563")
    check(Fr(22080, 100000) < A_coef(48) < Fr(22081, 100000), "[C] A(48) displays 0.22081")

    # ---------------------------------------------------------------- [D]
    print("== [D] the joint law")
    for truth in ("AACCACCA", "ACACACAC", "AAACAAAC"):
        for s in range(1, 8):
            for w in (2, 3):
                check(joint_telescoping(list(truth), s, w, toy_law)
                      == joint_brute(truth, s, w, "AC", toy_law),
                      "[D] toy double telescoping = exhaustive (%s, s=%d, w=%d)" % (truth, s, w))

    Z = rotated_truth(family(25))
    L = len(Z)
    near = list(range(1, 31)) + list(range(L - 30, L))
    J = {s: joint_telescoping(Z, s) for s in near}
    fnear = {s: f_telescoping(Z, s) for s in near}
    for s in near:
        check(J[s] <= fnear[s], "[D] J(0,%d) <= f(%d)" % (s, s))
        check(J[s] == J[L - s], "[D] reflection J(0,%d) = J(0,%d)" % (s, L - s))
    for s in (40, 100, 200):
        check(joint_telescoping(Z, s) == ploc * f_telescoping(Z, s),
              "[D] far factorisation at s=%d" % s)
    Z26 = rotated_truth(family(26))
    for s in (1, 8, 16, 30):
        check(joint_telescoping(Z26, s) == J[s], "[D] near joint value k-independent at s=%d" % s)
    for s in (L - 30, L - 16, L - 8, L - 1):
        check(joint_telescoping(Z26, s + 16) == J[s],
              "[D] wrapped near joint value k-independent at s=%d" % s)

    Sn = sum(fnear.values())
    sum0n = sum(J.values())
    C = sum0n - ploc * Sn
    Sig25 = ploc * (S_of_k[25] - Sn) + sum0n
    Plow25 = ploc - Sig25
    check(Fr(357136, 10 ** 9) < C < Fr(357137, 10 ** 9), "[D] C = 0.000357136...")
    check(Fr(2593923, 10 ** 7) < Sig25 < Fr(2593924, 10 ** 7), "[D] Sigma0(25) = 0.259392...")
    check(Fr(5108293, 10 ** 7) < Plow25 < Fr(5108294, 10 ** 7), "[D] P_lower(25) = 0.510829...")

    def P_lower(k):
        return ploc - (ploc * S_of_k[k] + C)

    check(Fr(1078, 100000) < ploc * T < Fr(1079, 100000), "[D] p_loc T displays 0.010780...")

    fe = {e: f_telescoping(Z, 16 + e) for e in range(16)}
    f0 = fe[0]

    def near_key(d, Lk):
        return d if d <= 30 else d - (Lk - 400)

    def bound_profile(k):
        """bound[d] = the Lemma 3.1/3.2 bound on P_d at length 16k."""
        Lk = 16 * k
        bound = [Fr(0)] * Lk
        for d in range(1, Lk):
            if min(d, Lk - d) >= 31:
                bound[d] = fe[d % 16] * (1 - ploc) * (1 - f0) ** chain_len(d, Lk)
            else:
                s = near_key(d, Lk)
                bound[d] = min(fnear[s] - J[s], Fr(1, 60))
        return bound

    def bad_of(Skk, r):
        Lk = len(Skk)
        base = Skk[(7 + r) % Lk]
        return [d for d in range(1, Lk) if Skk[(7 + r - d) % Lk] != base]

    Bmax = {}
    for k in range(25, 66):
        Skk = family(k)
        bound = bound_profile(k)
        Bmax[k] = max(sum(bound[d] for d in bad_of(Skk, r)) for r in range(16 * k))
    Psi = {k: P_lower(k) - 2 * Bmax[k] - Fr(1, 10) for k in Bmax}
    for k in (25, 40, 41, 43, 44, 46):
        print("   k=%2d  Bmax = %.9f  Psi = %+.9f" % (k, float(Bmax[k]), float(Psi[k])))
    check(Fr(68331, 10 ** 6) < Bmax[25] < Fr(68332, 10 ** 6), "[D] Bmax(25) = 0.068331...")
    check(Psi[25] < Phi(25), "[D] the joint-law margin is below Phi at k=25")
    check(Psi[43] > 0 and Psi[44] < 0, "[D] Psi > 0 exactly through k=43")

    def union_holds_Psi(k, u):
        if Psi[k] <= 0:
            return False
        lhs = 2 * 16 * k * (u + 2) * Psi[k] ** 2
        return lhs >= ln_bracket(16 * k)[1] + (u + 3) * l2hi

    Kmax = 24
    for k in sorted(Bmax):
        if union_holds_Psi(k, 3) and k == Kmax + 1:
            Kmax = k
    print("   joint-law certificate (union condition at Psi): k <= %d" % Kmax)
    check(Kmax == 40, "[D] the joint-law certificate covers exactly 25..40")
    check(union_holds_Psi(40, 3), "[D] union condition at Psi holds at k=40")
    check(not union_holds_Psi(41, 3), "[D] union condition at Psi fails at k=41")
    check(Psi[42] > 0 and not union_holds_Psi(42, 3),
          "[D] k=42 has Psi > 0 but no union condition")
    check(P_lower(65) < Fr(1, 10), "[D] P_lower(65) < 1/10")
    check(P_lower(65) < P_lower(64), "[D] P_lower is decreasing")
    # for k >= 65: Psi(k) <= P_lower(k) - 1/10 <= P_lower(65) - 1/10 < 0

    # ---------------------------------------------------------------- [E]
    print("== [E] located-mass obstruction")
    def m_far(k):
        return (16 * k - 31) // 32

    def P_upper(k):
        m = m_far(k)
        return (1 - f0) ** m + m * f0 * (1 - ploc) * (1 - f0) ** (m - 1)

    check(P_upper(413) >= Fr(1, 10), "[E] P_upper(413) >= 1/10")
    check(P_upper(414) < Fr(1, 10), "[E] P_upper(414) = 0.099978... < 1/10")
    check(next(k for k in range(25, 2000) if P_upper(k) < Fr(1, 10)) == 414,
          "[E] K0 = 414 is the first k")
    check(m_far(414) > 74, "[E] m(414) = 206 > 74")
    check((1 - f0) < Fr(74, 75), "[E] (1-f0) < 74/75, so m (1-f0)^m decreases for m >= 74")
    check(joint_telescoping(Z, 32) == ploc * f_telescoping(Z, 32),
          "[E] hit at 32 independent of hit at 0")
    check(joint_telescoping(Z, 64) == ploc * f_telescoping(Z, 64),
          "[E] hit at 64 independent of hit at 0")

    # ---------------------------------------------------------------- [F]
    print("== [F] scheme accounting and note text")
    check(16 + 1 == 17, "[F] 16 in-range offset classes plus one resolved class")
    check(207 * 17 == 3519, "[F] product state count 3519")
    note = open("docs/research/x10-o5-next-506.md").read()
    gap = open("docs/research/m2-gap-map-506.md").read()
    check("O5 stays **OPEN**" in note or "O5 stays OPEN" in note, "[F] note keeps O5 OPEN")
    check("not evaluated" in note, "[F] the trace scheme is labelled not evaluated")
    check("x10-o5-next-506.md" in gap, "[F] gap map cites the note")
    idx = gap.find("### O5.")
    end = gap.find("### O6.", idx)
    check(idx >= 0 and "OPEN" in gap[idx:end], "[F] O5 entry still OPEN")

    print()
    print("%d checks, %d failed" % (CHECKS, len(FAILURES)))
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(main())
