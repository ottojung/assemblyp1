#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-anchor-su-506.md (#506 milestone 2).

Standard library and fractions.Fraction only.  Every decision is exact
rational/integer arithmetic; logarithms are bounded by rational atanh series
with an explicit remainder bound.  No randomness, no floating point in any
decision (floats are printed only for readability, after the exact value).

Blocks
  [A] channel constants, the S_U / L=600 position-count Bernstein exponents
  [B] the no-partial-period hypothesis for the two 16-mers
  [C] the position-count variance inequality on exhaustive toy read laws
  [D] exact means / R values of the named words and the shift decomposition
  [E] exact conditional corruption probabilities for route (4)
  [F] text checks of the note
"""

from fractions import Fraction as F
import itertools
import sys

K_DIAG = F(19, 20)
K_OFF = F(1, 60)
ALPHA = "ACGT"
CHECKS = 0


def ok(cond, label):
    global CHECKS
    if not cond:
        raise SystemExit("FAIL: " + label)
    CHECKS += 1


def K(a, b):
    return K_DIAG if a == b else K_OFF


def windows(S, k=16):
    L = len(S)
    return ["".join(S[(i + t) % L] for t in range(k)) for i in range(L)]


def mean_S(S, w, k=16):
    """Exact sum_e K(e,w) over the L cyclic k-windows e of S."""
    L = len(S)
    tot = F(0)
    for i in range(L):
        e = "".join(S[(i + t) % L] for t in range(k))
        d = sum(1 for a, b in zip(e, w) if a != b)
        tot += K_DIAG ** (k - d) * K_OFF ** d
    return tot


def ln2_bounds():
    """Rational lower/upper bounds of ln 2 (atanh series, exact remainder)."""
    def atanh_series(x, terms):
        s = F(0)
        for m in range(terms):
            s += x ** (2 * m + 1) / (2 * m + 1)
        # remainder <= x^(2 terms+1)/((2 terms+1)(1-x^2))
        return s, x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    x = F(1, 3)
    s, rem = atanh_series(x, 30)
    lo = 2 * s
    hi = 2 * (s + rem)
    return lo, hi


def no_partial_period(w):
    """No h in [1,15] with w[s] == w[s+h] for every s in [0,15-h]."""
    n = len(w)
    for h in range(1, n):
        if all(w[s] == w[s + h] for s in range(n - h)):
            return False
    return True


# ---------------------------------------------------------------- [A]
def block_A():
    q16 = K_DIAG ** 16
    ok(q16 == F(288441413567621167681, 655360000000000000000), "q16 exact")
    ln2_lo, ln2_hi = ln2_bounds()
    ok(ln2_lo < ln2_hi and ln2_hi < F(7, 10), "ln 2 < 7/10")

    # S_U: T,C,G at 0,100,300; second offset-0 word C G A^14
    SU = ["A"] * 2000
    SU[0], SU[100], SU[300] = "T", "C", "G"
    SU = "".join(SU)
    L = 2000
    w = "CG" + "A" * 14
    mu = mean_S(SU, w)
    ok(mu == F(103408286333690108081, 368640000000000000000), "mu_SU")
    delta = mu - F(1, 4)
    ok(delta > 0, "mu_SU > 1/4")
    M = F(L, 16)
    ok(M == 125, "M_SU = L/16")
    E = (4 * L * delta * delta / 2) / (mu + M * delta / 3)  # exponent per (u+2)
    ok(E == F(126523945444679653481086563109461502561,
              52723527189882895391784960000000000000), "E_SU exact")
    ok(E >= F(7, 10), "E_SU >= 7/10 >= ln 2 (bound)")

    # L = 600 witness: A^300 C G A^298; second offset-0 word C A^15
    S6 = "A" * 300 + "C" + "G" + "A" * 298
    L = 600
    w = "C" + "A" * 15
    mu = mean_S(S6, w)
    ok(mu == F(1248931555845572395241, 276480000000000000000), "mu_600")
    delta = mu - F(1, 4)
    M = F(L, 16)
    E = (4 * L * delta * delta / 2) / (mu + M * delta / 3)
    ok(E == F(1391955307306750190703710295103601919448081,
              3685611111302068378157606400000000000000), "E_600 exact")
    ok(E >= F(7, 10), "E_600 >= 7/10")
    print("[A] q16, ln2 bound, the two position-count exponents: ok")


# ---------------------------------------------------------------- [B]
def block_B():
    for w in ["CG" + "A" * 14, "C" + "A" * 15, "C" + "A" * 14 + "G"]:
        ok(no_partial_period(w), "no partial period " + w)
    # a word that does have one, for the contrast
    ok(not no_partial_period("AAA"), "AAA has partial period 1")
    ok(not no_partial_period("ACACA"), "ACACA has partial period 2")
    print("[B] no-partial-period hypothesis: ok")


# ---------------------------------------------------------------- [C]
def read_law_enumerate(S, k):
    """All reads of length L over the 4-letter alphabet with exact law."""
    L = len(S)
    for letters in itertools.product(ALPHA, repeat=L):
        Y = "".join(letters)
        pr = F(0)
        for x in range(L):
            q = F(1, L)
            for u in range(L):
                q *= K(S[(x + u) % L], Y[u])
            pr += q
        if pr:
            yield Y, pr


def toy_moments(S, w):
    L = len(S)
    k = len(w)
    EX = F(0)
    EX2 = F(0)
    MX = 0
    for Y, pr in read_law_enumerate(S, k):
        X = sum(1 for q in range(L) if "".join(Y[(q + s) % L] for s in range(k)) == w)
        EX += pr * X
        EX2 += pr * X * X
        MX = max(MX, X)
    return EX, EX2 - EX * EX, MX


def block_C():
    S = "ACGTACGT"
    for w, want in [("ACG", True), ("AAA", False)]:
        EX, Var, MX = toy_moments(S, w)
        ok(no_partial_period(w) == want, "toy hypothesis " + w)
        ok(MX <= len(S) // len(w) if no_partial_period(w) else True, "toy max " + w)
        if no_partial_period(w):
            ok(Var <= EX, "Var <= E for " + w)
        else:
            ok(Var > EX, "Var > E without the hypothesis for " + w)
    print("[C] exhaustive toy read laws: Var <= E under the hypothesis: ok")


# ---------------------------------------------------------------- [D]
def Rval(S):
    from collections import Counter
    cnt = Counter(S)
    singles = sorted(ch for ch in cnt if cnt[ch] == 1)
    if not singles:
        return None
    c = singles[0]
    p = S.index(c)
    L = len(S)
    Ws = ["".join(S[(p - j + t) % L] for t in range(16)) for j in range(16)]
    ok(len(set(Ws)) == 16, "16 distinct anchor windows")
    return sum((mean_S(S, w) - K_DIAG ** 16 for w in Ws), F(0)), p, Ws


def block_D():
    SU = ["A"] * 2000
    SU[0], SU[100], SU[300] = "T", "C", "G"
    SU = "".join(SU)
    S6 = "A" * 300 + "C" + "G" + "A" * 298
    S400 = "A" * 399 + "C"
    for S, want in [
        (SU, F(29675907316662099138061, 122880000000000000000)),
        (S6, F(37736242496541452827489, 6635520000000000000000)),
        (S400, F(5833547812900836967421, 122880000000000000000)),
        ("A" * 16 + "C", F(799006685782884121, 5120000000000000000)),
    ]:
        r, p, Ws = Rval(S)
        ok(r == want, "R value")
        # shift decomposition: R = sum_{d != 0} sum_j K(W_j^(d), W_j)
        L = len(S)
        dec = F(0)
        for d in range(1, L):
            for j in range(16):
                wd = "".join(S[(p - j - d + t) % L] for t in range(16))
                dd = sum(1 for a, b in zip(wd, Ws[j]) if a != b)
                dec += K_DIAG ** (16 - dd) * K_OFF ** dd
        ok(dec == r, "shift decomposition")
    print("[D] exact R values and the shift decomposition: ok")


# ---------------------------------------------------------------- [E]
def config_weight(L, p, Q, B):
    w = F(1)
    for u in range(L):
        truth = "C" if u == p else "A"
        if u in Q:
            w *= F(19, 20) if truth == "C" else F(1, 60)
        elif u in B:
            w *= F(1, 30)
        else:
            w *= F(19, 20) if truth == "A" else F(1, 60)
    return w


def active_q(L, m, Q, B, q):
    X = (set(Q) - {q}) | set(B)
    if not X:
        return True
    for j in range(16):
        start = (q - j + 16) % L
        if all(((u - start) % L) < m for u in X):
            return True
    return False


def route4_exact(L):
    """For S = A^(L-1) C at p = L-1: exact P[corrupt at r | C] for every r,
    where C = {located at i0} under the anchor set {W_j}."""
    p = L - 1
    m = L - 16
    tot = F(0)
    num = [F(0)] * L
    maxk = m + 1
    # enumerate Q, B disjoint with |Q| >= 1, |Q|+|B| <= maxk
    positions = range(L)
    for kQ in range(1, maxk + 1):
        for Q in itertools.combinations(positions, kQ):
            rest = [u for u in positions if u not in Q]
            for kB in range(0, maxk - kQ + 1):
                for B in itertools.combinations(rest, kB):
                    Qs, Bs = set(Q), set(B)
                    act = [q for q in Qs if active_q(L, m, Qs, Bs, q)]
                    if act != [p]:
                        continue
                    pr = config_weight(L, p, Qs, Bs)
                    tot += pr
                    for r in range(L):
                        ur = (p + r) % L
                        obs = "C" if ur in Qs else ("bad" if ur in Bs else "A")
                        truth = "C" if ur == p else "A"
                        corrupted = not ((obs == "C" and truth == "C")
                                         or (obs == "A" and truth == "A"))
                        if corrupted:
                            num[r] += pr
    return tot, [num[r] / tot for r in range(L)]


def block_E():
    want = {
        17: F(2, 89),
        18: F(44, 1775),
        19: F(959, 35348),
    }
    for L, wv in want.items():
        tot, cond = route4_exact(L)
        ok(max(cond) == wv, "route-4 max conditional at L=%d" % L)
        ok(max(cond) < F(1, 20), "route-4 below 1/20 at L=%d" % L)
        print("    L=%d  P[C]=%s  max_r P[corrupt r|C]=%s < 1/20"
              % (L, tot, max(cond)))
    # L = 20 recorded (the same exact method; slower)
    if "--full" in sys.argv:
        tot, cond = route4_exact(20)
        ok(max(cond) == F(2963, 100427), "route-4 max conditional at L=20")
        print("    L=20 P[C]=%s  max_r=%s" % (tot, max(cond)))
    print("[E] exact conditional corruption probabilities: ok")


# ---------------------------------------------------------------- [F]
def block_F(note_text):
    for s in [
        "2.399762538",            # S_U exponent
        "377.6728648",            # L=600 exponent
        "0.44044334",             # FKG-free margin threshold
        "2/89", "44/1775", "959/35348",
        "Var(X) <= E[X]",
    ]:
        ok(s in note_text, "note contains " + s)
    print("[F] note text checks: ok")


def main():
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    try:
        with open("docs/research/x10-anchor-su-506.md") as f:
            note = f.read()
        block_F(note)
    except FileNotFoundError:
        print("[F] skipped: note not found (run from the repository root)")
    print("all checks passed:", CHECKS)


if __name__ == "__main__":
    main()
