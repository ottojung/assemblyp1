#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o4-dec-506.md (#506 milestone 2, O4).

Standard library only; exact integers and fractions.Fraction throughout; no
randomness; no floating point in any decision.

  [A] constants and gate arithmetic of the note;
  [B] the exact-count lemma (mean formula and the half-spacing rounding);
  [C] exhaustive scaled census of the ADM reconstruction logic: soundness
      for every word and completeness on the scaled home class;
  [D] literal instances at the real scale: H_adm membership of S_U, S4G and
      of the WIDE2 classes, a strictness witness, and a non-member;
  [E] the repeated-anchor homometry obstruction and the five-marker
      fixed-lag ambiguity instance;
  [F] text pins of the note.

Flags: --mutations (statement-level mutations, all must be caught),
--quick (skip the text pins), --fast (skip the exhaustive census).
"""

import re
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-dec-506.md"
ALPHA = "ACGT"

alpha = Fraction(1, 60)
beta = Fraction(14, 15)
tauL = Fraction(7, 15)     # times 1/L
tauP = Fraction(98, 225)   # times 1/L

checks = 0
def check(cond, msg):
    global checks
    checks += 1
    if not cond:
        raise AssertionError(msg)

# ---------------------------------------------------------------- helpers
def pair_counts(word, D=None):
    """Exact cyclic ordered-pair counts N_d(a,c) for 1 <= d <= D."""
    L = len(word)
    if D is None:
        D = L
    N = {}
    marks = [(p, word[p]) for p in range(L)]
    for (p, a) in marks:
        for (q, c) in marks:
            if p == q:
                continue
            d = (q - p) % L
            if 1 <= d <= D:
                N[(a, c, d)] = N.get((a, c, d), 0) + 1
    return N

def Nd(N, a, c, d):
    return N.get((a, c, d), 0)

def canon(word):
    L = len(word)
    return min(word[i:] + word[:i] for i in range(L))

def dist(p, x, L):
    return min((p - x) % L, (x - p) % L)

def in_hadm(word, D):
    L = len(word)
    m = {a: word.count(a) for a in ALPHA}
    for x in ALPHA:
        if m[x] != 1:
            continue
        xp = word.index(x)
        for b in ALPHA:
            if all(dist(p, xp, L) <= D for p in range(L) if word[p] != b):
                return True
    return False

def adm(word, D):
    """The ADM reconstruction of Definition 4.2 on exact counts."""
    L = len(word)
    m = {a: word.count(a) for a in ALPHA}
    N = pair_counts(word, D)
    out = set()
    for x in ALPHA:
        if m[x] != 1:
            continue
        P = {}
        bad = False
        for y in ALPHA:
            if y == x:
                continue
            pos = []
            for d in range(1, D + 1):
                if L % 2 == 0 and d == L // 2:
                    # the two directions name the same position; count it once
                    if Nd(N, x, y, d) + Nd(N, y, x, d):
                        pos.append(d)
                else:
                    pos += [d] * Nd(N, x, y, d)
                    pos += [((L - d) % L)] * Nd(N, y, x, d)
            if len(pos) != len(set(pos)) or len(pos) > m[y]:
                bad = True
                break
            P[y] = sorted(pos)
        if bad:
            continue
        U = [y for y in P if len(P[y]) < m[y]]
        if len(U) == 0:
            if 1 + sum(len(P[y]) for y in P) != L:
                continue
            g = [None] * L
            g[0] = x
            ok = True
            for y in P:
                for p in P[y]:
                    if g[p] is not None:
                        ok = False
                    g[p] = y
            if ok and all(v is not None for v in g):
                out.add(canon("".join(g)))
        elif len(U) == 1:
            b = U[0]
            g = [None] * L
            g[0] = x
            ok = True
            for y in P:
                if y == b:
                    continue
                for p in P[y]:
                    if g[p] is not None:
                        ok = False
                    g[p] = y
            if not ok:
                continue
            for p in range(L):
                if g[p] is None:
                    g[p] = b
            out.add(canon("".join(g)))
    return out

def gaps_word(letters, gaps_first, L):
    """letters in cyclic order, gaps_first for the first r-1 gaps."""
    pos = 0
    w = ["A"] * L
    for i, g in enumerate(gaps_first):
        w[pos % L] = letters[i]
        pos += g
    w[pos % L] = letters[len(letters) - 1]
    return "".join(w)

# ---------------------------------------------------------------- [A]
def block_A():
    check(2 * tauL == beta, "[A] 2 tau_L = beta/L")
    check(2 * tauP == beta * beta, "[A] 2 tau_P = beta^2/L")
    check(beta + alpha == Fraction(19, 20), "[A] K(a,a) = 19/20")
    check(alpha == Fraction(1, 60), "[A] K(a,b) = 1/60")
    paircoef = Fraction(98, 225) ** 2 / (2 * (1002 + Fraction(98, 225) / 3))
    check(paircoef == Fraction(2401, 25366800), "[A] pair Bernstein coefficient")
    lettercoef = Fraction(7, 15) ** 2 / (2 * (Fraction(1, 4) + Fraction(7, 15) / 3))
    check(lettercoef == Fraction(98, 365), "[A] letter Bernstein coefficient")
    check(10 ** 5 * paircoef * 5 >= Fraction(7, 10) * 20, "[A] pair exponent at v=3")
    check(10 ** 5 * paircoef > Fraction(7, 10), "[A] pair slope")
    check(10 ** 5 * lettercoef * 5 >= Fraction(7, 10) * 20, "[A] letter exponent at v=3")
    check(4 + 16 * 2000 < 2 ** 16, "[A] statistic count < 2^16")
    check(2 ** 29 * 10 ** 8 <= 10 ** 18, "[A] N_q^G <= 10^18 N*")
    check(125 * 2 ** 205 <= 2 ** 4148, "[A] 125 C_0 <= 2^4148")
    check(125 * 10 ** 18 <= 2 ** 4148, "[A] 125 c_q <= 2^4148")
    check(8 <= 16, "[A] k+1 <= 2^s")
    check(24 * 2000 == 48000 and 48000 + 1 == 48001, "[A] ADM work constant")
    check(2 ** 29 >= 10 ** 5, "[A] 2^29 >= 10^5")

# ---------------------------------------------------------------- [B]
def block_B():
    # the mean formula with literal counts
    for word in ["ACGT", "AACA", "CCAG", "TAAT", "GCGC", "AGCT"]:
        L = len(word)
        m = {a: word.count(a) for a in ALPHA}
        N = pair_counts(word)
        for a in ALPHA:
            for c in ALPHA:
                for d in range(1, L):
                    mean = (alpha ** 2 * L + alpha * beta * (m[a] + m[c])
                            + beta ** 2 * Nd(N, a, c, d)) / L
                    mu0 = alpha ** 2 + alpha * beta * (m[a] + m[c]) / L
                    check(mean == mu0 + beta ** 2 * Nd(N, a, c, d) / L,
                          "[B] pair mean decomposition")
    # literal expectation at L = 4 for one word: enumerate all reads exactly
    def read_expected(word, a, c, d):
        L = len(word)
        K = lambda s, t: Fraction(19, 20) if s == t else Fraction(1, 60)
        tot = Fraction(0)
        for start in range(L):
            for y in product(ALPHA, repeat=L):
                prob = Fraction(1)
                for j in range(L):
                    prob *= K(word[(start + j) % L], y[j])
                cnt = sum(1 for i in range(L - d) if y[i] == a and y[i + d] == c)
                tot += prob * Fraction(cnt, L - d)
        return tot / L
    for word in ["ACGT", "AACA", "CCAG"]:
        L = len(word)
        m = {a: word.count(a) for a in ALPHA}
        N = pair_counts(word)
        for (a, c) in [("A", "C"), ("C", "A"), ("A", "A"), ("T", "G")]:
            for d in range(1, L):
                exp_v = read_expected(word, a, c, d)
                formula = (alpha ** 2 * L + alpha * beta * (m[a] + m[c])
                           + beta ** 2 * Nd(N, a, c, d)) / L
                check(exp_v == formula, "[B] literal expectation = formula (%s,%s,%d)" % (a, c, d))
    # the half-spacing rounding identity
    for L in [2000, 2333, 4000, 4001]:
        for N in range(0, 51):
            for k in range(-3, 4):
                dev = Fraction(k, 8) * tauP / L
                val = (beta ** 2 * N / L + dev) * L / beta ** 2
                nearest = int(round(val))
                check(abs(val - nearest) < Fraction(1, 2),
                      "[B] rounding below half spacing")
                check(abs(dev) < tauP / L, "[B] deviation below tolerance")
    # the boundary is exactly ambiguous
    L = 2000
    val = (beta ** 2 * 3 / L + tauP / L) * L / beta ** 2
    check(val == Fraction(7, 2) and abs(val - 3) == Fraction(1, 2)
          and abs(val - 4) == Fraction(1, 2), "[B] boundary at tau_P")

# ---------------------------------------------------------------- [C]
def block_C(fast):
    cases = [("AC", 6, 1), ("AC", 7, 2), ("AC", 8, 3), ("ACG", 6, 1),
             ("ACG", 7, 2), ("ACG", 8, 3), ("ACG", 6, 2), ("ACGT", 6, 1),
             ("ACGT", 7, 2)]
    if fast:
        cases = [("AC", 6, 1), ("ACG", 6, 1), ("ACGT", 6, 1)]
    for alphabet, L, D in cases:
        for tup in product(alphabet, repeat=L):
            w = "".join(tup)
            out = adm(w, D)
            check(out <= {canon(w)}, "[C] soundness (%s,%d,%s)" % (alphabet, L, w))
            if in_hadm(w, D):
                check(canon(w) in out, "[C] completeness (%s,%d,%s)" % (alphabet, L, w))
        # boundary case L = 2D: soundness and, with the once-at-L/2 rule,
        # completeness on the home class
    for alphabet, L, D in [("ACG", 6, 3), ("ACGT", 6, 3)]:
        for tup in product(alphabet, repeat=L):
            w = "".join(tup)
            check(adm(w, D) <= {canon(w)}, "[C] soundness at L=2D")
            if in_hadm(w, D):
                check(canon(w) in adm(w, D), "[C] completeness at L=2D (%s)" % w)
    print("  [C] exhaustive scaled census done")

# ---------------------------------------------------------------- [D]
def wide2_member(word, D):
    L = len(word)
    m = {a: word.count(a) for a in ALPHA}
    if m == {"A": L - 3, "C": 1, "G": 1, "T": 1}:
        T = word.index("T")
        C = word.index("C")
        G = word.index("G")
        a1 = (C - T) % L
        a2 = (G - C) % L
        r1 = (G - T) % L
        r2 = (C - G) % L
        if 1 <= a1 <= D and 1 <= a2 <= D and a1 + a2 < L:
            return True
        if 1 <= r1 <= D and 1 <= r2 <= D and r1 + r2 < L:
            return True
        return False
    if m in ({"A": L - 4, "C": 2, "G": 1, "T": 1},
             {"A": L - 4, "C": 1, "G": 2, "T": 1}):
        T = word.index("T")
        order = sorted((p - T) % L for p in range(L) if word[p] not in ("A", "T"))
        letters = [word[(T + p) % L] for p in order]
        gaps = [order[0], order[1] - order[0], order[2] - order[1]]
        want = ["C", "G", "C"] if m["C"] == 2 else ["G", "C", "G"]
        return letters == want and all(151 <= g <= 300 for g in gaps)
    return False

def block_D():
    # S_U at L = 2000
    L = 2000
    w = ["A"] * L
    for p, x in [(0, "T"), (100, "C"), (300, "G")]:
        w[p] = x
    w = "".join(w)
    check(in_hadm(w, 1000), "[D] S_U in H_adm(1000)")
    N = pair_counts(w, 1000)
    check(Nd(N, "T", "C", 100) == 1 and Nd(N, "T", "G", 300) == 1,
          "[D] S_U anchor distances")
    check(Nd(N, "C", "T", 100) == 0, "[D] S_U reverse distance out of range")
    # S4G at L = 2000
    w = ["A"] * L
    for p, x in [(0, "T"), (200, "G"), (400, "C"), (600, "G")]:
        w[p] = x
    w = "".join(w)
    check(in_hadm(w, 1000), "[D] S4G in H_adm(1000)")
    # the antipodal boundary at the real scale: T at 0, C at L/2
    w = ["A"] * L
    w[0] = "T"
    w[L // 2] = "C"
    w = "".join(w)
    check(in_hadm(w, L // 2), "[D] antipodal word in H_adm(L/2)")
    check(adm(w, L // 2) == {canon(w)},
          "[D] antipodal word decoded with the once-at-L/2 rule")
    # strictness witness at L = 2000
    w = ["A"] * L
    for p, x in [(0, "T"), (500, "C"), (900, "C"), (1200, "G")]:
        w[p] = x
    w = "".join(w)
    check(in_hadm(w, 1000), "[D] strictness witness in H_adm(1000)")
    check(not wide2_member(w, 1000), "[D] strictness witness not in WIDE2")
    # four-marker WIDE2 families are recognised (repair R-O4D-6)
    for spec, tag in (([(0, "T"), (200, "C"), (400, "G"), (600, "C")], "H4"),
                     ([(0, "T"), (200, "G"), (400, "C"), (600, "G")], "H4G")):
        w4 = ["A"] * L
        for p, x in spec:
            w4[p] = x
        w4 = "".join(w4)
        check(wide2_member(w4, 1000), "[D] %s word is in WIDE2" % tag)
        check(in_hadm(w4, 1000), "[D] %s word is in H_adm" % tag)
    # WIDE2 word contains an anchor: H2000^TCG at L = 8000
    L = 8000
    w = ["A"] * L
    for p, x in [(0, "T"), (1500, "C"), (3000, "G")]:
        w[p] = x
    w = "".join(w)
    check(wide2_member(w, 2000), "[D] H2000^TCG word is in WIDE2")
    check(in_hadm(w, 2000), "[D] H2000^TCG word in H_adm(2000) via C")
    check(not in_hadm(w, 1499), "[D] H2000^TCG word not in H_adm(1499)")
    # far-marker non-member: T at 0, C at 2001, G at 2002, L = 8000
    w = ["A"] * L
    for p, x in [(0, "T"), (2001, "C"), (2002, "G")]:
        w[p] = x
    w = "".join(w)
    check(not in_hadm(w, 2000), "[D] far-marker word not in H_adm(2000)")
    # the strictness witness at a second length (D = 2000)
    L = 4001
    w = ["A"] * L
    for p, x in [(0, "T"), (500, "C"), (900, "C"), (1200, "G")]:
        w[p] = x
    w = "".join(w)
    check(in_hadm(w, 2000), "[D] strictness witness in H_adm(2000) at L=4001")
    check(not wide2_member(w, 2000), "[D] strictness witness not in WIDE2 at L=4001")

# ---------------------------------------------------------------- [E]
def distance_multiset(pos, L):
    out = []
    for i in range(len(pos)):
        for j in range(len(pos)):
            if i != j:
                out.append((pos[j] - pos[i]) % L)
    return sorted(out)

def block_E():
    # reflected triangle: equal directed distance multisets, distinct classes
    L = 903
    A = [0, 151, 451]
    B = [0, 300, 451]
    check(distance_multiset(A, L) == distance_multiset(B, L),
          "[E] triangle distance multisets agree")
    wa = ["A"] * L
    wb = ["A"] * L
    for p in A:
        wa[p] = "T"
    for p in B:
        wb[p] = "T"
    wa = "".join(wa)
    wb = "".join(wb)
    Na = pair_counts(wa)
    Nb = pair_counts(wb)
    for a in ALPHA:
        for c in ALPHA:
            for d in range(1, L):
                check(Nd(Na, a, c, d) == Nd(Nb, a, c, d),
                      "[E] full pair pattern equal")
    check(canon(wa) != canon(wb), "[E] distinct rotation classes")
    check(wa.count("T") == 3 == wb.count("T"), "[E] same multiplicity vector")
    # derived identities that make the equality structural
    m = 3
    for d in range(1, L):
        ntt = Nd(Na, "T", "T", d)
        check(Nd(Na, "T", "A", d) == m - ntt, "[E] T->A from T->T")
        check(Nd(Na, "A", "T", d) == m - ntt, "[E] A->T from T->T")
        check(Nd(Na, "A", "A", d) == (L - m) - (m - ntt), "[E] A->A from T->T")
    # five-marker fixed-lag ambiguity at D = 300-scale analogue
    L, D = 200, 12
    w1 = gaps_word("TCGCG", [6, 8, 6, 7], L)
    w2 = gaps_word("TCGCG", [6, 7, 6, 8], L)
    N1 = pair_counts(w1, D)
    N2 = pair_counts(w2, D)
    for a in ALPHA:
        for c in ALPHA:
            for d in range(1, D + 1):
                check(Nd(N1, a, c, d) == Nd(N2, a, c, d),
                      "[E] five-marker pattern equal")
    check(canon(w1) != canon(w2), "[E] five-marker classes distinct")

# ---------------------------------------------------------------- [F]
PINS = [
    "H_adm(D) = { S in H_10(L) : there is a letter x with m_x(S) = 1 and a letter b",
    "D(L) = 1000` for `2000 <= L < 4000` and `D(L) = 2000`",
    "`L >= 4000` (so always `D(L) <= L/2`",
    "WIDE2(L) subset H_adm(D(L))",
    "2401/25366800",
    "48001 nL",
    "10^5 L (v+2) <= 10^13 N*(B,L,2^-v)",
    "N_q^G(L,u) = 2^29 L (u+3+ceil(log2 L))",
    "2^205 N*(B,L,2^-u)",
    "C = 2^4149",
    "tag `21`",
    "have `T` at `{0, 151, 451}`",
    "`{0, 300, 451}` (and `A` elsewhere)",
    "O4` stays **OPEN**",
    "E22 is unchanged as a leaf",
    "exactly `eps = 1/20`",
    "unaudited",
]

def block_F():
    text = NOTE.read_text()
    for pin in PINS:
        check(pin in text, "[F] pin missing: %r" % pin[:60])


def one(pattern, text, what):
    found = re.findall(pattern, text)
    check(len(found) >= 1, "[F2] present: %s" % what)
    check(all(x == found[0] for x in found),
          "[F2] one value for every occurrence of %s" % what)
    return found[0]


def block_F2():
    """Semantic parsing of the displayed values (not substring pins)."""
    import re as _re
    text = _re.sub(r"\s+", " ", NOTE.read_text())
    # D(L), compared with the merged definition it cites
    m = one(r"D\(L\) = (\d+)` for `2000 <= L < (\d+)` and `D\(L\) = (\d+)` "
            r"for `L >= (\d+)`", text, "D(L) formula")
    check(tuple(int(x) for x in m) == (1000, 4000, 2000, 4000),
          "[F2] D(L) values")
    check(set(_re.findall(r"2000 <= L < (\d+)", text)) == {"4000"},
          "[F2] every stated cutoff is 4000")
    merged = _re.sub(r"\s+", " ",
                     (HERE / "x10-o4-next-506.md").read_text())
    m2s = _re.findall(r"D\(L\) = (\d+)` for `2000 <= L < (\d+)` and `D\(L\) = (\d+)` "
                      r"for `L >= (\d+)`", merged)
    check(len(m2s) >= 1 and all(x == m2s[0] for x in m2s),
          "[F2] merged D(L) formula unique in value")
    check(m == m2s[0], "[F2] D(L) agrees with the merged definition")
    # the N* gate and the two composite exponents
    one(r"10\^5 L \(v\+2\) <= 10\^13 N\*", text, "N* gate")
    one(r"C_0 = 2\^205` \(integer `u`\) / `2\^210`", text,
        "composite C_0")
    one(r"C = 2\^4149`, `s = 4`, `k = 7` at `L >= 2000`", text,
        "selector constants")
    # tag 21 is not in the merged registry 0-20
    one(r"free tag `21`", text, "tag 21")
    reg = (HERE / "x10-o4-reg-506.md").read_text() + \
        (HERE / "x10-t16-506.md").read_text() + \
        (HERE / "x10-o4-next-506.md").read_text()
    check("`20`" in reg, "[F2] registry reaches tag 20")
    check("`21`" not in reg, "[F2] tag 21 is free")
    # the homometry instance and the work constant
    one(r"Let `L >= 903` and `m = 3`", text, "homometry instance")
    one(r"48001 nL", text, "ADM work constant")
    one(r"N_q\^G\(L,u\) = 2\^29 L \(u\+3\+ceil\(log2 L\)\)", text,
        "N_q^G formula")

# ---------------------------------------------------------------- mutations
def mutations():
    """Every mutated claim must be FALSE."""
    claims = {}
    claims["half-spacing"] = lambda: 2 * Fraction(147, 225) == beta * beta
    paircoef = Fraction(98, 225) ** 2 / (2 * (1002 + Fraction(98, 225) / 3))
    claims["pair-coefficient"] = lambda: paircoef == Fraction(2401, 25366799)
    claims["gate-constant"] = lambda: 10 ** 4 * paircoef * 5 >= Fraction(7, 10) * 20
    claims["statistic-count"] = lambda: 4 + 24 * 2000 < 2 ** 15
    claims["gate-2^29"] = lambda: 2 ** 29 * 10 ** 8 > 10 ** 18
    claims["affordability"] = lambda: 125 * 2 ** 205 > 2 ** 4148
    claims["union-budget"] = lambda: 8 > 16
    L = 2000
    val = (beta ** 2 * 3 / L + tauP / L) * L / beta ** 2
    claims["exact-count-boundary"] = lambda: abs(val - 3) < Fraction(1, 2)
    claims["triangle-reflection"] = lambda: distance_multiset([0, 151, 451], 903) == \
        distance_multiset([0, 152, 451], 903)
    w = ["A"] * 8000
    for p, x in [(0, "T"), (2001, "C"), (2002, "G")]:
        w[p] = x
    w = "".join(w)
    claims["class-miss"] = lambda: in_hadm(w, 2000)
    L2 = 200
    w1 = gaps_word("TCGCG", [6, 8, 6, 7], L2)
    w2 = gaps_word("TCGCG", [6, 7, 6, 8], L2)
    N1 = pair_counts(w1, 12)
    N2 = pair_counts(w2, 12)
    claims["five-marker-resolved"] = lambda: Nd(N1, "C", "G", 6) != Nd(N2, "C", "G", 6) or \
        Nd(N1, "C", "C", 14) != Nd(N2, "C", "C", 14)
    caught = 0
    for name, f in claims.items():
        if f():
            raise AssertionError("mutation %r not caught" % name)
        caught += 1
    print("  mutations: %d of %d caught" % (caught, len(claims)))

# ---------------------------------------------------------------- main
def main(argv):
    quick = "--quick" in argv
    fast = "--fast" in argv
    block_A()
    block_B()
    if not fast:
        block_C(fast)
    block_D()
    block_E()
    if not quick:
        block_F()
        block_F2()
    if "--mutations" in argv:
        mutations()
    print("OK: %d exact checks passed" % checks)

if __name__ == "__main__":
    main(sys.argv[1:])
