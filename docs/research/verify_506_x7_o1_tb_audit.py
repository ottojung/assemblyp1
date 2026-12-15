#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x7-o1-tb-506.md (#506, M2, O1).

Written for the audit; shares no code with verify_506_x7_o1_tb.py and does
not import it.  Words are tuples of letters; all decisions are exact
integers/Fractions.  Checks finite instances and exact constant
inequalities only; no analytical proof is checked mechanically.
"""

import collections
import itertools
import sys
from fractions import Fraction
from math import comb, gcd, isqrt

CHECKS = 0
FAILS = []


def check(cond, name):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILS.append(name)


def W(s):
    return tuple(s)


def rotations(s):
    n = len(s)
    return {s[i:] + s[:i] for i in range(n)}


def is_primitive(s):
    n = len(s)
    return all(s != s[:d] * (n // d) for d in range(1, n) if n % d == 0)


def win_counter(s, L):
    n = len(s)
    return collections.Counter(
        tuple(s[(i + j) % n] for j in range(L)) for i in range(n)
    )


def vertices(s, L):
    wc = win_counter(s, L)
    out = set()
    for w in wc:
        out.add(w[:-1])
        out.add(w[1:])
    return out


def pattern_count(s, offs, letters):
    n = len(s)
    return sum(
        1
        for x in range(n)
        if all(s[(x + o) % n] == ch for o, ch in zip(offs, letters))
    )


def marginal_counter(s, offs):
    n = len(s)
    return collections.Counter(
        tuple(s[(x + o) % n] for o in offs) for x in range(n)
    )


def fibre_classes(s, L):
    """Rotation classes of length-|s| words spelling Euler circuits."""
    mult = win_counter(s, L)
    nbrs = collections.defaultdict(collections.Counter)
    for w, c in mult.items():
        nbrs[w[:-1]][w[1:]] += c
    start = min(nbrs)
    words = []

    def dfs(v, left, tail):
        if left == 0:
            words.append(tuple(tail))
            return
        for nx in sorted(nbrs[v]):
            if nbrs[v][nx] > 0:
                nbrs[v][nx] -= 1
                tail.append(nx[-1])
                dfs(nx, left - 1, tail)
                tail.pop()
                nbrs[v][nx] += 1

    dfs(start, sum(mult.values()), list(start))
    h = len(s)
    return len({min(rotations(w[:h])) for w in words}), len(words)


def main():
    Cprime = 1252698796
    alpha = Fraction(59, 56)
    V = Fraction(3307, 3136)

    # ---------------------------------------------------------- [A] constants
    vmax = {}
    for r in (3, 4, 5):
        vmax[r] = r * r * alpha ** (2 * r) + Fraction(1, 4)
    check(vmax[4] == 16 * alpha ** 8 + Fraction(1, 4), "[A1] V4max def")
    check(560 * vmax[4] <= 400 * Cprime, "[A2] 560 V4max <= 400 C'")
    check(560 * vmax[5] <= 400 * Cprime, "[A2b] 560 V5max <= 400 C'")
    check(560 * vmax[4] * 400 < Cprime, "[A3] deg-4 threshold <1 at L=400")
    check(560 * vmax[3] * 400 < Cprime, "[A3b] deg-3 threshold <1 at L=400")
    check(3 * 560 == 28 * 60 and Fraction(4, 60) == Fraction(1, 15),
          "[A4] guard algebra 560->60->1/15")
    check(Fraction(56, 225) < Fraction(1, 4), "[A5] 56/225 < 1/4")
    ok = True
    for g in range(7, 201):
        num = sum(comb(g, i) * 14 ** (g - i) for i in range((g + 1) // 2, g + 1))
        ok &= (2 ** g) * num <= 15 ** g
    check(ok, "[A6] majority tail <= 2^-g, g=7..200 (integer form)")

    # ------------------------------------------------------------- [B] costs
    check(256 <= 6 * 2 ** 28, "[B1] r=4 table constant")
    check(24 * 2 ** 28 == 6442450944, "[B2] r=5 counting crude value")
    check(1024 <= 24 * 2 ** 28, "[B2b] r=5 table crude")
    root = isqrt(120 * 2 ** 28)
    check(root == 179477 and root * root <= 120 * 2 ** 28
          and (root + 1) ** 2 > 120 * 2 ** 28,
          "[B3] r=6 counting crude boundary is 179477 (sharp)")
    check(4096 * 2804 ** 2 <= 120 * 2 ** 28,
          "[B4] note's 2804 is a (weaker) sufficient sub-bound")
    check(4096 * 7864320 <= 120 * 2 ** 28
          and 4096 * 7864321 > 120 * 2 ** 28,
          "[B5] r=6 table crude boundary 7864320")
    num = 400 * 400 * 3307 ** 400
    den = 3136 ** 400
    kk = isqrt(num // den)
    while kk * kk * den < num:
        kk += 1
    while (kk - 1) * (kk - 1) * den >= num:
        kk -= 1
    check(kk == 16356417, "[B6] K(400)")
    check(Fraction(400) / (24 * 2 ** 28 * V ** 600) < 1, "[B7a] r5 count home")
    check(Fraction(1024) / (24 * 2 ** 28 * V ** 800) < 1, "[B7b] r5 table home")
    check(Fraction(400 ** 2) / (120 * 2 ** 28 * V ** 600) < 1, "[B7c] r6 count home")
    check(Fraction(4096 * 400) / (120 * 2 ** 28 * V ** 800) < 1, "[B7d] r6 table home")
    # exact monotonicity: ((401/400)^2)^2 < V^3 and (401/400) < V^2
    check(401 ** 4 * 3136 ** 3 < 400 ** 4 * 3307 ** 3,
          "[B8] (401/400)^4 < V^3 exact")
    check(401 * 3136 ** 2 < 400 * 3307 ** 2, "[B9] (401/400) < V^2 exact")

    # ------------------------------------------------- [C] L=6 mechanism pair
    C6 = W("AAACAACCCACC")
    W6 = W("AAACCACCCAAC")
    L6 = 6
    check(is_primitive(C6) and is_primitive(W6) and W6 not in rotations(C6),
          "[C1] L6 words primitive, W not rotation of C")
    check(win_counter(C6 + W6, L6) == win_counter(C6, L6) + win_counter(W6, L6),
          "[C2] c_CW = 1_C + 1_W")
    check(not (set(win_counter(C6, L6)) & set(win_counter(W6, L6))),
          "[C2b] L6 edge sets disjoint")
    check(len(vertices(C6, L6) & vertices(W6, L6)) == 4, "[C3] shared vertices 4")
    ok = all(marginal_counter(C6, (0, t)) == marginal_counter(W6, (0, t))
             for t in range(L6))
    ok &= all(marginal_counter(C6, (0, a, b)) == marginal_counter(W6, (0, a, b))
              for a in range(1, L6) for b in range(a + 1, L6))
    check(ok, "[C4] L6 pair/triple marginals equal")
    # numeric Theorem 3.3 instance: quad at (0,1,2,4), S=CW, k=1
    offs = (0, 1, 2, 4)
    mc, mw_ = marginal_counter(C6, offs), marginal_counter(W6, offs)
    keys = set(mc) | set(mw_)
    diffs = {key: abs(mc.get(key, 0) - mw_.get(key, 0)) for key in keys}
    best = max(diffs.values())
    S1 = C6 + W6
    p6, h1 = len(C6), len(S1)
    num_ok = True
    for key in keys:
        dS = pattern_count(S1, offs, key)
        eC = pattern_count(C6, offs, key)
        num_ok &= (abs(p6 * dS - eC * h1) == p6 * diffs[key])
    check(best >= 1 and num_ok,
          "[C5] L6 quad differs; N_P = p|e_mu - e_P| exactly")
    ok = True
    for m in (1, 2, 3):
        Sm = C6 * m + W6
        hm = len(Sm)
        for r in (2, 3):
            for extra in itertools.combinations(range(1, L6), r - 1):
                off = (0,) + extra
                a = marginal_counter(Sm, off)
                b = marginal_counter(C6, off)
                ok &= all(a.get(k, 0) * p6 == b.get(k, 0) * hm
                          for k in set(a) | set(b))
    check(ok, "[C6] S_m pair+triple balanced for m=1,2,3")
    classes, tours = fibre_classes(S1, L6)
    check(tours == 4 and classes == 4, "[C7] L6 fibre: 4 tours, 4 classes")
    cC, _ = fibre_classes(C6, L6)
    cW, _ = fibre_classes(W6, L6)
    check(cC == 1 and cW == 1, "[C8] C,W alone singleton fibre at L=6")

    # ------------------------------------------------- [D] L=7 pair, parity
    X7 = W("AAAACAACCCCACC")
    Y7 = W("AAAACCACCCCAAC")
    check(is_primitive(X7) and is_primitive(Y7), "[D1] L7 primitive")
    ok = all(marginal_counter(X7, (0, t)) == marginal_counter(Y7, (0, t))
             for t in range(7))
    ok &= all(marginal_counter(X7, (0, a, b)) == marginal_counter(Y7, (0, a, b))
              for a in range(1, 7) for b in range(a + 1, 7))
    check(ok, "[D2] L7 pair/triple marginals equal")
    check(win_counter(X7 + Y7, 7) == win_counter(X7, 7) + win_counter(Y7, 7)
          and not (set(win_counter(X7, 7)) & set(win_counter(Y7, 7)))
          and is_primitive(X7 + Y7), "[D3] L7 two-cycle form")
    check(len(vertices(X7, 7) & vertices(Y7, 7)) == 2, "[D4] L7 shared vertices 2")
    cl7, tr7 = fibre_classes(X7 + Y7, 7)
    check(tr7 == 2 and cl7 == 2, "[D5] L7 fibre: 2 tours, 2 classes")
    XT = W("AAACAACAC")
    YT = W("AAACACAAC")
    check(set(XT) == {"A", "C"} and set(YT) == {"A", "C"},
          "[D6] XT,YT are binary (alphabet {A,C})")
    ok = all(marginal_counter(XT, (0, t)) == marginal_counter(YT, (0, t))
             for t in range(5))
    ok &= all(marginal_counter(XT, (0, a, b)) == marginal_counter(YT, (0, a, b))
              for a in range(1, 5) for b in range(a + 1, 5))
    shared = len(vertices(XT, 5) & vertices(YT, 5))
    check(ok and shared == 7 and shared % 2 == 1,
          "[D7] binary equal-marginal pair, 7 (odd) shared vertices")

    # ------------------------------------------------- [E] degree-4 collision
    X12 = W("AAAAACAAAACC")
    Y12 = W("AAAAACCAAAAC")
    check(is_primitive(X12) and is_primitive(Y12)
          and Y12 not in rotations(X12), "[E1] collision words primitive/distinct")
    ok = True
    for r in (2, 3, 4):
        for extra in itertools.combinations(range(1, 6), r - 1):
            ok &= marginal_counter(X12, (0,) + extra) == marginal_counter(Y12, (0,) + extra)
    check(ok, "[E2] equal deg-2,3,4 marginals at offsets <6")

    # ------------------------------------------- [F] insertion identity (L=6)
    ok = True
    words = {0: C6 + W6, 1: C6 * 2 + W6, 2: C6 * 3 + W6}
    for r in (3, 4):
        for extra in itertools.combinations(range(1, 6), r - 1):
            off = (0,) + extra
            for letters in itertools.product("ACGT", repeat=r):
                e = pattern_count(C6, off, letters)
                ok &= (pattern_count(words[1], off, letters)
                       - pattern_count(words[0], off, letters) == e)
                ok &= (pattern_count(words[2], off, letters)
                       - pattern_count(words[1], off, letters) == e)
    check(ok, "[F1] insertion d^(m+1)-d^(m)=e_P, all deg3/4 patterns")
    # runtime numerator identity on same family: reference S1 (m=1) vs S (m=3)
    ok = True
    href = len(words[0])
    for extra in itertools.combinations(range(1, 6), 3):
        off = (0,) + extra
        for letters in itertools.product("ACGT", repeat=4):
            e = pattern_count(C6, off, letters)
            dh = pattern_count(words[2], off, letters)
            dref = pattern_count(words[0], off, letters)
            ok &= (p6 * dh - e * len(words[2]) == p6 * dref - e * href)
    check(ok, "[F2] p d_h - e h = p d_ref - e H_ref (deg 4)")

    # ------------------------------------------- [G] Lemma 4.1 arithmetic step
    ok = True
    for p0 in range(2, 31):
        for w0 in range(1, 31):
            pp = p0 // gcd(p0, w0)
            for e in range(0, 81):
                if ((p0 + w0) * e) % p0 == 0:
                    ok &= (e % pp == 0)
    check(ok, "[G1] p d=(p+w)e => p' | e on grid")

    # ------------------------------------------- [H] Theorem 4.2 exhaustive
    bad = 0
    seen = 0
    for p in range(2, 6):
        for Cw in itertools.product("AC", repeat=p):
            Cw = W("".join(Cw))
            if not is_primitive(Cw):
                continue
            for L in range(2, p + 1):
                wc = win_counter(Cw, L)
                if len(wc) != p or max(wc.values()) != 1:
                    continue
                mers = {tuple(Cw[(i + j) % p] for j in range(L - 1))
                        for i in range(p)}
                if len(mers) != p:
                    continue
                for k in (1, 2, 3):
                    h = k * p
                    if h > 12:
                        continue
                    for Sw in itertools.product("AC", repeat=h):
                        Sw = W("".join(Sw))
                        ws = win_counter(Sw, L)
                        if all(ws.get(w, 0) == k * wc.get(w, 0)
                               for w in set(ws) | set(wc)):
                            seen += 1
                            if Sw not in rotations(Cw * k):
                                bad += 1
    check(seen > 0 and bad == 0,
          "[H1] Thm 4.2 under full hypotheses (binary p<=5)")
    Ca = W("AAC")
    Sa = W("AAACAC")
    check(len(win_counter(Ca, 2)) == 3
          and win_counter(Sa, 2) == collections.Counter(
              {w: 2 * c for w, c in win_counter(Ca, 2).items()})
          and Sa not in rotations(Ca * 2),
          "[H2] AAC necessity: vertex-distinctness essential")

    # ------------------------------------------- [I] p=401 audit family
    C401 = W("A" * 397 + "C" + "A" + "C" + "C")
    W401 = W("A" * 397 + "C" + "C" + "A" + "C")
    wC = win_counter(C401, 400)
    wW = win_counter(W401, 400)
    check(len(C401) == 401 and len(wC) == 401 and max(wC.values()) == 1,
          "[I1] C windows distinct")
    check(len(vertices(C401, 400)) == 401, "[I2] C vertices distinct")
    check(len(vertices(C401, 400) & vertices(W401, 400)) == 1
          and not (set(wC) & set(wW)), "[I3] one shared vertex, disjoint windows")
    e401 = pattern_count(C401, (0, 1, 3), "CCC")
    check(e401 == 0, "[I4] annihilating triple: e=0")
    ok = True
    for m in (1, 2, 3, 4):
        ok &= pattern_count(C401 * m + W401, (0, 1, 3), "CCC") == 1
    check(ok, "[I5] d^(m)=1 for m=1..4, numerator 401>0")
    check(any(w not in wC for w in win_counter(C401 + W401, 400)),
          "[I6] window multiset not proportional to 1_C")

    if FAILS:
        for name in FAILS:
            print("FAIL: " + name)
        print("FAILED")
        return 1
    print("OK: %d checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
