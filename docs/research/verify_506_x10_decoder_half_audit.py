#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-decoder-half-audit-506.md.

Independent audit of docs/research/x10-decoder-half-506.md and
docs/research/verify_506_x10_decoder_half.py. Integers and
fractions.Fraction only; no floating point anywhere, not even a printed
value; no randomness; standard library only.

Checks
  [A] the 5% channel at exactly 1/20: K, M = K^-1 exactly, 56 M integral
      with entries 59 / -1, alpha = 59/56, the order-16 Bernstein constant
      C_B, the gate 30000 >= (133/60) C_B, the log inequalities, the scale
      to N*, and the word-RAM size of the 2^38 inversion work;
  [B] the corrected H_inv relation, exhaustively on every binary word
      L = 1..12 and every 4-letter word L = 1..7:
        HInv == WindowsDistinct(14)
        HInv == H10 and WindowsDistinct(15) and Forced
        WindowsDistinct(14) == H10 and WindowsDistinct(15) and Forced
      and the Lean direction H10 and Forced -> WindowsDistinct(14);
  [C] the H_inv level consequences and the census table of the note,
      exhaustively on every binary word L = 14..17 and every 4-letter
      word L = 9 (primitive words for the k* statements);
  [D] the set algebra of the cover VC' and the disjointness claim, and
      the old three-piece identity, on every admissible boolean
      assignment;
  [E] the selector arithmetic, including the completed constant formula
      max(c_q, C_0,q) (the note's displayed formula drops c_q);
  [F] the length-54 witness: k* = 14, HInv, R1mult fails, exactly 41
      unique 9-mers, every anchor weight W <= 1/20, and the recorded exact
      maximum W;
  [G] the exact counterexample 0^15 1 at L = 16 and the recorded exact
      alpha^16 and C_B values;
  [H] the four-marker word at m = 182 has k* >= 16 (the k16 note's
      nonemptiness input for T_16), and its gaps are (m, 3m, 6m, m).

The census is evidence for the identities, not their proof; the identities
themselves are proved in the note under audit and, for the Lean form, in
AssemblyP1/X10K14Inversion.lean.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

FAIL = []


def check(name, ok, detail=""):
    if ok:
        print(f"[ok] {name}" + (f": {detail}" if detail else ""))
    else:
        FAIL.append(name)
        print(f"[FAIL] {name}" + (f": {detail}" if detail else ""))


# ---------------------------------------------------------------------------
# exact ln 2 (for the log inequalities; no floating point)
# ---------------------------------------------------------------------------
def ln2_bounds(terms=40):
    """(lower, upper) rational bounds for ln 2 = 2 atanh(1/3)."""
    x = Fraction(1, 3)
    s = sum((x ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), Fraction(0))
    lower = 2 * s
    tail = 2 * x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return lower, lower + tail


# ---------------------------------------------------------------------------
# [A] the 1/20 channel and the order-16 constants
# ---------------------------------------------------------------------------
def part_A():
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
         for a in range(4)]
    # K M = M K = I exactly, and rows of K sum to 1
    def matmul(X, Y):
        return [[sum((X[i][k] * Y[k][j] for k in range(4)), Fraction(0))
                 for j in range(4)] for i in range(4)]
    I4 = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    check("[A] K M = M K = I exactly (5% channel inverse)", matmul(K, M) == I4 and matmul(M, K) == I4)
    check("[A] K rows sum to 1 and K is symmetric",
          all(sum(row, Fraction(0)) == 1 for row in K)
          and all(K[i][j] == K[j][i] for i in range(4) for j in range(4)))
    tildeM = [[56 * M[i][j] for j in range(4)] for i in range(4)]
    check("[A] 56 M has integer entries 59 on the diagonal and -1 off it",
          all(tildeM[i][j].denominator == 1 for i in range(4) for j in range(4))
          and all(tildeM[i][i] == 59 for i in range(4))
          and all(tildeM[i][j] == -1 for i in range(4) for j in range(4) if i != j))

    alpha = Fraction(59, 56)
    check("[A] alpha = max |M(a,b)| = 59/56", max(abs(M[i][j]) for i in range(4) for j in range(4)) == alpha)
    a16 = alpha ** 16
    a32 = a16 * a16
    V16 = 256 * a32
    CB = 8 * V16 + Fraction(8, 3) * a16
    check("[A] V_16 = 16^2 alpha^32 and C_B = 8 V_16 + (8/3) alpha^16", V16 == 16 ** 2 * alpha ** 32)
    check("[A] 30000 >= (133/60) C_B exactly", 30000 >= CB * Fraction(133, 60),
          f"C_B = {CB} <= {Fraction(30000 * 60, 133)}")
    # (u+33) <= (19/6)(u+24): the difference is the increasing linear (13u+258)/6
    check("[A] (u+33) <= (19/6)(u+24) for every u >= 3 (linear, exact at u = 3)",
          Fraction(6 * (3 + 33)) <= 19 * (3 + 24))
    # u+24 <= 9(u+ln L) for u >= 3, ln L >= 2
    lo, hi = ln2_bounds()
    check("[A] ln 2 < 7/10 exactly", hi < Fraction(7, 10))
    check("[A] 4 ln 2 > 2, so ln L >= 2 for L >= 16", 4 * lo > 2)
    check("[A] u+24 <= 9(u+ln L) for u >= 3 and ln L >= 2 (exact at the corners)",
          3 + 24 <= 9 * (3 + 2))
    # N* scale: N* >= 10^-8 L(u+ln L)
    check("[A] 30000*9 = 270000 and 270000*10^8 = 2.7*10^13 <= 10^18",
          30000 * 9 * 10 ** 8 <= 10 ** 18)
    check("[A] 3*10^11/L <= 10^18 * 5*10^-8 L for L >= 16 (L^2 >= 6)",
          3 * 10 ** 11 <= 10 ** 18 * Fraction(5, 10 ** 8) * 16 * 16)
    check("[A] u+ln L >= 5 for u >= 3 and L >= 16, so N* >= 5*10^-8 L",
          3 + 2 >= 5)
    # work and size at the gate nL >= 3*10^11
    work = 16 * 4 * 4 ** 16
    check("[A] 16*4*4^16 = 2^38 <= 3*10^11 (inversion work at the gate)",
          work == 2 ** 38 and work <= 3 * 10 ** 11, f"16*4*4^16 = {work}")
    check("[A] 4^16 <= 2^38 <= 3*10^11 (dense table inside the gate's nL)",
          4 ** 16 <= work <= 3 * 10 ** 11)
    # every integer occurring at the gate is O(1) words of Theta(log(nL)) bits:
    # 56^16 (nL) < 2^133 and log2(nL) >= log2(3*10^11) > 38
    big = 56 ** 16 * (3 * 10 ** 11)
    check("[A] 56^16 nL < 2^133 and 2^38 < 2^39, so < 4 words at the gate",
          big < 2 ** 133 and 2 ** 38 < 2 ** 39 and 2 ** 133 <= 2 ** (4 * 38),
          f"56^16*3*10^11 < 2^{big.bit_length()}")
    check("[A] alpha^16 < 59/25", a16 < Fraction(59, 25), f"alpha^16 = {a16}")


# ---------------------------------------------------------------------------
# word predicates by exact base-q rolling codes
# ---------------------------------------------------------------------------
def window_codes(t, k, q):
    """All L cyclic k-window codes of t (letters in range(q)), MSB first."""
    L = len(t)
    qk1 = q ** (k - 1)
    code = 0
    for j in range(k):
        code = code * q + t[j % L]
    codes = [code]
    for i in range(1, L):
        code = (code - t[(i - 1) % L] * qk1) * q + t[(i - 1 + k) % L]
        codes.append(code)
    return codes


def windows_distinct(t, k, q):
    return len(set(window_codes(t, k, q))) == len(t)


def primitive(t):
    L = len(t)
    for p in range(1, L):
        if L % p == 0 and all(t[i] == t[i % p] for i in range(L)):
            return False
    return True


def forced(t, q):
    """The 14 -> 15 successor map is forced."""
    pref = {}
    for c in window_codes(t, 15, q):
        e, z = divmod(c, q)
        pref.setdefault(e, set()).add(z)
    return all(len(pref.get(e, ())) == 1 for e in set(window_codes(t, 14, q)))


def single_cycle(t, q):
    """The forced 14 -> 15 map is a single L-cycle on the 14-mer support."""
    L = len(t)
    succ = {}
    for c in window_codes(t, 15, q):
        e, z = divmod(c, q)
        if e in succ and succ[e] != z:
            return False
        succ[e] = z
    supp = set(window_codes(t, 14, q))
    if len(supp) != L or set(succ) != supp:
        return False
    e = min(supp)
    start = e
    seen = set()
    for _ in range(L):
        if e in seen:
            return False
        seen.add(e)
        e = (e % q ** 13) * q + succ[e]
    return e == start and len(seen) == L


def h_inv(t, q):
    return primitive(t) and forced(t, q) and single_cycle(t, q)


def kstar(t, q, kmax=None):
    """Least k >= 9 with distinct k-windows, or None if above kmax."""
    L = len(t)
    kmax = L if kmax is None else kmax
    for k in range(9, kmax + 1):
        if windows_distinct(t, k, q):
            return k
    return None


def r1mult(t, q):
    D9 = Counter(window_codes(t, 9, q))
    out = Counter()
    for c, mult in D9.items():
        digits = []
        x = c
        for _ in range(9):
            digits.append(x % q)
            x //= q
        if len(set(digits)) == 1:        # loop edge
            continue
        out[c // q] += mult
    return all(v <= 1 for v in out.values())


# ---------------------------------------------------------------------------
# [B] the corrected H_inv relation, exhaustively on small words
# ---------------------------------------------------------------------------
def part_B():
    ok = {"wd14_hinv": True, "wd14_lean": True, "lean_imp": True,
          "mono": True, "forced": True, "prim": True}
    counts = 0
    for q, maxL in ((2, 12), (4, 7)):
        for L in range(1, maxL + 1):
            for t in product(range(q), repeat=L):
                counts += 1
                wd14 = windows_distinct(t, 14, q)
                wd15 = windows_distinct(t, 15, q)
                prim = primitive(t)
                forc = forced(t, q)
                hi = prim and forc and single_cycle(t, q)
                if hi != wd14:
                    ok["wd14_hinv"] = False
                if wd14 != (prim and wd15 and forc):
                    ok["wd14_lean"] = False
                if (prim and forc) and not wd14:
                    ok["lean_imp"] = False
                if wd14 and not wd15:
                    ok["mono"] = False
                if wd14 and not forc:
                    ok["forced"] = False
                if wd14 and not prim:
                    ok["prim"] = False
    check("[B] HInv == WindowsDistinct(14) on every binary word L<=12 and "
          "4-letter word L<=7", ok["wd14_hinv"], f"{counts} words")
    check("[B] WindowsDistinct(14) == H10 and WindowsDistinct(15) and Forced",
          ok["wd14_lean"])
    check("[B] Lean direction H10 and Forced -> WindowsDistinct(14) "
          "(window14_injective)", ok["lean_imp"])
    check("[B] WindowsDistinct(14) -> WindowsDistinct(15) (monotonicity)", ok["mono"])
    check("[B] WindowsDistinct(14) -> Forced", ok["forced"])
    check("[B] WindowsDistinct(14) -> H10 (primitivity)", ok["prim"])


# ---------------------------------------------------------------------------
# [C] level consequences and the census table
# ---------------------------------------------------------------------------
NOTE_CENSUS = {
    # L: (prim, k<=13, k=14, k=15, k>=16, lvl15, lvl15-Hinv, HInv, R1, HInv&R1)
    14: (16254, 16254, 0, 0, 0, 16254, 0, 16254, 14574, 14574),
    15: (32730, 32610, 120, 0, 0, 32730, 0, 32730, 28320, 28320),
    16: (65280, 64928, 224, 128, 0, 65280, 128, 65152, 55840, 55808),
    17: (131070, 130118, 442, 238, 272, 130798, 238, 130560, 107270, 107202),
}


def mobius_primitive_count(L, q):
    """Number of primitive words of length L over q letters (inclusion-exclusion)."""
    def mu(n):
        result, m, p = 1, n, 2
        while p * p <= m:
            if m % p == 0:
                m //= p
                if m % p == 0:
                    return 0
                result = -result
            p += 1
        if m > 1:
            result = -result
        return result
    return sum(mu(L // d) * q ** d for d in range(1, L + 1) if L % d == 0)


def census_binary(maxL=17):
    print("\n[C] independent binary census of primitive words, L = 14..%d" % maxL)
    ok = {"table": True, "ident": True, "k14": True, "k15": True, "t16": True,
          "h15": True, "prim": True}
    outside17 = None
    r1_16_at_17 = None
    for L in range(14, maxL + 1):
        c = [0] * 10
        outside = 0
        r1_16 = 0
        for t in product((0, 1), repeat=L):
            if not primitive(t):
                continue
            codes = {k: window_codes(t, k, 2) for k in range(9, 17)}
            dist = {k: len(set(codes[k])) == L for k in codes}
            ks = next((k for k in range(9, 17) if dist[k]), None)
            label = ks if ks is not None and ks <= 15 else 16
            hi = dist[14]           # HInv == WD14, checked in [B]
            lvl15 = dist[15]
            r1 = r1mult(t, 2)
            c[0] += 1
            c[1 if label <= 13 else 2 if label == 14 else 3 if label == 15 else 4] += 1
            if lvl15:
                c[5] += 1
                if not hi:
                    c[6] += 1
            if hi:
                c[7] += 1
            if r1:
                c[8] += 1
            if hi and r1:
                c[9] += 1
            if not lvl15:
                if r1:
                    r1_16 += 1
                else:
                    outside += 1
            if ks is not None:
                if (hi and ks >= 14) != (ks == 14):
                    ok["k14"] = False
                if (lvl15 and not hi) != (ks == 15):
                    ok["k15"] = False
                if ks >= 16 and hi:
                    ok["t16"] = False
            if lvl15 and not forced_single_cycle(t, 2, 15):
                ok["h15"] = False
        print("  %2d %5d %6d %6d %6d %6d %6d %10d %5d %4d %7d"
              % tuple([L] + c))
        if tuple(c) != NOTE_CENSUS[L]:
            ok["table"] = False
            print("     note has", NOTE_CENSUS[L])
        if mobius_primitive_count(L, 2) != c[0]:
            ok["prim"] = False
        if L == 17:
            outside17 = outside
            r1_16_at_17 = r1_16
    check("[C] at L=17, where H_V = A_dag = H_ACAG^bal = empty, the census has "
          "238 words outside VC' = H_R1 u H^(15)", outside17 == 238, f"{outside17}")
    check("[C] at L=17 exactly 34 of the 272 words with k* >= 16 lie in H_R1",
          r1_16_at_17 == 34, f"{r1_16_at_17}")
    check("[C] the note's census table is reproduced exactly", ok["table"])
    check("[C] primitive binary counts match sum_{d|L} mu(L/d) 2^d", ok["prim"])
    check("[C] HInv cap {k* >= 14} == {k* = 14}", ok["k14"])
    check("[C] level-15 but not HInv == {k* = 15}", ok["k15"])
    check("[C] {k* >= 16} is disjoint from HInv", ok["t16"])
    check("[C] every level-15 word has a forced single 16-successor cycle", ok["h15"])


def forced_single_cycle(t, q, k):
    L = len(t)
    succ = {}
    for c in window_codes(t, k + 1, q):
        e, z = divmod(c, q)
        if e in succ and succ[e] != z:
            return False
        succ[e] = z
    supp = set(window_codes(t, k, q))
    if len(supp) != L or set(succ) != supp:
        return False
    e = min(supp)
    start = e
    seen = set()
    for _ in range(L):
        if e in seen:
            return False
        seen.add(e)
        e = (e % q ** (k - 1)) * q + succ[e]
    return e == start and len(seen) == L


def census_four(L=9):
    print("\n[C] independent 4-letter census, L = %d (primitive words)" % L)
    q = 4
    ok = {"k14": True, "k15": True, "t16": True}
    prim = 0
    for t in product(range(q), repeat=L):
        if not primitive(t):
            continue
        prim += 1
        hi = h_inv(t, q)
        lvl15 = windows_distinct(t, 15, q)
        ks = kstar(t, q)
        if ks is not None:
            if (hi and ks >= 14) != (ks == 14):
                ok["k14"] = False
            if (lvl15 and not hi) != (ks == 15):
                ok["k15"] = False
            if ks >= 16 and hi:
                ok["t16"] = False
    check("[C] 4-letter L=9: HInv cap {k* >= 14} == {k* = 14}", ok["k14"], f"{prim} primitive")
    check("[C] 4-letter L=9: level-15 but not HInv == {k* = 15}", ok["k15"])
    check("[C] 4-letter L=9: {k* >= 16} is disjoint from HInv", ok["t16"])


# ---------------------------------------------------------------------------
# [D] set algebra for the cover
# ---------------------------------------------------------------------------
def part_D():
    bad = 0
    old_bad = 0
    overlap = 0
    for V, ACAG, NP1, ADAG, SUPER, R1, H15, R16 in product((False, True), repeat=8):
        if H15 == R16:          # exactly one of k* <= 15 / k* >= 16
            continue
        RES = not (V or ACAG or NP1 or SUPER or ADAG)
        VC = V or ACAG or ADAG or R1 or H15
        rem = not VC
        t16 = R16 and RES and not R1
        np1r = R16 and NP1 and not (V or ACAG or ADAG or R1)
        supr = R16 and SUPER and not (V or ACAG or ADAG or R1)
        if rem != (t16 or np1r or supr):
            bad += 1
        if np1r and supr:
            overlap += 1
        COVER = V or ACAG or NP1
        RES2 = not (COVER or SUPER or ADAG)
        VC_old = V or ACAG or ADAG or R1
        rem_old = not VC_old
        rhs_old = ((RES2 and not R1)
                   or ((SUPER and not COVER) and not (ADAG or R1))
                   or (NP1 and not VC_old))
        if rem_old != rhs_old:
            old_bad += 1
    check("[D] H_10 \\ VC' = T_16 u (NP1-home remainder) u (SUPERLIN remainder) "
          "on every admissible boolean assignment", bad == 0)
    check("[D] the old three-piece identity on every admissible assignment", old_bad == 0)
    check("[D] the note's three pieces are NOT disjoint as written: "
          "NP1-home and SUPERLIN can both hold (the [E] check tests equality only)",
          overlap > 0, f"{overlap} assignments with both remainder pieces true")


# ---------------------------------------------------------------------------
# [E] selector arithmetic
# ---------------------------------------------------------------------------
def part_E():
    k, s = 5, 3
    check("[E] 2^s >= k+1 for k = 5, s = 3", 2 ** s >= k + 1)
    check("[E] 5^ceil(s/2) = 25", 5 ** ((s + 1) // 2) == 25)
    # constants of the five branches (c_q, C_0,q)
    branches = {
        "V": (Fraction(24, 10) * 10 ** 12, Fraction(24, 10) * 10 ** 12),
        "ACAG": (Fraction(24, 10) * 10 ** 12, Fraction(24, 10) * 10 ** 12),
        "ANCHOR": (3 * 10 ** 12, 3 * 10 ** 13),
        "out12": (3 * 10 ** 12, 3 * 10 ** 12),
        "out_inv16": (10 ** 18, 10 ** 18),
    }
    maxc = max(c for c, _ in branches.values())
    maxC0 = max(c0 for _, c0 in branches.values())
    factor = 5 ** ((s + 1) // 2)
    check("[E] max_q c_q = max_q C_0,q = 10^18 for the five branches",
          maxc == 10 ** 18 and maxC0 == 10 ** 18)
    check("[E] completed selector constant 5^ceil(s/2) max(c_q, C_0,q) "
          "= 2.5*10^19", factor * max(maxc, maxC0) == Fraction(25 * 10 ** 18))
    check("[E] the note's displayed formula 5^ceil(s/2) max C_0,q gives the "
          "same number here", factor * maxC0 == factor * max(maxc, maxC0))
    check("[E] the displayed formula is incomplete in general (it misses c_q)",
          factor * Fraction(2 * 10 ** 18) != factor * 10 ** 18)
    check("[E] (k+1) 2^-(t+3) <= 2^-t for t >= 3",
          all(Fraction(k + 1, 2 ** (t + 3)) <= Fraction(1, 2 ** t)
              for t in range(3, 60)))


# ---------------------------------------------------------------------------
# [F] the length-54 witness
# ---------------------------------------------------------------------------
def part_F():
    letters = {ch: i for i, ch in enumerate("ACGT")}
    S = tuple(letters[ch] for ch in
              "AGCCCTCTAAGAGTTGGTGCGAAGAGTTGGTGTAAGAGTTGGTGCTGCCCGTTC")
    L = len(S)
    q = 4
    check("[F] length-54 witness is primitive", primitive(S), f"L = {L}")
    ks = kstar(S, q)
    check("[F] length-54 witness: k* = 14 (13-windows repeat, 14 distinct)",
          ks == 14)
    check("[F] length-54 witness: in HInv", h_inv(S, q))
    check("[F] length-54 witness: R1mult fails", not r1mult(S, q))
    D9 = Counter(window_codes(S, 9, q))
    unique = [e for e, c in D9.items() if c == 1]
    check("[F] length-54 witness: exactly 41 unique 9-mers", len(unique) == 41,
          f"{len(unique)}")
    all9 = window_codes(S, 9, q)

    def dist(x, y):
        return sum(a != b for a, b in zip(x, y))

    def decode(code):
        return tuple((code // q ** j) % q for j in range(8, -1, -1))

    worst = Fraction(0)
    for a in unique:
        wa = decode(a)
        W = sum((Fraction(1, 60 ** dist(decode(w), wa))
                 for w in all9 if w != a), Fraction(0))
        worst = max(worst, W)
    check("[F] length-54 witness: every unique 9-mer has W <= 1/20",
          worst <= Fraction(1, 20), f"max W = {worst}")
    check("[F] length-54 witness: recorded max W is exact",
          worst == Fraction(13437022464161, 403107840000000))


# ---------------------------------------------------------------------------
# [G] exact recorded values and the counterexample
# ---------------------------------------------------------------------------
def part_G():
    S16 = (0,) * 15 + (1,)
    check("[G] 0^15 1 at L=16 is primitive", primitive(S16))
    check("[G] 0^15 1: WindowsDistinct(15) holds", windows_distinct(S16, 15, 2))
    check("[G] 0^15 1: WindowsDistinct(14) fails", not windows_distinct(S16, 14, 2))
    check("[G] 0^15 1: Forced fails", not forced(S16, 2))
    check("[G] 0^15 1: HInv fails and k* = 15",
          not h_inv(S16, 2) and kstar(S16, 2) == 15)
    alpha = Fraction(59, 56)
    check("[G] recorded alpha^16 is exact",
          alpha ** 16 == Fraction(21559177407076402401757871041,
                                  9354238358105289311446368256),
          f"alpha^16 = {alpha ** 16}")
    a16 = alpha ** 16
    CB = 8 * 256 * a16 * a16 + Fraction(8, 3) * a16
    check("[G] recorded C_B is exact",
          CB == Fraction(1395182163613562295951991853856487841896634130842632099459,
                         128176428603879402532689167928577701605642970486276096),
          f"C_B = {CB}")


# ---------------------------------------------------------------------------
# [H] the four-marker word at m = 182
# ---------------------------------------------------------------------------
def part_H():
    m = 182
    L = 11 * m
    t = [0] * L
    for pos in (0, m, 4 * m, 10 * m):
        t[pos] = 1
    t = tuple(t)
    check("[H] four-marker word m=182: primitive", primitive(t), f"L = {L}")
    check("[H] four-marker word m=182: k* >= 16 (no distinct windows at k=9..16)",
          all(not windows_distinct(t, k, 2) for k in range(9, 17)))
    gaps = []
    marks = [i for i in range(L) if t[i] == 1]
    for i in range(4):
        gaps.append((marks[(i + 1) % 4] - marks[i]) % L)
    check("[H] four-marker word m=182: cyclic C-gaps are (m,3m,6m,m)",
          sorted(gaps) == [m, m, 3 * m, 6 * m], f"{gaps}")


# ---------------------------------------------------------------------------
# [I] the shared-verifier tag registry
# ---------------------------------------------------------------------------
def part_I():
    # Registered tags, from the merged notes: 0-9 shared (shared-verify-
    # composition Sec. 2.1); 10 SHORT (x10-decoder Sec. 1); 11 anchor;
    # 12 out12; 13 x10-res; 14 x10-resrep; 16 out16 (x10-r11); 17 out_inv
    # (x10-k14); 18 out_eu (x10-euler Sec. 6, audit R4).
    registry = {0: "STRUCT", 1: "R1", 2: "R2-A", 3: "R2-B", 4: "R2-C",
                5: "R2-D", 6: "NP", 7: "ACAG", 8: "EULER", 9: "ALIGN",
                10: "SHORT", 11: "ANCHOR", 12: "out12", 13: "out13",
                14: "out14", 16: "out16", 17: "out_inv", 18: "out_eu"}
    check("[I] tag 18 is registered to the euler branch out_eu, so out_inv16 "
          "cannot use tag 18", registry.get(18) == "out_eu")
    check("[I] tag 19 is free (the out_inv16 tag repair)", 19 not in registry)


if __name__ == "__main__":
    part_A()
    part_B()
    census_binary()
    census_four()
    part_D()
    part_E()
    part_F()
    part_G()
    part_H()
    part_I()
    print()
    if FAIL:
        print("FAILED:", FAIL)
        raise SystemExit(1)
    print("all checks passed")
