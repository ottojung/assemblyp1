#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-decoder-half-506.md.

Integers and fractions.Fraction only; no floating point in any decision; no
randomness; standard library only.

Checks
  [A] exact ln 2 bracket and the elementary log inequalities;
  [B] the order-16 inversion constants (the exact 4 x 4 channel inverse,
      alpha powers, V_16, Bernstein C_B, the gate, the exact linear
      inequalities, the scale to N*, and the O(nL) work);
  [C] the corrected H_inv characterisation: HInv == WindowsDistinct(14),
      HInv cap {k* >= 14} == {k* = 14}, and {k* >= 16} disjoint from both
      HInv and the level-15 class, by exhaustive binary census L = 14..17;
  [D] the level-15 census (including the 128 words at L = 16 that are
      level-15 but not HInv) and the order-16 forced single-cycle property
      of every level-15 word;
  [E] the set-algebra identity for the slice cover and its remainder, the
      disjointness of the three remainder pieces, and the old three-piece
      identity;
  [F] the selector arithmetic for the five-branch slice composition,
      computed from the branch table;
  [G] the length-54 witness of the k14 note: k* = 14, HInv, R1mult fails,
      exactly 41 unique 9-mers, and every unique 9-mer has anchor weight
      W <= 1/20;
  [I] the tag registry: tag 18 is the Euler branch's out_eu, tag 19 is
      out_inv16, no extension tag is repeated and tag 15 is free.

Run with no argument for all checks; `--labels L` prints one line per
primitive binary word of length L with its census labels.
"""
from collections import Counter, defaultdict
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
# [A] exact ln 2
# ---------------------------------------------------------------------------
def ln2_bounds(terms=40):
    """(lower, upper) rational bounds for ln 2 = 2 atanh(1/3)."""
    x = Fraction(1, 3)
    s = sum((x ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), Fraction(0))
    lower = 2 * s
    tail = 2 * x ** (2 * terms + 1) / ((2 * terms + 1) * (1 - x * x))
    return lower, lower + tail


def part_A():
    lo, hi = ln2_bounds()
    check("[A] ln2 > 69/100 (exact series)", lo > Fraction(69, 100))
    check("[A] ln2 < 7/10 (exact series + geometric tail)", hi < Fraction(7, 10))
    check("[A] ln2 > 2/3", lo > Fraction(2, 3))
    check("[A] 4 ln2 > 2, so ln L >= 2 for L >= 16", 4 * lo > 2)


# ---------------------------------------------------------------------------
# [B] order-16 inversion constants
# ---------------------------------------------------------------------------
def part_B():
    alpha = Fraction(59, 56)
    a16 = alpha ** 16
    a32 = a16 * a16
    V16 = 256 * a32                      # k^2 alpha^(2k), k = 16
    CB = 8 * V16 + Fraction(8, 3) * a16   # Bernstein constant
    # the 4 x 4 channel at exactly 1/20 and its claimed inverse
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
         for a in range(4)]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in range(4)]
         for a in range(4)]
    KM = [[sum(K[a][x] * M[x][b] for x in range(4)) for b in range(4)]
          for a in range(4)]
    ident = [[Fraction(int(a == b)) for b in range(4)] for a in range(4)]
    check("[B] K M = I exactly (5% channel inverse)", KM == ident)
    check("[B] K rows sum to 1 and K is symmetric",
          all(sum(row) == 1 for row in K)
          and all(K[a][b] == K[b][a]
                  for a in range(4) for b in range(4)))
    M56 = [[56 * M[a][b] for b in range(4)] for a in range(4)]
    check("[B] 56 M is integral with 59 on the diagonal and -1 off it",
          all(x.denominator == 1 for row in M56 for x in row)
          and all(M56[a][b] == (59 if a == b else -1)
                  for a in range(4) for b in range(4)))
    check("[B] alpha = max |M(a,b)| = 59/56",
          max(abs(M[a][b]) for a in range(4) for b in range(4)) == alpha)
    # n >= C_B L (ln(2*4^16) + u ln2) = C_B L ln2 (u+33)
    #   <= C_B L (7/10)(19/6)(u+24) = C_B (133/60) L (u+24)
    check("[B] 30000 >= (133/60) C_B, so T = 30000 L(u+24) suffices",
          30000 >= CB * Fraction(133, 60),
          f"C_B = {CB} < {Fraction(30000 * 60, 133)}")
    # exact linear checks, not a sampled range: the difference
    # 19(u+24) - 6(u+33) = 13u + 258 is increasing with slope 19 - 6 > 0.
    check("[B] u+33 <= (19/6)(u+24) for every u >= 3 "
          "(linear: 6 <= 19 and exact at u = 3)",
          6 * (3 + 33) <= 19 * (3 + 24) and 6 <= 19)
    # 9(u+lnL) - (u+24) = 8u + 9 lnL - 24 is increasing in u (slope 8 >= 0)
    # and in ln L (slope 9 >= 0); its corner u = 3, ln L = 2 is 18 >= 0.
    check("[B] u+24 <= 9(u+ln L) for u >= 3 and ln L >= 2 "
          "(linear: exact at the corner u = 3, ln L = 2)",
          3 + 24 <= 9 * (3 + 2) and 8 >= 0 and 9 >= 0)
    check("[B] 30000*9 = 270000 <= 10^8 (scale to N*)",
          30000 * 9 <= 10 ** 8)
    check("[B] 3*10^11/L <= 10^18 * 5*10^-8 * L for L >= 16",
          3 * 10 ** 11 <= 10 ** 18 * Fraction(5, 10 ** 8) * 16 * 16)
    check("[B] 16*4*4^16 <= 3*10^11 (inversion work at the gate)",
          16 * 4 * 4 ** 16 <= 3 * 10 ** 11,
          f"16*4*4^16 = {16 * 4 * 4 ** 16}")
    check("[B] 4^16 <= 3*10^11 (dense table inside the gate's nL)",
          4 ** 16 <= 3 * 10 ** 11)
    check("[B] 56^16 * 3*10^11 < 2^132 (at most 4 words at the gate)",
          56 ** 16 * 3 * 10 ** 11 < 2 ** 132)
    check("[B] alpha^16 < 59/25", a16 < Fraction(59, 25),
          f"alpha^16 = {a16}")


# ---------------------------------------------------------------------------
# [C]/[D]/[G] exact word predicates
# ---------------------------------------------------------------------------
def primitive(t):
    L = len(t)
    for p in range(1, L):
        if L % p == 0 and all(t[i] == t[i % p] for i in range(L)):
            return False
    return True


def windows(t, k):
    L = len(t)
    return [tuple(t[(i + j) % L] for j in range(k)) for i in range(L)]


def counts(t, k):
    return Counter(windows(t, k))


def forced(Dk, Dk1):
    succ = defaultdict(set)
    for e in Dk1:
        succ[e[:-1]].add(e[-1])
    return all(len(succ[e]) == 1 for e in Dk)


def forced_single_cycle(Dk, Dk1, L):
    if len(Dk) != L:
        return False
    succ = defaultdict(set)
    for e in Dk1:
        succ[e[:-1]].add(e[-1])
    if any(len(succ[e]) != 1 for e in Dk):
        return False
    nxt = {e: e[1:] + (next(iter(succ[e])),) for e in Dk}
    start = next(iter(Dk))
    seen = set()
    e = start
    for _ in range(L):
        if e in seen or e not in nxt:
            return False
        seen.add(e)
        e = nxt[e]
    return e == start and len(seen) == L


def r1mult(D9):
    out = defaultdict(int)
    for e, c in D9.items():
        if len(set(e)) == 1:              # loop edge
            continue
        out[e[:-1]] += c
    return all(v <= 1 for v in out.values())


def classify(t):
    """Return (kstar_label, level15, h_inv, h15, r1) for primitive t (L >= 14)."""
    L = len(t)
    D = {k: counts(t, k) for k in range(9, 17)}
    dist = {k: len(D[k]) == L for k in D}
    kstar = 16
    for k in range(9, 16):
        if dist[k]:
            kstar = k
            break
    h_inv = forced(D[14], D[15]) and forced_single_cycle(D[14], D[15], L)
    h15 = forced_single_cycle(D[15], D[16], L)
    return kstar, dist[15], h_inv, h15, r1mult(D[9])


def census(maxL=17):
    print("\n[C/D] exhaustive binary census of primitive words, L = 14..%d" % maxL)
    print("  L  prim  k<=13  k=14  k=15  k>=16  lvl15  lvl15-Hinv  HInv  R1  HInv&R1")
    ok = {"ident": True, "h15": True, "k14": True, "t16": True}
    for L in range(14, maxL + 1):
        c = [0] * 10
        for t in product((0, 1), repeat=L):
            if not primitive(t):
                continue
            k, lvl, hi, h15, r1 = classify(t)
            c[0] += 1
            if k <= 13:
                c[1] += 1
            elif k == 14:
                c[2] += 1
            elif k == 15:
                c[3] += 1
            else:
                c[4] += 1
            if lvl:
                c[5] += 1
                if not hi:
                    c[6] += 1
            if hi:
                c[7] += 1
            if r1:
                c[8] += 1
            if hi and r1:
                c[9] += 1
            d14 = k <= 14
            if hi != d14:
                ok["ident"] = False
            if lvl and not h15:
                ok["h15"] = False
            if (hi and k >= 14) != (k == 14):
                ok["k14"] = False
            if k >= 16 and (hi or lvl):
                ok["t16"] = False
        print("  %2d %5d %6d %6d %6d %6d %6d %10d %5d %4d %7d"
              % tuple([L] + c))
        if L == 16:
            check("[D] L = 16: level-15 but not HInv = 128 (the audit count)",
                  c[6] == 128, f"got {c[6]}")
    check("[C] HInv == WindowsDistinct(14) on every primitive binary word "
          "L = 14..17", ok["ident"])
    check("[C] HInv cap {k* >= 14} == {k* = 14} on the census", ok["k14"])
    check("[D] every level-15 word has a forced single 16-successor cycle",
          ok["h15"])
    check("[D] {k* >= 16} is disjoint from HInv and from the level-15 class",
          ok["t16"])


# ---------------------------------------------------------------------------
# [E] set algebra for the slice cover
# ---------------------------------------------------------------------------
def part_E():
    bad = 0
    overlap = 0
    for V, ACAG, NP1, ADAG, SUPER, R1, H15, R16 in product((False, True), repeat=8):
        if H15 and R16:          # k* <= 15 and k* >= 16 are disjoint
            continue
        if not (H15 or R16):     # every k* is <= 15 or >= 16
            continue
        RES = not (V or ACAG or NP1 or SUPER or ADAG)
        VC = V or ACAG or ADAG or R1 or H15
        rem = not VC
        # the repaired remainder: the SUPERLIN piece carries NP1-home^c
        p1 = R16 and RES and not R1
        p2 = R16 and NP1 and not (V or ACAG or ADAG or R1)
        p3 = R16 and SUPER and not NP1 and not (V or ACAG or ADAG or R1)
        rhs = p1 or p2 or p3
        if rem != rhs:
            bad += 1
        if sum((p1, p2, p3)) > 1:
            overlap += 1
        # the old three-piece identity of the decoder note, Section 6.2
        COVER = V or ACAG or NP1
        RES2 = not (COVER or SUPER or ADAG)
        VC_old = V or ACAG or ADAG or R1
        rem_old = not VC_old
        rhs_old = ((RES2 and not R1)
                   or ((SUPER and not COVER) and not (ADAG or R1))
                   or (NP1 and not VC_old))
        if rem_old != rhs_old:
            bad += 1
    check("[E] H_10 \\ VC' = T_16 u (NP1-home remainder) u "
          "(SUPERLIN remainder with NP1-home^c), and the old three-piece "
          "identity, on every admissible boolean assignment",
          bad == 0)
    check("[E] the three remainder pieces are pairwise disjoint after the "
          "repair", overlap == 0)


# ---------------------------------------------------------------------------
# [F] selector arithmetic
# ---------------------------------------------------------------------------
def part_F():
    k, s = 5, 3
    check("[F] s = ceil(log2(k+1)) for k = 5", 2 ** (s - 1) < k + 1 <= 2 ** s)
    check("[F] 2^s >= k+1 for k = 5, s = 3", 2 ** s >= k + 1)
    check("[F] 5^ceil(s/2) = 25", 5 ** ((s + 1) // 2) == 25)
    # the five branches {V, ACAG, ANCHOR, out12, out_inv16}: (c_q, C_0,q)
    branches = [("V", 24 * 10 ** 11, 24 * 10 ** 11),
                ("ACAG", 24 * 10 ** 11, 24 * 10 ** 11),
                ("ANCHOR", 3 * 10 ** 12, 3 * 10 ** 13),
                ("out12", 3 * 10 ** 12, 3 * 10 ** 12),
                ("out_inv16", 10 ** 18, 10 ** 18)]
    max_c = max(c for _, c, _ in branches)
    max_C = max(C for _, _, C in branches)
    check("[F] max_q c_q = max_q C_0,q = 10^18 over the five branches",
          max_c == 10 ** 18 and max_C == 10 ** 18,
          f"max c_q = {max_c}, max C_0,q = {max_C}")
    check("[F] completed selector constant "
          "5^ceil(s/2) max(max c_q, max C_0,q) = 2.5*10^19",
          5 ** ((s + 1) // 2) * max(max_c, max_C) == 25 * 10 ** 18)
    check("[F] the earlier formula 5^ceil(s/2) max C_0,q gives the same "
          "number on this table",
          5 ** ((s + 1) // 2) * max_C == 25 * 10 ** 18)
    # a hypothetical table with c_q > C_0,q shows the earlier formula is
    # incomplete in general
    hyp = [(2, 1)]
    check("[F] the earlier formula is incomplete in general (it misses c_q)",
          5 ** ((s + 1) // 2) * max(C for _, C in hyp)
          < 5 ** ((s + 1) // 2) * max(max(c for c, _ in hyp),
                                     max(C for _, C in hyp)))
    check("[F] (k+1) 2^-(t+3) <= 2^-t for t >= 3 (exact: 6 <= 8)",
          Fraction(k + 1, 2 ** 3) <= 1)


# ---------------------------------------------------------------------------
# [G] the length-54 witness
# ---------------------------------------------------------------------------
def part_G():
    S = tuple("AGCCCTCTAAGAGTTGGTGCGAAGAGTTGGTGTAAGAGTTGGTGCTGCCCGTTC")
    L = len(S)
    D = {k: counts(S, k) for k in range(9, 17)}
    dist14 = len(D[14]) == L
    dist13 = len(D[13]) == L
    hi = forced(D[14], D[15]) and forced_single_cycle(D[14], D[15], L)
    check("[G] length-54 witness: primitive", primitive(S), f"L = {L}")
    check("[G] length-54 witness: k* = 14 (13-windows repeat, 14 distinct)",
          (not dist13) and dist14)
    check("[G] length-54 witness: in HInv", hi)
    check("[G] length-54 witness: R1mult fails", not r1mult(D[9]))
    D9 = D[9]
    unique = [e for e, c in D9.items() if c == 1]
    check("[G] length-54 witness: exactly 41 unique 9-mers",
          len(unique) == 41, f"{len(unique)}")
    worst = Fraction(0)
    for a in unique:
        W = sum((Fraction(1, 60 ** sum(x != y for x, y in zip(w, a)))
                 for w in windows(S, 9) if w != a), Fraction(0))
        worst = max(worst, W)
    check("[G] length-54 witness: every unique 9-mer has W <= 1/20 "
          "(so it satisfies the defining property of A_dag)",
          worst <= Fraction(1, 20), f"max W = {worst}")


# ---------------------------------------------------------------------------
# [I] tag registry (read from the merged notes)
# ---------------------------------------------------------------------------
def part_I():
    registry = {
        0: "STRUCT", 1: "R1", 2: "R2-A", 3: "R2-B", 4: "R2-C",
        5: "R2-D", 6: "NP", 7: "ACAG", 8: "EULER", 9: "ALIGN",
        10: "SHORT", 11: "ANCHOR", 12: "out12", 13: "out13", 14: "out14",
        16: "out16", 17: "out_inv", 18: "out_eu", 19: "out_inv16",
    }
    check("[I] the ten shared tags 0-9 are distinct",
          len({registry[t] for t in range(10)}) == 10)
    check("[I] tag 18 is registered to the euler branch out_eu, so "
          "out_inv16 cannot use tag 18", registry[18] == "out_eu")
    check("[I] tag 19 is registered to out_inv16 (the audit repair)",
          registry[19] == "out_inv16")
    ext = [t for t in registry if t >= 10]
    check("[I] no extension tag is repeated",
          len({registry[t] for t in ext}) == len(ext))
    check("[I] tag 15 is free", 15 not in registry)


def dump_labels(L):
    """Print one line per primitive binary word of length L with its labels."""
    for t in product((0, 1), repeat=L):
        if not primitive(t):
            continue
        k, lvl, hi, h15, r1 = classify(t)
        branch = ("out16" if k <= 13 else "out_inv" if k == 14
                  else "out_inv16" if k == 15 else "T16-or-other")
        print("".join(str(x) for x in t), f"k*={k}",
              "lvl15" if lvl else "-", "HInv" if hi else "-",
              "R1" if r1 else "-", branch)


if __name__ == "__main__":
    import sys
    if len(sys.argv) == 3 and sys.argv[1] == "--labels":
        try:
            dump_labels(int(sys.argv[2]))
        except BrokenPipeError:
            import os
            os._exit(0)
        raise SystemExit(0)
    part_A()
    part_B()
    census()
    part_E()
    part_F()
    part_G()
    part_I()
    print()
    if FAIL:
        print("FAILED:", FAIL)
        raise SystemExit(1)
    print("all checks passed")
