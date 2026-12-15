#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-next-506.md (gap-map leaf O4, eps = 1/20).

Written from the definitions in the merged notes; shares no code with the
author's verify_506_x10_o4_next.py.  Standard library and fractions.Fraction
only; exact integer/rational arithmetic; no randomness; no floating point in
any decision (float() is used only in printed diagnostics).

Blocks:
  [A] constants: variance algebra at the lag-2000 boundary, Bernstein
      coefficients, affine gate comparisons, union counts, power comparisons,
      exact pair-scan and overhead arithmetic;
  [B] literal members Snext (L = 4000) and S4G (L = 2000): exact
      multiplicities, primitivity, repeated-window orders, A^15/A^16 counts,
      exact W(a) minima, fold defects, D_16 mates and distinct classes,
      WIDE2/H2000/H4G containment and WIDE exclusion, present sets;
  [C] the whole PAIRW2 decision rule on scaled analogues: completeness on
      every class word and exhaustive soundness over all A*/B*/BG* words;
  [D] the fixed-lag obstruction: the D = 2000 instance (gaps 2001, 1, 2000)
      and parametric instances, present sets, and U membership;
  [E] note-text, repair and gap-map status checks.
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
fails = []
nchecks = 0


def chk(cond, msg):
    global nchecks
    nchecks += 1
    if cond:
        print("[ok] " + msg)
    else:
        fails.append(msg)
        print("[FAIL] " + msg)


# ---------------------------------------------------------------- utilities
def cyc_windows(w, k):
    """The L cyclic windows of length k, in position order."""
    L = len(w)
    assert 1 <= k <= L
    ww = w + w
    return [ww[i:i + k] for i in range(L)]


def minimal_period(w):
    L = len(w)
    for p in range(1, L + 1):
        if L % p == 0 and all(w[i] == w[i % p] for i in range(L)):
            return p
    return L


def rotate_to(w, ch):
    i = w.index(ch)
    return w[i:] + w[:i]


def marker_distances(w, letters="CGT"):
    """dict (a,c) -> set of directed nonzero distances, over the markers."""
    pos = defaultdict(list)
    for i, ch in enumerate(w):
        if ch in letters:
            pos[ch].append(i)
    L = len(w)
    out = {}
    for a in letters:
        for c in letters:
            out[(a, c)] = {(q - p) % L for p in pos[a] for q in pos[c]
                           if (q - p) % L != 0}
    return out


def present(dist, a, c, lo, hi):
    return {d for d in dist[(a, c)] if lo <= d <= hi}


def marker_gaps(w):
    """Cyclic gaps between consecutive non-A markers, and the marker order."""
    pos = [i for i, x in enumerate(w) if x != "A"]
    L = len(w)
    order = "".join(w[i] for i in pos)
    return [((pos[(j + 1) % len(pos)] - pos[j]) % L) for j in range(len(pos))], order


def word(L, marks):
    a = ["A"] * L
    for p, ch in marks.items():
        a[p] = ch
    return "".join(a)


def fold_defects(w):
    """(p, least Hamming distance to a p-periodic word) for p | L, 2p <= L."""
    L = len(w)
    out = []
    for p in range(1, L + 1):
        if L % p or 2 * p > L:
            continue
        q = L // p
        total = 0
        for r in range(p):
            cnt = Counter(w[r + j * p] for j in range(q))
            total += q - max(cnt.values())
        out.append((p, total))
    return out


def out_mult(w, prefix):
    """Non-loop out-edge multiplicity of the G9 vertex `prefix`."""
    k = len(prefix)
    nxt = Counter()
    for win in cyc_windows(w, k + 1):
        if win[:k] == prefix:
            nxt[win[k]] += 1
    return sum(v for ch, v in nxt.items() if ch != prefix[0])


def false_match_weight(w):
    """Exact min over unique 9-mers of W(a), and the count of unique 9-mers."""
    w9 = cyc_windows(w, 9)
    cnt = Counter(w9)
    uniq = [a for a, m in cnt.items() if m == 1]
    pow60 = [Fraction(1, 60 ** d) for d in range(10)]
    best = None
    for a in uniq:
        tot = Fraction(0)
        for x in w9:
            if x == a:
                continue
            d = sum(1 for p, q in zip(x, a) if p != q)
            tot += pow60[d]
        if best is None or tot < best:
            best = tot
    return best, len(uniq)


def in_HTCG(w, D):
    L = len(w)
    if Counter(w) != Counter({"A": L - 3, "C": 1, "G": 1, "T": 1}):
        return False
    pos = {ch: w.index(ch) for ch in "TCG"}
    a1 = (pos["C"] - pos["T"]) % L
    a2 = (pos["G"] - pos["C"]) % L
    return 1 <= a1 <= D and 1 <= a2 <= D and a1 + a2 < L


def in_HTGC(w, D):
    L = len(w)
    if Counter(w) != Counter({"A": L - 3, "C": 1, "G": 1, "T": 1}):
        return False
    pos = {ch: w.index(ch) for ch in "TCG"}
    r1 = (pos["G"] - pos["T"]) % L
    r2 = (pos["C"] - pos["G"]) % L
    return 1 <= r1 <= D and 1 <= r2 <= D and r1 + r2 < L


def marker_cycle_from_T(w):
    L = len(w)
    marks = [(i, ch) for i, ch in enumerate(w) if ch != "A"]
    start = [j for j, (_, ch) in enumerate(marks) if ch == "T"][0]
    marks = marks[start:] + marks[:start]
    gaps = [((marks[(j + 1) % len(marks)][0] - marks[j][0]) % L)
            for j in range(len(marks))]
    return "".join(ch for _, ch in marks), gaps


def in_H4(w):
    L = len(w)
    if Counter(w) != Counter({"A": L - 4, "C": 2, "G": 1, "T": 1}):
        return False
    order, g = marker_cycle_from_T(w)
    return order == "TCGC" and all(151 <= x <= 300 for x in g[:3])


def in_H4G(w):
    L = len(w)
    if Counter(w) != Counter({"A": L - 4, "C": 1, "G": 2, "T": 1}):
        return False
    order, g = marker_cycle_from_T(w)
    return order == "TGCG" and all(151 <= x <= 300 for x in g[:3])


def var_two_component(L, d):
    return Fraction(3, 4 * (L - d)) + Fraction(1, 4) * Fraction(d, L - d) ** 2


# ================================================================== [A]
print("== [A] constants ==")
# Variance at the boundary d = 2000, L = 4000 (d = L/2 exactly).
vb = var_two_component(4000, 2000)
chk(vb == Fraction(2003, 8000), "[A] boundary d=2000,L=4000 two-component bound = %s" % vb)
chk(vb <= Fraction(1002, 4000), "[A] boundary bound <= 1002/4000")
for L in (4000, 4001, 4096, 8192):
    mx = max(var_two_component(L, d) for d in range(1, 2001))
    chk(mx <= Fraction(1002, L), "[A] L=%d: max_{d<=2000} bound %s <= 1002/L" % (L, mx))
for L in (2000, 2001, 3000, 3999):
    mx = max(var_two_component(L, d) for d in range(1, 1001))
    chk(mx <= Fraction(502, L), "[A] L=%d: max_{d<=1000} bound %s <= 502/L" % (L, mx))

cP = Fraction(98, 225)
kap1002 = cP ** 2 / (2 * (Fraction(1002) + cP / 3))
kap502 = cP ** 2 / (2 * (Fraction(502) + cP / 3))
cL = Fraction(7, 15)
kapL = cL ** 2 / (2 * (Fraction(1, 4) + cL / 3))
chk(kap1002 == Fraction(2401, 25366800), "[A] pair coefficient at s=1002 = %s" % kap1002)
chk(kap502 == Fraction(2401, 12710550), "[A] pair coefficient at s=502 = %s" % kap502)
chk(kapL == Fraction(98, 365), "[A] letter coefficient = %s" % kapL)
G2 = 100000
for name, coef in (("letters", kapL), ("pairs-1002", kap1002), ("pairs-502", kap502)):
    chk(G2 * coef * 5 >= Fraction(7, 10) * 18 and G2 * coef >= Fraction(7, 10),
        "[A] gate 10^5 affine comparison at v=3 and slope for %s" % name)
chk(9504 < 2 ** 14, "[A] 9504 statistics < 2^14")
chk(5504 < 2 ** 13, "[A] 5504 statistics < 2^13")
chk(25 * 10 ** 13 <= 2 ** 205, "[A] 25*10^13 <= 2^205")
chk(125 * 2 ** 205 <= 2 ** 4148, "[A] 125*2^205 <= 2^4148")
chk(125 * 2 ** 210 <= 2 ** 4148, "[A] 125*2^210 <= 2^4148")
chk(125 * 10 ** 18 <= 2 ** 4148, "[A] 125*10^18 <= 2^4148")
chk(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "[A] 3*2^29*10^8 <= 10^18")
chk(2 ** 29 >= G2, "[A] 2^29 >= 10^5")
chk(2 ** 10 < 2000, "[A] 2^10 < 2000")

def scan_sum(L, dmax):
    return 9 * sum(L - d for d in range(1, 301)) + 4 * sum(L - d for d in range(301, dmax + 1))

for L in (4000, 4001, 4096, 100000):
    chk(2 * scan_sum(L, 2000) <= 19000 * L, "[A] L=%d: pair scans <= 19000 L" % L)
for L in (2000, 2001, 3000, 3999):
    chk(2 * scan_sum(L, 1000) <= 11000 * L, "[A] L=%d: pair scans <= 11000 L" % L)
chk(9500 + (4000 + 4000 + 2700 + 2700) + 12 <= 6 * 4000,
    "[A] PAIRW2 overhead at L>=4000: 22912 <= 6 nL for nL >= 4000")
chk(4 + 19000 + 6 + 1 <= 20000, "[A] PAIRW2 total 19011 <= 20000 nL at L>=4000")
# At 2000 <= L < 4000 the stage is PAIRW plus the BG type: fixed ops 14916.
chk(5504 + (2000 + 2000 + 2700 + 2700) + 12 == 14916,
    "[A] PAIRW2 fixed ops at L<4000 = 14916 (7 nL alone is insufficient at nL=2000)")
chk(4 + 11000 + 1 <= 20000 and 14916 <= 8000 * 2000,
    "[A] L<4000 total still <= 20000 nL (14916 absorbed by the slack)")

# ================================================================== [B]
print("== [B] literal members ==")
Snext = word(4000, {0: "T", 1500: "C", 3000: "G"})
Snext_mate = word(4000, {0: "T", 1500: "C", 3200: "G"})
S4G = word(2000, {0: "T", 200: "G", 400: "C", 600: "G"})
S4G_mate = word(2000, {0: "T", 200: "G", 400: "C", 700: "G"})


def member(name, s, mate, mult, a15, a16, np1min):
    L = len(s)
    chk(Counter(s) == Counter(mult), "[B] %s: multiplicities %s" % (name, dict(Counter(s))))
    chk(minimal_period(s) == L, "[B] %s: primitive (minimal period L)" % name)
    chk(Counter(s)["T"] == 1, "[B] %s: unique T (SING)" % name)
    cw = {k: Counter(cyc_windows(s, k)) for k in range(9, 17)}
    chk(cw[15]["A" * 15] == a15, "[B] %s: A^15 occurs %d times" % (name, cw[15]["A" * 15]))
    chk(cw[16]["A" * 16] == a16, "[B] %s: A^16 occurs %d times" % (name, cw[16]["A" * 16]))
    rep = all(cw[k].most_common(1)[0][1] >= 2 for k in (9, 10, 11, 12, 13, 14, 15))
    chk(rep, "[B] %s: a repeated k-window for every k = 9..15, hence k* >= 16" % name)
    chk(out_mult(s, "A" * 8) > 1, "[B] %s: A^8 non-loop out-multiplicity %d > 1 (not H_R1)"
        % (name, out_mult(s, "A" * 8)))
    chk("T" in s, "[B] %s: contains T (not H_ACAG^bal)" % name)
    minW, nuniq = false_match_weight(s)
    chk(minW > Fraction(1, 20), "[B] %s: min W over %d unique 9-mers = %s > 1/20 (not A_dag)"
        % (name, nuniq, minW))
    fd = fold_defects(s)
    chk(min(t for _, t in fd) == np1min and min(t for _, t in fd) >= 2,
        "[B] %s: min fold defect %d at every p | L, 2p <= L (not NP1-home)"
        % (name, min(t for _, t in fd)))
    chk(Counter(cyc_windows(s, 16)) == Counter(cyc_windows(mate, 16)),
        "[B] %s: D_16 equals the mate's D_16" % name)
    chk(rotate_to(s, "T") != rotate_to(mate, "T"),
        "[B] %s: mate is a distinct rotation class (Phi_16 >= 2, not E_16)" % name)
    chk(minimal_period(mate) == L, "[B] %s: mate primitive" % name)


member("Snext(L=4000)", Snext, Snext_mate,
       {"A": 3997, "C": 1, "G": 1, "T": 1}, 3955, 3952, 3)
member("S4G(L=2000)", S4G, S4G_mate,
       {"A": 1996, "C": 1, "G": 2, "T": 1}, 1940, 1936, 4)

# WIDE2 containment and WIDE exclusion.
chk(in_HTCG(Snext, 2000), "[B] Snext in H2000^TCG")
chk(not in_HTCG(Snext, 1000) and not in_HTGC(Snext, 1000) and not in_H4(Snext),
    "[B] Snext not in WIDE (H1000^TCG u H1000^TGC u H4)")
chk(in_H4G(S4G), "[B] S4G in H4G_151,300")
chk(not in_HTCG(S4G, 1000) and not in_HTGC(S4G, 1000) and not in_H4(S4G),
    "[B] S4G not in WIDE")
chk(in_HTCG(Snext, 1000) is False and in_HTCG(word(4000, {0: "T", 500: "C", 900: "G"}), 1000),
    "[B] WIDE subset WIDE2: H1000^TCG words remain H2000^TCG")

# Present sets of the two members.
dist = marker_distances(Snext)
chk(present(dist, "T", "C", 1, 2000) == {1500}
    and present(dist, "C", "G", 1, 2000) == {1500},
    "[B] Snext: (T,C) = (C,G) = {1500} over [1,2000]")
chk(present(dist, "T", "G", 1, 2000) == set()
    and present(dist, "G", "C", 1, 2000) == set(),
    "[B] Snext: (T,G) and (G,C) empty over [1,2000] (type R excluded)")

dist = marker_distances(S4G)
chk(present(dist, "T", "G", 1, 300) == {200}
    and present(dist, "G", "C", 1, 300) == {200}
    and present(dist, "C", "G", 1, 300) == {200},
    "[B] S4G: (T,G) = (G,C) = (C,G) = {200} over [1,300]")
chk(all(present(dist, a, c, 1, 300) == set()
        for a, c in (("T", "C"), ("C", "T"), ("G", "T"), ("C", "C"), ("G", "G"), ("T", "T"))),
    "[B] S4G: the other six pairs are empty over [1,300]")

# ================================================================== [C]
print("== [C] scaled decision logic ==")


def decision(w, DA, DB, gmin):
    """PAIRW2 steps 3-5 on the good event: present iff N_d >= 1."""
    L = len(w)
    dist = marker_distances(w)
    out = {}

    def one(a, c, lo, hi):
        s = present(dist, a, c, lo, hi)
        return next(iter(s)) if len(s) == 1 else None

    m = Counter(w)
    if m == Counter({"A": L - 3, "C": 1, "G": 1, "T": 1}):
        a1 = one("T", "C", 1, DA)
        a2 = one("C", "G", 1, DA)
        if a1 is not None and a2 is not None and a1 + a2 < L:
            out["A"] = word(L, {0: "T", a1: "C", a1 + a2: "G"})
        r1 = one("T", "G", 1, DA)
        r2 = one("G", "C", 1, DA)
        if r1 is not None and r2 is not None and r1 + r2 < L:
            out["R"] = word(L, {0: "T", r1: "G", r1 + r2: "C"})
    if m == Counter({"A": L - 4, "C": 2, "G": 1, "T": 1}):
        e1 = one("T", "C", gmin, DB)
        e2 = one("C", "G", gmin, DB)
        e3 = one("G", "C", gmin, DB)
        others = all(present(dist, a, c, 1, DB) == set()
                     for a, c in (("T", "G"), ("T", "T"), ("C", "T"),
                                  ("C", "C"), ("G", "T"), ("G", "G")))
        if None not in (e1, e2, e3) and others and e1 + e2 + e3 < L:
            out["B"] = word(L, {0: "T", e1: "C", e1 + e2: "G", e1 + e2 + e3: "C"})
    if m == Counter({"A": L - 4, "C": 1, "G": 2, "T": 1}):
        e1 = one("T", "G", gmin, DB)
        e2 = one("G", "C", gmin, DB)
        e3 = one("C", "G", gmin, DB)
        others = all(present(dist, a, c, 1, DB) == set()
                     for a, c in (("T", "C"), ("T", "T"), ("C", "T"),
                                  ("C", "C"), ("G", "T"), ("G", "G")))
        if None not in (e1, e2, e3) and others and e1 + e2 + e3 < L:
            out["BG"] = word(L, {0: "T", e1: "G", e1 + e2: "C", e1 + e2 + e3: "G"})
    return out


Lc, DAc, DBc, gmc = 96, 30, 10, 6
bad = 0
tot = 0
for a1 in range(1, DAc + 1):
    for a2 in range(1, DAc + 1):
        if a1 + a2 >= Lc:
            continue
        s = word(Lc, {0: "T", a1: "C", a1 + a2: "G"})
        tot += 1
        cc = decision(s, DAc, DBc, gmc)
        if list(cc) != ["A"] or cc["A"] != s:
            bad += 1
        s = word(Lc, {0: "T", a1: "G", a1 + a2: "C"})
        tot += 1
        cc = decision(s, DAc, DBc, gmc)
        if list(cc) != ["R"] or cc["R"] != s:
            bad += 1
for e1, e2, e3 in product(range(gmc, DBc + 1), repeat=3):
    s = word(Lc, {0: "T", e1: "C", e1 + e2: "G", e1 + e2 + e3: "C"})
    tot += 1
    cc = decision(s, DAc, DBc, gmc)
    if list(cc) != ["B"] or cc["B"] != s:
        bad += 1
    s = word(Lc, {0: "T", e1: "G", e1 + e2: "C", e1 + e2 + e3: "G"})
    tot += 1
    cc = decision(s, DAc, DBc, gmc)
    if list(cc) != ["BG"] or cc["BG"] != s:
        bad += 1
chk(bad == 0, "[C] scaled completeness: %d class words, %d failures" % (tot, bad))

Le, DAe, DBe, gme = 17, 6, 5, 3
bad = 0
tot = 0
defined = Counter()
for tp, cp, gp in permutations(range(Le), 3):
    s = word(Le, {tp: "T", cp: "C", gp: "G"})
    tot += 1
    cc = decision(s, DAe, DBe, gme)
    for t, g in cc.items():
        defined[t] += 1
        if g != rotate_to(s, "T"):
            bad += 1
for cpair in combinations(range(Le), 2):
    rest = [i for i in range(Le) if i not in cpair]
    for tp in rest:
        for gp in rest:
            if gp == tp:
                continue
            s = word(Le, {tp: "T", gp: "G", cpair[0]: "C", cpair[1]: "C"})
            tot += 1
            cc = decision(s, DAe, DBe, gme)
            for t, g in cc.items():
                defined[t] += 1
                if t != "B" or g != rotate_to(s, "T"):
                    bad += 1
            s = word(Le, {tp: "T", gp: "C", cpair[0]: "G", cpair[1]: "G"})
            tot += 1
            cc = decision(s, DAe, DBe, gme)
            for t, g in cc.items():
                defined[t] += 1
                if t != "BG" or g != rotate_to(s, "T"):
                    bad += 1
chk(bad == 0 and defined["A"] > 0 and defined["B"] > 0 and defined["BG"] > 0,
    "[C] exhaustive scaled soundness: %d words, defined %s, %d wrong"
    % (tot, dict(defined), bad))

# The literal members through the whole good-event rule at their real lengths.
cc = decision(Snext, 2000, 300, 151)
chk(list(cc) == ["A"] and cc["A"] == rotate_to(Snext, "T"),
    "[C] Snext at L=4000: exactly one type-A candidate = its T-at-0 rotation")
cc = decision(S4G, 1000, 300, 151)
chk(list(cc) == ["BG"] and cc["BG"] == rotate_to(S4G, "T"),
    "[C] S4G at L=2000: exactly one type-BG candidate = its T-at-0 rotation")

# ================================================================== [D]
print("== [D] fixed-lag obstruction ==")
D = 2000
L = 4002
Sobs = word(L, {0: "T", D + 1: "C", D + 2: "G"})
gaps, order = marker_gaps(Sobs)
chk(gaps == [D + 1, 1, L - D - 2] == [2001, 1, 2000] and order == "TCG",
    "[D] D=2000, L=4002 gaps from T = %s = (2001, 1, 2000), sum %d" % (gaps, sum(gaps)))
chk(sum(gaps) == L, "[D] gaps sum to L (the note's 1999 would sum to 4001)")
dist = marker_distances(Sobs)
chk(present(dist, "T", "C", 1, D) == set() and present(dist, "T", "G", 1, D) == set(),
    "[D] (T,C) and (T,G) present sets empty over [1,2000]")
chk(present(dist, "C", "G", 1, D) == {1}, "[D] (C,G) present set {1}")
chk(Counter(Sobs) == Counter({"A": 3999, "C": 1, "G": 1, "T": 1}),
    "[D] obstruction word has A* multiplicities")
chk(minimal_period(Sobs) == L, "[D] obstruction word primitive")
chk(all(v >= 2 for _, v in fold_defects(Sobs)), "[D] obstruction word not NP1-home")
chk(out_mult(Sobs, "A" * 8) > 1, "[D] obstruction word fails H_R1")
chk("T" in Sobs, "[D] obstruction word contains T (not H_ACAG^bal)")
mw, _ = false_match_weight(Sobs)
chk(mw > Fraction(1, 20), "[D] obstruction word not A_dag (min W = %s > 1/20)" % mw)
chk(all(Counter(cyc_windows(Sobs, k)).most_common(1)[0][1] >= 2 for k in (9, 15)),
    "[D] obstruction word k* >= 16 (repeated 9- and 15-windows)")
for Dp in (300, 301, 500, 1000, 2000):
    Lp = max(2000, 2 * Dp) + 2
    sp = word(Lp, {0: "T", Dp + 1: "C", Dp + 2: "G"})
    dp = marker_distances(sp)
    chk(present(dp, "T", "C", 1, Dp) == set() and present(dp, "T", "G", 1, Dp) == set(),
        "[D] D=%d, L=%d: (T,C), (T,G) present sets empty" % (Dp, Lp))

# ================================================================== [E]
print("== [E] note and gap map ==")
note_p = HERE / "x10-o4-next-506.md"
gap_p = HERE / "m2-gap-map-506.md"
review_p = HERE / "x10-o4-next-review-506.md"
note = note_p.read_text(encoding="utf-8")
for tok in ("PAIRW2", "PAIRWG2", "WIDE2", "H2000", "tag `15`", "2^4149",
            "O4 stays **OPEN**", "unaudited", "## Ledger"):
    chk(tok in note, "[E] note contains %r" % tok)
def norm(t):
    return " ".join(t.split())


chk("(2001, 1, 2000)" in note and "(2001, 1, 1999)" not in note,
    "[E] note repair R1 applied: obstruction gaps are (2001, 1, 2000)")
chk("plus the `BG` type" in note,
    "[E] note repair R2 applied: the L < 4000 stage includes the BG type")
chk("U_aud''' u WIDE2" in note, "[E] note keeps the union form U_aud''' u WIDE2")
gtxt = gap_p.read_text(encoding="utf-8")
o4 = gtxt[gtxt.index("### O4."):gtxt.index("### O5.")]
chk("x10-o4-next-506.md" in o4, "[E] O4 entry cites x10-o4-next-506.md")
chk("O4 stays **OPEN**" in o4 or "O4 stays OPEN" in o4, "[E] O4 entry retains OPEN")
audit_quote = ("Overall for merge into `optimal-noisy`: **PASS with repairs** "
               "R1-R4 (applied on this review branch); every packet item passes "
               "after the repairs.")
chk("AUDIT-STATUS" in o4 and norm(audit_quote) in norm(o4),
    "[E] O4 entry has this audit's AUDIT-STATUS quote")
chk(review_p.exists() and norm(audit_quote) in norm(review_p.read_text(encoding="utf-8")),
    "[E] review note exists and its section 0 carries the same AUDIT-STATUS")

print("TOTAL: %d checks, FAILURES: %d" % (nchecks, len(fails)))
if fails:
    for f in fails:
        print("FAIL: " + f)
    sys.exit(1)
print("OK")
