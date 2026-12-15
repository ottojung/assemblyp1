#!/usr/bin/env python3
"""Exact verifier for x10-o4-next-506.md (gap-map leaf O4, eps = 1/20).

Standard library only; exact integer/Fraction arithmetic; no randomness;
no floating point in any decision (float() appears only in a few printed
diagnostics, never in a comparison).

Blocks:
 [A] registration/gate constants for the widened stage PAIRW2;
 [B] variance algebra for lags <= 2000 (L >= 4000) and <= 1000 (L >= 2000);
 [C] literal explicit members of the residual at L = 4000 and L = 2000,
     plus scaled exhaustive analogues of the PAIRW2 decision logic;
 [D] the fixed-lag obstruction instance (D = 2000);
 [E] note-text and gap-map status checks.
"""
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
fails = []
nchecks = 0


def chk(cond, msg):
    global nchecks
    nchecks += 1
    if cond:
        print(f"[ok] {msg}")
    else:
        fails.append(msg)
        print(f"[FAIL] {msg}")


# ---------- helpers ----------
def windows(s, k):
    L = len(s)
    s2 = s + s[:k - 1]
    return [s2[i:i + k] for i in range(L)]


def canon(s):
    """Minimal rotation (Booth); exact string comparison only."""
    s2, n = s + s, len(s)
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = s2[i + k], s2[j + k]
        if a == b:
            k += 1
        elif a < b:
            i = i + k + 1
        else:
            j = j + k + 1
        if i == j:
            j += 1
    m = min(i, j)
    return s2[m:m + n]


def word_with(L, marks):
    s = ['A'] * L
    for p, ch in marks.items():
        s[p] = ch
    return ''.join(s)


def positions(s):
    pos = {}
    for i, ch in enumerate(s):
        pos.setdefault(ch, []).append(i)
    return pos


def present_sets(s, pairs, dmax):
    """Exact sets {d in [1,dmax] : N_d(a,c;S) >= 1} from literal positions."""
    L = len(s)
    pos = positions(s)
    out = {}
    for (a, c) in pairs:
        st = set()
        for pa in pos.get(a, []):
            for pc in pos.get(c, []):
                d = (pc - pa) % L
                if 1 <= d <= dmax:
                    st.add(d)
        out[(a, c)] = st
    return out


def rotate_to_T(s):
    i = s.index('T')
    return s[i:] + s[:i]


def make_word(L, marks):
    """marks: list of (pos, ch) with T at 0."""
    return word_with(L, dict(marks))


# ================= [A] constants =================
print("== [A] constants ==")
# Bernstein coefficients (recomputed exactly).
cP = Fraction(98, 225)
kap_old = cP * cP / (2 * (Fraction(502) + cP / 3))
kap_new = cP * cP / (2 * (Fraction(1002) + cP / 3))
chk(kap_old == Fraction(2401, 12710550), f"[A] kappa(502) = {kap_old}")
chk(kap_new == Fraction(2401, 25366800), f"[A] kappa(1002) = {kap_new}")
kap_L = Fraction(98, 365)
G2 = 100000
# Affine comparisons: G2*coef*(v+2) >= (7/10)(v+15) for all v >= 3
# (checked at v = 3 plus positive slope difference).
for nm, coef in (("letters", kap_L), ("pairs-1002", kap_new), ("pairs-502", kap_old)):
    lhs3 = G2 * coef * 5
    rhs3 = Fraction(7, 10) * 18
    chk(lhs3 >= rhs3 and G2 * coef >= Fraction(7, 10),
        f"[A] gate {G2} affine check {nm}: at v=3 {float(lhs3):.3f} >= {float(rhs3)} "
        f"and slope {float(G2 * coef):.3f} >= 0.7")
chk(9504 < 16384, "[A] 9504 statistics < 2^14 (union budget at L >= 4000)")
chk(5504 < 8192, "[A] 5504 statistics < 2^13 (union budget at 2000 <= L < 4000)")
chk(25 * 10**13 <= 2**205, "[A] 25*10^13 <= 2^205 (slice soundness from 2^205)")
chk(125 * 2**205 <= 2**4148, "[A] 125*2^205 <= 2^4148")
chk(125 * 2**210 <= 2**4148, "[A] 125*2^210 <= 2^4148")
chk(125 * 10**18 <= 2**4148, "[A] 125*10^18 <= 2^4148 (completeness affordability)")
chk(3 * 2**29 * 10**8 <= 10**18, "[A] 3*2^29*10^8 <= 10^18 (N_q^G gate comparison)")
chk(2**29 >= G2, "[A] 2^29 >= 10^5 (guard gate dominates PAIRW2 gate)")
chk(2**10 < 2000, "[A] 2^10 < 2000 (ln L > 2 via audited ln 2 > 2/3)")
# Work arithmetic: overhead counters+classifications at L >= 4000.
chk(9500 + (4000 + 4000 + 2700 + 2700) + 12 <= 6 * 4000,
    "[A] PAIRW2 overhead 22912 <= 6 nL for nL >= 4000")
chk(4 + 19000 + 6 + 1 <= 20000, "[A] PAIRW2 total <= 20000 nL (4+19000+6+1)")

# ================= [B] variance algebra =================
print("== [B] variance ==")
for L in (4000, 4001, 4096, 8192):
    mx = max(Fraction(3, 4 * (L - d)) + Fraction(1, 4) * Fraction(d, L - d) ** 2
             for d in range(1, 2001))
    chk(mx <= Fraction(1002, L), f"[B] L={L}: max_d<=2000 two-component bound {float(mx):.6f} <= 1002/L")
for L in (2000, 2001, 3000, 3999):
    mx = max(Fraction(3, 4 * (L - d)) + Fraction(1, 4) * Fraction(d, L - d) ** 2
             for d in range(1, 1001))
    chk(mx <= Fraction(502, L), f"[B] L={L}: max_d<=1000 bound {float(mx):.6f} <= 502/L")
for L in (4000, 4096, 100000):
    s1 = sum(L - d for d in range(1, 301))
    s2 = sum(L - d for d in range(301, 2001))
    chk(2 * (9 * s1 + 4 * s2) <= 19000 * L, f"[B] L={L}: pair-scan sum <= 19000 L")

# ================= [C] literal members + scaled analogues =================
print("== [C] literal members ==")
POW60 = [Fraction(1, 60**d) for d in range(10)]


def member_checks(name, s, mate, expect):
    L = len(s)
    cnt = Counter(s)
    chk(cnt == expect['mult'], f"[C] {name}: multiplicities {dict(cnt)}")
    # primitive: minimal period is L (unique T already forces it; checked exactly)
    minper = next(p for p in range(1, L + 1)
                  if L % p == 0 and all(s[i] == s[i % p] for i in range(L)))
    chk(minper == L, f"[C] {name}: primitive (minimal period L)")
    chk(cnt['T'] == 1, f"[C] {name}: SING via unique T")
    for k in (15, 16):
        cA = Counter(windows(s, k))['A' * k]
        chk(cA == expect[f"a{k}"] and cA >= 2,
            f"[C] {name}: A^{k} occurs exactly {cA} times (expected {expect[f'a{k}']}; >1 gives k* >= 16)")
    # R1mult failure at vertex A^8 (G9).
    outA8 = Counter(w[8] for w in windows(s, 9) if w[:8] == 'A' * 8)
    nonloop = sum(v for ch, v in outA8.items() if ch != 'A')
    chk(nonloop > 1, f"[C] {name}: A^8 non-loop out-multiplicity {nonloop} > 1 (not R1mult, not H_R1/H_V)")
    chk('T' in s, f"[C] {name}: contains T, hence not H_ACAG^bal (letters A,C,G only there)")
    # A_dag failure: every unique 9-mer has W > 1/20 (exact).
    w9 = windows(s, 9)
    c9 = Counter(w9)
    uniq = [a for a, n in c9.items() if n == 1]
    chk(c9['A' * 9] >= 2, f"[C] {name}: A^9 not unique (count {c9['A' * 9]})")
    minW = None
    for a in uniq:
        dc = Counter()
        for w in w9:
            if w == a:
                continue
            dc[sum(1 for x, y in zip(w, a) if x != y)] += 1
        W = sum(n * POW60[d] for d, n in dc.items())
        minW = W if minW is None or W < minW else minW
    chk(minW is not None and minW > Fraction(1, 20),
        f"[C] {name}: min over {len(uniq)} unique 9-mers of W = {float(minW):.4f} > 1/20 (not A_dag)")
    # NP1-home failure: fold defect >= 2 for every divisor p|L with 2p<=L.
    ok_np1 = True
    worst = None
    for p in range(1, L + 1):
        if L % p or 2 * p > L:
            continue
        q = L // p
        tot = 0
        for r in range(p):
            cls = Counter(s[r + j * p] for j in range(q))
            tot += q - max(cls.values())
        worst = tot if worst is None or tot < worst else worst
        ok_np1 = ok_np1 and tot >= expect['np1']
    chk(ok_np1, f"[C] {name}: NP1 fold defect >= {expect['np1']} for all p|L, 2p<=L (min {worst}; not NP1-home)")
    # E16 failure: mate with equal D16, distinct class.
    chk(Counter(windows(s, 16)) == Counter(windows(mate, 16)),
        f"[C] {name}: D16 equals mate's D16")
    chk(canon(s) != canon(mate), f"[C] {name}: distinct rotation class from mate (not E_16)")
    # gaps from T (literal positions)
    pos = positions(s)
    chk(pos['T'] == [0], f"[C] {name}: T at 0; C at {pos['C']}, G at {pos['G']}")


Snext = word_with(4000, {0: 'T', 1500: 'C', 3000: 'G'})
Snext_mate = word_with(4000, {0: 'T', 1500: 'C', 3200: 'G'})
member_checks("Snext(L=4000)", Snext, Snext_mate,
              {'mult': Counter({'A': 3997, 'C': 1, 'G': 1, 'T': 1}),
               'a15': 3955, 'a16': 3952, 'np1': 3})
# Not in WIDE: gaps 1500,1500 exceed 1000; multiplicities exclude H4.
ps = present_sets(Snext, [('T', 'C'), ('C', 'G')], 2000)
chk(ps[('T', 'C')] == {1500} and ps[('C', 'G')] == {1500},
    "[C] Snext: (T,C) present set {1500}, (C,G) present set {1500} over [1,2000]")
chk(1500 > 1000, "[C] Snext: gap 1500 > 1000, hence in H2000^TCG \\ WIDE")

S4G = word_with(2000, {0: 'T', 200: 'G', 400: 'C', 600: 'G'})
S4G_mate = word_with(2000, {0: 'T', 200: 'G', 400: 'C', 700: 'G'})
member_checks("S4G(L=2000)", S4G, S4G_mate,
              {'mult': Counter({'A': 1996, 'C': 1, 'G': 2, 'T': 1}),
               'a15': 1940, 'a16': 1936, 'np1': 4})
ps = present_sets(S4G, [('T', 'G'), ('G', 'C'), ('C', 'G'),
                        ('T', 'C'), ('C', 'T'), ('G', 'T'), ('C', 'C'), ('G', 'G'), ('T', 'T')], 300)
chk(ps[('T', 'G')] == {200} and ps[('G', 'C')] == {200} and ps[('C', 'G')] == {200},
    "[C] S4G: (T,G)={200}, (G,C)={200}, (C,G)={200} over [1,300]")
chk(all(ps[q] == set() for q in [('T', 'C'), ('C', 'T'), ('G', 'T'), ('C', 'C'), ('G', 'G'), ('T', 'T')]),
    "[C] S4G: other six pairs have empty present sets over [1,300] (type-BG pattern)")
chk(Counter(S4G)['C'] == 1 and Counter(S4G)['G'] == 2,
    "[C] S4G: multiplicities (1,2) for (C,G) exclude H4_151,300 (2,1) and both H1000 classes")


# --- scaled analogues of the full PAIRW2 decision logic (evidence only) ---
def scaled_candidates(s, DA, DB, gmin):
    """Present-set form of PAIRW2 steps 3-5 at scaled parameters.

    Returns dict type -> candidate word (T at 0). Letter tests are the
    exact multiplicity equalities (the good-event reduction)."""
    L = len(s)
    cnt = Counter(s)
    out = {}
    all9 = [(a, c) for a in 'CGT' for c in 'CGT']
    pDA = present_sets(s, [('T', 'C'), ('C', 'G'), ('T', 'G'), ('G', 'C')], DA)
    pDB = present_sets(s, all9, DB)
    Astar = {'A': L - 3, 'C': 1, 'G': 1, 'T': 1}
    Bstar = {'A': L - 4, 'C': 2, 'G': 1, 'T': 1}
    BGstar = {'A': L - 4, 'C': 1, 'G': 2, 'T': 1}
    inr = lambda st: len(st) == 1 and gmin <= next(iter(st)) <= DB
    if cnt == Astar:
        if len(pDA[('T', 'C')]) == 1 and len(pDA[('C', 'G')]) == 1:
            a1 = next(iter(pDA[('T', 'C')])); a2 = next(iter(pDA[('C', 'G')]))
            if a1 + a2 < L:
                out['A'] = make_word(L, [(0, 'T'), (a1, 'C'), (a1 + a2, 'G')])
        if len(pDA[('T', 'G')]) == 1 and len(pDA[('G', 'C')]) == 1:
            r1 = next(iter(pDA[('T', 'G')])); r2 = next(iter(pDA[('G', 'C')]))
            if r1 + r2 < L:
                out['R'] = make_word(L, [(0, 'T'), (r1, 'G'), (r1 + r2, 'C')])
    if cnt == Bstar:
        pat = (inr(pDB[('T', 'C')]) and inr(pDB[('C', 'G')]) and inr(pDB[('G', 'C')])
               and all(pDB[q] == set() for q in [('T', 'G'), ('T', 'T'), ('C', 'T'),
                                                  ('C', 'C'), ('G', 'T'), ('G', 'G')]))
        if pat:
            e1 = next(iter(pDB[('T', 'C')])); e2 = next(iter(pDB[('C', 'G')])); e3 = next(iter(pDB[('G', 'C')]))
            if e1 + e2 + e3 < L:
                out['B'] = make_word(L, [(0, 'T'), (e1, 'C'), (e1 + e2, 'G'), (e1 + e2 + e3, 'C')])
    if cnt == BGstar:
        pat = (inr(pDB[('T', 'G')]) and inr(pDB[('G', 'C')]) and inr(pDB[('C', 'G')])
               and all(pDB[q] == set() for q in [('T', 'C'), ('T', 'T'), ('C', 'T'),
                                                  ('C', 'C'), ('G', 'T'), ('G', 'G')]))
        if pat:
            e1 = next(iter(pDB[('T', 'G')])); e2 = next(iter(pDB[('G', 'C')])); e3 = next(iter(pDB[('C', 'G')]))
            if e1 + e2 + e3 < L:
                out['BG'] = make_word(L, [(0, 'T'), (e1, 'G'), (e1 + e2, 'C'), (e1 + e2 + e3, 'G')])
    return out


print("== [C] scaled analogues ==")
# Completeness at L=90, DA=24, DB=9, gmin=5: every class word (up to the
# fixed T-at-0 rotation) yields exactly one candidate, the right type.
Lg, DA, DB, gmin = 90, 24, 9, 5
bad = 0; tot = 0
for a1 in range(1, DA + 1):
    for a2 in range(1, DA + 1):
        if a1 + a2 >= Lg: continue
        s = make_word(Lg, [(0, 'T'), (a1, 'C'), (a1 + a2, 'G')]); tot += 1
        cc = scaled_candidates(s, DA, DB, gmin)
        if list(cc) != ['A'] or cc.get('A') != s: bad += 1
        s = make_word(Lg, [(0, 'T'), (a1, 'G'), (a1 + a2, 'C')]); tot += 1
        cc = scaled_candidates(s, DA, DB, gmin)
        if list(cc) != ['R'] or cc.get('R') != s: bad += 1
for e1 in range(gmin, DB + 1):
    for e2 in range(gmin, DB + 1):
        for e3 in range(gmin, DB + 1):
            s = make_word(Lg, [(0, 'T'), (e1, 'C'), (e1 + e2, 'G'), (e1 + e2 + e3, 'C')]); tot += 1
            cc = scaled_candidates(s, DA, DB, gmin)
            if list(cc) != ['B'] or cc.get('B') != s: bad += 1
            s = make_word(Lg, [(0, 'T'), (e1, 'G'), (e1 + e2, 'C'), (e1 + e2 + e3, 'G')]); tot += 1
            cc = scaled_candidates(s, DA, DB, gmin)
            if list(cc) != ['BG'] or cc.get('BG') != s: bad += 1
chk(bad == 0, f"[C] scaled completeness: {tot} class words, {bad} failures (evidence only)")

# Exhaustive soundness at L=18, DA=6, DB=4, gmin=3 over all A*/B*/BG* words.
Le, DAe, DBe, gmne = 18, 6, 4, 3
bad = 0; tot = 0; defined = Counter()
letters = ['A'] * 0
for marks in permutations(range(Le), 3):
    # (T,C,G) positions, A* multiplicities
    s = word_with(Le, {marks[0]: 'T', marks[1]: 'C', marks[2]: 'G'}); tot += 1
    cc = scaled_candidates(s, DAe, DBe, gmne)
    for t, g in cc.items():
        defined[t] += 1
        if g != rotate_to_T(s): bad += 1
from itertools import combinations
for tc in combinations(range(Le), 2):
    rest = [i for i in range(Le) if i not in tc]
    for tp in rest:
        for gp in rest:
            if gp == tp: continue
            s = word_with(Le, {tp: 'T', gp: 'G', tc[0]: 'C', tc[1]: 'C'}); tot += 1
            cc = scaled_candidates(s, DAe, DBe, gmne)
            for t, g in cc.items():
                defined[t] += 1
                if t != 'B' or g != rotate_to_T(s): bad += 1
            s = word_with(Le, {tp: 'T', gp: 'C', tc[0]: 'G', tc[1]: 'G'}); tot += 1
            cc = scaled_candidates(s, DAe, DBe, gmne)
            for t, g in cc.items():
                defined[t] += 1
                if t != 'BG' or g != rotate_to_T(s): bad += 1
chk(bad == 0, f"[C] scaled exhaustive soundness: {tot} words, defined={dict(defined)}, {bad} wrong (evidence only)")

# ================= [D] fixed-lag obstruction instance =================
print("== [D] obstruction instance ==")
Sobs = word_with(4002, {0: 'T', 2001: 'C', 2002: 'G'})
ps = present_sets(Sobs, [('T', 'C'), ('C', 'G'), ('T', 'G'), ('G', 'C')], 2000)
chk(ps[('T', 'C')] == set() and ps[('T', 'G')] == set(),
    "[D] D=2000 instance (a1=2001,a2=1): (T,C) and (T,G) present sets empty over [1,2000]")
chk(ps[('C', 'G')] == {1}, "[D] D=2000 instance: (C,G) present set is {1}")
chk(Counter(Sobs) == Counter({'A': 3999, 'C': 1, 'G': 1, 'T': 1}),
    "[D] obstruction word has A* multiplicities (LetterA passes on its good event)")

# ================= [E] note text / gap map =================
print("== [E] note/gap-map ==")
note_p = HERE / "x10-o4-next-506.md"
gap_p = HERE / "m2-gap-map-506.md"
if note_p.exists():
    txt = note_p.read_text(encoding="utf-8")
    for tok in ("PAIRW2", "PAIRWG2", "WIDE2", "H2000", "tag `15`", "2^4149",
                "O4 stays **OPEN**", "unaudited", "## Ledger"):
        chk(tok in txt, f"[E] note contains {tok!r}")
else:
    chk(False, "[E] note x10-o4-next-506.md exists")
if gap_p.exists():
    gtxt = gap_p.read_text(encoding="utf-8")
    chk("x10-o4-next-506.md" in gtxt, "[E] gap map cites x10-o4-next-506.md")
    o4 = gtxt[gtxt.index("### O4."):gtxt.index("### O5.")]
    chk("O4 stays **OPEN**" in o4 or "O4 stays OPEN" in o4, "[E] O4 entry retains OPEN label")

print(f"TOTAL: {nchecks} checks, FAILURES: {len(fails)}")
if fails:
    for f in fails:
        print("FAIL:", f)
    sys.exit(1)
print("OK")
