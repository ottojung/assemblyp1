#!/usr/bin/env python3
"""Independent re-audit checker for x10-orient-audit-506.md / x10-orient-506.md.

Re-audits the repaired derived lag set Lambda of
docs/research/x10-orient-506.md after the audit repairs R-O1..R-O9.

Written from scratch for this re-audit.  The only branch code this script
touches is `derived_lags` from docs/research/verify_506_x10_orient.py,
extracted verbatim with `ast` and used ONLY as the object under test (the
note's formula is implemented independently below and compared against it);
the witness words W/W2 are extracted as string literals with `ast` from
docs/research/verify_506_x10_big_e16.py, and W33/S_U/S_U' are built from
their displayed definitions.  No branch verification logic is reused.

Standard library only; exact integers and fractions.Fraction in every
decision; no randomness except the fixed-seed word generator used to build
test words (the words themselves are then checked exactly); no floating
point.

Blocks:
  [A] the note's repaired Lambda formula equals the verifier's derived_lags
      on W435, W441, W33, S_U and on exhaustive/random words;
      the pre-repair formula on W435 is the one the audit says it was.
  [B] Lambda properties: rotation invariance; Lambda(rev) = -Lambda on SING;
      L-1 in Lambda on SING; |Lambda| <= 37; the AAA non-SING counterexample.
  [C] reversal transpose and Gamma(rev) = Gamma(S) on SING; the 3*tau gap.
  [D] named witnesses: Lambda, Gamma, asymmetry entries, separating lags.
  [E] constants: union 1184, budgets, rational bounds on e, yardstick algebra.
  [F] the read law and the R-O8 example: q_ACG vs q_CGA (a rotation) and
      q_ACG vs q_AGC.
"""
import ast
import random
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SIGMA = "ACGT"

CHECKS = []


def check(cond, msg):
    CHECKS.append(bool(cond))
    if not cond:
        raise SystemExit("FAILED: " + msg)
    print("[ok] " + msg)


# --------------------------------------------------------------- utilities
def rev(w):
    n = len(w)
    return "".join(w[(-i) % n] for i in range(n))


def rot(w, k):
    n = len(w)
    return w[k % n:] + w[:k % n]


def rot_eq(a, b):
    return len(a) == len(b) and a in (b + b)


def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def pair_counts(w, p):
    n = len(w)
    c = Counter()
    for i in range(n):
        c[(w[i], w[(i + p) % n])] += 1
    return c


def full_pair_matrix(w, p):
    c = pair_counts(w, p)
    return tuple(c.get((a, b), 0) for a in SIGMA for b in SIGMA)


def hamming16_windows(w):
    n = len(w)
    ww = w + w[:15]
    return len({ww[i:i + 16] for i in range(n)})


# ------------------------------------------------- the note formula, mine
def lam_note(w):
    """Lambda(g) exactly as printed in x10-orient-506.md Section 0 after R-O1:

        {1} u {(y-x) mod L : x,y in SingPos(g), x != y}
            u {d(x,b), -e(x,b) : x in SingPos(g), b present in g, b != g_x}

    with d(x,b) the least d >= 1 with g_{x+d} = b and e(x,b) the least
    e >= 1 with g_{x-e} = b (cyclic).
    """
    n = len(w)
    cnt = Counter(w)
    present = [b for b in SIGMA if cnt[b] > 0]
    sing = [x for x in range(n) if cnt[w[x]] == 1]
    lags = {1}
    for x in sing:
        for y in sing:
            if x != y:
                lags.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d = 1
            while w[(x + d) % n] != b:
                d += 1
            e = 1
            while w[(x - e) % n] != b:
                e += 1
            lags.add(d % n)
            lags.add((-e) % n)
    lags.discard(0)
    return sorted(lags)


def lam_old(w):
    """The pre-repair printed formula, for the R-O1 counterexample:
    {1} u singleton-singleton distances u {d(x,b), -d(x,b)}."""
    n = len(w)
    cnt = Counter(w)
    present = [b for b in SIGMA if cnt[b] > 0]
    sing = [x for x in range(n) if cnt[w[x]] == 1]
    lags = {1}
    for x in sing:
        for y in sing:
            if x != y:
                lags.add((y - x) % n)
        for b in present:
            if b == w[x]:
                continue
            d = 1
            while w[(x + d) % n] != b:
                d += 1
            lags.add(d % n)
            lags.add((-d) % n)
    lags.discard(0)
    return sorted(lags)


# ------------------------------------------- branch verifier as object
def extract_function(path, name):
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == name:
            segment = ast.get_source_segment(src, node)
            ns = {"Counter": Counter, "SIGMA": SIGMA}
            exec(segment, ns)  # the object under test only
            return ns[name]
    raise SystemExit("function %s not found in %s" % (name, path))


def extract_string_assignment(path, name):
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == name:
                    return ast.literal_eval(node.value)
    raise SystemExit("assignment %s not found in %s" % (name, path))


branch_derived_lags = extract_function(
    HERE / "verify_506_x10_orient.py", "derived_lags")
W435 = extract_string_assignment(HERE / "verify_506_x10_big_e16.py", "W")
W441 = extract_string_assignment(HERE / "verify_506_x10_big_e16.py", "W2")

W33 = "C" + "A" * 15 + "G" + "A" * 16
SU = "".join("T" if i == 0 else "C" if i == 100 else "G" if i == 300 else "A"
             for i in range(2000))
SUp = "".join("T" if i == 0 else "C" if i == 100 else "G" if i == 500 else "A"
              for i in range(2000))

check(len(W435) == 435 and len(W441) == 441, "[A] witness lengths 435 and 441")
check(len(W33) == 33 and len(SU) == 2000 and len(SUp) == 2000,
      "[A] W33/S_U/S_U' lengths 33/2000/2000")

# ------------------------------------------------------------------ [A]
named = [("W33", W33), ("S_U", SU), ("W435", W435), ("W441", W441)]
for name, w in named:
    mine = lam_note(w)
    branch = branch_derived_lags(w)
    check(mine == branch, "[A] %s: note formula Lambda = verifier Lambda = %s"
          % (name, mine))

mismatch = 0
tested = 0
for L in range(2, 8):
    for code in range(4 ** L):
        w = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        tested += 1
        if lam_note(w) != branch_derived_lags(w):
            mismatch += 1
check(mismatch == 0, "[A] note formula = verifier on all %d DNA words L=2..7"
      % tested)

mismatch = 0
tested3 = 0
for code in range(3 ** 8):
    w = "".join("ACG"[(code // 3 ** i) % 3] for i in range(8))
    tested3 += 1
    if lam_note(w) != branch_derived_lags(w):
        mismatch += 1
check(mismatch == 0, "[A] note formula = verifier on all %d ternary words L=8"
      % tested3)

rng = random.Random(506)
mismatch = 0
for _ in range(300):
    L = rng.randrange(2, 15)
    w = "".join(rng.choice(SIGMA) for _ in range(L))
    if lam_note(w) != branch_derived_lags(w):
        mismatch += 1
check(mismatch == 0, "[A] note formula = verifier on 300 random DNA words L<15")

mismatch = 0
for _ in range(120):
    L = rng.randrange(2, 90)
    w = [rng.choice("ACG") for _ in range(L)]
    w[rng.randrange(L)] = "T"          # guarantees SING
    w = "".join(w)
    if lam_note(w) != branch_derived_lags(w):
        mismatch += 1
check(mismatch == 0, "[A] note formula = verifier on 120 random SING words L<90")

for L in (100, 399, 400, 435, 441, 1000):
    w = [rng.choice("ACG") for _ in range(L)]
    w[rng.randrange(L)] = "T"
    w = "".join(w)
    check(lam_note(w) == branch_derived_lags(w),
          "[A] note formula = verifier on a random SING word L=%d" % L)

check(lam_old(W435) == [1, 6, 9, 426, 429, 434],
      "[A] pre-repair formula on W435 = [1, 6, 9, 426, 429, 434] (R-O1 defect)")
check(lam_note(W435) == [1, 6, 9, 429, 432, 434],
      "[A] repaired formula on W435 = [1, 6, 9, 429, 432, 434] (recorded note value)")
check(lam_old(W435) != lam_note(W435),
      "[A] the repair changes the W435 lag set")

# ------------------------------------------------------------------ [B]
bad_rot = 0
for L in range(2, 8):
    for code in range(4 ** L):
        w = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        if lam_note(w) != lam_note(rot(w, 1)):
            bad_rot += 1
check(bad_rot == 0, "[B] Lambda is rotation invariant on all DNA words L=2..7")

bad_neg = 0
sing_count = 0
max_size = 0
bad_lm1 = 0
for L in range(2, 8):
    for code in range(4 ** L):
        w = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        lam = lam_note(w)
        max_size = max(max_size, len(lam))
        if min(Counter(w).values()) == 1:
            sing_count += 1
            neg = sorted({(L - p) % L for p in lam})
            if neg != lam_note(rev(w)):
                bad_neg += 1
            if (L - 1) not in lam:
                bad_lm1 += 1
check(bad_neg == 0, "[B] Lambda(rev) = -Lambda on all %d SING DNA words L=2..7"
      % sing_count)
check(bad_lm1 == 0, "[B] L-1 in Lambda for every SING word L=2..7")
check(max_size <= 37, "[B] |Lambda| <= 37 (max seen %d on L=2..7)" % max_size)

# the count 1 + 12 + 24: at most four singleton positions, at most four
# present letters
check(1 + 4 * 3 + 4 * 3 * 2 == 37, "[B] the count 1+12+24 = 37")
check(lam_note("AAA") == [1] and sorted({(3 - p) % 3 for p in lam_note("AAA")}) == [2],
      "[B] non-SING AAA: Lambda={1} but -Lambda={2}")

# the R-O2 argument, finitely: a SING word symmetric at every lag is a
# rotation of its reversal
bad_sym = 0
sym_sing = 0
for L in range(2, 7):
    for code in range(4 ** L):
        w = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        if min(Counter(w).values()) != 1:
            continue
        if all(all(pair_counts(w, p).get((a, c), 0) == pair_counts(w, p).get((c, a), 0)
               for a in SIGMA for c in SIGMA) for p in range(1, L)):
            sym_sing += 1
            if not rot_eq(w, rev(w)):
                bad_sym += 1
check(bad_sym == 0 and sym_sing > 0,
      "[B] all-lag-symmetric SING words L=2..6 are rotations of their "
      "reversal (%d such words; R-O2 argument)" % sym_sing)

# ------------------------------------------------------------------ [C]
bad_tr = 0
for L in range(2, 6):
    for code in range(4 ** L):
        w = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        for p in range(L):
            nc = pair_counts(w, p)
            nr = pair_counts(rev(w), p)
            for a in SIGMA:
                for c in SIGMA:
                    if nr.get((a, c), 0) != nc.get((c, a), 0):
                        bad_tr += 1
check(bad_tr == 0,
      "[C] N_p(rev S)(a,c) = N_p(S)(c,a) for all DNA S L=2..5, all p, a, c")


def gamma(w, lags=None):
    if lags is None:
        lags = lam_note(w)
    best = 0
    arg = None
    for p in lags:
        c = pair_counts(w, p)
        for a in SIGMA:
            for b in SIGMA:
                d = abs(c.get((a, b), 0) - c.get((b, a), 0))
                if d > best:
                    best, arg = d, (p, a, b, c.get((a, b), 0), c.get((b, a), 0))
    return best, arg


bad_gamma = 0
for L in range(2, 8):
    for code in range(4 ** L):
        w = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        if min(Counter(w).values()) == 1:
            if gamma(w)[0] != gamma(rev(w))[0]:
                bad_gamma += 1
check(bad_gamma == 0, "[C] Gamma(rev S) = Gamma(S) on all SING DNA words L=2..7")
check(Fraction(196, 225) == 3 * Fraction(196, 675),
      "[C] one asymmetry unit = 3*tau_L exactly (196/225 = 3*196/675)")

# ------------------------------------------------------------------ [D]
lam33 = lam_note(W33)
g33, arg33 = gamma(W33)
check(lam33 == [1, 16, 17, 32], "[D] W33 Lambda = [1, 16, 17, 32]")
check(g33 == 1 and arg33[0] == 16 and arg33[1:3] == ("A", "C")
      and arg33[3] == 1 and arg33[4] == 0,
      "[D] W33 Gamma = 1 at lag 16: N_16(A,C)=1, N_16(C,A)=0")
check(primitive(W33) and not rot_eq(W33, rev(W33)),
      "[D] W33 primitive with a distinct reversal class")

lamU = lam_note(SU)
gU, argU = gamma(SU)
check(lamU == [1, 100, 200, 300, 1700, 1800, 1900, 1999],
      "[D] S_U Lambda = [1, 100, 200, 300, 1700, 1800, 1900, 1999]")
cU100 = pair_counts(SU, 100)
check(gU == 1 and argU[0] == 100,
      "[D] S_U Gamma = 1 attained at lag 100")
check(cU100.get(("T", "C"), 0) == 1 and cU100.get(("C", "T"), 0) == 0,
      "[D] S_U lag 100: N_100(T,C)=1, N_100(C,T)=0")
check(primitive(SU) and not rot_eq(SU, rev(SU)),
      "[D] S_U primitive with a distinct reversal class")

for name, w, lam_want, asym in [
        ("W435", W435, [1, 6, 9, 429, 432, 434], (22, 30)),
        ("W441", W441, [1, 6, 9, 435, 438, 440], (23, 31))]:
    lam = lam_note(w)
    g, arg = gamma(w)
    check(lam == lam_want, "[D] %s Lambda = %s" % (name, lam_want))
    check(g == 8 and arg[0] == 1 and arg[1:3] == ("A", "C")
          and (arg[3], arg[4]) == asym,
          "[D] %s Gamma = 8 at lag 1: (A,C) %d vs %d" % (name, asym[0], asym[1]))
    check(primitive(w) and not rot_eq(w, rev(w)),
          "[D] %s primitive with a distinct reversal class" % name)
    check(min(Counter(w).values()) == 1 and hamming16_windows(w) == len(w),
          "[D] %s in SING and in H^(16)" % name)

S400 = "AACACGC" + "A" * 393
lam400 = lam_note(S400)
g400, _ = gamma(S400)
check(len(S400) == 400 and primitive(S400) and min(Counter(S400).values()) == 1,
      "[D] S=AACACGC A^393 is a primitive SING word at L=400")
check(not rot_eq(S400, rev(S400)), "[D] [S] != [rev S] for AACACGC A^393")
check(lam400 == [1, 2, 398, 399],
      "[D] Lambda(AACACGC A^393) = [1, 2, 398, 399]")
check(g400 == 0,
      "[D] Gamma = 0 on that Lambda: the reversal rival is not rejected")

SSTAR = "GAAAAAATAAAAGAAAAAAAGAAAAGAAAAAAA"
GSTAR = "GAAAAAATAAAAGAAAAGAAAAAGAAAAAAAAA"
check(len(SSTAR) == 33 and len(GSTAR) == 33, "[D] obstruction pair length 33")
check(lam_note(GSTAR) == [1, 5, 26, 32],
      "[D] Lambda(g*) = [1, 5, 26, 32]")
check(Counter(SSTAR) == Counter(GSTAR) == Counter({"A": 28, "G": 4, "T": 1}),
      "[D] obstruction counts equal A^28 G^4 T^1")
check(primitive(SSTAR) and primitive(GSTAR) and not rot_eq(SSTAR, GSTAR),
      "[D] obstruction words primitive with distinct classes")
check(min(Counter(SSTAR).values()) == 1 and hamming16_windows(SSTAR) == 31,
      "[D] S* in SING \\ H^(16) (31 distinct cyclic 16-windows)")
check(all(full_pair_matrix(SSTAR, p) == full_pair_matrix(GSTAR, p)
          for p in lam_note(GSTAR)),
      "[D] obstruction pair matrices equal at every lag of Lambda(g*)")

check(full_pair_matrix(SU, 100) == full_pair_matrix(SUp, 100),
      "[D] S_U/S_U' full lag-100 pair matrices equal")
separating = sorted({p for p in lam_note(SUp)
                     if full_pair_matrix(SU, p) != full_pair_matrix(SUp, p)})
check(separating == [400, 500, 1500, 1600],
      "[D] S_U/S_U' separated at Lambda(S_U') lags %s (not only 400)"
      % separating)

# ------------------------------------------------------------------ [E]
check(2 * 37 * 16 == 1184, "[E] union count 2*37*16 = 1184")
E = lambda u: Fraction(196, 675) ** 2 * 100 * (u + 2)
ok = all(E(u) >= Fraction(7, 10) * (u + 2) + 8 for u in range(3, 60))
check(ok, "[E] pair exponent E(u) >= (7/10)(u+2)+8 for u=3..59")
check(E(3) - (Fraction(7, 10) * 5 + 8) > 0,
      "[E] E(u)-(7/10)(u+2)-8 is positive at u=3, and its slope is positive")
counts = lambda u: Fraction(75, 4) * (u + 2)
check(all(counts(u) >= Fraction(7, 10) * (u + 2) + Fraction(21, 10)
          for u in range(3, 60)),
      "[E] counts exponent 75(u+2)/4 >= (7/10)(u+2)+21/10 for u=3..59")

# e > 27/10: partial sum of the exponential series plus a geometric tail
partial = 1 + 1 + Fraction(1, 2) + Fraction(1, 6) + Fraction(1, 24) + Fraction(1, 120)
tail = Fraction(1, 720) / (1 - Fraction(1, 7))
check(partial > Fraction(27, 10), "[E] 1+1+1/2+1/6+1/24+1/120 > 27/10")
check(partial + tail < Fraction(14, 5), "[E] e < 14/5 (partial sum + tail)")
check(Fraction(27, 10) ** 7 > 1024, "[E] (27/10)^7 > 1024, hence e^7 > 1024, ln 2 <= 7/10")
check(Fraction(27, 10) ** 8 > 1184, "[E] (27/10)^8 > 1184, hence ln 1184 < 8")
check(Fraction(14, 5) ** 2 < 400, "[E] (14/5)^2 < 400, so L >= 400 gives ln L > 2")
check(Fraction(2 * 10 ** 10) * Fraction(1, 10 ** 8) == 200,
      "[E] 2*10^10 * 10^-8 = 200 (the completeness constant)")
check(3 * Fraction(1, 2 ** 5) == Fraction(3, 4) * Fraction(1, 2 ** 3),
      "[E] 3*2^-(u+2) = (3/4)*2^-u < 2^-u")

# ------------------------------------------------------------------ [F]
def q_dist(S):
    """Literal read law at h=L: q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)."""
    L = len(S)
    K = lambda a, b: Fraction(19, 20) if a == b else Fraction(1, 60)
    out = {}
    for code in range(4 ** L):
        y = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        total = Fraction(0)
        for r in range(L):
            prod = Fraction(1)
            for i in range(L):
                prod *= K(S[(i + r) % L], y[i])
            total += prod
        out[y] = total / L
    return out


bad_rev = 0
for L in range(2, 5):
    for code in range(4 ** L):
        S = "".join(SIGMA[(code // 4 ** i) % 4] for i in range(L))
        qS = q_dist(S)
        qR = q_dist(rev(S))
        for y in qS:
            if qR[y] != qS[rev(y)]:
                bad_rev += 1
check(bad_rev == 0,
      "[F] q_{rev S}(y) = q_S(rev y) for all DNA S and y, L=2..4")

qACG = q_dist("ACG")
qCGA = q_dist("CGA")
qAGC = q_dist("AGC")
check(qACG == qCGA,
      "[F] q_ACG EQUALS q_CGA: CGA is a rotation of ACG, so the R-O8 example is wrong")
check(qACG != qAGC,
      "[F] q_ACG differs from q_AGC (distinct rotation classes): corrected example")
check(not rot_eq("ACG", "AGC"), "[F] [ACG] != [AGC]")

# ------------------------------------------------------------------ [G]
CW = "GACAGAAAAAGAAAGAACAA"
check(len(CW) == 20 and primitive(CW) and min(Counter(CW).values()) >= 2,
      "[G] CW = GACAGAAAAAGAAAGAACAA is a primitive non-SING word L=20")
check(not rot_eq(CW, rev(CW)), "[G] [CW] != [rev CW]")
check(all(all(pair_counts(CW, p).get((a, c), 0) == pair_counts(CW, p).get((c, a), 0)
            for a in SIGMA for c in SIGMA) for p in range(1, 20)),
      "[G] CW has symmetric pair matrices at every lag (Obstruction B)")

print("all checks passed (%d recorded checks)" % len(CHECKS))
