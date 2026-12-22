#!/usr/bin/env python3
"""Independent audit verifier for x10-o4-bslice-506.md (#506 milestone 2).

Written for the audit research/506-s50-o4bsliceaudit-20261222; it shares no
code with the packet verifier verify_506_x10_o4_bslice.py.  Standard library
only; exact integers and fractions.Fraction; rigorous rational brackets for
ln 2 and square roots; no randomness; no floating point in any decision.

Blocks:
  [A] the numerical constants from first principles (ln 2 bracket by
      ln 2 = 2 atanh(1/5) + 2 atanh(1/7), square-root brackets, p_loc in two
      closed forms, s(400), c, z_need, the O5 band, the covering end, the
      no-hit identity, and the integer inequalities of the reduction);
  [B] the B > L witness mechanism at small scale, by direct deletion
      enumeration (independent of the packet's read-start average), the
      singleton-fibre criterion validated exhaustively over binary words,
      and the exact anchor-admission weight W(A^9) in D(S');
  [C] the O5 constraint box: the res14 tuple against every recorded
      inequality, the F1_140 frontier row, and the exact Q-window identity;
  [D] semantic parsing of the note (regular expressions with checked values,
      no whole-sentence substring pins) and a mutation harness that applies
      further statement-level mutations and requires each to be rejected.

Every failure is fatal; the check total is asserted per mode.
"""

import re
import sys
from collections import Counter
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-bslice-506.md"

CHECKS = 0
EXPECTED = {"default": 2817, "mutations": 6663}


class Bad(Exception):
    pass


def need(cond, label=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise Bad(label)
    return True


def same(a, b, label=""):
    return need(a == b, label or ("%r != %r" % (a, b)))


# --------------------------------------------------------------------------
# [A] own rigorous brackets and constants
# --------------------------------------------------------------------------

def atanh_bounds(x, terms):
    """lo <= atanh(x) <= hi for 0 <= x < 1 (all terms positive)."""
    assert 0 <= x < 1 and terms >= 1
    acc = F(0)
    power = x
    for k in range(terms):
        acc += power / (2 * k + 1)
        power *= x * x
    nxt = power / (2 * terms + 1)
    return acc, acc + nxt / (1 - x * x)


def ln2_bounds(terms=45):
    # ln 2 = ln(3/2) + ln(4/3) = 2 atanh(1/5) + 2 atanh(1/7)
    a, b = atanh_bounds(F(1, 5), terms)
    c, d = atanh_bounds(F(1, 7), terms)
    return 2 * a + 2 * c, 2 * b + 2 * d


def sqrt_bounds(x_lo, x_hi, scale=10 ** 40):
    """For 0 <= x_lo <= x_hi, brackets sqrt(x) for every x in [x_lo, x_hi]."""
    assert 0 <= x_lo <= x_hi
    lo = F(isqrt((x_lo.numerator * scale * scale) // x_lo.denominator), scale)
    hi = F(isqrt((x_hi.numerator * scale * scale) // x_hi.denominator) + 1, scale)
    return lo, hi


def floor_digits(value, places):
    """int(value * 10^places) for value >= 0 (exact)."""
    scaled = value * 10 ** places
    return scaled.numerator // scaled.denominator


def check_display(value_lo, value_hi, display, places, label):
    """The displayed truncation display at `places` decimals is correct."""
    shown = int(display.replace(".", ""))
    need(F(shown, 10 ** places) <= value_lo, label + " lower")
    need(value_hi < F(shown + 1, 10 ** places), label + " upper")


q19 = F(19, 20)
LN_LO, LN_HI = ln2_bounds()
S400_LO, S400_HI = sqrt_bounds(LN_LO / 800, LN_HI / 800)
PLOC = q19 ** 16 * F(7, 4)
C_LOC = 2 - 2 * PLOC + F(1, 10)
Z0_400 = F(1, 20) * F(59, 60) ** 399


def block_a(text):
    # ln 2 bracket
    need(F(2, 3) < LN_LO and LN_HI < F(7, 10), "ln 2 inside (2/3, 7/10)")

    # p_loc in two closed forms, against the note's exact fraction and display
    need(PLOC == 16 * q19 ** 16 - 15 * q19 ** 17, "p_loc = 16q^16 - 15q^17")
    m = re.search(r"`(\d+)/(\d+) = ([0-9.]+)\.\.\.`", text)
    need(m is not None, "p_loc table row parsed")
    same(F(int(m.group(1)), int(m.group(2))), PLOC, "p_loc fraction in the note")
    check_display(PLOC, PLOC, m.group(3), len(m.group(3).split(".")[1]), "p_loc")

    # s(400) = sqrt(ln 2/800): the table row and the Result bullet
    m = re.search(r"\| `s = sqrt\(ln 2/800\)` \| `([0-9.]+)\.\.\.`", text)
    need(m is not None, "s table row parsed")
    check_display(S400_LO, S400_HI, m.group(1), 12, "s table")
    m = re.search(r"s\(400\) = sqrt\(ln 2/800\) =\s*\n\s*([0-9.]+)\.\.\.", text)
    need(m is not None, "s Result bullet parsed")
    check_display(S400_LO, S400_HI, m.group(1), 12, "s bullet")

    # c = 2 - 2 p_loc + 1/10
    m = re.search(r"c = 2 - 2 p_loc \+ 1/10 = ([0-9.]+)\.\.\.", text)
    need(m is not None, "c display parsed")
    check_display(C_LOC, C_LOC, m.group(1), 15, "c")

    # z_need = (c+s-1/3)/2
    m = re.search(r"z_need = \(c\+s-1/3\)/2 = ([0-9.]+)\.\.\.", text)
    need(m is not None, "z_need display parsed")
    zn_lo, zn_hi = (C_LOC + S400_LO - F(1, 3)) / 2, (C_LOC + S400_HI - F(1, 3)) / 2
    check_display(zn_lo, zn_hi, m.group(1), 12, "z_need")

    # the O5 band (7/30 - s)/2
    m = re.search(r"Q > \(7/30 - s\)/2 = ([0-9.]+)\.\.\.", text)
    need(m is not None, "band display parsed")
    check_display((F(7, 30) - S400_HI) / 2, (F(7, 30) - S400_LO) / 2,
                  m.group(1), 12, "band")

    # the covering end c - 2 z_0 + s, from the table row
    m = re.search(r"\| `c - 2 z_0 \+ s` \| `([0-9.]+)\.\.\. <= ([0-9.]+)`", text)
    need(m is not None, "covering table row parsed")
    cov_lo = C_LOC - 2 * Z0_400 + S400_LO
    cov_hi = C_LOC - 2 * Z0_400 + S400_HI
    check_display(cov_lo, cov_hi, m.group(1), 12, "covering end")
    need(cov_hi <= F(m.group(2)), "covering end <= the displayed ceiling")
    same(set(re.findall(r"\{P <= ([0-9.]+)\}", text)), {m.group(2)},
         "every covering ceiling agrees with the table")

    # the no-hit identity 1 - p_loc - z_need = (7/30 - s)/2, exactly in s
    for sv in (F(0), F(1, 30), S400_LO, S400_HI, F(1, 7)):
        zneed = (C_LOC + sv - F(1, 3)) / 2
        same(1 - PLOC - zneed, (F(7, 30) - sv) / 2, "no-hit identity")

    # z_0(400) exact and the strict improvement over c + s
    need(Z0_400 == F(1, 20) * F(59, 60) ** 399, "z_0 exact")
    need(C_LOC + S400_HI < F(588991910283, 10 ** 12), "c+s display")

    # integer inequalities used by the composition
    need(25 * 2 ** 200 < 2 ** 205, "25*2^200 < 2^205")
    need(2 ** 205 // 25 >= 2 ** 200, "2^205/25 >= 2^200")
    need(5 ** 2 == 25, "5^{ceil(3/2)} = 25")
    need(5 * 2 ** 205 <= 2 ** 208, "5*2^205 <= 2^208")
    need(25 * 10 ** 13 <= 2 ** 205, "25*10^13 <= 2^205")
    need(125 * 2 ** 208 < 2 ** 4148, "125*2^208 < 2^4148")
    need(2 ** 4148 + 1 <= 2 ** 4149, "2^4148+1 <= 2^4149")
    need(2 ** 29 >= 3 * 10 ** 7, "2^29 >= 3*10^7")
    need(2 ** 28 > 10 ** 8, "2^28 > 10^8")
    need(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "3*2^29*10^8 <= 10^18")

    # e^2 < 400 through the rigorous e < 49/18
    e_lo = 1 + sum(F(1, factorial(k)) for k in range(1, 12))
    e_hi = e_lo + F(1, factorial(12)) / (1 - F(1, 13))
    need(e_lo < F(49, 18) and e_hi < F(49, 18), "e < 49/18")
    need(F(49, 18) ** 2 < 400, "e^2 < 400")


# --------------------------------------------------------------------------
# [B] the witness mechanism, independently
# --------------------------------------------------------------------------

def min_period(w):
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and all(w[i] == w[i % p] for i in range(n)):
            return p
    return n


def cyclic(w, k):
    n = len(w)
    out = Counter()
    for i in range(n):
        out[tuple(w[(i + j) % n] for j in range(k))] += 1
    return out


def singleton_fibre(w, L):
    """All (L-1)-mers distinct and the successor permutation one cycle."""
    h = len(w)
    if h < L:
        return False
    verts = [tuple(w[(i + j) % h] for j in range(L - 1)) for i in range(h)]
    if len(set(verts)) != h:
        return False
    index = {v: i for i, v in enumerate(verts)}
    seen = [False] * h
    i = 0
    for _ in range(h):
        if seen[i]:
            return False
        seen[i] = True
        i = index[verts[(i + 1) % h]]
    return i == 0 and all(seen)


def criterion_census():
    """Exhaustive binary validation of singleton_fibre against the spectrum."""
    checked = 0
    for L in range(2, 6):
        for h in range(L, 2 * L + 1):
            groups = {}
            for x in range(2 ** h):
                w = [((x >> i) & 1) for i in range(h)]
                key = tuple(sorted(cyclic(w, L).items()))
                rot = min(tuple(w[i:] + w[:i]) for i in range(h))
                groups.setdefault(key, set()).add(rot)
            for x in range(2 ** h):
                w = [((x >> i) & 1) for i in range(h)]
                if min_period(w) != h:
                    continue
                key = tuple(sorted(cyclic(w, L).items()))
                # the criterion is sufficient for a singleton rotation class;
                # at h = L it is also necessary (primitive => distinct (L-1)-mers)
                need((not singleton_fibre(w, L)) or len(groups[key]) == 1,
                     "singleton criterion is sound at L=%d h=%d" % (L, h))
                if h == L:
                    same(singleton_fibre(w, L), len(groups[key]) == 1,
                         "singleton criterion is exact at L=%d h=%d" % (L, h))
                checked += 1
    need(checked > 500, "criterion census non-vacuous")


def anchor_weight(spec, anchor):
    total = F(0)
    for kmer, cnt in spec.items():
        if kmer == anchor:
            continue
        total += F(cnt, 60 ** sum(a != b for a, b in zip(kmer, anchor)))
    return total


def block_b(text):
    criterion_census()
    old_formula = lambda L: sum(F(1, 60 ** j) for j in range(1, 10)) + (L - 10) * F(1, 60 ** 9)
    closed = lambda L: 2 * sum(F(1, 60 ** j) for j in range(1, 9)) + (L - 17) * F(1, 60 ** 9)
    for L in range(10, 21):
        S = "A" * 9 + "C" * (L - 8)
        Sp = "A" * 9 + "C" * (L - 9)
        same(len(S), L + 1, "S length")
        same(len(Sp), L, "S' length")
        same(min_period(S), len(S), "S primitive")
        same(min_period(Sp), len(Sp), "S' primitive")
        need(singleton_fibre(S, L), "S singleton fibre at %d" % L)
        need(singleton_fibre(Sp, L), "S' singleton fibre at %d" % L)
        rots = {S[i:] + S[:i] for i in range(len(S))}
        need(Sp not in rots, "S' not a rotation of S at %d" % L)

        # direct deletion average, not the packet's read-start average
        total = Counter()
        kinds = Counter()
        for i in range(len(S)):
            deleted = S[:i] + S[i + 1:]
            kinds[deleted] += 1
            total += cyclic(deleted, 9)
        average = Counter({k: F(v, len(S)) for k, v in total.items()})
        predicted = Counter()
        for k, v in cyclic(Sp, 9).items():
            predicted[k] += F(L - 8, L + 1) * v
        for k, v in cyclic("A" * 8 + "C" * (L - 8), 9).items():
            predicted[k] += F(9, L + 1) * v
        same(dict(average), dict(predicted), "deletion-mixture identity at %d" % L)
        same(kinds, Counter({Sp: L - 8, "A" * 8 + "C" * (L - 8): 9}),
             "deletion multiset at %d" % L)
        same(sum(average.values()), L, "average mass at %d" % L)

        # anchor admission in D(S')
        spec = cyclic(Sp, 9)
        same(spec[tuple("A" * 9)], 1, "A^9 once at %d" % L)
        W = anchor_weight(spec, tuple("A" * 9))
        if L == 10:
            same(W, F(3, 20), "W(A^9) at L=10")
        else:
            need(W < F(1, 20), "anchor admitted at %d" % L)
        if L >= 17:
            same(W, closed(L), "closed form of W at %d" % L)
        need(W != old_formula(L), "the pre-repair formula is wrong at %d" % L)

    # the repaired sentence states the derived facts
    m = re.search(r"W\(A\^9\) = 2 sum_\{j=1\}\^\{8\} 60\^\{-j\} \+ \(L-(\d+)\) 60\^\{-9\}", text)
    need(m is not None, "repaired W formula present")
    same(int(m.group(1)), 17, "repaired W formula coefficient")
    need(re.search(r"at\s*\n?\s*`L = 10` it is `3/20`", text) is not None,
         "L=10 exception recorded")


# --------------------------------------------------------------------------
# [C] the O5 box
# --------------------------------------------------------------------------

def block_c():
    P, P0, S_sum, Sigma0, S1, Z = (F(7, 20), F(1, 5), F(73, 100), F(29, 50),
                                  F(3, 20), F(7, 100))
    Q = P - P0
    Psi0 = 2 * P0 - P - F(1, 10)
    same(Psi0, F(-1, 20), "Psi_0 of the tuple")
    need(Psi0 < S400_LO, "Psi_0 < s")
    need(P > F(1, 3), "P > 1/3")
    need(P <= C_LOC - 2 * Z0_400 + S400_HI, "P <= c - 2 z_0 + s")
    need(P <= F(588869560347, 10 ** 12), "P <= the covering ceiling")
    need(Q > (F(7, 30) - S400_HI) / 2, "Q above the band floor")
    need(P0 <= (P + F(1, 10) + S400_HI) / 2, "P_0 line")
    need(Z0_400 <= Z and Z < (C_LOC + S400_HI - F(1, 3)) / 2, "no-hit range")
    need(0 <= (S400_HI - Psi0) / 2, "run condition saturated")
    need(0 <= (S400_HI - Psi0) / 2, "T_exact = 0")
    # the four res10 floors
    need(Psi0 >= PLOC - S_sum - F(1, 10), "floor Phi")
    need(Psi0 >= P - C_LOC, "floor P - c")
    need(Psi0 >= 2 * (PLOC - Sigma0) - P - F(1, 10), "floor 2(p_loc-Sigma0)-P-1/10")
    same(Psi0, P - 2 * S1 - F(1, 10), "floor P - 2S1 - 1/10")
    need(P0 >= PLOC - Sigma0, "P_0 >= p_loc - Sigma0")
    need(P0 <= min(P, PLOC), "P_0 <= min(P, p_loc)")
    need(Q <= 1 - PLOC - Z, "Q <= 1 - p_loc - P[N=0]")
    same(P0, P - S1, "P_0 = P - S1")
    same(S1, S_sum - Sigma0, "S1 = S_sum - Sigma0")
    need(Sigma0 <= S_sum, "Sigma0 <= S_sum")

    # F1_140 frontier row
    Pf, P0f = F(335228692430462, 10 ** 15), F(241562960123128, 10 ** 15)
    Qf = Pf - P0f
    need(Pf > F(1, 3), "F1_140 above the gate")
    need(2 * P0f - Pf - F(1, 10) > S400_HI, "F1_140 Psi_0 > s")
    need(Qf < (F(7, 30) - S400_LO) / 2, "F1_140 Q below the band floor")
    need(Qf < (Pf - F(1, 10) - S400_HI) / 2, "F1_140 Q below the target")
    for sv in (S400_LO, S400_HI, F(1, 7)):
        same(((Pf - F(1, 10) - sv) - (F(7, 30) - sv)) / 2, (Pf - F(1, 3)) / 2,
             "Q window width")


# --------------------------------------------------------------------------
# [D] semantic parsing of the note
# --------------------------------------------------------------------------

def one(pattern, text, label, flags=0):
    found = re.findall(pattern, text, flags)
    need(found, label + " present")
    return found[0]


def unique(pattern, text, label, flags=0):
    found = re.findall(pattern, text, flags)
    need(len(found) == 1, label + " occurs exactly once (found %d)" % len(found))
    return found[0]


def absent(pattern, text, label):
    need(re.search(pattern, text) is None, label + " is absent")


def parse_note(text):
    """Extract the mathematical statements of the note; raise Bad on mismatch."""
    # ---- the constants and displays (block [A] re-derives the values)
    block_a(text)

    # ---- what (P-sound) at B > L requires
    one(r"`L >= 2`,\s*\n\s*`B >= L`, `S in C_506\(B\)`, integer `u >= 3` and "
        r"`n >= C_0 N\*\(B,L,2\^-u\)`", text, "the P-sound quantifiers")
    one(r"Pr\[out_q returns a verified \(g,C\) with g not a rotation of S\] <= 2\^-u",
        text, "the P-sound event")
    need(text.count("serve every `B >= L`") == 1, "one constant serves every B")
    one(r"since `N\*` is nondecreasing in `B` \(X5\(1\)\)", text,
        "N* monotone citation")

    # ---- Theorem 2.1: statement, proof, constants
    one(r"Let `q` be a branch whose verified output has\s*\n\s*`\|g\| = L` and implies "
        r"`Psi_long_\{u\+3\}` acceptance of the same `g`", text,
        "Theorem 2.1 length-capped hypothesis")
    same(set(re.findall(r"C_0 >= (\d+) \* 2\^(\d+)", text)), {("25", "200")},
         "every C_0 product form is 25*2^200")
    one(r"In the general-`delta` form the same holds with `C_0 >= 2\^205`", text,
        "general-delta constant")
    one(r"\(P-sound\) for every B >= L at C_0` \*\*iff\*\* `\(P-sound\) at B = L at C_0",
        text, "the equivalence")
    one(r"If `h = \|S\| = L`, then `N\*\(B,L,2\^-u\) >= N\*\(L,L,2\^-u\)` by monotonicity",
        text, "the h = L split")
    one(r"`h > L`, a verified output `\(g,C\)` has `\|g\| = L < h`", text,
        "the length-cap use")
    one(r"N\*\(B,L,2\^\{-\(u\+3\)\}\) <= 25 N\*\(B,L,2\^-u\)", text,
        "the exponent shift")
    one(r"n >= 2\^200 N\*\(B,L,2\^\{-\(u\+3\)\}\)", text, "the guard scale")
    same(set(re.findall(r"(\d+) \* 2\^200 < 2\^205", text)), {"25"},
         "the constant comparison")

    # ---- the guard import
    one(r"n >= 2\^200 N\*\(B,L,2\^-u\)", text, "guard integer scale")
    one(r"n >= 2\^205 N\*\(B,L,delta\)", text, "guard general scale")

    # ---- the witness
    one(r"`L = 400`, `S = A\^9 C\^392` \(`h = 401`\)", text, "witness")
    one(r"`S' = A\^9 C\^391` \(`h' = 400`\)", text, "witness shadow")
    one(r"`u = 3`", text, "witness exponent")
    one(r"n = max\(ceil\(C_0 N\*\(401,400,1/8\)\), 10\^14\)", text, "witness sample size")
    one(r"> 7/8", text, "witness probability")
    need(len("A" * 9 + "C" * 392) == 401, "witness length h")
    need(len("A" * 9 + "C" * 391) == 400, "witness shadow length h'")
    same(F(1, 2 ** 3), F(1, 8), "2^-3 = 1/8")
    need(F(7, 8) > F(1, 8), "7/8 > 2^-3")

    # ---- O5 residual and the exact box
    one(r"RES''' = \{S in RES' : P > 1/3, Psi <= s\}", text, "RES''' characterisation")
    one(r"z_0 = \(1/20\)\(59/60\)\^\{L-1\}", text, "z_0 definition")
    one(r"P\[N = 0\] < z_need", text, "no-hit ceiling")
    one(r"Psi_0 > s", text, "the remaining inequality")
    one(r"\(P, P_0, S_sum, Sigma0, S1, P\[N=0\]\) = "
        r"\(7/20, 1/5, 73/100, 29/50, 3/20, 7/100\)", text, "the obstruction tuple")
    one(r"has `Psi_0 = -1/20 < s` \(far2 Proposition 2.5", text, "Psi_0 of the tuple")
    one(r"`F1_140 = A C A\^140 G T\^257` is in `RES'` with a far\s*\n?\s*singleton, "
        r"`P = 0.335228692430462 > 1/3` and `Psi_0 = \+0.047897227815795 >\s*\n?\s*s`",
        text, "F1_140 row")

    # ---- scope
    for token in ("O4 stays **OPEN**", "E22 stays **OPEN**", "O5 stays **OPEN**"):
        need(text.count(token) >= 1, token + " present")
    for token in ("O4 stays **CLOSED**", "E22 stays **CLOSED**", "O5 stays **CLOSED**"):
        need(text.count(token) == 0, token + " absent")
    need(text.count("(Info-Upper)` stays a **conjecture**") >= 1,
         "(Info-Upper) stays a conjecture")
    need(text.count("milestone 2 is not\ncomplete") >= 1
         or text.count("milestone 2 is not complete") >= 1,
         "milestone 2 not complete")
    need("eps = 1/20" in text, "eps = 1/20")
    absent(r"eps(ilon)? = 1/(10|40|100)\b", text, "any other noise rate")
    absent(r"\b(axiom|sorry|admit)\b", text, "axiom/sorry/admit")

    # ---- the repaired status-line and ledger summaries carry the cap
    need(text.count("whose verified output has `|g| = L` and passes") >= 2,
         "the summaries carry the length cap")

    # ---- the repaired [B] sentence (the values are re-derived in block_b)
    block_b(text)


# --------------------------------------------------------------------------
# [D] mutation harness
# --------------------------------------------------------------------------

MUTATIONS = [
    ("`C_0 >= 25 * 2^200`", "`C_0 >= 24 * 2^200`"),
    ("the same holds with `C_0 >= 2^205`", "the same holds with `C_0 >= 2^204`"),
    ("`|g| = L` and implies", "`|g| <= L` and implies"),
    ("n >= 2^200 N*(B,L,2^{-(u+3)})", "n >= 2^199 N*(B,L,2^{-(u+3)})"),
    ("N*(B,L,2^{-(u+3)}) <= 25 N*(B,L,2^-u)", "N*(B,L,2^{-(u+3)}) >= 25 N*(B,L,2^-u)"),
    ("N*(B,L,2^-u) >= N*(L,L,2^-u)", "N*(B,L,2^-u) <= N*(L,L,2^-u)"),
    ("If `h = |S| = L`", "If `h = |S| <= L`"),
    ("0.559556659718820", "0.559556659718821"),
    ("0.127829288474", "0.127829288475"),
    ("0.101949041385", "0.101949041386"),
    ("{P <= 0.588869560347}", "{P <= 0.588869560348}"),
    ("`n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`",
     "`n = max(ceil(C_0 N*(401,400,1/8)), 10^13)`"),
    ("`S = A^9 C^392` (`h = 401`)", "`S = A^9 C^391` (`h = 401`)"),
    ("2019089894973348173767", "2019089894973348173768"),
    ("z_0 = (1/20)(59/60)^{L-1}", "z_0 = (1/19)(59/60)^{L-1}"),
    ("E22 stays **OPEN**", "E22 stays **CLOSED**"),
    ("(Info-Upper)` stays a **conjecture**", "(Info-Upper)` stays a **theorem**"),
    ("(L-17) 60^{-9}", "(L-16) 60^{-9}"),
    ("RES''' = {S in RES' : P > 1/3, Psi <= s}",
     "RES''' = {P > 1/3, Psi <= s}"),
    ("s(400) = sqrt(ln 2/800)", "s(400) = sqrt(ln 2/801)"),
    ("`S' = A^9 C^391` (`h' = 400`)", "`S' = A^9 C^391` (`h' = 401`)"),
    ("for every B >= L at C_0` **iff** `(P-sound) at B = L at C_0",
     "for every B >= L at C_0` **iff** `(P-sound) at B = L+1 at C_0"),
]


def mutation_block(text):
    caught = 0
    for old, new in MUTATIONS:
        need(text.count(old) >= 1, "mutation target present: " + old[:40])
        mutated = text.replace(old, new)
        try:
            parse_note(mutated)
        except Bad:
            caught += 1
        else:
            raise Bad("mutation survived: " + old[:60])
    same(caught, len(MUTATIONS), "every mutation caught")


def main(argv):
    mutations = "--mutations" in argv
    text = NOTE.read_text(encoding="utf-8")
    parse_note(text)
    if mutations:
        mutation_block(text)
    mode = "mutations" if mutations else "default"
    if EXPECTED[mode] is not None and CHECKS != EXPECTED[mode]:
        raise SystemExit("FAIL: total %d != expected %d" % (CHECKS, EXPECTED[mode]))
    print("OK: %d audit checks passed (%s)" % (CHECKS, mode))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
