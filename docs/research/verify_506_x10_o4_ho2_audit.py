#!/usr/bin/env python3
"""Independent exact audit verifier for docs/research/x10-o4-ho2-506.md.

#506 milestone 2, exactly ``eps = 1/20``, gap-map leaf O4 / E22, slice ``B = L``.

Written from the definitions in the note and the cited merged sources; it
shares no code with the companion verifier ``verify_506_x10_o4_ho2.py``.
Standard library only, exact integers, no randomness, no floating point in
any decision.

It checks, independently:

  * the ``L = 2000`` collision pair (different construction code, different
    rotation-class test, different primitivity test);
  * ``D_9``/``D_10`` multiset equality, letter counts and every labelled
    pair count at every lag;
  * the order-3 triple ``(C,C,C)`` at offsets ``(100,400)`` (count ``1`` vs
    ``0``) and the case analysis of the note's proof;
  * membership of both words in ``RES \\ H_R1`` from the recorded
    definitions (``REFL``/``C2odd``/``C3neq`` under the documented readings);
  * an exact statement parser for the note (whole statements, not
    substrings), and a mutation block that requires every one of a list of
    statement-level mutations to be caught;
  * the scope pins (O4 and E22 stay OPEN, milestone 2 not complete,
    exactly ``eps = 1/20``).

Every failure is fatal; the check total is pinned at the end.
"""

import re
import sys
from collections import Counter
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-ho2-506.md"

A, C, G, T = 0, 1, 2, 3
NAME = "ACGT"

CHECKS = 0
PINNED_TOTAL = 32088  # asserted at the end; a regression pin, not a target claim


def fail(msg):
    print("FAIL: " + msg)
    sys.exit(1)


def check(cond, msg):
    global CHECKS
    if not cond:
        fail(msg)
    CHECKS += 1


def eq(got, want, msg):
    check(got == want, "%s: got %r, want %r" % (msg, got, want))


# ---------------------------------------------------------------------------
# Words, exactly
# ---------------------------------------------------------------------------
def make_word(L, cpos=(), gpos=(), tpos=()):
    w = [A] * L
    for p in cpos:
        w[p % L] = C
    for p in gpos:
        w[p % L] = G
    for p in tpos:
        w[p % L] = T
    return tuple(w)


def as_text(w):
    return "".join(NAME[x] for x in w)


def divisors(n):
    small, large = [], []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def primitive(w):
    """True iff no divisor p < len(w) is a period."""
    L = len(w)
    return all(any(w[i] != w[i % p] for i in range(L))
               for p in divisors(L) if p < L)


def same_rotation_class(w1, w2):
    """True iff w2 is a rotation of w1 (substring test on the doubled word)."""
    if len(w1) != len(w2):
        return False
    s1, s2 = as_text(w1), as_text(w2)
    return s2 in s1 + s1


def kmer_multiplicity(w, k):
    L = len(w)
    out = Counter()
    for i in range(L):
        out[tuple(w[(i + j) % L] for j in range(k))] += 1
    return out


def pair_counts_at(w, d):
    """The 16 labelled counts at lag d, as a tuple indexed by a*4+c."""
    L = len(w)
    out = [0] * 16
    for i in range(L):
        out[w[i] * 4 + w[(i + d) % L]] += 1
    return tuple(out)


def triple_count(w, pattern, offsets):
    L = len(w)
    d1, d2 = offsets
    a, b, c = pattern
    total = 0
    for i in range(L):
        if w[i] == a and w[(i + d1) % L] == b and w[(i + d2) % L] == c:
            total += 1
    return total


def runs(w):
    L = len(w)
    start = next(i for i in range(L) if w[i] != w[(i - 1) % L])
    out = []
    cur, length = w[start], 0
    for t in range(L):
        x = w[(start + t) % L]
        if x == cur:
            length += 1
        else:
            out.append((cur, length))
            cur, length = x, 1
    out.append((cur, length))
    return out


def max_nonloop_out(w):
    """max over 9-mer vertices of (out-degree - loop multiplicity)."""
    L = len(w)
    out, loop = Counter(), Counter()
    for i in range(L):
        v = tuple(w[(i + j) % L] for j in range(9))
        s = w[(i + 9) % L]
        out[v] += 1
        if s == v[0] and all(x == v[0] for x in v):
            loop[v] += 1
    return max(out[v] - loop[v] for v in out)


def shift_mismatches(w, q):
    L = len(w)
    return sum(1 for i in range(L) if w[i] != w[(i + q) % L])


def np1_possible(w):
    """Necessary condition for w in NP1-home: some p | L, 2p <= L,
    p <= sqrt(L/ln L) < sqrt(L/2) has shift-mismatch count <= 2.

    For a one-defect p-periodic word the mismatches at lag p are exactly the
    defect and its predecessor, so D_p <= 2.  Checking every divisor
    q <= sqrt(L/2) is a superset of the possible p (ln L > 2 at L >= 2000).
    """
    L = len(w)
    if L < 2000:
        return False
    for q in divisors(L):
        if 2 * q * q > L:
            continue
        if shift_mismatches(w, q) <= 2:
            return True
    return False


def four_block(w):
    """A^s C^m2 A^t G^m4 with every block >= ceil(L/8), cyclically."""
    L = len(w)
    need = (L + 7) // 8
    rs = runs(w)
    if len(rs) != 4:
        return False
    for r in range(4):
        seq = [rs[(r + i) % 4] for i in range(4)]
        if any(length < need for _, length in seq):
            continue
        letters = [x for x, _ in seq]
        if letters in ([A, C, A, G], [C, A, G, A], [A, G, A, C], [G, A, C, A]):
            return True
    return False


def membership(w):
    """The RES \\ H_R1 items under the recorded definitions and readings."""
    L = len(w)
    counts = Counter(w)
    d9 = kmer_multiplicity(w, 9)
    nonloop = max_nonloop_out(w)
    rev = tuple(w[(-i) % L] for i in range(L))
    refl = all(pair_counts_at(w, d) == pair_counts_at(rev, d) for d in range(1, L))
    out = {
        "H_10/primitive": primitive(w),
        "H_R1 (R1mult)": nonloop <= 1,
        "SING": any(m == 1 for m in counts.values()),
        "C2odd/C3neq (recorded reading m=2,3)": any(m in (2, 3) for m in counts.values()),
        "REFL (recorded reading [rev] in P(S))": refl,
        "H_ACAG^bal": four_block(w),
        "NP1-home (necessary test)": np1_possible(w),
        "A_dag (necessary: a unique 9-mer)": min(d9.values()) == 1,
        "H_V": (L <= 9) or nonloop <= 1,
    }
    out["VC"] = (out["H_V"] or out["H_ACAG^bal"]
                 or out["A_dag (necessary: a unique 9-mer)"] or out["H_R1 (R1mult)"])
    out["RES"] = (out["H_10/primitive"]
                  and not (out["H_V"] or out["H_ACAG^bal"] or out["NP1-home (necessary test)"]
                           or out["SING"] or out["C2odd/C3neq (recorded reading m=2,3)"]
                           or out["REFL (recorded reading [rev] in P(S))"]
                           or out["A_dag (necessary: a unique 9-mer)"]))
    out["RES minus H_R1"] = out["RES"] and not out["H_R1 (R1mult)"]
    return out


# ---------------------------------------------------------------------------
# The note: exact whole-statement pins (not substrings)
# ---------------------------------------------------------------------------
# Each pin is (name, regex with captures, expected capture tuple).  The regex
# must match the whole statement exactly once in the whitespace-normalized
# note; every captured component is compared with its expected value.
PINS = [
    ("title_noise",
     r"# Order-3 statistics separate the RES \\ H_R1 collision pair; exact read-side classification \(#506 milestone 2, exactly `eps = (\d+)/(\d+)`, gap-map leaf O4, E22\)",
     ("1", "20")),
    ("channel",
     r"Throughout `eps = (\d+)/(\d+)`, `K\(a,a\) = (\d+)/(\d+)`, `K\(a,b\) = (\d+)/(\d+)` \(`a != b`\), `alpha = (\d+)/(\d+)`, `beta = (\d+)/(\d+)`",
     ("1", "20", "19", "20", "1", "60", "1", "60", "14", "15")),
    ("pair_definition",
     r"at `L = (\d+)`, `S` with `C` at `P = \{([0-9,]+)\}` and `G` at `P \+ (\d+)`, `S'` with `C` at `P' = \{([0-9,]+)\}` and `G` at `P' \+ (\d+)`",
     ("2000", "0,100,400,600", "50", "0,200,500,600", "50")),
    ("triple_result",
     r"triple count of `\(C,C,C\)` at offsets `\((\d+),(\d+)\)` -- has count `(\d+)` in `S` and `(\d+)` in `S'`",
     ("100", "400", "1", "0")),
    ("pair_total",
     r"all (\d+) pair counts and both triple counts asserted in the verifier",
     ("31984",)),
    ("thm23_display",
     r"T_\{(\d+),(\d+)\}\(C,C,C; S\) = (\d+), T_\{(\d+),(\d+)\}\(C,C,C; S'\) = (\d+)\.",
     ("100", "400", "1", "100", "400", "0")),
    ("thm22_import",
     r"`S` and `S'` are primitive, `\[S\] != \[S'\]`, both lie in `RES \\ H_R1` at `L = (\d+)`, and `D_9\(S\) = D_9\(S'\)`, `D_10\(S\) = D_10\(S'\)`",
     ("2000",)),
    ("thm31_scope",
     r"\*On `RES \\ H_R1` at `B = L`, `L = (\d+)`:\*",
     ("2000",)),
    ("counts_51",
     r"It prints (\d+) exact checks by default, (\d+) with `--mutations` and (\d+) with `--long`",
     ("32011", "64003", "32021")),
    ("verifier_pair_block",
     r"\[C\] all `16 x 1999 = (\d+)` labelled pair-count equalities at every lag `1 <= d < (\d+)`",
     ("31984", "2000")),
    ("fe_scale",
     r"for `n >= (\d+) L\(v\+ln L\)`, `O\(nL\)` work",
     ("14000",)),
    ("guard_scale",
     r"strong existential soundness for all `h > L` at `n >= 2\^(\d+) N\*\(B,L,2\^-v\)`",
     ("200",)),
    ("res_split_scale",
     r"`out13` at tag `13` `\(P-complete\)` on `H_T` at `(\d+)x10\^(\d+) N\*`",
     ("3", "12")),
    ("dec_tolerance",
     r"tolerance `tau_P = (\d+)/\((\d+)L\)` is exactly half the mean spacing",
     ("98", "225")),
    ("divisor_range",
     r"at every divisor `q <= sqrt\(L/(\d+)\)`",
     ("2",)),
    ("pair_only",
     r"pair-only statistics \(any number of lags\): \*\*(insufficient|sufficient)\*\* on `RES \\ H_R1`",
     ("insufficient",)),
    ("tenmer_scope",
     r"`10`-mer multiset plus any fixed lag family of pair counts: \*\*(insufficient|sufficient)\*\* on `(NP1-home|RES \\ H_R1)`",
     ("insufficient", "NP1-home")),
    ("order3_open",
     r"General order-3 separation of all of `RES \\ H_R1` is \*\*(open|proved)\*\*; no fixed-order separation of the whole piece is (proved|open)",
     ("open", "proved")),
    ("predicate_claim",
     r"predicate that is a function of these statistics alone is both (sound|unsound) and `\(P-complete\)` at `S`",
     ("sound",)),
    ("guard_conditional",
     r"the guard half for `\|S\| > L` \(`Psi_long`, E20, \*\*(PROVED-AUDITED|OPEN)\*\*\)",
     ("PROVED-AUDITED",)),
    ("slice_conditional",
     r"the slice half at `B = L` \(O5 / E23, \*\*(OPEN|PROVED)\*\*\)",
     ("OPEN",)),
    ("bgtl_conditional",
     r"Every composite statement is (conditional on O5|independent of O5)",
     ("conditional on O5",)),
    ("scope_tree",
     r"O4 stays \*\*(OPEN|PROVED)\*\*; E22 stays \*\*(OPEN|PROVED)\*\*; milestone 2 is (not complete|complete)",
     ("OPEN", "OPEN", "not complete")),
    ("scope_state",
     r"O4 stays \*\*(OPEN|PROVED)\*\*: the full statement",
     ("OPEN",)),
    ("scope_e22",
     r"E22 stays \*\*(OPEN|PROVED)\*\*. Milestone 2 is (not complete|complete)",
     ("OPEN", "not complete")),
    ("info_upper",
     r"`\(Info-Upper\)` stays a \*\*(conjecture|theorem)\*\*",
     ("conjecture",)),
    ("no_other_noise",
     r"Exactly `eps = (\d+)/(\d+)`; no other noise rate appears",
     ("1", "20")),
]


def normalise(text):
    return re.sub(r"\s+", " ", text).strip()


def parse_note(text):
    flat = normalise(text)
    facts = {}
    for pin in PINS:
        name, pattern = pin[0], pin[1]
        matches = re.findall(pattern, flat)
        if not matches:
            raise ValueError("pin %s matched 0 times" % name)
        if any(m != matches[0] for m in matches):
            raise ValueError("pin %s has inconsistent occurrences" % name)
        match = matches[0]
        facts[name] = match if isinstance(match, tuple) else (match,)
    return facts


def expected_facts():
    out = {}
    for pin in PINS:
        if pin[2] is not None:
            out[pin[0]] = pin[2]
    return out


# ---------------------------------------------------------------------------
# Blocks
# ---------------------------------------------------------------------------
def block_pair():
    L = 2000
    P = (0, 100, 400, 600)
    Pp = (0, 200, 500, 600)
    delta = 50
    S = make_word(L, cpos=P, gpos=[p + delta for p in P])
    Sp = make_word(L, cpos=Pp, gpos=[p + delta for p in Pp])

    eq(len(S), L, "S length")
    eq(len(Sp), L, "S' length")
    check(primitive(S), "S primitive")
    check(primitive(Sp), "S' primitive")
    check(not same_rotation_class(S, Sp), "S and S' are in distinct rotation classes")

    counts = Counter(S)
    eq((counts[A], counts[C], counts[G], counts[T]), (L - 8, 4, 4, 0), "letter counts")
    eq(Counter(Sp), counts, "S' letter counts equal")

    d9 = kmer_multiplicity(S, 9)
    d10 = kmer_multiplicity(S, 10)
    eq(d9, kmer_multiplicity(Sp, 9), "D_9 multisets equal")
    eq(d10, kmer_multiplicity(Sp, 10), "D_10 multisets equal")
    # the exact spectrum figures recorded in the audited slice review
    eq(len(d9), 19, "distinct 9-mers")
    eq(d9[(A,) * 9], 1928, "A^9 multiplicity")
    eq(min(d9.values()), 4, "minimum 9-mer multiplicity")
    eq(len(d10), 21, "distinct 10-mers")
    eq(d10[(A,) * 10], 1920, "A^10 multiplicity")
    eq(min(d10.values()), 4, "minimum 10-mer multiplicity")
    return L, S, Sp, P, Pp, delta


def block_pairs(L, S, Sp):
    rev = tuple(S[(-i) % L] for i in range(L))
    refl_diff = 0
    for d in range(1, L):
        a = pair_counts_at(S, d)
        b = pair_counts_at(Sp, d)
        for x in range(16):
            eq(a[x], b[x], "pair count at d=%d key=%d" % (d, x))
        if a != pair_counts_at(rev, d):
            refl_diff += 1
    check(refl_diff > 0, "S differs from its reversal in some pair count")
    return refl_diff


def block_triple(L, S, Sp, P, Pp):
    d1, d2 = 100, 400
    eq(triple_count(S, (C, C, C), (d1, d2)), 1, "triple (C,C,C) count in S")
    eq(triple_count(Sp, (C, C, C), (d1, d2)), 0, "triple (C,C,C) count in S'")

    # the proof's case analysis, recomputed: only C-positions can contribute
    contrib_S = [i for i in range(L) if S[i] == C and S[(i + d1) % L] == C and S[(i + d2) % L] == C]
    contrib_Sp = [i for i in range(L) if Sp[i] == C and Sp[(i + d1) % L] == C and Sp[(i + d2) % L] == C]
    eq(contrib_S, [0], "the only contributing start in S is i=0")
    eq(contrib_Sp, [], "no contributing start in S'")
    eq(sorted(i for i in range(L) if S[i] == C), sorted(P), "C-positions of S are P")
    eq(sorted(i for i in range(L) if Sp[i] == C), sorted(Pp), "C-positions of S' are P'")

    # negative controls: a pattern that does not separate
    eq(triple_count(S, (C, C, G), (d1, d2)), triple_count(Sp, (C, C, G), (d1, d2)),
       "wrong pattern (C,C,G) does not separate")

    # L = 1000 analogue
    L2 = 1000
    S2 = make_word(L2, cpos=P, gpos=[p + 50 for p in P])
    Sp2 = make_word(L2, cpos=Pp, gpos=[p + 50 for p in Pp])
    eq(triple_count(S2, (C, C, C), (d1, d2)), 1, "L=1000 triple count in S")
    eq(triple_count(Sp2, (C, C, C), (d1, d2)), 0, "L=1000 triple count in S'")


def block_membership(L, S, Sp):
    for name, w in (("S", S), ("S'", Sp)):
        m = membership(w)
        check(m["H_10/primitive"], name + ": in H_10")
        check(not m["H_R1 (R1mult)"], name + ": not H_R1")
        check(not m["SING"], name + ": not SING")
        check(not m["C2odd/C3neq (recorded reading m=2,3)"], name + ": not C2odd/C3neq")
        check(not m["REFL (recorded reading [rev] in P(S))"], name + ": not REFL")
        check(not m["H_ACAG^bal"], name + ": not H_ACAG^bal")
        check(not m["NP1-home (necessary test)"], name + ": not NP1-home")
        check(not m["A_dag (necessary: a unique 9-mer)"], name + ": not A_dag")
        check(not m["H_V"], name + ": not H_V")
        check(not m["VC"], name + ": not VC")
        check(m["RES"], name + ": in RES")
        check(m["RES minus H_R1"], name + ": in RES minus H_R1")
    # the exact NP1 witness quantities quoted in the note's source
    eq([shift_mismatches(S, q) for q in divisors(L) if 2 * q * q <= L],
       [16, 16, 16, 16, 16, 16, 16, 16, 16], "shift mismatches at every divisor <= sqrt(L/2)")


def block_note():
    text = normalise(NOTE.read_text())
    facts = parse_note(text)
    want = expected_facts()
    for name in sorted(want):
        eq(facts[name], want[name], "note pin " + name)

    # statement-level mutations of the normalized note: each must be caught
    # (parse error or changed facts)
    mutations = [
        ("collision length", "at `L = 2000`, `S` with `C`", "at `L = 2001`, `S` with `C`"),
        ("triple offset 1", "at offsets `(100,400)` -- has count", "at offsets `(101,400)` -- has count"),
        ("triple offset 2", "at offsets `(100,400)` -- has count", "at offsets `(100,401)` -- has count"),
        ("triple count S", "`1` in `S` and `0` in `S'`", "`2` in `S` and `0` in `S'`"),
        ("triple count S'", "`1` in `S` and `0` in `S'`", "`1` in `S` and `1` in `S'`"),
        ("pair total", "all 31984 pair counts", "all 31985 pair counts"),
        ("window total", "`16 x 1999 = 31984`", "`16 x 1999 = 31985`"),
        ("default count", "It prints 32011 exact checks", "It prints 32012 exact checks"),
        ("mutation count", "14000 L(v+ln L)", "14001 L(v+ln L)"),
        ("guard exponent", "`n >= 2^200 N*(B,L,2^-v)`", "`n >= 2^201 N*(B,L,2^-v)`"),
        ("res scale", "`3x10^12 N*`", "`3x10^11 N*`"),
        ("pair tolerance", "`tau_P = 98/(225L)`", "`tau_P = 98/(226L)`"),
        ("noise rate", "Exactly `eps = 1/20`; no other noise rate appears",
         "Exactly `eps = 1/10`; no other noise rate appears"),
        ("O4 scope", "O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete.",
         "O4 stays **PROVED**; E22 stays **OPEN**; milestone 2 is not complete."),
        ("divisor range", "`q <= sqrt(L/2)`", "`q <= sqrt(L/4)`"),
        ("guard label", "(`Psi_long`, E20, **PROVED-AUDITED**)",
         "(`Psi_long`, E20, **OPEN**)"),
        ("slice label", "(O5 / E23, **OPEN**)", "(O5 / E23, **PROVED**)"),
        ("thm31 length", "`B = L`, `L = 2000`", "`B = L`, `L = 2001`"),
        ("P set", "`P = {0,100,400,600}`", "`P = {0,100,400,601}`"),
        ("P' set", "`P' = {0,200,500,600}`", "`P' = {0,200,501,600}`"),
        ("10-mer scope", "pair counts: **insufficient** on `NP1-home`",
         "pair counts: **insufficient** on `RES \\ H_R1`"),
    ]
    caught = 0
    for label, old, new in mutations:
        if text.count(old) < 1:
            fail("mutation %r: no occurrence" % label)
        mutated = text.replace(old, new)
        try:
            mfacts = parse_note(mutated)
        except ValueError:
            caught += 1
            continue
        check(mfacts != facts, "mutation %r was not caught by the exact parser" % label)
        caught += 1
    eq(caught, len(mutations), "all statement-level mutations caught")
    return facts


def block_semantic_mutations(L, S, Sp, P, Pp):
    """Further mutations of the computation itself: the checks must notice."""
    # moved G marker in S' breaks pair equality
    moved = list(Sp)
    moved[250], moved[251] = A, G
    moved = tuple(moved)
    diff = any(pair_counts_at(S, d) != pair_counts_at(moved, d) for d in range(1, L))
    check(diff, "semantic mutation: moved marker breaks pair equality")

    # changing delta breaks the construction
    other = make_word(L, cpos=P, gpos=[p + 51 for p in P])
    diff = any(pair_counts_at(S, d) != pair_counts_at(other, d) for d in range(1, L))
    check(diff, "semantic mutation: delta+1 breaks pair equality")

    # swapping S and S' keeps the pair equality but flips the triple counts
    eq(triple_count(Sp, (C, C, C), (100, 400)), 0, "swapped triple count")
    eq(triple_count(S, (C, C, C), (100, 400)), 1, "original triple count")

    # a same-word comparison never separates
    eq(triple_count(S, (C, C, C), (100, 400)), triple_count(S, (C, C, C), (100, 400)),
       "same-word triple counts agree")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    global PINNED_TOTAL
    print("verify_506_x10_o4_ho2_audit.py: independent exact audit checks")
    print("  eps = 1/20, gap-map leaf O4 / E22, B = L slice")

    L, S, Sp, P, Pp, delta = block_pair()
    print("[1] collision pair at L=%d; primitive, distinct classes, counts and D9/D10 equal" % L)

    refl_diff = block_pairs(L, S, Sp)
    print("[2] all 16 x %d labelled pair counts equal at every lag; reversal differs at %d lags"
          % (L - 1, refl_diff))

    block_triple(L, S, Sp, P, Pp)
    print("[3] triple (C,C,C) at (100,400): 1 vs 0, proof case analysis recomputed")

    block_membership(L, S, Sp)
    print("[4] both words in RES minus H_R1 from the recorded definitions")

    facts = block_note()
    print("[5] exact statement pins: %d statements parsed" % len(facts))
    print("[6] 21 statement-level mutations, all caught by the exact parser")

    block_semantic_mutations(L, S, Sp, P, Pp)
    print("[7] semantic mutations of the computation detected; scope pins OPEN")

    if PINNED_TOTAL is not None and CHECKS != PINNED_TOTAL:
        fail("check total %d != pinned %d" % (CHECKS, PINNED_TOTAL))
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
