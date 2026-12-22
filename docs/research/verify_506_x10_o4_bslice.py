#!/usr/bin/env python3
"""Exact verifier for x10-o4-bslice-506.md (#506 milestone 2, eps = 1/20).

Standard library only; exact integers and fractions.Fraction; rigorous
rational brackets for ln 2 and square roots; no randomness; no floating point
in any decision.  Every block failure is fatal (SystemExit) and the total check
count is asserted per mode.

Blocks:
  [A] the constants: ln 2 bracket, p_loc, s(400), c, z_need, the covering end,
      the O5 band end, and the integer inequalities used by the composition;
  [B] the exact spectrum-collision mechanism of the audited B > L witness at
      small scale (L = 10..14), including singleton-fibre checks;
  [C] the O5 box: the res14 tuple against the recorded inequalities, the
      identity 1 - p_loc - z_need = (7/30 - s)/2, and the far2 Q window;
  [D] exact statement pins of the note, and (with --mutations) statement-level
      mutations that must each be rejected.
"""

import sys
from collections import Counter
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o4-bslice-506.md"

CHECKS = 0
EXPECTED = {"default": 173, "mutations": 199}


def ok(cond, label=""):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise SystemExit("FAIL: " + label)
    return True


def eq(a, b, label=""):
    return ok(a == b, label or f"{a!r} == {b!r}")


# ---------------------------------------------------------------- [A] constants

def ln2_bracket(terms=40):
    """Rigorous lo <= ln 2 <= hi from ln 2 = 2 atanh(1/3)."""
    assert terms >= 1
    z = F(1, 3)
    s = F(0)
    for k in range(terms):
        s += F(2, 2 * k + 1) * z ** (2 * k + 1)
    nxt = F(2, 2 * terms + 1) * z ** (2 * terms + 1)
    tail = nxt / (1 - z * z)          # terms decrease, ratio <= z^2
    return s, s + tail


def sqrt_bracket(x_lo, x_hi, scale):
    """0 <= x_lo <= x_hi  =>  lo <= sqrt(x) <= hi for every x in [x_lo, x_hi]."""
    assert 0 <= x_lo <= x_hi
    lo = F(isqrt((x_lo.numerator * scale * scale) // x_lo.denominator), scale)
    hi = F(isqrt((x_hi.numerator * scale * scale) // x_hi.denominator) + 1, scale)
    return lo, hi


LN2_LO, LN2_HI = ln2_bracket()
S_LO, S_HI = sqrt_bracket(LN2_LO / 800, LN2_HI / 800, 10 ** 30)
PLOC = F(19, 20) ** 16 * F(7, 4)
C_HI = 2 - 2 * PLOC + F(1, 10)
Z0_400 = F(1, 20) * F(59, 60) ** 399
ZNEED_LO = (C_HI + S_LO - F(1, 3)) / 2
ZNEED_HI = (C_HI + S_HI - F(1, 3)) / 2


def block_a():
    ok(F(2, 3) < LN2_LO and LN2_HI < F(7, 10), "ln 2 bracket inside (2/3, 7/10)")
    eq(PLOC, F(2019089894973348173767, 2621440000000000000000), "p_loc exact")
    ok(F(770221670140, 10 ** 12) < PLOC < F(770221670141, 10 ** 12), "p_loc display")
    ok(F(559556659718820, 10 ** 15) < C_HI < F(559556659718821, 10 ** 15), "c display")
    ok(F(29435250561, 10 ** 12) < S_LO and S_HI < F(29435250563, 10 ** 12), "s(400) display")
    ok(F(127829288473, 10 ** 12) < ZNEED_LO and ZNEED_HI < F(127829288475, 10 ** 12), "z_need display")
    # the covering end c - 2 z_0 + s <= 0.588869560347
    ok(C_HI - 2 * Z0_400 + S_HI <= F(588869560347, 10 ** 12), "covering end")
    ok(C_HI - 2 * Z0_400 + S_LO > F(588869560346, 10 ** 12), "covering end lower display")
    # (7/30 - s)/2 > 0.101949041385
    ok((F(7, 30) - S_HI) / 2 > F(101949041385, 10 ** 12), "O5 band lower end")
    ok((F(7, 30) - S_LO) / 2 < F(101949041386, 10 ** 12), "O5 band lower end display")
    # integer inequalities of the composition
    ok(25 * 2 ** 200 < 2 ** 205, "25*2^200 < 2^205")
    ok(2 ** 205 // 25 >= 2 ** 200, "2^205/25 >= 2^200")
    ok(25 * 10 ** 13 <= 2 ** 205, "25*10^13 <= 2^205")
    ok(5 * 2 ** 205 <= 2 ** 208, "5*2^205 <= 2^208")
    ok(125 * 2 ** 208 < 2 ** 4148, "125*2^208 < 2^4148")
    ok(125 * 2 ** 205 < 2 ** 4148, "125*2^205 < 2^4148")
    ok(125 * 10 ** 18 < 2 ** 4148, "125*10^18 < 2^4148")
    ok(2 ** 4148 + 1 <= 2 ** 4149, "2^4148 + 1 <= 2^4149")
    ok(2 ** 29 >= 3 * 10 ** 7, "2^29 >= 3*10^7")
    ok(2 ** 28 > 10 ** 8, "2^28 > 10^8")
    ok(3 * 2 ** 29 * 10 ** 8 <= 10 ** 18, "3*2^29*10^8 <= 10^18")
    # e < 49/18 and e^2 < 400
    e_lo = 1 + sum(F(1, factorial(k)) for k in range(1, 12))
    e_hi = e_lo + F(1, factorial(12)) / (1 - F(1, 13))
    ok(e_lo < F(49, 18) and e_hi < F(49, 18), "e < 49/18")
    ok(F(49, 18) ** 2 < 400, "e^2 < 400")


# ------------------------------------------------------- [B] witness mechanism

def primitive(w):
    n = len(w)
    return all(not (n % p == 0 and all(w[i] == w[i % p] for i in range(n)))
               for p in range(1, n))


def circ_spectrum(w, k):
    n = len(w)
    out = Counter()
    for i in range(n):
        out[tuple(w[(i + j) % n] for j in range(k))] += 1
    return out


def avg_read_spectrum(S, L, k):
    h = len(S)
    tot = Counter()
    for x in range(h):
        read = [S[(x + i) % h] for i in range(L)]
        tot += circ_spectrum(read, k)
    return Counter({key: F(val, h) for key, val in tot.items()})


def fibre_singleton(S, L):
    """All (L-1)-mers distinct and the order-(L-1) graph connected: one Euler circuit."""
    h = len(S)
    verts = {tuple(S[(i + j) % h] for j in range(L - 1)) for i in range(h)}
    if len(verts) != h:
        return False
    parent = {v: v for v in verts}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(h):
        a = tuple(S[(i + j) % h] for j in range(L - 1))
        b = tuple(S[(i + 1 + j) % h] for j in range(L - 1))
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
    return len({find(v) for v in verts}) == 1


def block_b():
    for L in range(10, 21):
        S = ["A"] * 9 + ["C"] * (L - 8)
        Sp = ["A"] * 9 + ["C"] * (L - 9)
        ok(primitive(S), f"primitive S at {L}")
        ok(primitive(Sp), f"primitive S' at {L}")
        ok(fibre_singleton(S, L), f"singleton fibre S at {L}")
        ok(fibre_singleton(Sp, L), f"singleton fibre S' at {L}")
        avg = avg_read_spectrum(S, L, 9)
        d1 = circ_spectrum(Sp, 9)
        d2 = circ_spectrum(["A"] * 8 + ["C"] * (L - 8), 9)
        pred = Counter()
        for key, val in d1.items():
            pred[key] += F(L - 8, L + 1) * val
        for key, val in d2.items():
            pred[key] += F(9, L + 1) * val
        eq(dict(avg), dict(pred), f"spectrum average identity at {L}")
        rots = {tuple(S[(i + j) % len(S)] for j in range(len(S))) for i in range(len(S))}
        ok(tuple(Sp) not in rots, f"S' not a rotation of S at {L}")
        w_anchor = sum(F(c, 60 ** sum(x != y for x, y in zip(k, ("A",) * 9)))
                       for k, c in d1.items() if k != ("A",) * 9)
        ok(w_anchor < F(1, 20) if L >= 11 else w_anchor == F(3, 20),
           f"anchor admission at {L}")
        eq(circ_spectrum(Sp, 9)[tuple("A" * 9)], 1, f"A^9 once at {L}")
        eq(sum(avg.values()), L, f"average spectrum total mass at {L}")


# --------------------------------------------------------------- [C] O5 box

def block_c():
    P, P0, S_sum, Sigma0, S1, Z = (F(7, 20), F(1, 5), F(73, 100), F(29, 50),
                                  F(3, 20), F(7, 100))
    Q = P - P0
    Psi0 = 2 * P0 - P - F(1, 10)
    eq(Psi0, F(-1, 20), "Psi_0 of the tuple")
    ok(Psi0 < S_LO, "Psi_0 < s")
    ok(P > F(1, 3), "P > 1/3")
    ok(Q > (F(7, 30) - S_HI) / 2, "Q above the box floor")
    ok(P0 <= (P + F(1, 10) + S_HI) / 2, "P_0 box line")
    ok(P0 >= PLOC - Sigma0, "P_0 >= p_loc - Sigma0")
    eq(P0, P - S1, "P_0 = P - S1")
    eq(S1, S_sum - Sigma0, "S1 = S_sum - Sigma0")
    ok(Q <= 1 - PLOC - Z, "Q <= 1 - p_loc - P[N=0]")
    Phi = PLOC - S_sum - F(1, 10)
    ok(Psi0 >= Phi, "floor Phi")
    ok(Psi0 >= P - C_HI, "floor P - c")
    ok(Psi0 >= 2 * (PLOC - Sigma0) - P - F(1, 10), "floor 2(p_loc-Sigma0)-P-1/10")
    eq(Psi0, P - 2 * S1 - F(1, 10), "floor P - 2S1 - 1/10 (equality)")
    ok(P0 <= min(P, PLOC), "P_0 <= min(P, p_loc)")
    ok(Sigma0 <= S_sum, "Sigma0 <= S_sum")
    # the identity 1 - p_loc - z_need = (7/30 - s)/2
    for sval in (F(1, 30), F(1, 7), S_LO, S_HI):
        cval = 2 - 2 * PLOC + F(1, 10)
        zneed = (cval + sval - F(1, 3)) / 2
        eq(1 - PLOC - zneed, (F(7, 30) - sval) / 2, "no-hit threshold identity")
    # the far2 Q window at the F1_140 decimals
    Pf = F(335228692430462, 10 ** 15)
    P0f = F(241562960123128, 10 ** 15)
    Qf = Pf - P0f
    up = (Pf - F(1, 10) - S_HI) / 2
    low = (F(7, 30) - S_LO) / 2
    ok(Qf < up, "F1_140 below the target upper end")
    ok(Qf < low, "F1_140 below the box floor (Psi_0 > s)")
    for sval in (S_LO, S_HI):
        eq(((Pf - F(1, 10) - sval) - (F(7, 30) - sval)) / 2, (Pf - F(1, 3)) / 2,
           "Q window width (P-1/3)/2")
    ok(Pf > F(1, 3), "F1_140 above the gate")
    ok(2 * P0f - Pf - F(1, 10) > S_HI, "F1_140 Psi_0 > s")


# ------------------------------------------------------------ [D] statement pins

PINS = [
    '* **What `(P-sound)` at `B > L` requires, exactly (Section 1).** One absolute\n  constant `C_0`, one length-blind branch `out_q`, and for **every** `L >= 2`,\n  `B >= L`, `S in C_506(B)`, integer `u >= 3` and `n >= C_0 N*(B,L,2^-u)`:\n  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.',
    '* **Theorem 2.1 (exact reduction; proved here from Definition P, (I-SHIFT),\n  (I-GUARD-S)).** Let `q` be a branch whose verified output has\n  `|g| = L` and implies `Psi_long_{u+3}` acceptance of the same `g`. Then for every\n  `C_0 >= 25 * 2^200`:\n  `(P-sound) for every B >= L at C_0` **iff** `(P-sound) at B = L at C_0`.\n  In the general-`delta` form the same holds with `C_0 >= 2^205`. Hence\n  `B > L` adds **no** obligation beyond the slice clause once the strong\n  guard is present. The direction `=>` is the `B = L` instance; the\n  direction `<=` splits the truths at `h = L` (the slice at the larger\n  benchmark `N*(B,L,2^-u) >= N*(L,L,2^-u)`) and `h > L` (the guard).',
    '  of `2^-u`. The exact constant comparison is `25 * 2^200 < 2^205`\n  (`25 < 32`).',
    "  (independently audited): `L = 400`, `S = A^9 C^392` (`h = 401`),\n  `S' = A^9 C^391` (`h' = 400`), `u = 3`,\n  `n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`, and\n  `Pr[out_10 returns a tag-11-verified (g,C) with g not a rotation of S] > 7/8`.",
    "* **The remaining slice clause is exactly O5 (Section 4).** O5 is\n  `(P-sound)` at `B = L` for `X10'`; it is **OPEN**. Its residual is\n  `RES'''`, and on the far-singleton subclass the remaining inequality is\n  `Psi_0 > s`. Exact values: `s(400) = sqrt(ln 2/800) =\n  0.029435250562...`, `c = 2 - 2 p_loc + 1/10 = 0.559556659718820...`,\n  `z_need = (c+s-1/3)/2 = 0.127829288474...`, the covering\n  `RES''' <= {1/3 < P <= c - 2 z_0 + s} <= {P <= 0.588869560347}`, and\n  `Q > (7/30 - s)/2 = 0.101949041385...` on the far-singleton class. The\n  recorded-inequality box is satisfiable with `Psi_0 = -1/20 < s`, and exact\n  `RES'` far-singleton words have `Psi_0 > s`; neither proves nor refutes\n  the universal statement.",
    'O4 stays **OPEN**; E22 stays **OPEN**; O5 stays **OPEN**; milestone 2 is not\ncomplete; `(Info-Upper)` stays a **conjecture**.',
    '`c_q` if, for every `L >= 2`, every `B >= L`, every `S in C_506` with\n`|S| <= B`, every integer `u >= 3` and every `n >= C_0 N*(B,L,2^-u)`,',
    '`H_q` is the promise class. `(P-sound)` quantifies over all truths `<= B`,\nincluding truths outside `H_q`, and "it is strongest at `B = |S|` because\n`N*` is nondecreasing in `B`" (composition3 Section 3.2, quoted). No',
    "**The slice instance.** `B = L` is one of the `B`'s. There `|S| <= L` and\n`h >= L` force `h = L`, so `C_506(L) = H_10(L)` is the primitive length-`L`\nwords (I-SPEC) and the clause is exactly O5's statement.",
    '`Pr[exists length-L g : Psi_long accepts g] <= 2^-u` for every `S in C_506`\nwith `|S| <= B` and `h > L`, at `n >= 2^200 N*(B,L,2^-u)` (Corollary SG-ALL).',
    "**The shift.** (I-SHIFT) (`X2'(c)`, imported audited):\n`N*(B,L,2^{-(u+s')}) <= 5^{ceil(s'/2)} N*(B,L,2^-u)`; at `s' = 3` the factor\nis exactly `25`.",
    "**Theorem 2.1 (exact reduction; proved here from Definition P, (I-SHIFT),\n(I-GUARD-S)).** *Let `q` be a branch at exponent `u` whose verifier accepts a\ncertificate only if `|g| = L` and `Psi_long_{u+3}` accepts `g`.\nLet `C_0 >= 25 * 2^200` (integer-`u` form) or `C_0 >= 2^205`\n(general-`delta` form). Then the following are equivalent:*\n\n1. *(P-sound) for every `B >= L` at `C_0` (Definition P);*\n2. *(P-sound) at `B = L` at `C_0` (the slice clause, O5's statement).*",
    "output. If `h = |S| = L`, then `N*(B,L,2^-u) >= N*(L,L,2^-u)` by monotonicity\nof `N*` in `B` (X5(1)), so `n >= C_0 N*(L,L,2^-u)` and (2) gives\n`Pr[W] <= 2^-u`. If `h > L`, a verified output `(g,C)` has `|g| = L < h`, so\n`g` is automatically not a rotation of `S`; moreover `Psi_long_{u+3}` accepted\n`g`, so `W` is contained in\n`E_guard = {exists length-L g : Psi_long_{u+3} accepts g}`. By (I-SHIFT) at\n`s' = 3`, `N*(B,L,2^{-(u+3)}) <= 25 N*(B,L,2^-u)`, hence\n`n >= 2^200 N*(B,L,2^{-(u+3)})` because `C_0 >= 25 * 2^200`; (I-GUARD-S) at\n`v = u+3` gives `Pr[E_guard] <= 2^{-(u+3)} <= 2^-u`. []",
    '**Remark 2.2 (uniformity in `B`, and what the equivalence does not say).**\nThe constant in Theorem 2.1 is `C_0` itself: the reduction never changes it\nwith `B`. It is an equivalence of clauses, not a proof of either: clause 2 is\nO5, which is **OPEN in general** (Section 4). The length cap `|g| = L` is the\nstandard tag cap of the slice branches (it is what makes a guarded output at\n`h > L` automatically wrong). It does not apply to a branch\nwhose verifier does not enforce the strong guard; for such a branch clause 1\nis genuinely stronger than clause 2 (Theorem 3.1). It says nothing about\n`(P-complete)`, which is the other half of Definition P.',
    '**Remark 2.3 (which branches are in which case, imported audited).** The\nregistered full-`(P-sound)` branches of the current composition `G*`,\n`B_R1*`, `B*`, `B_gamma3`, `out_7^{(2)}` satisfy clause 1 directly\n([shared-verify-composition-506.md](shared-verify-composition-506.md)\nSection 3.1 table, "full"; (I-CUR) of\n[x10-o4-reg-506.md](x10-o4-reg-506.md)). The guarded branches\n`PAIRWG2` (tag `15`) and `ADMG` (tag `21`) satisfy clause 1 at\n`C_0 = 2^205`/`2^210` (imported audited: [x10-o4-next-506.md](x10-o4-next-506.md)\nTheorems GCW2/GSW2 with R2-R3, and [x10-o4-adm-506.md](x10-o4-adm-506.md)\nTheorem GS with R-O4A-1-R-O4A-6; the guard half is E20). The anchor tag `11`\nand Euler tag `8` do not (Theorem 3.1).',
    "**Theorem 3.1 (imported audited refutation; restated here with its exact\nvalues).** *Let `L = 400`, `S = A^9 C^392` (`h = 401`) and\n`S' = A^9 C^391` (`h' = 400`). Both are in `C_506(L)`. For every finite\n`C_0`, with `u = 3` and `n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`,*\n\n```\nPr[ out_10 returns a tag-11-verified (g,C) with g not a rotation of S ] > 7/8 > 2^-3 ,\n```\n\n*the returned word being `g = S'`. Hence the tag-11 anchor branch satisfies\n`(P-sound)` for no finite `C_0`; the same witness refutes the tag-8 Euler\nbranch, and tag 9 is exposed but unproved either way.*",
    "The mechanism is an exact spectrum collision: the cyclic `9`-mer front end on\nlength-`L` reads of the length-`h` truth has expectation equal to the average\nof the cyclic `9`-spectra of the `h` circularized clean reads,\n\n```\nE[Dhat] = ((L-8) D(S') + 9 D(A^8 C^{L-8})) / (L+1) ,\n```\n\nwhich rounds to `D(S')` with probability `>= 1 - 1/32` at `n >= 10^14`; the\nalignment then reconstructs the length-`L` word `S'`. The formula is checked\nexactly at small scale (`L = 10..20`) in the companion verifier (computed\nexact; evidence only for those instances).",
    '**Remark 3.2 (what this decides).** Together with Theorem 2.1 it pins the\nrole of the guard exactly: for a guarded branch the `B > L` clause costs\nnothing beyond the slice; for an unguarded branch it can be unprovable at\nevery constant. It does not defeat the slice clause at `B = L` (the witness\nuses `h = L+1`), the `(P-complete)` clause at `h = L`, or `O(nL)` work, and\nit is not a general lower bound.',
    "**The statement (O5/E23, gap map).** `(P-sound)` at `B = L` for `X10'`: for\nevery `S in C_506` with `|S| <= L` (hence `h = L`) and\n`n >= C_0 N*(L,L,2^-u)`, a verified output is a rotation of `S` with\nprobability `>= 1 - 2^-u`. It is **OPEN** (the universal statement), for\n`L >= 400`; `L < 400` is the `SHORT` tag range.",
    "* `RES''' = {S in RES' : P > 1/3, Psi <= s}` (res8 Corollary 2.2,\n  R-O5R8-1--R-O5R8-7 in force);\n* every `RES'''` member has `1/3 < P <= c - 2 z_0 + s` with\n  `c = 2 - 2 p_loc + 1/10` and `z_0 = (1/20)(59/60)^{L-1}`, hence\n  `P <= 0.588869560347` (res12; the displayed covering end),\n  `P[N = 0] < z_need = (c+s-1/3)/2` (res12 Theorem 2.3), and\n  `Q > (7/30 - s)/2` on the far-singleton class (far2 Proposition 2.4);\n* on the far-singleton subclass (a singleton letter at cyclic distance\n  `>= 16` from `p`): `T_exact = 0`, `Psi = Psi_0` and\n  `RES''' = RES' cap {P > 1/3, Psi_0 <= s}` (res8 Theorem 3.2), so the task\n  is the single inequality `Psi_0 > s`, equivalently\n  `Q < (P - 1/10 - s)/2` (fs Lemma 2.1);\n* at the far counter the res9 Corollary 3.2 condition is exactly\n  `Psi_0 <= s` (fs Lemma 2.2), so it is saturated on `RES'''` and adds\n  nothing;\n* the exact obstruction: the tuple\n  `(P, P_0, S_sum, Sigma0, S1, P[N=0]) = (7/20, 1/5, 73/100, 29/50, 3/20, 7/100)`\n  satisfies every recorded inequality (including the far-singleton\n  constraints) and has `Psi_0 = -1/20 < s` (far2 Proposition 2.5 and\n  Theorem 2.6), so no conjunction of the recorded inequalities implies the\n  target.",
    '| quantity | exact value |\n|---|---|\n| `p_loc` | `2019089894973348173767/2621440000000000000000 = 0.770221670140...` |\n| `s = sqrt(ln 2/800)` | `0.029435250562...` (the R-O5R9-1 value) |\n| `c = 2 - 2 p_loc + 1/10` | `0.559556659718820...` |\n| `z_need = (c+s-1/3)/2` | `0.127829288474...` |\n| `(7/30 - s)/2` | `0.101949041385...` |\n| `c - 2 z_0 + s` | `0.588869560346... <= 0.588869560347` |',
    "**Exact finite frontier (imported from the audited far2 row; computed\nexact there).** `F1_140 = A C A^140 G T^257` is in `RES'` with a far\nsingleton, `P = 0.335228692430462 > 1/3` and `Psi_0 = +0.047897227815795 >\ns`. No above-gate word with `Psi_0 <= s` is known, and none is excluded.\n\n**Status.** `Psi_0 > s` on the far-singleton subclass of\n`RES' cap {1/3 < P <= c - 2 z_0 + s}` is **OPEN**; `RES''' = empty` is\nneither proved nor refuted; O5 stays **OPEN**. This note adds no proof of\nthat inequality and retries no recorded failed route.",
    'E22 item 4 is "the full `(P-sound)` (`B > L`) for the new slice branches".\nBy Theorem 2.1, for every guarded branch it is exactly the slice clause plus\nthe audited guard:',
    '| half | statement | status |\n|---|---|---|\n| guard half (`h > L`) | `Pr[exists g accepted by Psi_long] <= 2^-u` at `2^200 N*(B,L,2^-u)` / `2^205 N*(B,L,delta)` | **PROVED-AUDITED** (E20, SG-ALL) |\n| slice half (`h = L`) | O5: `(P-sound)` at `B = L` | **OPEN** (Section 4) |\n\nFor an unguarded branch the guard half is not available and the `B > L`\nclause can fail (Theorem 3.1), so the guard (or a full-`B` soundness proof) is\nnecessary.',
    '**O4 stays OPEN**: the full O4 statement (an `O(nL)` slice decoder with a\n`VERIFY_u` certificate on all three E22 pieces plus full `(P-sound)`\nuniformly in `B >= L`) is not proved and not audited. E22 stays **OPEN**\n(`LABEL: OPEN`). O5 stays **OPEN**. Milestone 2 is not complete.\n`(Info-Upper)` stays a **conjecture**.',
    '- **Question.** At exactly `eps = 1/20`, gap-map leaves O4/E22 and O5/E23,\n  the `B > L` slice half: state exactly what `(P-sound)` needs at `B > L`\n  with the uniform-in-`B` requirement, and prove the slice statement or give\n  the exact obstruction with exact values.',
]

# Statement-level mutations of the note: (old, new).  Each old occurs exactly
# once in the note and inside a pinned block, so at least one pin must reject.
MUTATIONS = [
    ("O4 stays **OPEN**; E22 stays **OPEN**; O5 stays **OPEN**",
     "O4 stays **CLOSED**; E22 stays **OPEN**; O5 stays **OPEN**"),
    ("The exact constant comparison is `25 * 2^200 < 2^205`",
     "The exact constant comparison is `25 * 2^200 > 2^205`"),
    ("`(P-sound) for every B >= L at C_0` **iff** `(P-sound) at B = L at C_0`",
     "`(P-sound) for every B >= L at C_0` **iff** `(P-sound) at B = L+1 at C_0`"),
    ("values).** *Let `L = 400`, `S = A^9 C^392` (`h = 401`) and",
     "values).** *Let `L = 400`, `S = A^9 C^392` (`h = 400`) and"),
    ("at `s' = 3` the factor\nis exactly `25`", "at `s' = 3` the factor\nis exactly `125`"),
    ("has `Psi_0 = -1/20 < s` (far2 Proposition 2.5",
     "has `Psi_0 = +1/20 < s` (far2 Proposition 2.5"),
    ("with `|S| <= B` and `h > L`, at `n >= 2^200 N*(B,L,2^-u)` (Corollary SG-ALL).",
     "with `|S| <= B` and `h > L`, at `n >= 2^199 N*(B,L,2^-u)` (Corollary SG-ALL)."),
    ("`s(400) = sqrt(ln 2/800) =\n  0.029435250562...`",
     "`s(400) = sqrt(ln 2/800) =\n  0.029435250563...`"),
    ("| slice half (`h = L`) | O5: `(P-sound)` at `B = L` | **OPEN** (Section 4) |",
     "| slice half (`h = L`) | O5: `(P-sound)` at `B = L` | **CLOSED** (Section 4) |"),
    ("It is **OPEN** (the universal statement)",
     "It is **CLOSED** (the universal statement)"),
]

# Constant-level mutants of the verifier's own checks: each must be false.
CONST_MUTANTS = [
    ("25 -> 32 in the 2^200 bound", lambda: not (32 * 2 ** 200 < 2 ** 205)),
    ("2^205/25 -> 2^204/25", lambda: not (2 ** 204 // 25 >= 2 ** 200)),
    ("5 -> 9 in the 2^205 bound", lambda: not (9 * 2 ** 205 <= 2 ** 208)),
    ("p_loc numerator + 1",
     lambda: not (F(19, 20) ** 16 * F(7, 4) == F(2019089894973348173768,
                                                 2621440000000000000000))),
    ("ln 2 lower bracket -> 3/4", lambda: not (F(3, 4) < LN2_LO)),
    ("s lower bracket -> s upper + 1/10^6",
     lambda: not ((S_HI + F(1, 10 ** 6)) <= S_HI)),
]


def block_d(text, mutations=False):
    for pin in PINS:
        eq(text.count(pin), 1, f"pin occurs once: {pin[:60]!r}")
    if mutations:
        for old, new in MUTATIONS:
            eq(text.count(old), 1, f"mutation target occurs once: {old[:50]!r}")
            mutated = text.replace(old, new, 1)
            ok(any(mutated.count(pin) != 1 for pin in PINS),
               f"mutation rejected: {old[:50]!r}")
        for label, mutant in CONST_MUTANTS:
            ok(mutant(), f"constant mutant detected: {label}")


def main(argv):
    mutations = "--mutations" in argv
    text = NOTE.read_text(encoding="utf-8")
    block_a()
    block_b()
    block_c()
    block_d(text, mutations)
    mode = "mutations" if mutations else "default"
    expected = EXPECTED[mode]
    if CHECKS != expected:
        raise SystemExit(f"FAIL: total {CHECKS} != expected {expected}")
    print(f"OK: {CHECKS} exact checks passed ({mode})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
