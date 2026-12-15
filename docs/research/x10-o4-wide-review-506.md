# Independent audit of `x10-o4-wide-506.md`: the widened guarded pair decoder `PAIRWG_u` on `WIDE` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repair R1, applied to the
audited note on this branch; not Lean-checked; no milestone completion;
no general lower bound.** Session 50, 2026-12-15, branch
`research/506-s50-o4wideaudit-20261215`, based on
`origin/research/506-s50-o4wide-20261215` (`0d306ae9`) with
`origin/optimal-noisy` merged first. I did not write the audited note
and I did not reuse its verifier code. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Audited note: [x10-o4-wide-506.md](x10-o4-wide-506.md), author verifier
`verify_506_x10_o4_wide.py` (207 recorded checks, all passing on this
branch).

Companion finite verifier of this audit:
[`verify_506_x10_o4_wide_audit.py`](verify_506_x10_o4_wide_audit.py)
(written from the definitions, sharing no code with the author's
verifier; standard library and `fractions.Fraction`; exact integer and
rational arithmetic; no randomness; no floating point in any decision).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only),
**repair**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The three `WIDE` subclasses; `WIDE` strictly contains `H_300`; `S_U^(L) in WIDE` exactly at every `L >= 2000` | **PASS with repair R1** (implicit position range) |
| 2 | `PAIRW`: classification logic in both marker orders and for four markers; variance to lag `1000` with `d <= L/2`; slice gate `20000 L(v+2) <= 2*10^12 N*`; cross-exclusion identity `L + a1` | **PASS** |
| 3 | `(P-complete)` on `WIDE` at `N_q^G = 2^29 L(u+3+ceil(log2 L)) <= 10^18 N*`; full `(P-sound)` via the guard for all `B >= L` at `2^205`/`2^210` | **PASS** |
| 4 | Worst-case `PAIRW` work `<= 11100 nL` (every input) and length blindness | **PASS** |
| 5 | Scope: O4 stays OPEN, nothing upgraded beyond what is proved | **PASS** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1 (applied on this review branch); every packet item passes after the repair.>>

## 1. Method and scope

I read the audited note in full, the goal scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) §3.2 (with
§1.1-1.3), the O4 entry of [m2-gap-map-506.md](m2-gap-map-506.md) and
the O4 statement of [m2-plan-506.md](m2-plan-506.md), and the notes
this packet builds on:

* [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) with its audit
  [x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md)
  (PASS with repair R1: the mean law, the `17/L` variance, the
  `604`-test union budget, the slice soundness, `S_U in H_300`);
* [x10-o4-hguard-506.md](x10-o4-hguard-506.md) with its audit
  [x10-o4-hguard-review-506.md](x10-o4-hguard-review-506.md)
  (PASS with repairs R1-R2: the guard composition at exponent `u+3`,
  `N_q^G <= 10^18 N*`, `h = L` and `h > L` cases, `2^205`/`2^210`);
* the located-vote obstruction [x10-o4-decoder-506.md](x10-o4-decoder-506.md)
  with its audit [x10-o4-decoder-review-506.md](x10-o4-decoder-review-506.md)
  (PASS with repairs R1-R3);
* the `Psi_long` source [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
  with [full-read-bl-guard-long-audit-506.md](full-read-bl-guard-long-audit-506.md),
  and [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
  with [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md),
  at their audited constants `(2^29, 2^200)` / `2^205`;
* the `S_U` membership [x10-pu-remainder-506.md](x10-pu-remainder-506.md)
  with [x10-pu-remainder-audit-506.md](x10-pu-remainder-audit-506.md)
  (PASS with repairs R-A1-R-A7).

Then I re-derived every new lemma from the definitions and recomputed
the exact claims with my own code
([`verify_506_x10_o4_wide_audit.py`](verify_506_x10_o4_wide_audit.py)):

* the combination constants and the `u+3` error budgets;
* the variance bound at **every** lag `1..1000` for
  `L = 2000, 2001, 2048, 4096`, the two Bernstein coefficients and the
  affine exponent comparisons for `v = 3..1999`;
* literal instances of all three subclasses at `L = 2000, 2001, 2048`
  (multiplicities, `N_d` present sets over the scanned ranges,
  containment, strictness, disjointness, and both cross-exclusion
  identities);
* a scaled analogue of the **whole** `PAIRW` decision logic: for
  `L = 120`, `D_A = 30`, `D_B = 9`, minimum gap `5`, every class word
  of the three types (900 TCG, 900 TGC, 125 H4) yields exactly one
  candidate, of the right type, equal to the rotation; and an
  exhaustive soundness enumeration at `L = 20`, `D_A = 6`, `D_B = 4`,
  minimum gap `3`, over all `6840` words with the `A*` multiplicities
  and all `58140` words with the `B*` multiplicities, where every
  defined candidate equals the `T`-at-`0` rotation.

Taken as imported at their audited scopes (not re-proved here):
Definition P/V, `X5(1)`/`X5(3)`, `X2'(c)`, the slice mean and letter
variance laws, `(I-GUARD-C/S/RT)`, and the `S_U`/`E_16` memberships.

## 2. Item 1: the classes (PASS with repair R1)

**Definitions.** `WIDE = H1000^TCG u H1000^TGC u H4_151,300`, all with
`L >= 2000`. The two `H1000` subclasses have multiplicities
`(L-3,1,1,1)` with `T` at `0` and, respectively, `C` then `G` or `G`
then `C` at directed gaps at most `1000`; `H4_151,300` has
multiplicities `(L-4,2,1,1)` with the markers in increasing order from
`T` equal to `C, G, C` at three gaps in `[151,300]`. I checked these
are exactly the intended sets and that each word is determined up to
rotation by its gaps.

**Containment and strictness.** `H_300` is the nonloc class with the
same `(L-3,1,1,1)` multiplicities and `T -> C, C -> G` gaps in
`[1,300]`; it is literally `H1000^TCG` with `300` in place of `1000`.
Hence `H_300 subset H1000^TCG subset WIDE`. Strictness is witnessed
literally: gaps `(301,301)` at `L = 2000` are in `H1000^TCG` but not
`H_300`; a four-marker word (e.g. gaps `(200,200,200)`) has `m_C = 2`
and lies outside both `H1000` subclasses. My verifier checks these
words, their multiplicities and their present sets.

**Disjointness.** `H1000^TCG cap H1000^TGC = empty` because the cyclic
marker order from the unique `T` differs; both are disjoint from
`H4_151,300` because `m_C = 1` there versus `2`. My verifier checks
this on a parameter grid at `L = 2000` through literal membership
predicates.

**`S_U^(L)`.** `S_U^(L)` is `T, C, G` at `0, 100, 300` and `A`
elsewhere; its gaps are `100, 200 in [1,300]`, so it lies in `H_300`
and hence in `WIDE` for **every** `L >= 2000` (the third gap is
`L - 300 >= 1700`). The `U`, `SING`, `E_16^c` memberships are the
audited import (I-PU), not re-proved. My verifier checks the literal
counts and gaps at `L = 2000, 2001, 2048`.

**Repair R1 (applied).** Definition 3.1 wrote `pos(G) = a1 + a2` (and
`pos(C) = r1 + r2`) without recording that positions are in `[0, L)`.
At `L = 2000`, `a1 = a2 = 1000` would give `pos(G) = 0 = pos(T)`,
which no word realises, and the completeness proof uses the third gap
`L - a1 - a2 >= 1`. The definition now says explicitly that
`a1 + a2 < L` resp. `r1 + r2 < L`, automatic for a word because
`G != T`. No theorem, constant or class changes.

## 3. Item 2: the widened candidate stage `PAIRW` (PASS)

### 3.1 Variance to lag 1000

`PAIRW` scans lags `1..300` for all nine ordered pairs over `{C,G,T}`
and `301..1000` for `(T,C), (C,G), (T,G), (G,C)`: `9*300 + 4*700 =
5500` pair statistics, `5504` with the letters. Every lag used is at
most `1000 <= L/2` for `L >= 2000`, so the hypothesis of the
conditional-variance step (`L - d >= L/2`) holds for **every** scanned
lag, including the boundary `d = 1000`, `L = 2000`.

Lemma 2.2 is re-derived: given the read start the indicator
`xi_i = 1[Y_i=a, Y_{i+d}=c]` has nonzero covariance only with
`j = i +- d` (at most two partners per `i`, each covariance at most
`1/4` in absolute value), so `Var(Z|x) <= 3/(4(L-d)) <= 3/(2L)`; the
conditional mean is the average of `v_p = K(S_p,a)K(S_{p+d},c)` over a
cyclic arc of length `L-d`, hence lies in an interval of length
`d/(L-d)`, and Popoviciu gives `Var_x(E[Z|x]) <= (1/4)(d/(L-d))^2 <=
10^6/L^2 <= 500/L`. Total `501.5/L <= 502/L`.

My verifier computes the exact two-component bound
`3/(4(L-d)) + (1/4)(d/(L-d))^2` for **all** `d = 1..1000` at
`L = 2000, 2001, 2048, 4096`; the maximum is attained at `d = 1000`
and equals `1003/4000 <= 251/1000 = 502/2000` at the boundary. No lag
is out of range.

### 3.2 Concentration

With `s = 1/4` or `502` and tolerance `c/L`, Bernstein gives the
coefficients `98/365` (letters) and `2401/12710550` (pairs); both are
recomputed exactly in my verifier. At the gate `n >= 20000 L(v+2)` the
exponents dominate `(7/10)(v+14) >= (v+14) ln 2` (using the audited
`ln 2 < 7/10`), so each two-sided deviation has probability at most
`2^{-(v+13)}`, and `5504 < 8192 = 2^13` gives the union bound
`< 2^-v`. I checked the affine comparisons exactly for every
`v = 3..1999`, a range rather than samples.

### 3.3 Classification logic

I re-implemented steps 3-5 independently (present set = exact
`N_d >= 1` set, which is what the good event `E_v` reduces the
frequency tests to) and tested:

* **Completeness in all three subclasses.** At the scaled parameters
  `L = 120`, `D_A = 30`, `D_B = 9`, minimum gap `5` (chosen so that
  `min > D_B/2`, the fourth gap exceeds `D_A`, and the other
  `C`/`G`/`T` distances exceed `D_B`): all `900` TCG words yield exactly
  one type-`A` candidate equal to the rotation, all `900` TGC words one
  type-`R`, all `125` H4 words one type-`B`. This exercises the whole
  rule, not only the type-`B` forcing.
* **Soundness exhaustively.** At `L = 20`, `D_A = 6`, `D_B = 4`,
  minimum gap `3`: over all `6840` words with multiplicities
  `(L-3,1,1,1)` and all `58140` with `(L-4,2,1,1)`, every defined
  candidate equals the `T`-at-`0` rotation of the word. The type-`B`
  candidate is defined for exactly `160 = 20 * 2^3` words, i.e. exactly
  the H4 analogue, and never wrongly.

The general proofs are in the note; these are exact instances at
parameters different from the author's (`L = 40`, `D = 12`, minimum
`7`), hence evidence, not proof.

### 3.4 Cross-exclusion identity

For `S in H1000^TCG` the forward distances of the `R` pairs are
`T -> G = a1 + a2` and `G -> C = L - a2`, whose sum is `L + a1`: the
note's corrected identity. If both `R` sets were singletons, their
lags would sum to `L + a1 > L`, contradicting the type-`R` condition
`r1 + r2 < L`; if a distance exceeds `1000` its set is empty. The
symmetric identity for `H1000^TGC` is `T -> C + C -> G = L + r1`. My
verifier checks both literally on several gap pairs at three lengths.

## 4. Item 3: completeness, gate and soundness (PASS)

### 4.1 Gate

`N_q^G(L,u) = 2^29 L(u+3+ceil(log2 L))`. With `ceil(log2 L) >= 11`
for `L >= 2000` and `2^29 >= 20000`, it dominates the `PAIRW` gate
`20000 L(u+5)` of Theorem W at `v = u+3`; with `ln L <= log2 L` it
dominates the guard-completeness gate `2^29 L(u+3+ln L)`. For the
`10^18` comparison, `ceil(log2 L) <= (3/2) ln L + 1` (audited
`ln 2 >= 2/3`) gives `u+3+ceil(log2 L) <= 3(u+ln L)` for `u >= 3`,
and `N*(B,L,2^-u) >= 10^-8 L(u+ln L)` (audited `X5(3)` plus
monotonicity in `B`) gives
`N_q^G <= 3*2^29*10^8 N* = 161061273600000000 N* <= 10^18 N*`.
All constants are exact in my verifier.

### 4.2 Completeness on `WIDE`

On the good event, `PAIRW` defines exactly one candidate, the
`T`-at-`0` rotation `g_S` (unique `T` in all three subclasses). The
guard runs at `v = u+3` on the fixed word `g_S`, so `(I-GUARD-C)`
applies and the union bound is
`2^{-(u+3)} + 2^{-(u+3)} = 2^{-(u+2)} <= 2^-u`. The gate comparison is
4.1. This is exactly the hguard argument with Theorem W in place of
`PAIR300`'s Theorems C/Snd.

### 4.3 Full soundness for all `B >= L`

The `(M1)/(M2)` monotonicity steps are unchanged: a guarded output is
an unguarded `PAIRW` output of the same `g`, and it lies in
`E_guard = {exists length-L g : Psi_long_{u+3} accepts g}`.

* `h = L`: `(M1)` plus Theorem W(b) at `v = u+3`. The hypothesis
  `n >= 2^205 N*(B,L,2^-u)` implies
  `n >= 2*10^12 N*(L,L,2^{-(u+3)})` because
  `N*(L,L,2^{-(u+3)}) <= 25 N*(L,L,2^-u)` (audited shift) and
  `25*2*10^12 <= 2^205`; Lemma 4.1 then gives the `PAIRW` gate, and
  the bound is `2^{-(u+3)} <= 2^-u`.
* `h > L`: `(M2)` plus `(I-GUARD-S)` at `v = u+3`, using
  `N*(B,L,2^{-(u+3)}) <= 25 N*(B,L,2^-u)` and `25*2^200 <= 2^205`.
  The guard covers `L < h < 2L` (SG-2L) and `h >= 2L` (SG-LONG) with
  no gap at `h = 2L`; the existential form is what `(M2)` needs, and
  no independence between the two stages is used.

The general-`delta` conversion is the audited one: for
`u_delta = ceil(log2(1/delta)) + 2`, the shift exponent is
`s' in [2,3]` so the factor is at most `25`,
`25*2^205 <= 2^210`, and `2^{-u_delta} <= delta/4`.

I re-read the guard composition against the hguard audit: nothing
in it depends on the candidate stage beyond "on success the candidate
is a fixed rotation", so it carries over unchanged.

## 5. Item 4: work and length blindness (PASS)

For `L >= 2000`, `n >= 1`: letters `4nL`; the `5500` distinct scans cost
`2n[9 sum_{d=1}^{300}(L-d) + 4 sum_{d=301}^{1000}(L-d)]`. My verifier
evaluates the exact sum `2(9(300L-45150) + 4(700L-455350))` at
`L = 2000, 2001, 2048, 4096` and confirms it is at most `11000 L`.
Counters plus classifications plus letter tests are
`5500 + 6700 + 8 = 12208 <= 7 nL` (since `nL >= 2000`), and the
output is at most `L <= nL`. Total `11012 nL <= 11100 nL`.

At `n = 0` (or `L < 2000`) step 0 abstains in `O(1)`; the constant
`11100 nL` is a bound for `n >= 1`, as the note states (this is the
convention of the audited predecessor, whose repair R1 introduced the
`n = 0` guard). The `PAIRW` stage consults only `(n, L)` and the reads;
the guard is audited length-blind, and `u+3` is a function of the
design exponent. Neither `h` nor `B` occurs: no read is located,
aligned or mutated.

## 6. Item 5: scope (PASS)

The note's status, Section 0, Section 8 and ledger all keep O4
**OPEN** and limit the result to the branch's own Definition P clauses
on `WIDE`. Nothing is upgraded: gaps above `1000`, other marker
patterns or counts, non-`A` backgrounds, `U \ SING` in general, a lag
bound growing with `L`, `L < 2000` decoding and the selector
registration are explicitly open. The O4 gap-map entry keeps its
`OPEN` label. The located-vote obstruction of
[x10-o4-decoder-506.md](x10-o4-decoder-506.md) is consistent: `PAIRW`
never locates a read, so it is outside the obstructed family `FV`.
The `R > 1/4` part of `U \ E_16` is not claimed decoded in general;
only the named sparse subclasses, containing `S_U^(L)`, are covered.

## 7. Repairs

* **R1.** Definition 3.1 of
  [x10-o4-wide-506.md](x10-o4-wide-506.md): the `H1000` bullets now
  record that positions are in `[0, L)`, hence `a1 + a2 < L` and
  `r1 + r2 < L` for a word (automatic since `G != T`). Reason: the
  completeness proof uses the third gap `L - a1 - a2 >= 1`, and the
  degenerate parameter `a1 + a2 = L` at `L = 2000` realises no word.
  No theorem, exponent, constant, class or label changes.

## 8. Gap-map update

A prose paragraph with this audit's status quote is added under O4 in
[m2-gap-map-506.md](m2-gap-map-506.md), after the widening-packet
paragraph. The `E22` entry is unchanged and the O4 label stays
**OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1 (applied on this review branch); every packet item passes after the repair.>>

## 9. Honesty

**Proved here (this audit):** no new mathematical theorem; the audit
re-derives the note's lemmas and constants, tests the decision logic
on scaled analogues, and finds one definitional repair.

**Verified finite (exact, bounded; evidence only):** the literal class
instances at `L = 2000, 2001, 2048`; the exact variance bound at every
lag for four lengths; the analogue completeness and the exhaustive
analogue soundness at `L = 20`.

**Imported audited:** Definition P/V, `X5` items, `X2'(c)`, the slice
mean/letter variance laws, `Psi_long`'s Theorem COMP and Corollary
SG-ALL (with SG-2L), and the `S_U`/`E_16` memberships, each at its
audited scope.

**Open:** everything the note lists in its Section 8. Not
Lean-checked. No leaf is upgraded, and no general lower bound or
milestone completion is claimed.

## Ledger

- **Question.** For packet #506 milestone 2 (exactly `eps = 1/20`),
  gap-map leaf O4: are the three `WIDE` subclasses as stated, with
  `H_300` strictly contained and `S_U^(L)` contained at every
  `L >= 2000`; is `PAIRW`'s classification correct in both marker
  orders and for four markers; is the variance bound valid at every lag
  up to `1000`; is the slice gate `20000 L(v+2) <= 2*10^12 N*`; is the
  cross-exclusion identity `L + a1`; is `PAIRWG_u` `(P-complete)` on
  `WIDE` at `N_q^G <= 10^18 N*` and fully `(P-sound)` for all
  `B >= L` at `2^205`/`2^210`; is the worst case `<= 11100 nL` and
  length-blind; and does O4 stay OPEN?
- **Result.** Yes, after repair R1. Every lag used satisfies
  `d <= 1000 <= L/2`, and the exact two-component variance bound is at
  most `502/L` at every lag for `L = 2000, 2001, 2048, 4096` (boundary
  value `1003/4000 <= 251/1000`). The `5504`-test union budget, both
  Bernstein coefficients and the affine comparisons for `v = 3..1999`
  are exact. The three subclasses are disjoint, strictly contain
  `H_300`, and contain `S_U^(L)` for every `L >= 2000`; the
  cross-exclusion sums are `L + a1` and `L + r1`. The scaled analogue
  of the full decision rule is complete on all class words and sound
  exhaustively. The `u+3` budget split, `N_q^G <= 10^18 N*` and the
  guard composition carry over from the audited hguard packet
  unchanged. `PAIRW` costs at most `11012 nL <= 11100 nL` for
  `n >= 1` and is `O(1)` at `n = 0`. O4 stays OPEN.
- **Epistemic class.** Independent audit of an analytical research note
  composing audited imports, with exact finite verification; PASS with
  repair R1; not Lean-checked; no milestone completion; no general
  lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  `L >= 2000` for the home class; `u >= 3`; Definition P/V; the audited
  imports of the note's Section 1 at their scopes.
- **Evidence.** Sections 2-6 above;
  `verify_506_x10_o4_wide_audit.py` (exact arithmetic: every lag, the
  literal class patterns, the analogue decision logic, the exhaustive
  analogue soundness); the audited sources listed in Section 1; the
  author's verifier rerun (207 checks pass).
- **Failed approaches.** Trying to break the variance bound at the
  boundary `d = 1000, L = 2000` (it is tight but holds:
  `1003/4000 <= 1004/4000`); trying to realise `a1 + a2 = L` as a word
  (it would put `G` on `T`); looking for a type-`B` false positive in
  the analogue (none: exactly the `L * (D_B - min + 1)^3` H4 words are
  classified, all correctly); reading the `11100 nL` constant as a
  bound at `n = 0` (the branch abstains in `O(1)` there).
- **Recommended next packet.** Registration of `PAIRWG`/`VERIFY^{PW}_u`
  in the selector bookkeeping, or a second four-marker pattern
  (repeated `G`/`T`), or an exact obstruction for growing-lag pair
  statistics inside `O(nL)`.
- **Branch and commit.** `research/506-s50-o4wideaudit-20261215`,
  based on `origin/research/506-s50-o4wide-20261215` (`0d306ae9`) with
  `origin/optimal-noisy` merged first; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
