# Independent audit of the O5 anchor packet: `A^{L-2}CG` decided by a tail-pattern automaton, the located bad mass, and the class `TAIL(292)` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`, `L >= 400`)

Status: **independent audit research note, PASS / PASS with repairs / FAIL
per item: all five items PASS, no repair is needed, no closure is claimed and
no general lower bound is proved; the universal O5 statement stays OPEN and
it is not Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-o5anchoraudit-20261215`,
based on `origin/research/506-s50-o5anchor-20261215` (tip `ce38d201`) with
`origin/optimal-noisy` merged. The audited object is the packet
[x10-o5-anchor-506.md](x10-o5-anchor-506.md) and its exact verifier
`verify_506_x10_o5_anchor.py`; I wrote neither. Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. The scope is the
one of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2) at the slice `B = L` of the `X10'` branch.

Independent exact checker:
[verify_506_x10_o5_anchor_audit.py](verify_506_x10_o5_anchor_audit.py)
(written from scratch for this audit; standard library and
`fractions.Fraction` only; no randomness; no floating point in any decision;
102 recorded checks). It shares no code with the packet's verifier: the tail
automaton is re-implemented as a sparse state distribution, `p_loc` is
computed twice by different exact routes (the geometric closed form and
inclusion-exclusion over the 16 anchor windows), every profile is recomputed
from `r_d = sum_j K(W_j^(d), W_j)`, and the hit characterisation is
re-enumerated exhaustively at small `(L, k)`.

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a statement of another note at its audited scope), **open**.

## 0. Verdicts

| Item | Claim re-checked | Verdict |
|---|---|---|
| 1 | `A^{L-2}CG` and `A^350 C G^{L-351}` lie in the stated classes at every `L >= 400` (a uniform argument), with `R >= (L-32) lambda > 2.84` resp. `R >= 320 lambda > 2.47` | **PASS** |
| 2 | the hit-origin characterisation and the tail automaton: state space, weights at exactly 5% substitution, monotonicity in the run length, and `F(368)` bounding `P` at every `L >= 400`; recomputed exactly | **PASS** |
| 3 | `B_r <= 1/20`: `1/30` at `A`-counters and `P - P_0 <= F(368)(1-p_loc) < 0.04684` at singleton counters, including the independence step in `Z`-coordinates | **PASS** |
| 4 | `TAIL(292)`: the class definition, `P <= F(292) <= 1/3` on all of it, abstention covering every counter, and nonvacuity by `A^350 C G^{L-351}` at every `L >= 400` | **PASS** |
| 5 | scope: O5 OPEN, nothing upgraded beyond the proved slice statements, nothing claimed off `B = L` | **PASS** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS**; every packet item passes, and the universal O5 statement stays **OPEN**.>>

No counterexample was found to any claim of the packet. The packet's own
verifier runs and prints `69 checks, 0 failed`; my independent verifier
prints `102 checks, 0 failed`.

## 1. Setting and the statements re-used

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`L >= 400`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and one read
has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`: the start is uniform
and, given it, positions are independently substituted.

`SING` is the set of words with some letter of multiplicity `1`; `c*` is the
least singleton letter, at position `p`; `H^(16)` is the set of primitive
words whose `L` cyclic 16-windows are pairwise distinct. `W_j = S[p-j..p-j+15]`
(`j = 0..15`), `r_d = sum_j K(W_j^(d), W_j)` with `W_j^(d) = S[p-j-d..p-j-d+15]`,
`R = sum_{d != 0} r_d`, `P_d = P[located at d]`, `P = sum_d P_d`,
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`, `B_r = sum_{d in bad(r)} P_d`.

I use, at their audited scopes, `P_d <= r_d` and `R = sum_{d != 0} r_d`
([x10-anchor-su-506.md](x10-anchor-su-506.md) Section 3, audit PASS with
R-1--R-4), `P_d <= min(r_d, 1/60)` for `d != 0` and
`B_r <= (L - mult(S[p+r]))/60` ([x10-o5-vote-506.md](x10-o5-vote-506.md)
Lemmas 2.1, 4.2, audit PASS), the repaired gate theorem
`P <= 1/3 => ANCHOR abstains except with probability <= 3 x 2^{-(u+2)} <= 2^-u`
at `n = 4L(u+2)` on `C_506(L) cap SING` (same note, Theorem 4.1 as repaired
in R-O5V-1 of [x10-o5-vote-review-506.md](x10-o5-vote-review-506.md)), and the
`Z`-coordinate product law `Z[t] = Y[t+i0]`, `i0 = p - x`:
`Z[t]` carries truth `S[p+t]` and is independently substituted, so `Z` is a
product measure and events on disjoint position sets are independent
([x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2, audit Section 1). I do
not re-audit the interiors of those notes.

## 2. Item 1: membership and `R` at every `L >= 400`

**`A^{L-2}CG`.** `C` and `G` occur once and `A` occurs `L-2 >= 2` times, so
`C` is the least singleton and `S in SING`. A period shift maps the unique
`C` to itself, hence is `0`: primitive. The `A`-run has length `L-2 >= 398`,
so `A^16` occurs at least twice and `S notin H^(16)`. For the `R` bound,
`[c-15,c+15]` avoids both defects (`p` and `p+1`) for `L - 32` centres `c`:
`31 + 31 - 30 = 32` centres are excluded, and `c != p` so `d = p - c != 0`
(this uses only `L >= 32`). For such a centre every `W_j^(d)` is `A^16`, so
`r_d >= K(A^16, W_15) = (19/20)^15/60 = lambda`, and
`R >= (L-32) lambda >= 368 lambda = 2.84151954497982064515... > 2.84 > 1/4`.
Every step is uniform in `L >= 400`; nothing is checked only at one length.

**`A^350 C G^{L-351}`.** Counts `A : 350`, `C : 1`, `G : L-351 >= 49`; the
least singleton is `C` at `p`. A period fixes the unique `C`, so it is
primitive, and `A^16` repeats in the 350-run, so it is not in `H^(16)`. The
centres `c = p-335, ..., p-16` (`320` of them) have `[c-15,c+15]` inside the
`A`-run, so `r_d >= lambda` there and
`R >= 320 lambda = 2.47088656085201795231... > 2.47 > 1/4`. The run has `350`
letters `A`, hence the preceding `A^15` and a `292`-arc.

**Finite instances.** My verifier recomputes, exactly,
`R(A^{398}CG) = 24792334186858730067289/6635520000000000000000 =
3.736306150363307...` at `L = 400` (the value displayed in the packet and in
the mass audit), the `368` good centres with the constant
`r_good = lambda + 15 (19/20)^14/60^2 = 799006685782884121/81920000000000000000`,
and the bad-set sizes `{2, 399}`; for `A^350 C G^{L-351}` it recomputes `320`
good centres at `L = 400, 401, 500`, `R = 2.9045326676533345...` at `L = 400`
(`>= 320 lambda`), and the runs. These are verified finite, evidence for the
displayed instances; the bounds themselves are the uniform arguments above.

## 3. Item 2: hit origins and the tail automaton

**Hit origins (Lemma 3.2).** With `Z` in coordinates where the truth is
`C` at `0`, `G` at `1`, `A` elsewhere, the patterns are
`W_j = A^j C G A^{14-j}` (`j <= 14`) and `W_15 = A^15 C`. A window equal to
`W_j` has its `C` at offset `j` and its `G` at offset `j+1`, so its origin is
the `C` position `q`; a window equal to `W_15` also has origin `q`. With
`a(q)` the distance back from `q` to the previous observed non-`A` and `b(q)`
the distance forward from `q+1` to the next one, a start
`s = q-j in [q-14, q]` with no non-`A` in `[s, s+15]` other than `q, q+1`
exists iff `max(q-14, q-a+1) <= min(q, q+1+b-16)`, whose only nontrivial
cross condition is `a + b >= 16`. I re-derived this and my verifier checks the
equivalence exhaustively at `(L,k) = (6,3), (7,3), (8,3), (8,4)` over all
`4^L` words, and on `L = 400` instances (including the cases `a+b` just below
and above `16`, and words with several defects) directly from the literal
pattern definition. No mismatch.

**The automaton (Lemma 2.2).** The state `(run, c)` - trailing observed-`A`
count capped at `15`, occurrence count capped at `2` - is sufficient: whether
the next letter completes an occurrence depends only on the capped run, and
the cap at `2` preserves `{c <= 1}`. The per-position weights at a truth-`A`
position are exactly the 5% substitution law: `A : 57/60`, `c* : 1/60`, the
other two letters `: 2/60` (this is `19/20` for a match and `1/60` per
mismatch, independent of which letter `c*` is). Monotonicity `F(m) >= F(m+1)`
is the coupling that extends the segment: occurrences can only be added, so
`{T <= 1}` shrinks.

**Exact recomputation.** My own sparse DP gives

```
F(291) = 0.33382117763554093870...  > 1/3,
F(292) = 0.33176931427052597530...  <= 1/3   (< 0.33177),
F(368) = 0.20380706659444732151...  < 0.20381 <= 1/3,
F(398) = 0.16671158985652828767...,
```

strictly decreasing on `280, 292, 300, 320, 368, 398`, with `F(15) = 1`,
`F(16) = 1`, `F(31) = 1`, `F(32) = 1 - (19/20)^30 (1/20)^2` as hand-computed
sanity values, and equality with exhaustive weighted enumeration at
`(m,k) = (6,2), (7,2), (6,3), (7,3), (6,4)`. The packet's displayed decimals
are correct truncations of these exact rationals.

**The bound `P <= F(368)` at every `L >= 400`.** In `F_CG` take
`I = {17, ..., L-16}`, `L-32 >= 368` truth-`A` positions. Each occurrence of
`A^15 c*` wholly inside `I` is a hit with origin the `c*` position, and
distinct occurrences have distinct origins; a located read has one origin, so
`{X = 1} subseteq {T_I <= 1}`. Because `Z` is a product measure on `I`,
`P[T_I <= 1] = F(L-32) <= F(368)`. Every step is uniform in `L`.

## 4. Item 3: the located bad mass `B_r`

**`A`-counters.** As `d` runs over the nonzero shifts, `p+r-d` runs over all
positions except `p+r`, so `|bad(r)| = L - mult(S[p+r])`; at an `A`-counter of
`F_CG` this is `L - (L-2) = 2`, and `P_d <= 1/60` for `d != 0` gives
`B_r <= 2/60 = 1/30 <= 1/20`.

**Singleton counters (`r = 0` at `C`, `r = 1` at `G`).** `bad(r)` is every
nonzero shift, so `B_r = P - P_0 = P[X = 1 and 0 not active]`. On that event
`0` is not active and `T_I <= 1`, and the two events live on disjoint position
sets: `{0 not active}` is determined by `Z[-15..15]` (`a(0) >= 16` is the tail
case; otherwise `a(0) = k <= 15` and `b(0) >= 16-k` only reads positions
`2..15-k+1 <= 15`), and `{T_I <= 1}` by `I = [17, L-16]`. By the `Z`-product
law they are independent, so
`B_r <= F(L-32)(1 - p_loc) <= F(368)(1 - p_loc)` with
`p_loc = P[0 active]`.

**`p_loc`.** `P[0 active] = (19/20)[(19/20)^15 + (19/20) sum_{k=1}^{15}
(19/20)^{k-1}(1/20)(19/20)^{15-k}]`: position `0` is truth `C` and position
`1` is truth `G` (both observed correctly with probability `19/20`), and the
sum partitions by `a(0) = k`. This equals `(19/20)^16 (7/4)`. My verifier
computes the value by two independent exact routes, the displayed geometric
sum and inclusion-exclusion over the 16 anchor windows,
`sum_{J != empty} (-1)^{|J|+1} (19/20)^{|U(J)|}`, both equal to
`2019089894973348173767/2621440000000000000000 = 0.77022167014058997107...`,
the anchor note's `p_loc`. The final constant is
`F(368)(1-p_loc) = 0.04683044737561766321... < 0.04684 <= 1/20`.

**The independence step in the right coordinates.** This is the point the
mass audit insisted on: in `Y`-coordinates the letters are not independent
unconditionally (`L = 2`, `S = AC`: `P[Y_0 = A] = P[Y_1 = A] = 1/2` but the
joint is `0`). In `Z`-coordinates the law is the product law for every start,
and my scaled exhaustive toy (truth `C` at `0`, `G` at `1`, `A` elsewhere,
`(L,k) = (12,3)`, all `3^12` category sequences with the exact weights) checks
that `X = 1` implies `T_I <= 1`, that `P[X=1] <= P[T_I <= 1]`, that
`P[T_I<=1, 0 not active] = P[T_I<=1] P[0 not active]` exactly, and that the
law of `T_I` is the tail DP with `k-1` preceding `A`s. No violation.

## 5. Item 4: `TAIL(292)`

**Definition.** `S` at the slice `B = L`, `L >= 400`, `S in SING \ H^(16)`,
`R(S) > 1/4`, least singleton `c*` at `p`, `S[p-15..p-1] = A^15`, and some
`292` consecutive cyclic positions all `A`.

**The gate hypothesis on all of it.** `S[p-15..p-1] = A^15` gives
`W_15 = A^15 c*`. Choose `I` as `292` consecutive truth-`A` positions of the
run (a cyclic arc not containing `p`, since `p` is `c*`). By Lemma 2.1 a
located read has `T_I <= 1`, and by the `Z`-product law
`P <= P[T_I <= 1] = F(292) = 0.33176931427052597530... <= 1/3`, for every
`L >= 400` (the bound uses only the fixed arc). Hence the repaired gate
applies and `ANCHOR` abstains except with probability `<= 3 x 2^{-(u+2)}
<= 2^-u` at `n = 4L(u+2)`, `u >= 3`: `(P-sound)` on the class. Since the
conclusion is abstention, no counter (including `r = 0`) is voted at all; the
packet explicitly claims no `B_r` bound on the class. I checked the class
definition against the proof: the proof uses only `W_15 = A^15 c*`, the
`292`-arc, and the slice hypothesis (which supplies `S in C_506(L)`, needed by
the gate). No step fails.

**Nonvacuity.** `A^350 C G^{L-351}` is in the class at every `L >= 400`
(Section 2 above), with `L - 350` non-`A` positions, unbounded in `L`. The
`292`-arc is inside a `350`-run, so the class is not a near-constant family.
`F_CG` itself is also a member (its run before `p` has length `L-2 >= 398`),
which is consistent: Theorem 3.4's additional `B_r` bound is family-specific.

## 6. Item 5: scope

* O5 stays **OPEN**: the packet's Section 0, Section 5 and gap-map paragraph
  say so, and the universal vote bound on `{S in SING \ H^(16) : R(S) > 1/4}`
  is neither proved nor refuted.
* Nothing is upgraded beyond slice statements: both theorems conclude
  `(P-sound)` at `B = L` for the named family/class, with `C_0 <= 6 x 10^8`,
  via the audited gate. No `(P-complete)` claim, no `B > L` claim, no
  composition claim, no milestone completion, no general lower bound.
* The gap-map edit is a progress paragraph under O5 with the label unchanged
  (`ENTRY E23` stays `LABEL: OPEN`), and the plan Section 3.1 statement is not
  touched (its dated correction from the vote audit stands; nothing here
  revives the refuted `equivalently`).
* Nothing is claimed off the slice `B = L`: the packet's remaining-objects
  list keeps `B > L` and composition open.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o5_anchor_audit.py` (my own code,
`Fraction`/integer arithmetic, no randomness, no floating point in any
decision; 102 checks, `0` failed):

* `[A]` the tail DP at `291, 292, 368, 398`, the `1/3` threshold, the
  `0.33177`/`0.20381` bounds, strict decrease on a sample, the hand-computed
  sanity values at `m = 15, 16, 31, 32`, and equality with brute force at
  five `(m,k)` pairs;
* `[B]` `p_loc` by the geometric closed form and by inclusion-exclusion over
  the 16 windows, equality of the two, and equality with the anchor
  fraction;
* `[C]` `F(368)(1-p_loc) < 0.04684 <= 1/20`, `368 lambda > 2.84`,
  `320 lambda > 2.47`, `2/60 <= 1/20`;
* `[D]` exact profiles at `L = 400, 401` (and `500` for the subfamily):
  primitivity, failure of `H^(16)`, `c*` and `p`, `R > 1/4`, `L-32` resp.
  `320` good centres with `r_d = r_good` resp. `r_d >= lambda`, the exact
  `R(A^398CG)` fraction, the bad-set sizes `{2, 399}`, and the `350`-run and
  `292`-arc;
* `[E]` the hit characterisation exhaustively at `(6,3), (7,3), (8,3), (8,4)`
  and on eleven handcrafted `L = 400` instances by the literal pattern
  definition;
* `[F]` the scaled exhaustive independence toy of Section 4;
* `[G]` note and gap-map text checks (`O5` OPEN, the displayed constants).

## 8. Honesty

**Proved here (my own arguments):** the uniform membership and `R` bounds of
Section 2 (re-derived, not new mathematics), the re-derivation of the hit
characterisation, the automaton sufficiency and monotonicity, the
`B_r` decomposition and the independence at singleton counters, and the
`TAIL(292)` gate application.

**Verified finite (exact, bounded):** the exact values `F(291), F(292),
F(368), F(398)`, `p_loc` (two routes), `F(368)(1-p_loc)`, `368 lambda`,
`320 lambda`, the `L = 400` profiles of `A^{398}CG` and
`A^350 C G^{L-351}`, the exhaustive toys. These are evidence for the
displayed instances; the all-`L` statements are the arguments.

**Imported audited:** `P_d <= r_d`, `R = sum_{d != 0} r_d`,
`P_d <= min(r_d, 1/60)`, `B_r <= (L - mult(S[p+r]))/60`, the repaired gate
theorem, and the `Z`-coordinate product law, at the scopes of Section 1.

**Open:** the universal vote bound on `SING \ H^(16)` for `R > 1/4`; a `B_r`
bound beyond `F_CG` (in particular on `TAIL(292)` or at a general anchor
counter); `(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`. No
general lower bound is claimed and no milestone is completed.

## Ledger

- **Question.** Is the O5 anchor packet at exactly `eps = 1/20`, slice
  `B = L`, `L >= 400`, correct: the membership and `R` bounds of
  `A^{L-2}CG` and `A^350 C G^{L-351}` at every `L`, the hit-origin
  characterisation, the tail automaton and its `F(368) < 0.20381` bound on
  `P`, the `B_r <= 1/20` bounds on `A^{L-2}CG` including the singleton-counter
  independence, the `TAIL(292)` theorem, and the scope statement (O5 OPEN,
  nothing upgraded, nothing off the slice)?
- **Result.** Yes, all five items PASS. Every exact value reproduces on my
  own code: `F(291) > 1/3 >= F(292)`, `F(368) = 0.203807... < 0.20381`,
  `p_loc = (19/20)^16 7/4 = 2019089894973348173767/2621440000000000000000` by
  two routes, `F(368)(1-p_loc) = 0.046830... < 0.04684`, `368 lambda =
  2.841519... > 2.84`, `320 lambda = 2.470886... > 2.47`, and
  `R(A^{398}CG) = 24792334186858730067289/6635520000000000000000` at
  `L = 400`. The characterisation is re-enumerated exhaustively at small
  parameters and checked on `L = 400` instances, and the independence step is
  re-checked in `Z`-coordinates on a scaled exhaustive toy. The `TAIL(292)`
  hypotheses imply `P <= F(292) <= 1/3`, so the gate gives `(P-sound)` there
  by abstention, covering every counter. No counterexample was found.
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS, no repair needed, no closure, no general lower
  bound, no refutation.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the packet's Section 1 imports at their
  audited scopes.
- **Evidence.** Sections 2--7; `verify_506_x10_o5_anchor_audit.py` (102 exact
  checks); the packet's own verifier re-run (`69 checks, 0 failed`).
- **Failed approaches.** Attempting to make `{0 not active}` depend on
  position `16` (it is confined to `[-15, 15]`, so independence from the arc
  `[17, L-16]` is exact); a first version of the scaled independence toy that
  used one weight table at the two defect sites and forgot the "wholly
  inside `I`" condition, which reported a spurious factorisation failure -
  the corrected toy of Section 4 confirms the factorisation. No claim of the
  packet failed.
- **Recommended next packet.** A `B_r` bound at the anchor counter beyond
  `F_CG` (on `TAIL(292)` or in general), and a lowering of the `292` run
  length by two-sided pattern automata; the universal O5 statement stays
  OPEN.
- **Branch and commit.** `research/506-s50-o5anchoraudit-20261215`, based on
  `origin/research/506-s50-o5anchor-20261215` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS**
