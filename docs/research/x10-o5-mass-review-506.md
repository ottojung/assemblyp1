# Independent audit of the O5 mass packet: the gate class on `A^{L-1}C` / `S1`, the `B_r` bound by disjoint blocks, and the `1/57` span lemma (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`, `L >= 400`)

Status: **independent audit research note, PASS / PASS with repair per item;
two repairs applied on this branch (R-O5M-1, R-O5M-2, both in
[x10-o5-mass-506.md](x10-o5-mass-506.md)); no closure is claimed, no general
lower bound is proved, the universal O5 statement stays OPEN, and it is not
Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-o5massaudit-20261215`,
based on `origin/research/506-s50-o5mass-20261215` with `origin/optimal-noisy`
merged. The object of the audit is the packet
[x10-o5-mass-506.md](x10-o5-mass-506.md) and its exact verifier
`verify_506_x10_o5_mass.py` (commit `43ea1ee5`). Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. The scope is the
one of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2) at the slice `B = L` of the `X10'` branch.

Companion exact checker:
[verify_506_x10_o5_mass_audit.py](verify_506_x10_o5_mass_audit.py) (written
for this audit; standard library and `fractions.Fraction` only; no
randomness; no floating point in any decision; 93 recorded checks). It shares
no code with the packet's verifier: the block probability is recomputed with
a different automaton (distances to the last and second-last non-`A`
position instead of pending-`Q` gaps), and every profile is recomputed
directly from `r_d = sum_j K(W_j^(d), W_j)`.

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a statement of another note at its audited scope), **open**,
**repaired** (a repair applied on this branch).

## 0. Verdicts

| Item | Claim re-checked | Verdict |
|---|---|---|
| 1 | `A^{L-1}C` and `S1` lie in `{P <= 1/3} cap {R > 1/4} cap (SING \ H^(16))` at every `L >= 400`; `R >= (L-31) r_good` resp. `(L-62) r_good`; `P <= P[Bin(m,p_24) <= 1]` by disjoint 24-blocks | **PASS with repair** R-O5M-2 (textual: the displayed upper bounds were truncated downward; the exact inequalities are confirmed) |
| 2 | `B_r <= 1/20` on both families: multiplicity bound off the singleton counters, `B_0 = P - P_0 <= P[S <= 1] (1 - p_loc)` at them, constant `0.0331...` | **PASS with repair** R-O5M-2 (same display; independence, multiplicity and the constant are exact) |
| 3 | the `1/57` span lemma and the insufficiency sum `0.828118666230...` at `A^{399}C`, `d = 16` | **PASS** |
| 4 | no overstatement: two named families only, universal O5 OPEN, nothing upgraded, `A^{L-2}CG` undecided | **PASS with repair** R-O5M-1 (`A^{L-2}CG`'s `R > 1/4` provenance; the undecided status is correct) |

No counterexample was found to any proved claim. The two repairs are listed
in Section 6.

## 1. Setting, the read law, and why `Z` is the right coordinates

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`L >= 400`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and one read
has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`: the start `x` is
uniform and, given `x`, every position is substituted independently.

`SING = {S : some letter has multiplicity 1}`; `c*` is the least singleton
letter, at position `p`. `H^(16)` is the set of `S in H_10` whose `L` cyclic
16-windows are pairwise distinct. `W_j = S[p-j..p-j+15]`; a hit is a pair
`(j,t)` with `Y[t..t+15] = W_j`, at origin `t+j`.

The packet works in `Z[t] = Y[t+i0]`, `i0 = p - x` (the true origin). This is
the decisive point for every independence claim below, and it is worth
spelling out because the letters of `Y` are **not** independent across
positions unconditionally (vertical audit repair R-1/R-4 of
[x10-anchor-su-audit-506.md](x10-anchor-su-audit-506.md)): given `x`,
`Z[t]` carries truth `S[x + t + p - x] = S[p+t]` and is independently
substituted, so the conditional law of `Z` is

```
prod_t law(S[p+t])      (law(a) = 19/20 at a, 1/60 at each other letter),
```

which does **not depend on `x`**. Hence the mixture over `x` is that same
product law: the positions of `Z` are independent with truth letter `S[p+t]`.
Every event of the packet (`0 active`, the block successes) is a function of
`Z`, so the independence statements are exact in these coordinates.

A cautionary counterexample in `Y`-coordinates: for `L = 2`, `S = AC`, one
has `P[Y_0 = A] = P[Y_1 = A] = 1/2` but `P[Y_0 = A, Y_1 = A] = 0` (one of the
two positions is always `C`). This is why the audit checks that the packet's
events are in `Z`, not in `Y`.

I use the audited statements of the packet's Section 1 at their scopes:
(I-SPAN) chain rigidity and hit spans of [x10-anchor-off-506.md](x10-anchor-off-506.md)
Theorem 1 / Lemma 2.4 and [x10-anchor-su-506.md](x10-anchor-su-506.md)
Lemma 3.4 (audits R-AO1--R-AO5, R-1--R-4); (I-R) `R`, `r_d` and `p_loc`;
(I-SINGLE) [x10-o5-vote-506.md](x10-o5-vote-506.md) Lemmas 2.1, 4.2 (audit
PASS); (I-GATE) Theorem 4.1 as repaired in R-O5V-1 of
[x10-o5-vote-review-506.md](x10-o5-vote-review-506.md); (I-S1)
[x10-cond19-506.md](x10-cond19-506.md) Definition 3.1. I do not re-audit the
interiors of those notes.

## 2. Item 1: the two families at every `L >= 400`, `R` bounds, and the `P` bound

### 2.1 Membership and `R > 1/4`

For every `L >= 400`:

* `A^{L-1}C`: `C` occurs once and `A` occurs `L-1 >= 2` times, so the least
  singleton is `C` and `S in SING`. The `A`-run has length `L-1 >= 399`, so
  `A^16` occurs at least twice and `S notin H^(16)`. A period shift fixes the
  unique `C`, hence is `0`: `S` is primitive. `R >= (L-31) r_good`,
  `r_good = 16(19/20)^15/60 = 0.123544...`.
* `S1`: `c*` and `X` are singletons with `c* < X`, `A` occurs `L-2 >= 2`
  times, so `S in SING`. Each `A`-arc between the two sites has at least
  `48` letters (`dist >= 49`), so `A^16` occurs at least twice and
  `S notin H^(16)` (the cond19 audit proves `S1 cap H^(16) = empty`). A
  period shift must send the unique `c*` to itself: primitive. `R >= (L-62)
  r_good`.
* Both counts come from: if the centre `p-d` avoids the 31 positions around
  each defect, then all `W_j^(d) = A^16` and `r_d = 16 q15/60`; `d = 0` is
  never good. At `L = 400` the two lower bounds are `45.587857...` and
  `41.757982...`, both `> 1/4`, and `(L-c) r_good` is increasing in `L`. My
  verifier recomputes the good-shift counts and the bound at
  `L = 400, 401, 424, 425, 500, 777` and the exact profiles at `L = 400`
  (`R(A^399C) = 5833547812900836967421/122880000000000000000 = 47.4735...`,
  the audited value, and `R(S1 instance) = 45.652880...`).

Note that the cond19 audit's bound `R >= 16(L-32) q15/60` (per-window count)
is stronger than the packet's simultaneous good-shift count; the packet's
weaker bound suffices, so there is no issue.

### 2.2 The `P` upper bound and the block argument

The packet's Lemma 2.1 (hits are exactly the active `Q`s; located iff exactly
one active `Q`; `P = P[X = 1]`) is correct: a window equals `W_j` iff it has
exactly one `Q` at offset `j` and no `B`, and a `Q` is active iff
`a(q)+b(q) >= 17` with `a,b` the nearest-`D` distances.

The block probability `p_24` is exact. My independent automaton (state: capped
distances to the last and second-last `D`, last type, found) gives exactly
`p_24 = 5647542716486874330340328240693/25165824000000000000000000000000 =
0.224413184980029...`, the packet's value, and the `B = 16` value
`16(1/60)(19/20)^15`. Two further exact cross-checks: (i) the automaton
equals direct enumeration for `B = 8`, `k = 2,3,4`; (ii) truncated direct
window enumeration over `|D| <= 3` and `|D| <= 4` brackets `p_24` from below
and above by the exact binomial tail, `0.224180... <= p_24 <= 0.230154...`
for `|D| <= 4`.

The block argument really bounds `P`:

* **Disjoint.** The `L-31` positions `16..L-16` are at cyclic distance
  `> 15` from `0`, and for `S1` also from `s` (since `s >= 49`). Consecutive
  24-blocks are pairwise disjoint, and `floor((L-31)/24) >= 15` for
  `L >= 400`.
* **Independent.** Each block indicator depends only on the positions of
  that block. `Z` has the product law of Section 1, so the indicators are
  independent Bernoulli(`p_24`); the law of a block of all-`A` truth is the
  same for every block position.
* **Success gives a ring-active `Q`.** The in-block criterion (a 16-window
  inside the block with exactly one `Q` and no `B`) uses virtual `D`s at the
  block boundary, which are at least as close as any real `D` outside the
  block; hence the ring gaps satisfy `a + b >= a' + b' >= 17`, and the `Q` is
  active on the ring by Lemma 2.1. Successes in different blocks are
  distinct `Q`s.
* **Location is excluded only pairwise.** With `S` the number of successful
  blocks, `S <= X` (each success is a distinct active `Q`), so
  `{X = 1} subseteq {S <= 1}` and `P = P[X=1] <= P[S <= 1]`. One success
  alone does **not** exclude `X = 1`; two do.

Then `P <= P[Bin(m,p_24) <= 1]` with `m = 15` (`A` family) or `14` (`S1`,
one block discarded for `s`); these are `0.118035692508666...` and
`0.143942876035562...`, both `< 1/3`, and `P[Bin(m,p_24)<=1]` is decreasing
in `m`. The bound is uniform in `L >= 400` because the block count is
nondecreasing. A Monte Carlo run during this audit gave located fractions
`0.017` and `0.006` on the two families (evidence only, consistent).

Hence `{P <= 1/3} cap {R > 1/4} cap (SING \ H^(16))` is nonempty at every
`L >= 400`, and the audited gate (I-GATE) yields slice `(P-sound)` on these
two families. This is a nonvacuity statement for the two families only.

## 3. Item 2: the located bad mass `B_r`

`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}` and `B_r = sum_{d in bad(r)} P_d`.

**Multiplicity part.** As `d` runs over the nonzero shifts, `p+r-d` runs over
all positions except `p+r`, so `|bad(r)| = L - mult(S[p+r])`. On `A^{L-1}C`:
`|bad(0)| = L-1` and `|bad(r)| = 1` for `r != 0`. On `S1`: `|bad| = L-1` at
the two singleton counters `r = 0, s`, and `2` elsewhere. With (I-SINGLE)
`P_d <= 1/60` (`d != 0`), every non-singleton counter has
`B_r <= 2/60 = 1/30 < 1/20`. I recomputed every bad-set size.

**The singleton counters.** At `r = 0` and (for `S1`) `r = s`, the bad set is
all nonzero shifts, so `B_r = P - P_0` with `P_0 = P[X=1, active Q at 0]`.
On `{X = 1, active Q != 0}` we have `0` inactive and `S <= 1` (`S` counts
successful blocks), so

```
P - P_0 <= P[{S <= 1} cap {0 not active}] = P[S <= 1] P[0 not active]
        = P[S <= 1] (1 - p_loc).
```

**Independence (the delicate step).** `{0 active}` is determined by the
positions `[-15, 15]`: `Y[0] = c*` is position `0`, and `A + B >= 17` only
asks whether there is a `D` within distance 15 on each side (a side with none
is the sentinel 16, which already gives the sum). The generic blocks lie in
`[16, L-16]`, disjoint from `[-15,15]`. Both events are functions of `Z` on
disjoint position sets, and `Z` is a product measure (Section 1). Hence the
factorisation is exact. There is **no** counterexample in these coordinates;
the counterexample of Section 1 shows only that the same claim in
`Y`-coordinates would be false. A scaled-down analogue (`k = 2`, `L = 12`,
truth `C` at `0` and `A` elsewhere, all `3^12` type configurations) confirms
exhaustively that block successes never exceed active `Q`s and that
`P[{S<=1} cap {0 inactive}] = P[S<=1] P[0 inactive]` exactly.

**`P[0 active] = p_loc`.** With `A, B` the nearest-`D` distances,
`P[0 active] = (57/60)(1 - sum_{a+b<=16} (19/20)^{a+b-2}(1/20)^2) =
2019089894973348173767/2621440000000000000000 = 0.770221670140589...`, which
equals the imported `p_loc` (and the anchor note's `(19/20) P[a+b>=17]`
form). `1 - p_loc = 0.229778329859410...`.

**The constant.** `P[Bin(15,p_24)<=1] (1-p_loc) = 0.027122044288440...` and
`P[Bin(14,p_24)<=1] (1-p_loc) = 0.033074953650611...`, both `< 1/20`. So
`B_r <= 1/20` for every counter on both families.

Remark (not a claim of the packet): with `P` this small the FKG-free vote
margin `P - 2 B_r - 1/10` is negative, so nothing here is a correct-majority
statement; soundness on the families is the gate's abstention, as the packet
itself says.

## 4. Item 3: the `1/57` span lemma and its insufficiency

**Lemma.** For `S in SING`, `d != 0`, an interval `J = [a,b]` of hit offsets,
`U = [-b, 15-a]` and `m(d,U) = #{u in U : S[p-d+u] != S[p+u]}`:

```
P[located at d with hit-offset interval J] <= prod_{u in U} K(S[p-d+u], S[p+u])
                                          = (19/20)^{|U|} (1/57)^{m(d,U)}.
```

The proof is correct: a located read with hit set `J` and origin `i` agrees
with `S` at every `u in U` (the span identity is the unconditional
combinatorics of hits: a hit at `j` gives agreement on `[-j,15-j]`, and
intersecting gives `[-max J, 15-min J]`; the chain-check hypothesis of
Lemma 2.4 is not used for this part), and given the start `x` the position
`i+u = p-x-d+u` carries truth `S[p-d+u]` and is independently substituted, so
the agreement probability is the displayed product, independently of `x`.

I checked the lemma on exhaustive toys of my own by the literal read law
(`(S,k) = (ACGTA,2), (ATAGA,2), (ACGTAA,3)`): hit-offset sets are intervals,
located reads agree on the span, and the accumulated mass for every `(d,J)`
is at most the span product. No violation.

**Insufficiency.** At `S = A^{399}C`, `d = 16`, every one of the 136 intervals
has `m = 1` (the mismatch at `u = 0`; `u = 16` is outside every span), and

```
sum_J (19/20)^{|U(J)|} (1/57) = 0.828118666230...
```

(exact rational), which exceeds `1/20` by a wide margin: the span bound alone
already exceeds the target at this single shift, so it cannot give the
located-mass estimate. This is the exact failure of a route, not of the
lemma; the block argument is the joint-law input that the span bound misses.

## 5. Item 4: scope and overstatement

* The note's Status, Section 0, Section 5 and Ledger say: two named families
  only, universal O5 **OPEN**, no general lower bound, no milestone
  completion. That matches what is proved.
* The gap-map edit is a progress paragraph under O5 with the label unchanged
  (`ENTRY E23` stays `LABEL: OPEN`; `O5 stays **OPEN**`). Nothing is
  upgraded.
* `A^{L-2}CG` is reported as **not decided**. That is right: `R > 1/4` does
  hold there (my verifier: `L-32` good shifts,
  `r_good = 15(19/20)^14/60^2 + (19/20)^15/60`, `(L-32) r_good = 3.589...` at
  `L = 400`, increasing; exact `R(A^{398}CG) = 3.736306...` at `L = 400`,
  the audited value), but `P <= 1/3` is not attempted and the block method
  is indeed far too weak (matching windows need two adjacent non-`A`
  observations, probability `O(1/60^2)`). The only defect is that the note
  attributed the `R > 1/4` to an audited import, which no audited note
  proves for every `L >= 400`; repair R-O5M-1 replaces it by the good-shift
  count.
* The hypothesis `P <= 1/3` of the gate now has explicit witnesses at every
  `L >= 400`, which the vote audit recorded as missing. This advances the
  nonvacuity question, not the universal vote bound.

## 6. Repairs applied on this branch

| Repair | Where | Change |
|---|---|---|
| R-O5M-1 | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 0 and Section 5 | `A^{L-2}CG`'s `R > 1/4` was called an audited import; no audited note proves it for every `L >= 400`. Replaced by the good-shift count (with the exact `r_good` and `L-32` shifts), which the audit verifier checks. |
| R-O5M-2 | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 0, Theorem 4.3 and the Ledger | the upper-bound displays `0.118035692508666`, `0.143942876035562`, `0.027122044288440`, `0.033074953650611` were truncated downward (the exact values are `0.11803569250866649...`, `0.14394287603556288...`, `0.02712204428844026...`, `0.03307495365061173...`). Each now carries an ellipsis plus the rounded-up value (`... < 0.118035692508667`, etc.); the packet's verifier text checks still pass. |

Both repairs are textual; no mathematical claim of the packet changes.

## 7. The independent verifier

`python3 docs/research/verify_506_x10_o5_mass_audit.py` (93 exact checks,
`0` failed):

* `[A]` the independent block automaton, the `B = 16` closed form, `p_24`
  against the packet's fraction, direct-enumeration equality at `B = 8`, the
  two truncated-enumeration brackets, and the exhaustive `k = 2`, `L = 12`
  ring toy (block success implies ring-activity, `S <= X`, exact
  factorisation with `{0 not active}`, `P[S<=1] = Bin(2,p_4)<=1`);
* `[B]` the binomial values and the `1/3`, `1/20` comparisons, the downward
  truncation of the displayed decimals (repair R-O5M-2), `p_loc` in both
  forms, and monotonicity in the block count;
* `[C]` the exact `L = 400` profiles of `A^{399}C`, the `S1` instance and
  `A^{398}CG`, the good-shift counts and linear bounds at
  `L = 400, 401, 424, 425, 500, 777`, and every bad-set size;
* `[D]` the `1/57` span lemma on three exhaustive toys of my own and the
  insufficiency sum;
* `[E]` the note and gap-map text checks (rounded-up bounds, `A^{L-2}CG`
  undecided, O5 OPEN, AUDIT-STATUS).

## Ledger

- **Question.** Is the O5 mass packet at exactly `eps = 1/20`, slice `B = L`,
  `L >= 400`, correct: are `A^{L-1}C` and `S1` in
  `{P <= 1/3} cap {R > 1/4} cap (SING \ H^(16))` at every `L >= 400`, is
  `B_r <= 1/20` on them, is the `1/57` span lemma proved and insufficient
  alone, and is the scope statement right (`A^{L-2}CG` undecided, O5 OPEN)?
- **Result.** Yes with two textual repairs. The block probability
  `p_24`, the binomial values, `p_loc`, both `L = 400` profiles and the
  `1/57` sum reproduce exactly by independent computation; the disjoint-block
  bound on `P`, the exact independence of the blocks from the position-0
  event (in `Z`-coordinates), the multiplicity bound and the constant
  `0.0331... < 1/20` are all correct. `A^{L-2}CG` is correctly undecided; its
  `R > 1/4` is proved here by the good-shift count instead of the claimed
  import (R-O5M-1), and four upper-bound displays are rounded up (R-O5M-2).
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS / PASS with repairs, no closure, no general
  lower bound, no refutation.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the packet's Section 1 imports at
  their audited scopes.
- **Evidence.** Sections 1--7; `verify_506_x10_o5_mass_audit.py`; the
  packet's own verifier re-run (`45 checks, 0 failed`).
- **Failed approaches.** None needed; the block route works. The audited
  `1/57` route is the one shown insufficient.
- **Recommended next packet.** The located probability and `B_r` for
  `A^{L-2}CG` by an exact cycle automaton for its two-adjacent-marker
  patterns; and a `B_r` bound beyond these near-constant families, in
  particular at the anchor counter in general.
- **Branch and commit.** `research/506-s50-o5massaudit-20261215`, based on
  `origin/research/506-s50-o5mass-20261215` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**.
