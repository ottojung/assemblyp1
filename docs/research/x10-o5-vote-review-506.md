# Independent audit of the O5 vote packet: the exact refutation of the displayed `r_d` reduction, the singleton-origin located bound, the conditional gate and the bad-vote multiplicity bound (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **independent audit research note, PASS / PASS with repairs /
FAIL per item; repairs R-O5V-1--R-O5V-3 applied to
[x10-o5-vote-506.md](x10-o5-vote-506.md) and to the gap-map/plan
bookkeeping on the audit branch; no closure is claimed and no general lower
bound is proved.**

Session 50, 2026-12-15, branch `research/506-s50-o5voteaudit-20261215`,
based on `origin/research/506-s50-o5vote-20261215` (commit `fc4c6976`)
with `origin/optimal-noisy` merged in. The audited packet is
[x10-o5-vote-506.md](x10-o5-vote-506.md) and its verifier
[verify_506_x10_o5_vote.py](verify_506_x10_o5_vote.py); I wrote none of it.
Exactly `eps = 1/20`; no other noise rate is considered. No Lean, no
manuscript or slide change, no edit of a merged note other than the audited
packet, the O5 gap-map entry and the dated correction under plan §3.1.

Independent exact checker:
[verify_506_x10_o5_vote_audit.py](verify_506_x10_o5_vote_audit.py)
(written from scratch for this audit; standard library and
`fractions.Fraction` only; no randomness; no floating point in any
decision; decimal displays are truncations computed by exact integer
scaling; 83 recorded checks). It does not import or copy the branch's
verifier.

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a named audited note at its scope), **open**.

## 0. Verdicts

| Item | Verdict | Repair |
|---|---|---|
| 1. the displayed `r_d` reduction is stated as the plan states it; `A^{399}C` and `A^{398}CG` are in `SING \ H^(16)` with `R > 1/4`; all refuting values recomputed exactly | **PASS** | none; the refutation is of the reduction only, and of the literal `r_d` form, not of a located-mass form |
| 2. singleton-origin lemma and `P_d <= min(r_d, 1/60)` for `d != 0` | **PASS** | none |
| 3. conditional gate theorem `P <= 1/3 => abstain` | **PASS with repairs** | R-O5V-1: the `E1 cap E2` failure is missing from the displayed `2^{-(u+3)}`; repaired to `1 - 3 x 2^{-(u+2)} >= 1 - 2^-u`, with `L >= 400` and `S in SING`. No `L >= 400` witness of the hypothesis in the class is proved, so the theorem does not advance O5 |
| 4. `B_r <= (L - mult(S[p+r]))/60` | **PASS** | none; the earlier Hamming-distance form is indeed invalid (`A^{398}CG`, `r = 399`: `|bad| = 399`, Hamming distance `3`) |
| 5. gap-map edit and scope statement (O5 OPEN, nothing upgraded) | **PASS with repair** | R-O5V-2: the ledger check count `51` is corrected to `53` (the verifier prints `53`); R-O5V-3: the O5 paragraph's "Not independently audited" is updated, the `AUDIT-STATUS` quote is added, and plan §3.1 gets a dated correction |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5V-1--R-O5V-3 (applied on this review branch); every packet item passes after the repairs, and the universal O5 statement stays **OPEN**.>>

## 1. The displayed `r_d` reduction and the exact witnesses (item 1)

**The statement audited.** [m2-plan-506.md](m2-plan-506.md) §3.1 says, after
the universal vote bound at `n = O(L(u+2))`:

> equivalently `sum_{d in bad(r)} r_d <= 1/20` on the located event, with
> `R = sum_{d != 0} r_d` and `P[located at d] <= r_d`.

The packet reproduces exactly this display in its §0 and §3 (the block
display drops the word "with", which is not material). The definitions used
are not in the plan: `r_d = sum_{j=0}^{15} K(W_j^(d), W_j)`,
`R = sum_{d != 0} r_d` and `P_d <= r_d` are Definition 3.1, Lemma 3.2 and
Lemma 3.3 of [x10-anchor-su-506.md](x10-anchor-su-506.md) (imported audited
[I-SU]), and `bad(r) = {d != 0 : S[p+r-d] != S[p+r]}` is the packet's
notation. That is a citation gap of the plan, not of the packet.

**The two witnesses are in the class.** At `L = 400`, with `H^(16) = {S in
H_10 : the L cyclic 16-windows are pairwise distinct}`:

| `S` | primitive | `c*` | `p` | `H^(16)` | exact `R(S)` | `R > 1/4` |
|---|---|---|---|---|---|---|
| `A^{399}C` | yes | `C` | `399` | no (`A^16` occurs `384` times) | `5833547812900836967421/122880000000000000000 = 47.4735...` | yes |
| `A^{398}CG` | yes | `C` | `398` | no (`A^16` occurs) | `24792334186858730067289/6635520000000000000000 = 3.7363...` | yes |

Primitivity: a period `q < 400` would map the unique `C` (at `399`
resp. `398`) to `C`, hence `q = 0`. Both words are in `SING` because `C` is a
singleton (`G` too in the second), and `H^(16)` fails because of the `A`-run.
`R > 1/4` is exact for both.

**Every refuting value, recomputed independently** (from the definitions,
by two routes: the direct profile and, for `R`, the identity
`R = sum_j (mean_S(W_j) - q16)` of Lemma 3.2):

For `S = A^{399}C`:

* `r_0 = 16 q16 = 7.0420...`; `r_d = r_16` for every `d in [16, 384]`;
* `r_16 = 16 (19/20)^15/60 = 15181127029874798299/122880000000000000000 = 0.12354... > 1/20`;
* `bad(0) = {1,...,399}` and `bad(16) = {16}`;
* `sum_{d in bad(0)} r_d = R = 47.4735... > 1/20`;
* `sum_{d in bad(0)} min(r_d, 1/60) = 815453020057348652363/122880000000000000000 = 6.6361... >= (L-31)/60 > 1/20`
  (the exact value behind the packet's `6.636...`);
* `sum_{d in bad(16)} min(r_d, 1/60) = min(r_16, 1/60) = 1/60`.

For `S = A^{398}CG`:

* `bad(1) = {1,...,399}` (the `G` at `399` is unique), and every `r_d` with
  `d != 0` is at most `1/60`;
* `sum_{d in bad(1)} min(r_d, 1/60) = R = 3.7363... > 1/20`;
* `(L-33) r_100 = 3.5795... > 1/20`.

The packet's decimal displays (`47.47`, `0.12354`, `6.636`, `3.7363`,
`3.5795`) are correct truncations, and `R(A^{399}C)` is exactly the value
already recorded in [x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md)
§7 (`47.473534`).

**What the refutation does and does not show.** It shows that the literal
displayed condition is false on the whole target class, not merely unproved:
at `r = 0`, `bad(0)` is every nonzero shift and the sum is `R > 1/4`, and the
two witnesses fail at nonzero counters and in the min-corrected form too.
So no verifier of O5 can be that inequality alone, and the plan's
"equivalently" is wrong. It does **not** refute the vote theorem: with
`P_d <= r_d`, the inequality `sum_{d in bad(r)} r_d <= 1/20` is a sufficient
condition for `sum_{d in bad(r)} P_d <= 1/20`, and a sufficient condition
failing says nothing about its conclusion. No wrong accepted output is
exhibited. The located-mass form `sum_{d in bad(r)} P_d <= 1/20` is a
different statement and is not refuted by these numbers: at `r = 0` it is
`P - P_0`, which is not computable exactly at `L = 400`; the Monte Carlo
located fraction of `A^{399}C` (about `0.0025`, from the audited anchor-off
audit, evidence only) is below `1/20`. The packet states all of this
correctly and does not overstate the refutation; the one place worth
watching is the word "equivalently" in the plan, which the dated correction
now fixes.

## 2. The singleton-origin lemma (item 2)

**Lemma 2.1 of the packet, re-derived.** Let `S in SING`, `c*` at `p`, and
`W_j = S[p-j..p-j+15]`. If a read `Y` has a hit `(j,t)` with origin
`i = t+j`, then `Y[i] = Y[t+j] = W_j[j] = S[p] = c*`. A read located at `d`
has all hits at the common origin `i0 - d`, and at least one hit, so
`Y[i0-d] = c*`. The read position `i0-d = p-x-d` carries the truth letter
`S[x + p - x - d] = S[p-d]`, which is not `c*` when `d != 0` because `c*`
occurs only at `p`. The substitution is `c*` from a different letter with
probability `1/60`, and from `c*` itself with probability `19/20` (the
`d = 0` case). With the imported audited `P_d <= r_d`:

```
P_d <= min(r_d, K(S[p-d], c*)) = min(r_d, 1/60)  for d != 0,
P_0 <= min(r_0, 19/20) = 19/20.
```

The proof is correct, including the `d = 0` edge case and the use of
uniqueness of `c*`. It is a genuinely new constraint: `r_d` is a union bound
over the 16 anchor windows and does not see that all hits of a located read
share one origin.

**Exact toy check (mine, different word).** `S = GTCAG`, `L = 5`, `k = 2`,
`c* = A` at `p = 3`, exhaustive enumeration of the literal read law over all
`4^5` reads and all starts: `P_d <= min(r_d, K(S[p-d], c*))` for every `d`
(e.g. `P_0 = 0.932065... <= 0.95`, `P_4 = 0.001544... <= 0.016111...`),
`P_d <= 1/60` for every `d != 0`, and `sum_d P_d = P`. The packet's own toy
(`AACGA`) gives the same kind of values; my checker uses a different word and
does not read the packet's code.

## 3. The conditional gate theorem (item 3)

**The mechanism.** `ANCHOR` Definition 2.1 step 4 of
[x10-anchor-506.md](x10-anchor-506.md) abstains if fewer than `n/2` reads are
located. On `E1 cap E2` with the chain check passed, `Ahat = {W_j}`
(Theorem 1 of the anchor-off note) and the located count is
`n' ~ Binomial(n, P)`. If `P <= 1/3`, the Chernoff bound at threshold `n/2`
is `exp(-n D(1/2||P))`, and
`D(1/2||p) = (1/2) ln(1/(4p(1-p)))` is decreasing in `p` on `(0,1/2)`, so
`D(1/2||P) >= D(1/2||1/3) = (1/2) ln(9/8) = atanh(1/17) >= 1/17`
(the last by the positive series for `atanh`). At `n = 4L(u+2) >= 8000`,
`u >= 3` and `ln 2 < 7/10`, `n/17 >= (u+3) ln 2`:
`40L(u+2) - 119(u+3) >= 40*400*5 - 119*6 = 79286 > 0`. The sample size and
the constant are `n = 4L(u+2)` and `C_0 = 6 x 10^8`: by [I-YARD]
`4L(u+2) <= 6 x 10^8 N*` is `4(u+2) <= 6(u+ln L)`, i.e. `4 <= u + 3 ln L`,
which at the boundary `u = 3`, `L = 2` needs `ln 2 >= 1/3` (true, since
`ln 2 = 2 atanh(1/3) >= 2/3`).

**Repair R-O5V-1 (the constant).** The packet's first display claims
abstention with probability `>= 1 - 2^{-(u+3)}` with no conditioning. That
omits the failure of `E1 cap E2`, which costs
`2^{-(u+1)} + 2^{-(u+3)}` (Lemmas 2.1 and 2.2). What is proved is

```
P[ANCHOR outputs] <= 2^{-(u+1)} + 2^{-(u+3)} + 2^{-(u+3)}
                   = 3 x 2^{-(u+2)} = (3/4) 2^-u <= 2^-u,
```

so `(P-sound)` does follow, but the displayed abstention constant was too
strong. Two smaller points are folded into the same repair: `P` is defined
only for `S in SING` (for `S notin SING` Lemma 2.1 gives abstention up to
`2^{-(u+1)}`), and `E2`'s proof needs `L >= 17`, while the slice is
`L >= 400`. The repaired theorem is now stated in the packet as
`1 - 3 x 2^{-(u+2)} >= 1 - 2^-u`. The wrapped `ANCHOR`/orient branch only
filters `ANCHOR` outputs, so it inherits the bound.

**Is the hypothesis ever met in the class?** No `L >= 400` witness is
proved, and none is proved impossible. Two things can be said.

* It is not vacuous for a trivial reason: the audited Lemma 3.3 gives
  `P_0 >= p_loc - R(S)`, hence `P > 1/3` for every truth with
  `1/4 < R < p_loc - 1/3 = 0.436888...`. So any member of
  `{P <= 1/3} cap {R > 1/4}` must have `R >= 0.436888...`, just below the
  crude threshold `Rf = 0.440443...`. The hypothesis is confined to exactly
  the range where the existing `R`-budget argument stops.
* The only `L >= 400` evidence is the Monte Carlo located fraction of
  `A^{399}C` (about `0.0025`, audited anchor-off audit, evidence only), which
  suggests `P <= 1/3` there; it is not a proof, and `P` is not exactly
  computable at that length by enumeration.

So the hypothesis is neither proved vacuous nor proved nonvacuous: the
theorem is a conditional reduction, exactly as the packet's ledger says, and
it does not advance the universal O5 statement.

## 4. The bad-vote multiplicity bound (item 4)

**Lemma 4.2, re-derived.** `B_r = sum_{d in bad(r)} P_d` with
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`. As `d` runs over `1,...,L-1`,
`p+r-d` runs over every position of `Z_L` except `p+r`, so
`|bad(r)| = L - mult(S[p+r])`. By the singleton-origin lemma
`P_d <= 1/60` for every `d != 0`, hence
`B_r <= (L - mult(S[p+r]))/60`. The proof is correct; the margin
`P - 2B_r - 1/10 > 0` holds whenever `(L-mult)/60 < P/2 - 1/20`.

**Checks.** On my toy (`GTCAG`, `L = 5`, `k = 2`) the exact located masses
satisfy `B_r <= (L - mult(S[p+r]))/60` at every `r` (e.g. at `r = 0`,
`B_0 = 0.001913... <= 4/60`). The set-size identity
`|bad(r)| = L - mult(S[p+r])` also holds on every length-5 quaternary word
with a singleton (checked exhaustively from the definitions in the
verifier).

**The corrected set-size error.** The earlier version used the Hamming
distance `D(r) = #{x : S[x] != S[x+r]}`. That is a different set:
`bad(r)` counts positions whose letter differs from the single letter
`S[p+r]`, not positions that differ after a shift. Exact counterexample:
`S = A^{398}CG`, `r = 399`: `|bad(399)| = L - mult(G) = 399`, while
`D(399) = 3` (only the three `A|C`, `C|G`, `G|A` boundaries). So
`|bad| <= D` is false and the Hamming route was indeed invalid; the
packet's ledger records the correction, and the corrected lemma above is
what is used. For `A^{399}C`, `r = 16`, the two also differ (`1` vs `2`),
so the identity fails in both directions.

**What it does not cover.** The anchor counter `r = 0`, where
`mult(c*) = 1` gives `B_0 <= (L-1)/60`, is useless. The packet says so and
leaves `g[0] = c*` as the only protection there. That is an honest open
item, not an error.

## 5. Gap map, plan correction and scope (item 5)

The packet's O5 paragraph in [m2-gap-map-506.md](m2-gap-map-506.md) is
accurate: it records the `min(r_d, 1/60)` lemma, the exact refutation of the
displayed reduction, the conditional gate class with no `L >= 400` witness,
and the multiplicity bound; it keeps O5 **OPEN**, says nothing is
independently audited (at packet time) and claims no closure. That is the
correct scope. After this audit the paragraph is updated by R-O5V-3: a
sentence points to this review, an `AUDIT-STATUS` line is added at the end of
the O5 entry, and the O5 label stays **OPEN** - nothing is upgraded.

The packet itself is equally scoped: its §0 says it "does not prove and does
not refute the universal statement", its §5 keeps it **OPEN**, and its
ledger says "Partial". The only overstatement I found is the abstention
constant of Theorem 4.1, repaired above; it does not affect the final
`(P-sound)` conclusion.

Plan §3.1 needs the correction note: its `equivalently` is false, and a
reader could take the displayed `r_d` inequality as the statement to prove.
The dated note added under §3.1 points to this audit and keeps the universal
statement **OPEN**; the plan's own statement is not rewritten.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o5_vote_audit.py` (my own code,
`Fraction`/integer arithmetic, no randomness, no floating point in any
decision):

* `[A]` the plan's §3.1 sentence is present verbatim (the `r_d` display,
  `R = sum_{d != 0} r_d`, `P[located at d] <= r_d`), and the packet contains
  the same display;
* `[B]` the exact profile of `A^{399}C` and `A^{398}CG`: `r_0 = 16 q16`,
  `r_16 = 16 (19/20)^15/60`, constancy on `[16, L-16]`, `R` by both routes,
  the exact fractions, `R > 1/4`, the bad sets, both sums and both
  min-corrected sums, and every `> 1/20` comparison;
* `[C]` the singleton-origin lemma on the independent toy `GTCAG`
  (`k = 2`) by full enumeration of the literal read law, the `1/60` bound,
  the vote inequalities `Q_a - P/20 <= P[vote = a] <= Q_a + P/20`, the
  inexactness of the naive identity, and `B_r <= (L-mult)/60`;
* `[D]` the exact constants `p_loc`, `p_loc - 1/3`, `Rf`, the monotonicity of
  `D(1/2||p)`, the `atanh` bound, the gate polynomial and the yardstick
  boundary, and the repaired union `3 x 2^{-(u+2)} <= 2^-u`;
* `[E]` the bad-set identity on all length-5 quaternary words with a
  singleton, and the Hamming-distance counterexamples;
* `[F]` note-text checks (the exact fractions and the repaired constants in
  the packet, `53` checks in both places, the O5 entry's `OPEN` status).

The packet's verifier runs and prints `53 checks, 0 failed`; the count in
the packet's §7 agrees, and the ledger's `51` was the only stale value
(R-O5V-2).

## 7. Honesty

**Proved here (my own arguments):** the singleton-origin restatement with
the `d = 0` edge case; the `E1 cap E2` repair of Theorem 4.1's constant
(`3 x 2^{-(u+2)} <= 2^-u`); the constraint `R >= p_loc - 1/3` on any member of
`{P <= 1/3} cap {R > 1/4}`; the exact witness values are finite facts
verified below.

**Verified finite (exact, bounded):** the `L = 400` profiles, `R`, bad sets
and min-corrected sums of the two witnesses; the toy read law of `[C]`; the
constant arithmetic of `[D]`; the exhaustive bad-set identity of `[E]`.
These are evidence for the displayed instances only.

**Imported audited:** `P_d <= r_d` and `R = sum_{d != 0} r_d`
([x10-anchor-su-506.md](x10-anchor-su-506.md)); `R(S)` and
`P_0 >= p_loc - R` ([x10-anchor-off-506.md](x10-anchor-off-506.md)); the
`ANCHOR` definition and `E1`, `E2` ([x10-anchor-506.md](x10-anchor-506.md)).
The packet's own §1 import table is at these scopes.

**Open:** the universal vote bound on `SING \ H^(16)` for `R > 1/4`; a bound
on `B_r` beyond Lemma 4.2 (the joint law of the hit interval and the shift);
nonvacuity of the conditional class `{P <= 1/3} cap {R > 1/4}` at
`L >= 400`; the anchor counter `r = 0`; `(P-complete)` on `U \ E_16`;
`B > L`; composition into `X10'`. No general lower bound is claimed and no
milestone is completed.

## Ledger

- **Question.** Is the O5 vote packet's work at exactly `eps = 1/20`,
  slice `B = L`, `L >= 400`, correct: the exact refutation of the displayed
  `r_d` reduction, the singleton-origin lemma, the conditional gate theorem
  and the bad-vote multiplicity bound, and is the scope statement (O5 OPEN,
  nothing upgraded) right?
- **Result.** Yes with repairs. Item 1 passes: the plan's literal `r_d`
  condition is exactly refuted on the class by `A^{399}C` and `A^{398}CG`
  (all values recomputed), and this says nothing against the vote theorem.
  Item 2 passes. Item 3 passes after R-O5V-1 (the `E1 cap E2` failure is
  missing from the displayed `2^{-(u+3)}`; the repaired bound is
  `3 x 2^{-(u+2)} <= 2^-u`), and its hypothesis has no proved `L >= 400`
  witness, so it does not advance O5. Item 4 passes; the Hamming version was
  indeed invalid. Item 5 passes with R-O5V-2 (ledger `51` -> `53`) and
  R-O5V-3 (gap-map pointer and `AUDIT-STATUS`, dated plan §3.1 correction).
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS / PASS with repairs, one constant repaired, no
  closure, no general lower bound, no refutation of the vote theorem.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400` for the slice statements; Definition P/V; the imports of the
  packet's Section 1 at their audited scopes.
- **Evidence.** Sections 1--6; `verify_506_x10_o5_vote_audit.py` (83 exact
  checks); the packet's own verifier re-run (`53 checks, 0 failed`).
- **Failed approaches.** Treating the displayed `r_d` inequality as an
  equivalent form of the vote bound (it is only sufficient, and it is false
  on the class); the Hamming-distance set-size bound (wrong set); trying to
  close the conditional class by `P_0 >= p_loc - R` (it gives the opposite
  constraint, `P > 1/3`, in the lower `R` band).
- **Recommended next packet.** A bound on the located bad mass `B_r` from
  the joint law of the hit interval and the shift (the `1/57`-per-mismatch
  structure inside the span), and an exact or interval-arithmetic bound on
  `P` for an explicit `L >= 400` family, to test whether
  `{P <= 1/3} cap {R > 1/4}` is nonempty.
- **Branch and commit.** `research/506-s50-o5voteaudit-20261215`, based on
  `origin/research/506-s50-o5vote-20261215` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**.
