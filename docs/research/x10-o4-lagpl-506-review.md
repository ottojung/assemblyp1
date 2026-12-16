# Independent audit of `x10-o4-lagpl-506.md`: the `(P1)-(P7)` decomposition of `GROW-IMP`, the wider kind DS+, and Theorem GROW-IMP-PL (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs L-A1-L-A3 (applied on
this review branch); not Lean-checked; no milestone completion; no
general lower bound.** Session 50, 2026-12-16, branch
`research/506-s50-o4lagplaudit-20261216`, based on
`origin/research/506-s50-o4wide-20261216` (`dcc39996`) with
`origin/optimal-noisy` (`33044be5`) merged first (already an ancestor).
I did not write the audited note and I did not reuse its verifier
code. Exactly `eps = 1/20` symmetric substitution; no other noise rate
is considered.

Audited note: [x10-o4-lagpl-506.md](x10-o4-lagpl-506.md), author
verifier [`verify_506_x10_o4_lagpl.py`](verify_506_x10_o4_lagpl.py)
(`110` recorded checks, all passing on this branch; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_lagpl_audit.py`](verify_506_x10_o4_lagpl_audit.py)
(written from the definitions, sharing no code with the author's
verifier; standard library and `fractions.Fraction` only; exact
integer and rational arithmetic; no randomness beyond deterministic
xorshift reads used to compare three counting methods; `173` checks,
all passing on this branch).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **repair**, **heuristic**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The decomposition `(P1)-(P7)` of what `GROW-IMP` uses about kind DS, checked against `GROW-IMP` and its audit (`R-A1-R-A8`) | **PASS** (each listed property is used exactly as stated; `(P6)` is a robustness property, not a load-bearing one, and the note says so) |
| 2 | Theorem GROW-IMP-PL: DS+ precise and really containing DS; the proof; `K_PL = 6250000000/7`; `E[min(X,Z)] >= L/200`; `u = max(3600, ceil(6 ln L))`; not a general lower bound | **PASS with repairs L-A1-L-A3** (the theorem and all constants are correct; the literal DS+ definition did not contain DS's full loop, the min-side chain used a false intermediate inequality `Var(X-Z) <= Var X + Var Z`, and the fixed-`u` display needs one line for `u < 6 ln L`; all three are repaired without changing a theorem statement) |
| 3 | Droppability: `(P3)` at factor `<= 150`; `(P1)/(P5)`/sequential and `(P2)/(P4)` only by leaving the kind; the `T`-conditioned enrichment labelled heuristic and never a premise; exact gap `98/37605` | **PASS** (the `150` ratio is exact, the heuristic is labelled and unused, and `98/37605 = beta^2/(L alpha + beta)` at `L = 20000` is exact) |
| 4 | Imports (`GROW-IMP` + audit, Lemma LT, `PAIRWG2`, `I-X5`, `I-MEAN`) at their audited scopes; assumptions `L >= 20000`, `B(L) <= L/4`, `u >= 3` stated | **PASS** (all six imports are merged notes with independent PASS audits, cited at the same scopes; the three assumptions are explicit in Section 1 and in the theorem hypotheses; one observation on the imported small-`r_d` range is recorded in Section 5 and does not change the import's conclusion) |
| 5 | Scope: no decoder outside DS/`WIDE2`; O4 stays OPEN; no other leaf upgraded | **PASS** (the gap-map change is one O4 progress paragraph plus this audit paragraph; the O4 label is unchanged and no other entry is touched) |
| 6 | The verifier: rerun; the `110` checks test the stated claims and are not vacuous | **PASS with recorded limits** (all `110` pass; most are exact non-trivial computations; `[B]` tests a deterministic `N_d >= 1` proxy rather than the threshold present test, `[A]`'s min-side quadratic encodes the pre-repair step, and no check covers the DS/DS+ inclusion or the min-side chain; limits recorded, the verifier is left unchanged) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** L-A1-L-A3 (applied on this review branch); every packet item passes after the repairs.>>

## 1. Method and scope

I read the audited note in full and its companion verifier, the goal
scope lock ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) §3.2 and the
`X5` yardstick, the O4 statement and entry of
[m2-gap-map-506.md](m2-gap-map-506.md), and the notes this packet
builds on:

* [x10-o4-grow-506.md](x10-o4-grow-506.md) with its audit
  [x10-o4-grow-506-review.md](x10-o4-grow-506-review.md) (PASS with
  repairs `R-A1-R-A8`), which supply Lemma LT at `R >= 467` and the
  `GROW-IMP` proof skeleton;
* [x10-o4-next-506.md](x10-o4-next-506.md) with its audit
  [x10-o4-next-review-506.md](x10-o4-next-review-506.md) (PASS with
  repairs `R1-R4`), which supply `PAIRW2`, `PAIRWG2`, `WIDE2`,
  Theorems GCW2/GSW2/REG2 and Proposition 8.1 (`PAIRW2` stage
  `<= 20000 nL`);
* [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) with its audit
  [x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md)
  (PASS with repair `R1`), which supply the slice mean law
  `E[Z_d^{a,c}] = (1/L)[alpha^2 L + alpha beta (m_a+m_c) + beta^2 N_d]`;
* [x10-o4-wide-506.md](x10-o4-wide-506.md) with its audit
  [x10-o4-wide-review-506.md](x10-o4-wide-review-506.md) (PASS with
  repair `R1`) and [composition3-audit-506.md](composition3-audit-506.md)
  for the `PAIRW`/`X5` context.

Then I re-derived the new statements from the definitions and
recomputed the exact claims with my own code
([`verify_506_x10_o4_lagpl_audit.py`](verify_506_x10_o4_lagpl_audit.py)):
the theorem constants `K_PL`, `K_fwd`, `K_u` and their relations; the
gate arithmetic `c0 L u >= 288000`; the exact one-read variances and
covariance of `X` and `Z` (cross-checked against brute force at small
`L`); the position-list/full-loop identities; the literal `H_d` present
sets with the exact mean separation; the `T`-conditioned gap; and the
note/gap-map text facts.

## 2. Item 1: the decomposition `(P1)-(P7)` (PASS)

**What is right.** Reading `GROW-IMP` (Sections 3-5) and the audit
repairs literally, the seven properties are exactly what the proof
uses:

* `(P1)` content-independence of `R_d`: used twice, for Lemma LT
  conditioned on `r_d` (the selected reads are then iid copies) and for
  the truth-independence of the distribution of `r_d`, which lets the
  per-lag bound proved under `H_d` be summed in the work expectation
  under `H_{d0}`. This is precisely the repaired `R-A1` clause
  (`r_d >= 1`, subsets chosen independently of read contents).
* `(P2)` exact `Zbar`: used by `(I-MEAN)` (`thr`, `a_gap`) and by
  Lemma LT, whose tilting/Fourier argument is about exactly this
  average. `R-A3`/`R-A4` repair the proof, not the statistic.
* `(P3)` full-loop cost: the only place the evaluation method enters,
  `sum_d r_d (L-d) >= (3L/4) sum_d r_d` for `d <= L/4`. `R-A1` makes it
  load-bearing by excluding one-letter position lists from DS.
* `(P4)` present-set necessity: implication (1), including the
  type-`B`/`BG` multiplicity argument added by `R-A1`.
* `(P5)` content-independent scanned lags: every `d <= B(L)` is
  scanned at the gate, otherwise `r_d = 0` and (1) fails; the `r_d = 0`
  case is `R-A6`.
* `(P6)` only marginals: the proof never uses cross-lag independence;
  this is a robustness property, and the note presents it as such
  (Section 0 calls only `(P1)`, `(P2)`, `(P4)` statistically
  load-bearing).
* `(P7)` uniformity in `u`: Definition P's fixed home class and
  absolute constants, instantiated at `u = max(3600, ceil(6 ln L))`.

The "not used" list is also correct: `(P-sound)`, the `Psi_long` guard
(a post-decision filter), any property of lags `d > L/4`, and any
lower bound on the letter-frequency pass beyond nonnegativity.

## 3. Item 2: Theorem GROW-IMP-PL (PASS with repairs L-A1-L-A3)

**The theorem is correct.** With `n0 = N_q(L,L,u)`,
`n0 <= c_q 15000 L (u + ln L)` by `(I-PV)` and `(I-X5)`; the imported
per-lag necessity gives `E[r_d] >= (49/12500) L u`; the work lower
bound `C_w n0 L >= (L/200) B(L) (49/12500) L u` gives
`B(L) <= (37500000000/49) C_w c_q (1 + (ln L)/u)` at fixed `u`, and
`(37500000000/49)(7/6) = 6250000000/7 <= 10^9` at
`u >= 6 ln L`. The forward-only variant `(L/80)` gives
`2500000000/7 <= 4*10^8`. My verifier recomputes all three constants
and their relations exactly, including `K_PL = 150 K_GROW`.

**Repair L-A1 (DS+ containment).** As written, clause 2 of DS+ allows
only one-sided position-list evaluation. A kind-DS stage uses the full
double loop, and `PAIRW2`'s pair stage does too, so the claim "kind DS
is contained in DS+" (and "`PAIRW2` ... is in DS+") was not literally
true. The theorem's proof only uses that every admissible evaluation
costs at least the min-side, which the full loop satisfies
(`L-d >= min-side`). The note now says explicitly that the full double
loop is an admissible mode and that clause 2 is a cost floor. Nothing
in the theorem weakens: the class only grows, and the lower bound uses
the same floor.

**Repair L-A2 (the min-side Cauchy--Schwarz step).** The displayed
chain was

```
E[min(X,Z)] >= E[X] - (1/2) sqrt(Var X + Var Z),
```

which needs `Var(X-Z) <= Var X + Var Z`. That intermediate inequality
is false: at `L = 20000`, `d = 5000`, truth `H_1`, the exact one-read
values are `Var X = Var Z = 12301/50` and
`Cov(X,Z) = -3203701/1125000`, hence
`Var(X-Z) - (Var X + Var Z) = 3203701/562500 > 0` (my verifier [B],
whose formula is cross-checked against brute force at
`L = 20, 24, 30`). The valid bound is
`(1/2) sqrt(Var(X-Z)) <= sqrt((Var X + Var Z)/2)`, and with
`Var X + Var Z <= L/2 + 1/2` the conclusion is
`E[min] >= L/80 - sqrt(L+1)/2 >= L/200`, whose sufficient inequality
is `9L^2 >= 40000 L + 40000` (true at `L = 20000`,
`3.6*10^9 >= 8.0004*10^8`, and increasing). The theorem's conclusion
`E[min(X,Z)] >= L/200` and every constant are unchanged; only the
intermediate display and the sufficient quadratic are corrected. The
honesty line now states the correct Cauchy--Schwarz step.

**Repair L-A3 (fixed-`u` display).** The direct `q_d` computation
behind the display needs `q_d <= 1/50`, which the imported argument
establishes at `u >= 3600` for `L <= 10^400` and at `u >= 6 ln L`. For
`u < 6 ln L` and `L > 10^400` the direct route is not established; but
there the display follows from the already proved uniform bound,
because `7/6 <= 1 + (ln L)/u`. The note now records this one line. The
display itself is unchanged and correct.

**The `u` instantiation.** `u = max(3600, ceil(6 ln L))` satisfies
`u >= 6 ln L` and `u >= 3600`, so Lemma LT's used range
`R >= c0 L u >= 288000` and the `7/6` step both apply; my verifier [A]
checks `c0 * 20000 * 3600 = 288000` and [G] checks the trivial algebra
`u >= 6x => (u+x)/u <= 7/6`.

**Not a general lower bound.** The note says repeatedly, in Section 0,
Section 6, Section 9, the ledger and the gap-map paragraph, that this
is a method obstruction for DS+ only. That is accurate: the theorem is
about a named kind with exact `Zbar` statistics, content-independent
subsets and present-set decisions, and it proves nothing about
content-adaptive, sequential, subsampled, ratio-statistic or
convolution front ends.

## 4. Item 3: the droppability analysis (PASS)

* `(P3)` is dropped inside DS+ at a factor `<= 150`: the proof's cost
  ratio is `(3L/4)/(L/200) = 150` (and `60` forward-only), exactly
  `6*10^6 * 150 = 9*10^8 <= 10^9` relative to `GROW-IMP`'s constant.
  Section 5.1's `Theta(L)` reading is right: `E[min(X,Z)]` is at least
  `L/200` and at most `E[X] ~ L/60`, so the saving is a constant
  factor, not a scaling change.
* `(P1)/(P5)`/sequential and `(P2)/(P4)` are droppable only by leaving
  the kind: content-dependent subsets or lags, other statistics and
  other decision rules are exactly the exclusions of DS+, and the note
  states for each what would break (`Lemma LT`'s conditioning,
  implication (1), or a fresh per-lag necessity). The convolution route
  is correctly placed at `O(nL log L)`, outside the budget.
* The `T`-conditioned enrichment is labelled **heuristic** in Section
  5.2 ("No claim is made"), in Section 9 and in the ledger, and it is
  never used as a premise; the theorem does not mention it.
* The exact gap: at `L = 20000`, `m_T = m_C = 1`,
  `beta^2/(L alpha + beta) = (196/225)/(20000/60 + 14/15) = 98/37605`
  exactly; the Bernoulli variance at `N_d = 0` is `< 1/50`; the
  normal-approximation count `3 sigma^2/delta^2` is `7259`, in
  `(7000, 8000)`. All three are recomputed exactly in my verifier [E],
  and the normal approximation itself stays labelled heuristic.

## 5. Item 4: imports and assumptions (PASS)

All six imports are notes merged into `origin/optimal-noisy` with
independent PASS audits at the cited scopes: `(I-PV)` and `(I-X5)`
from composition3 §3.2/§X5(3) (`full-read-nstar-sharp`, audited
PASS), `(I-MEAN)` from `x10-o4-nonloc` Lemma 2.1 (audit `R1`),
`(I-LT)` and `(I-GROW)` from `x10-o4-grow` (audit `R-A1-R-A8`), and
`(I-PAIRW2)` from `x10-o4-next` (audit `R1-R4`). Lemma LT is imported
at its repaired scope `R >= 467` with the `1/2000` constant, and
`GROW-IMP` only needs it at `R >= 288000`. The assumptions
`L >= 20000`, `B(L) <= L/4` and `u >= 3` are stated in Section 1, in
the theorem hypotheses and in the ledger.

**Observation on the imported proof (not a defect of this note).**
`GROW-IMP` applies Lemma LT on `{r_d >= 1}`, and `r_d` can be smaller
than `467` on that event; the audit's `R-A2` remark that this "loses
nothing because `r_d >= 288000`" is not literally right, since `r_d`
is random on the complement. The range is easily covered: for one read
`Z in [0,1]` with mean `mu = thr + a_gap` and `a_gap = tau_P`, Markov
on `1 - Zbar_r` gives
`Pr[Zbar_r <= thr] >= (1-mu)/(1-mu+a_gap) >= 0.9999` for `L >= 20000`,
while `g(r) <= g(1) <= 1/(2000 sqrt(L)) <= 3.6*10^-6` there. So the
import's conclusion is sound; I record the gap and its one-line repair
without editing the merged `GROW-IMP` note or its audit.

## 6. Item 5: scope (PASS)

The note constructs no decoder outside DS/`WIDE2`, claims no general
lower bound and no milestone completion, and keeps O4 **OPEN**. The
gap-map diff adds one progress paragraph under O4; the O4 label is
unchanged and no other leaf is touched. The scope lock is respected:
exactly `eps = 1/20`, no other noise rate, no claim beyond the named
kind.

## 7. Item 6: the author's verifier (PASS with recorded limits)

I reran `python3 docs/research/verify_506_x10_o4_lagpl.py`: `110/110`
checks pass, `OK` (about 26 s). The checks are exact
`Fraction`/integer computations and are not vacuous overall: `[A]`
recomputes the three constants, the coefficient identity, the
`E[count]` value and the `150` ratio; `[B]` checks literal `H_d`
words; `[C]` checks forward/backward list counts against the full loop
on deterministic reads up to `L = 20000`; `[D]` recomputes the exact
conditional gap; `[E]` checks the note/gap-map tokens. Limits
(recorded, verifier left unchanged, following the `R-A7` precedent):

* `[A]`'s min-side check `9L^2 >= 20000L + 20000` is the pre-repair
  sufficient inequality; the repaired step needs
  `9L^2 >= 40000L + 40000` (my verifier [A]).
* `[B]`'s present set uses `N_d >= 1`, not the threshold
  `Zbar > mu0 + tau_P`; the exact mean separation is checked instead in
  my verifier [D].
* `[D]` is labelled heuristic arithmetic (the note says so), and no
  check covers the DS/DS+ inclusion or the min-side chain (my verifier
  [B], [C] do).

## 8. Repairs applied

All repairs are inline in [x10-o4-lagpl-506.md](x10-o4-lagpl-506.md)
with a dated Section 10 "Repairs from the independent audit":

* **L-A1** (Section 3): DS+ clause 2 is a cost floor; the full double
  loop is admissible, so kind DS and `PAIRW2` are literally contained.
* **L-A2** (Section 4): the min-side chain uses
  `Var(X-Z) <= 2(Var X + Var Z)` and `9L^2 >= 40000L + 40000`; the
  exact covariance counterexample is recorded; the conclusion
  `L/200` is unchanged.
* **L-A3** (Section 4): the fixed-`u` display for `u < 6 ln L` follows
  from the uniform bound.

No repair changes a theorem statement, a proved constant, a class
inclusion that the theorem needs, or a label. The repaired note is not
re-audited.

## Ledger

- **Question.** Are the decomposition `(P1)-(P7)`, Theorem GROW-IMP-PL
  for the wider kind DS+, the droppability analysis and the imports of
  `x10-o4-lagpl-506.md` correct at their stated scopes, and is its
  verifier genuine?
- **Result.** Yes, with repairs L-A1-L-A3. The decomposition matches
  `GROW-IMP` and `R-A1-R-A8`; the theorem, `K_PL = 6250000000/7`,
  `K_u = 37500000000/49`, `K_fwd = 2500000000/7` and
  `E[min(X,Z)] >= L/200` are correct; DS+ needs its clause-2 cost
  floor to contain DS; the min-side display needed the factor
  `sqrt 2`; the fixed-`u` display needed one line for `u < 6 ln L`.
- **Epistemic class.** Independent audit of an analytical research
  note; exact finite verification with my own code; not
  Lean-checked; the repaired note is not re-audited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  Definition P/V; `L >= 20000`, `B(L) <= L/4`, `u >= 3`; the
  audited imports listed in Section 1.
- **Evidence.** This review; `verify_506_x10_o4_lagpl_audit.py`
  (`173` exact checks: constants and gate arithmetic, exact
  variance/covariance with brute-force cross-checks, the failure of
  the intermediate inequality, position-list/full-loop identities,
  literal `H_d` facts with the exact mean separation, the
  `T`-conditioned gap, note/gap-map text, and the `u` algebra); the
  author's verifier rerun (`110/110`).
- **Failed approaches.** Using `Var(X-Z) <= Var X + Var Z` (false;
  the covariance is negative); reading DS+ as containing DS without
  admitting the full loop; deriving the fixed-`u` display directly at
  `u < 6 ln L` for `L > 10^400`; reading the author's `[B]` as the
  threshold present test; treating the `T`-conditioned normal
  approximation as a theorem.
- **Recommended next packet.** A bandit-style lower bound for
  content-adaptive sequential elimination (the class Section 5.2
  leaves open), or a growing-lag front end outside DS+ with a proved
  `O(nL)` bound, or a decoder for another named subclass of
  `U \ E_16` outside `WIDE2`.
- **Branch and commit.** `research/506-s50-o4lagplaudit-20261216`,
  based on `origin/research/506-s50-o4wide-20261216` (`dcc39996`)
  with `origin/optimal-noisy` (`33044be5`) merged first; signed
  commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
