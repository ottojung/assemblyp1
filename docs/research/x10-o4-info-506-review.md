# Independent audit of `x10-o4-info-506.md`: the `e = 1` cycle identity, exact small-`L` KL tests, and large-`L` float scaling (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-AUD1-R-AUD3 (applied on
this review branch; the repaired note is not re-audited); no unconditional
lower bound; no milestone completion; O4 stays OPEN.** Session 50,
2026-12-16, branch `research/506-s50-o4infoaudit-20261216`, based on
`origin/research/506-s50-o4info-20261216` (`d4e27cd8`) with
`origin/optimal-noisy` merged first (already an ancestor of the packet
tip; the merge was attempted and reported up to date). I did not write
the audited note and I did not reuse its verifier code. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Audited note: [x10-o4-info-506.md](x10-o4-info-506.md), author verifier
[`verify_506_x10_o4_info.py`](verify_506_x10_o4_info.py) (`268`
recorded checks, all passing on rerun; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_info_audit.py`](verify_506_x10_o4_info_audit.py)
(written from the definitions, sharing no code with the author's
verifier: sliding-window law DP instead of residue classes,
first-letter-enumerated cycle DP, independently structured rigorous
`Fraction` log bounds, own float DP; standard library only; exact
integer/rational arithmetic where exactness is claimed; no randomness;
`8072` checks, all passing on this branch).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **computed float** (floating-point computation;
evidence only, not exact), **heuristic** (labelled; never a premise),
**conjecture** (labelled; never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma I1 (`e = 1` start-averaged linear count law is an exact mixture of the cycle-count law): statement, hypotheses, proof; exhaustive exact rational tests on small `L` with own code | **PASS** (proof is correct; identity holds exactly on every tested law, including non-`H_d` circular truths and exhaustive per-`Y` counting over all `4^L` noisy reads at `L <= 5`) |
| 2 | Exact mean-equality off the diagonal (second-order mechanism): the proof | **PASS** (every computed off-diagonal mean agrees exactly as `Fraction`s; the mechanism is confirmed by an explicit marker-expansion argument re-derived here: first moments agree, so the KL gap is second-order) |
| 3 | Computed exact finite range: full `(d,e)` KL matrices to `L = 32`; every Info-Off ratio far below `1` (max `0.0023` at `L = 8`, shrinking with `L`); diagonal `L*KL` growing `2.8 -> 18.8` at `e = 1` | **PASS** (reproduced in full on the same grid with independent code: max written-reading ratio `0.00223` at `L = 8`, `e = 2`; diagonal values match the quoted table to `2e-9`; `L*KL` grows `2.82 -> 18.83` at `e = 1`) |
| 4 | Float evidence (`e = 1`): `L*KL` peaks `~1110` near `L = 4096`, declines to `709` at `L = 65536`; orientation split (reverse `~0`, forward noise `L/3600` meets one-pair signal near `L = 1500..3600`); labelled evidence only; validation against exact values at `L <= 64` | **PASS with repair R-AUD2** (evidence-only labelling is correct and no proof is claimed; table spot-checks at `L = 256,512,1024` reproduce exactly; float/exact agreement is `1.1e-16..5.6e-16` at `L = 8,16`; the reverse-`~1e-6`-throughout wording is narrowed: reverse per-orientation KL is `~2e-6` at `L = 16` and decays) |
| 5 | Conditional failure theorem restated with every hypothesis; Corollary 6.2 kept conditional; SEQ-TC note and its audit repairs used only at audited scopes (in particular the wrong-way-round bound finding, hence two unproved steps) | **FAIL as written; PASS after repairs R-AUD1, R-AUD3** (Section 5 was committed truncated mid-sentence, so the restatement was unverifiable; repaired by narrowing to the displayed scope lock plus an explicit pointer to the seq note's repaired Corollary 6.2; the note uses both (Info-Off) and (Info-Upper) as conjectures and never as proved premises) |
| 6 | Failed approaches, including the claim that a uniform finite-instance refutation is impossible in principle | **PASS with repair R-AUD3** (the impossibility claim in Section 1 is correctly stated as a quantifier argument; the Section 6 decoder-sketch forward reference pointed into the truncated tail and is narrowed: the sketch is not reconstructed and nothing depends on it) |
| 7 | Scope: O4 stays OPEN; no leaf upgraded; no general lower bound claimed | **PASS** (the repaired note states O4 OPEN throughout, claims no decoder, no leaf upgrade, and no general lower bound) |
| 8 | The verifier: rerun; its `268` checks test the stated claims and are not vacuous | **PASS with recorded limits** (all `268` pass on rerun; blocks [A]-[E] are genuine exact computations over the full grid; the `L = 8`, `e = 1` written-reading ratio instance is an empty sum, but the extended reading is checked alongside; block [F] is shallow text presence only) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-AUD1-R-AUD3 (applied on this review branch); the repaired note is not re-audited.>>

## 1. Method and scope

I read the audited note in full, its companion verifier, the goal
scope lock ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
the SEQ-TC note ([x10-o4-seq-506.md](x10-o4-seq-506.md)) Sections 5-6 and
its audit ([x10-o4-seq-506-review.md](x10-o4-seq-506-review.md)) Sections 4-5
(the wrong-way-round bound, repairs S-A4/S-A5, (Info-Off) + (Info-Upper)),
and the O4 entry of [m2-gap-map-506.md](m2-gap-map-506.md).

Then I re-derived the claims from the definitions and recomputed them
with my own code
([`verify_506_x10_o4_info_audit.py`](verify_506_x10_o4_info_audit.py)):
laws by a sliding-window DP (trailing-`e`-tuple state) rather than the
author's residue-class DP, cross-checked for equality on the grid;
cycle laws by a first-letter-enumerated DP; rigorous `Fraction`-interval
KL by independently structured range-reduced atanh bounds; the Lemma I1
counting step by exhaustive enumeration over all `4^L` noisy reads at
`L <= 5`; float cycle-DP + mixture spot-checks; orientation-split and
crossover arithmetic; note/gap-map text facts.

The headline defect: the note was committed truncated — Section 5 ends
mid-sentence at `of unknown` followed by a literal truncation marker,
so packet items 5-6 were unverifiable as written. Repairs R-AUD1-R-AUD3
narrow the affected passages without adding new mathematics.

## 2. Item 1: Lemma I1 (PASS)

**Statement and hypotheses.** At the `B = L` slice (`h = L`, read length
`L`), for every circular truth `S`, every `L >= 2`, lag `e = 1`,
`M(Y)` the cycle `(T,C)` count of the noisy circular read `Y` and
`C(Y,t)` the linear count at start `t`, the note claims
`C(Y,t) = M(Y) - B(Y,t)` with binary `B(Y,t) = [Y_{t-1} = T][Y_t = C]`
and the start-averaged mixture (I1). The hypotheses are exactly what the
argument needs: the read covers the whole circle (so the cyclic law of
`Y` is start-independent and only the linearization changes with `t`),
uniform start, `e = 1` (single missing edge). The remark that no such
identity holds for `e >= 2` (there `e` edges wrap past the boundary) is
correct.

**Proof.** Each linearized window `(i,i+1)`, `i <= L-2`, is a cycle edge;
the single missed edge is `(t-1,t)`. Hence `C(Y,t) = M(Y) - B(Y,t)`.
For fixed `Y` with `M(Y) = m`, `#{t : B(Y,t) = 1}` counts the `TC`
cycle edges, i.e. equals `m` (`t |-> s = t-1` is a bijection), so
`#{t : C(Y,t) = k} = (L-m) 1{m = k} + m 1{m = k+1}`. Averaging over `t`
and `Y` gives (I1), including the edge cases (`k = 0` gives weight
`1` on `P(M = 0)`; `k = L` gives `0`). Every step checks out; the
`O(L*K)` consequence (one residue class; no rotation loop) follows.

**Exact tests (own code).** Per-`Y` identity `Clin = M - B` and the
missing-edge count `#{t : B = 1} = M` hold for every one of the all
`4^L` noisy circular reads at `L = 2,3,4,5`. The distributional mixture
identity holds exactly (as `Fraction`s) for `L = 2..8` all `d`, for the
note's grid `L = 8,12,16,24,32` with `d in {1,D'}`, and for three
non-`H_d` circular truths (all-`T`, alternating, period-4). The two DP
formulations (author's residue classes vs mine) agree on every tested
law.

## 3. Item 2: off-diagonal mean equality (PASS)

Every computed off-diagonal mean agrees exactly: `E[count]` under `H_d`
equals `E[count]` under `H_{D'}` as `Fraction`s for all `d != e` in the
grid (`L = 8,12,16` all `e`; `L = 24,32` at `e = 1,2`). I re-derived the
mechanism analytically by marker expansion, confirming it is not a
numerical accident. Write `p_T(a) = P(Y = T | a)`,
`p_C(b) = P(Y = C | b)` (`b_T = 1/60` baseline, jumps `Delta_T`,
`Delta_C` at the markers). The `G` marker is invisible to `(T,C)`
pairs (`p_T(G) = p_C(G) = b_T`). Forward orientation:
`E = L b_T b_C + b_T Delta_C + Delta_T b_C + Delta_T Delta_C 1{e = d}`,
each single-marker term counted exactly once for every `d`, so all
`d != e` agree. Reverse orientation: `R = rc(S)` carries one `C`
marker in a sea of `T`; position-chasing gives exactly one `(T,C)`
truth pair at lag `e` for every `d` (for `1 <= e <= L/2` the potentially
colliding start never lands on a marker). Hence first moments agree and
the KL gap is purely second-order — the note's mechanism sentence is
accurate.

## 4. Item 3: exact finite range (PASS)

Reproduced the full grid with independent code (same
`(L,d,e)` coverage as the author: `L = 8,12,16` all `e`; `L = 24,32`
at `e = 1,2`; `8072` audit checks total, all passing):

* Diagonal KL intervals match the quoted table to `2e-9` with interval
  width `<= 1e-9`: `e = 1`: `0.352030682` (`8`), `0.424808819`
  (`12`), `0.4742302632` (`16`), `0.5413598654` (`24`),
  `0.5884135917` (`32`); `e = 2`: `0.2340008571`, `0.3066832798`,
  `0.3653006726`, `0.4484139285`, `0.5077887696`. `L*KL` grows
  `2.82, 5.10, 7.59, 12.99, 18.83` at `e = 1` — the `U/L` order is
  nowhere visible on the exact range, as the note says.
* Off-diagonal ratios (both the written `d < D` and extended `d <= D`
  readings): max written-reading ratio `0.00223` at `L = 8`, `e = 2`
  (within the quoted `<= 0.0023`); at fixed `e` the ratios shrink with
  `L` (`e = 1`: `5.2e-07 -> 2.3e-07`; `e = 2`: `5.0e-06 -> 5.1e-07`
  from `L = 12` to `L = 32`). Every ratio is far below `1`. No
  counterexample to (Info-Off) at any computed instance.
* Limits (recorded, not hidden): exactness reaches `L = 32`; the
  `(Info-Upper)` regime (`L >= 20000`) is far beyond it; the diagonal
  at `e >= 3`, `L >= 24` is sampled, not exhaustive. Finite
  computations constrain constants on their range only.

## 5. Item 4: float scaling (PASS with repair R-AUD2)

**Evidence-only labelling (PASS).** Section 4 is headed "computed
float, evidence only", states the `1/L` reading as consistency ("the
data are consistent with ..."), and explicitly says "hence not a proof
of (Info-Upper)". The mechanism paragraph is labelled heuristic. No
float number is used as a proof premise anywhere.

**Spot-checks (own float DP, no truncation, full support).**
`L = 256`: `KL = 0.880489`, `L*KL = 225.4`;
`L = 512`: `0.817741`, `418.7`;
`L = 1024`: `0.673171`, `689.3` — all matching the table (relative
error `< 1e-6`). The `L = 2048..65536` rows were not recomputed here
(cost); the checked rows cover the rising branch through the turnover
region's onset. Float route vs exact rational laws: max abs diff
`3.4e-16` (`L = 8`), `5.6e-16` (`L = 16`), validating the note's
`~1e-16` agreement claim at the checked sizes (`L <= 64` validation as
stated was not rechecked beyond `L = 16` — recorded limit).

**Orientation and crossover.** At `L = 16` my code gives forward
per-orientation `KL = 1.6768` (inside the quoted `1.68-1.93` band up to
rounding) and reverse `2.08e-06`. Repair R-AUD2 narrows the note's
"reverse `~10^-6` throughout": reverse is `~2e-6` at `L = 16` and
decays (`~3e-7` at `32`, `~7e-8` at `64`, `~4e-9` at `256`). Forward
carries essentially all the KL, as claimed. Crossover arithmetic
checks out: one-pair signal
`(57/60)^2 - 1/3600 = 0.9022` vs forward noise mean `L/3600` meet at
`L ~= 3248`, inside the quoted `1500-3600` turnover scale. Uniformity
over `e <= L/4` remains unproved, as the note states.

## 6. Item 5: conditional failure theorem (FAIL as written; PASS after R-AUD1/R-AUD3)

As committed, Section 5 ended mid-sentence, so the "restated with
every hypothesis" claim was unverifiable: **FAIL**. Repair R-AUD1
completes the cut-off sentence with the scope-lock hypotheses already
displayed in Section 0 and points explicitly to the repaired Corollary
6.2 of the seq note (repairs S-A1-S-A7) for the authoritative
conditional statement; the missing tail is not reconstructed and no
further claim from it is used. After repair: both (Info-Off) and
(Info-Upper) are used only as labelled conjectures, never as proved
premises; the implication itself is the audited repaired proof, not
re-examined here (its scope is the SEQ-TC target-measurable class at
`u0 = max(3600, ceil(6 ln L))`). In particular the earlier audit's
finding is preserved: the original corollary used Lemma INFO's lower
bound the wrong way round, so the repaired form needs both unproved
steps — the upper bound (Info-Upper) for the read-count direction and
(Info-Off) for the lag-budget direction. No unconditional bound is
asserted.

## 7. Item 6: failed approaches (PASS with repair R-AUD3)

The impossibility-in-principle claim (Section 1) is correctly stated:
both conjectures quantify over all `L >= 20000` with existentially
quantified constants, so a finite computation can only bound constants
from below on its range and look for counterexample trends — it cannot
refute either statement. That logic is sound and correctly scoped. The
Section 0 forward reference to a Section 6 hypothetical-decoder sketch
pointed into the truncated tail; repair R-AUD3 narrows it (sketch not
reconstructed; nothing depends on it). No failed approach is
misrepresented as a general obstruction.

## 8. Item 7: scope (PASS)

The repaired note keeps O4 **OPEN** in the status block, Sections 0, 1,
3, 5, 6, and the gap-map entry; upgrades no leaf; constructs no
decoder; claims no general lower bound (the Section 5 header sentence
"No unconditional lower bound is proved" and the Section 6 record
state this explicitly). Scope lock respected: exactly `eps = 1/20`,
`B = L` slice only.

## 9. Item 8: the author's verifier (PASS with recorded limits)

Rerun: `python3 docs/research/verify_506_x10_o4_info.py` prints
`OK: 268 exact checks passed` (about 21s here). Assessment by block:

* **[A]** genuine: total-weight identities `sum = 2L*60^L` and support
  agreement over the full grid; would fail on any miscount.
* **[B]** genuine: exact `Fraction` mean equalities at every
  off-diagonal grid point.
* **[C]** genuine: rigorous KL intervals with explicit geometric tails,
  tight (`<= 1e-9`) around the quoted table.
* **[D]** genuine with one vacuous instance: the `L = 8`, `e = 1`
  written-reading sum is empty (`= 0`); the extended `d <= D` reading
  (`1.04e-6`) is checked alongside, and every other instance is a
  genuine small-positive ratio. Not vacuous overall.
* **[E]** genuine: cycle-total identities plus exact mixture equalities
  at `L = 8,12,16,24,32`.
* **[F]** shallow text presence checks only (recorded limit); the
  Section 4 float table has no author-verifier coverage — it is covered
  by my block [F] spot-checks instead.

Following the S-A7 precedent, limits are recorded here and the author
verifier is left unchanged.

## 10. Repairs applied

All repairs are inline in [x10-o4-info-506.md](x10-o4-info-506.md)
(Sections 0, 5, 6) with dated notes, and in the O4 gap-map entry:

* **R-AUD1** (Section 5): truncated restatement narrowed to the
  displayed scope lock plus pointer to the seq note's repaired
  Corollary 6.2; no unconditional claim added; Corollary 6.2 stays
  conditional.
* **R-AUD2** (Section 4): reverse-orientation wording narrowed
  (`~2e-6` at `L = 16`, decaying — not `~1e-6` throughout).
* **R-AUD3** (Section 0 item 5, Section 6): decoder-sketch forward
  reference narrowed (sketch lost to truncation, not reconstructed;
  nothing depends on it); Section 6 now holds the repair record.

The repaired note is not re-audited.

## Ledger

- **Question.** Are Lemma I1, the off-diagonal mean equality, the exact
  `(d,e)` KL computations to `L = 32`, the `e = 1` float scaling curve,
  the conditional failure restatement, the failed-approach/impossibility
  claims, the scope, and the `268`-check verifier in
  `x10-o4-info-506.md` correct at their stated scopes?
- **Result.** Yes after repairs R-AUD1-R-AUD3: Lemma I1 proved and
  exactly confirmed; mean equality exact with the second-order
  mechanism derived; all exact numbers reproduce (max ratio `0.00223`,
  diagonal `L*KL` `2.82 -> 18.83`); float table spot-checks match with
  evidence-only labelling intact; the conditional theorem is complete
  only after the truncation repair and stays conditional on both
  (Info-Off) and (Info-Upper); O4 stays OPEN.
- **Epistemic class.** Independent audit of an analytical research
  note; exact finite verification with my own code (sliding-window DP,
  exhaustive per-`Y` counting, rigorous KL intervals; `8072` checks)
  plus float spot-checks; not Lean-checked; the repaired note is not
  re-audited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`
  slice (`h = L`); the audited SEQ-TC imports (Lemma INFO, Theorem KLB,
  repaired Corollary 6.2) at their audited scopes.
- **Evidence.** This review;
  `verify_506_x10_o4_info_audit.py` (`8072` audit checks: laws/means/
  KL-intervals/ratios/identity/float/text); the author verifier rerun
  (`268/268`).
- **Failed approaches.** Reading the truncated Section 5 as a complete
  restatement (repaired by narrowing, not reconstruction); using the
  float curve as proof (the note does not — evidence only); inverting a
  KL lower bound into a read-count bound (the seq audit's finding,
  preserved: two unproved steps are needed).
- **Recommended next packet.** Prove (Info-Upper) (`KL_e(e) <= U/L`,
  the more tractable missing bound) and (Info-Off) (or a slowly growing
  `Kappa(L)`) to turn the repaired Corollary 6.2 into a theorem; or
  extend the exact DP reach toward the turnover scale (`L ~ 10^3`) to
  tighten the finite evidence.
- **Branch and commit.** `research/506-s50-o4infoaudit-20261216`,
  based on `origin/research/506-s50-o4info-20261216` (`d4e27cd8`)
  with `origin/optimal-noisy` merged first (already an ancestor);
  signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
