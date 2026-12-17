# Independent audit of `x10-o4-law-506.md`: the exact two-component count-law decomposition, the `L <= 32` table, the exact anchors and the `e = L/4` float diagonal (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-L1-R-L5 (applied on
this audit branch; the repaired note is not re-audited); no general
lower bound; no milestone completion; `(Info-Upper)` stays a
conjecture and O4 stays OPEN.** Session 50, 2026-12-17, branch
`research/506-s50-o4lawaudit-20261217`, based on
`origin/research/506-s50-o4law-20261217` (`43c89e4d`) with
`origin/optimal-noisy` (`c7b44983`) merged first. I did not write the
audited note and I did not reuse its verifier code. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Audited note: [x10-o4-law-506.md](x10-o4-law-506.md), author verifier
[`verify_506_x10_o4_law.py`](verify_506_x10_o4_law.py) (`74` recorded
checks, all passing on rerun in 1 min 56 s; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_law_audit.py`](verify_506_x10_o4_law_audit.py)
(written from the definitions, sharing no code with the author's
verifier: an own 4-state chain DP instead of the author's 2-state DP, an
own rank-2 transfer-matrix cycle DP instead of the author's 2-state cycle
DP, an own fixed-point `atanh` logarithm with a geometric tail bound
instead of the author's `Decimal` margin, and an own `numpy` float path;
`406` exact checks, 7 min 8 s, peak RSS `85 MB`).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **computed float** (floating-point computation;
evidence only, not exact), **heuristic** (labelled; never a premise),
**conjecture** (labelled; never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma L1: the exact two-component decomposition of the pooled count law at `L = m e` with the zero atom split by orientation; re-derive it and check every hypothesis (`1 <= e <= D <= L/4`, `D' = L//4+1`, the `H_d` family); independent exact small-case tests | **PASS with repair R-L4** (the display is re-derived: for a fixed window the noisy letters are independent, `C_e` is the sum of independent residue-chain counts, a chain without a marker letter is all `A` forward and all `T` reverse, so the joint law is the marker product times `gA^{e-k}` or `gT^{e-k}`; the hypotheses `e \| L`, `e >= 3`, `1 <= d <= L/2` are exactly the ones used, and `H_d` is primitive with `d, d+1` distinct from `0`; the identity holds as an exact `Fraction` identity against the full pooled window DP in every one of the 127 tested `(L,e,d)` cases, including `e = 3`, `e = L`, `d = e`, `d = D'`, `d = L/2` and marker-coincidence cases; the proof's `k_t` parenthetical is wrong when markers share a residue class - `k_t <= 3`, filled to `3` - which is R-L4) |
| 2 | The exact all-`e` diagonal table at `L <= 32` and the exact anchors `L*KL = 974.886250494` at `L = 2048, e = 1` (width `8.2e-67`) and `L*KL = 95.062268` at `L = 256, e = 64`, reproduced with own code (rigorous intervals or exact rationals) | **PASS with repair R-L1** (all `23` table entries reproduce: my rigorous interval for each entry lies inside the `+/-0.5e-5` band of the printed value, e.g. `2.81625` at `L = 8, e = 1` and `7.92312` at `L = 32, e = 8`; the `L = 2048` anchor reproduces as `974.886250494` with my own interval of width `1.3e-149`; the `L = 256, e = 64` anchor reproduces as `95.062268`. The stated width `8.2e-67` is not what the committed verifier produces: it runs at 60 digits with margin `10^-50`, so its width is `8.2e-47`; `8.2e-67` corresponds to an 80-digit, `10^-70` run - R-L1. The value is unaffected) |
| 3 | Float evidence (`e = L/4` diagonal to `L = 8192`, `L*KL` still rising to about `565`; `e = 1` values `1109.8` at `4096` and `996.0` at `8192`): labelled as floats, and "the peak near `L = 4096` is real at the computed level" claims no more than the evidence shows; does the evidence support or weaken (Info-Upper)? | **PASS with recorded limits** (labels are correct: Section 5's table is headed "computed float, validated exactly to `L = 256`" and Section 7 says "Computed (finite range; exact at 2048, float elsewhere)"; I reproduce the `e = L/4` values independently as `95.0623, 187.8041, 313.2362, 447.1823, 541.8513, 564.8591`, strictly rising, and the `e = 1` values as `1109.84` at `4096` and `995.98` at `8192`; float against exact at `L = 64, 128, 256` deviates by at most `1.3e-15` in the laws. The peak claim is properly hedged: with my exact `L*KL = 1109.8428627876` at `L = 4096` the rise from the exact `974.886250494` at `2048` is now exact, while the decline to `8192` remains float, so "peak" as opposed to a plateau rests on float only; the `11%`/`14%` margins are far above float error. The evidence is consistent with (Info-Upper) with `U` of order `10^3` and contains no counterexample; it neither proves nor weakens the conjecture, and the still-rising `e = L/4` family (`565` at `8192`) does not support a small `U` either) |
| 4 | Scope: (Info-Upper) stays a conjecture, O4 stays OPEN, no leaf upgraded; no earlier merged theorem contradicted; the failed approaches and the recommended next step correctly stated | **PASS with repair R-L2 and one recorded limit** (the note keeps (Info-Upper) a conjecture and O4 OPEN throughout and upgrades no leaf; I found no contradiction with an earlier merged theorem - Lemma I1 is used only at `e = 1`, Lemma F3 only at `L >= 5` after F-A4, Lemma U1/U2 at their audited scopes, and the SEQ-TC steps only as conjectures. The mean-shift baseline (`~11.8`, not the mechanism), the chi-square (`3.78` down to `0.51`, blocked in order unless `O(1/L)`) and the naive telescoping (`0.66`-`0.91` of the target, no contraction) are correctly stated. The bulk mean is not: `L/3600 >= 5.5` is the `e = O(1)` value, while the worst case on `e <= L/4` is `(L-e)/3600 = 4.2` at `e = L/4` - R-L2. The projection-dual `L1` bound at `e = Theta(L)` is not recorded in any note on the branch, so I could not verify it; the exact diagonal KL does decay (`0.371` to `0.069` over `e = L/4`, `L = 256..8192`), so the sentence's conclusion is consistent, but the attestation is missing. The killed exact `L = 4096` run is consistent with the resource limit: my single exact cycle DP at `L = 4096` takes 68 s, so the four-run KL is about 4.5 min and at `L = 8192` about 36 min, beyond this packet's budget) |
| 5 | The verifier: rerun it; its `74` checks test the stated claims and are not vacuous (mutations) | **PASS with recorded limits** (`python3 verify_506_x10_o4_law.py` prints `OK: 74 exact checks passed` in 1 min 56 s. Blocks `[A]` (brute force over all noisy chains and a full window at `L = 6`), `[B]` (pooled brute force at `L = 8`), `[C]` (Lemma L1 against the full window DP at seven `(L,e)`) and `[D]` (Lemma I1) are substantive; `[E]` checks rounded interval midpoints of the table, `[F]`/`[G]` the anchors with `1e-6` tolerance and a width bound, `[H]` only the orientation dominance at `L = 32`, and `[J]` text presence only. I ran 16 mutations: 12 are caught; the survivors are one slack mutation (`[G]`'s target changed in its last digit, inside the `1e-6` tolerance), one equivalent mutation (swapping the `C`/`G` wrap bookkeeping in `cycle_int` is invisible because `H_d` has `T` at `0`, so `w_C = w_G = 1`), and two coverage reductions (dropping `d = e` from block `[C]`; changing block `[B]`'s `e` from `2` to `3`). Recorded limits: no float claim of the note is checked by the verifier (the float path is not committed), the `8.2e-67` width is not what it computes (R-L1), and block `[G]` alone is about 2 min of the runtime) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-L1-R-L5 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the audited note in full, its author verifier, the scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), the Fisher note
([x10-o4-fisher-506.md](x10-o4-fisher-506.md)) with its review
([x10-o4-fisher-506-review.md](x10-o4-fisher-506-review.md), repairs
F-A1-F-A5), the information note ([x10-o4-info-506.md](x10-o4-info-506.md))
with its review (R-AUD1-R-AUD3), the upper note
([x10-o4-upper-506.md](x10-o4-upper-506.md)) with its review (U1-A1,
U2-A1, U-A2), and the SEQ-TC note's quoted steps.

I then re-derived the claims from the definitions and recomputed them
with my own code
([`verify_506_x10_o4_law_audit.py`](verify_506_x10_o4_law_audit.py)):

* the exact one-read laws by an own 4-state chain DP (state = previous
  noisy letter, substitution weights, shift on `(T,C)`), validated
  against brute-force enumeration of every noisy chain and of every
  noisy window at `L = 6`;
* the pooled window law by convolving the chains of all `2L` windows;
* the `e = 1` cycle law by an own rank-2 transfer-matrix product
  (`J + (x-1)e_T e_C^T = U V^T`), validated against brute force at
  `L = 4..7`, and the Lemma I1 mixture derived and checked against the
  full window law;
* `KL` brackets by fixed-point `atanh` logarithms with a geometric tail
  bound (integer arithmetic, no `Decimal`, no float), so every bracket
  is rigorous for the exact rational laws;
* the float evidence by an own `numpy` path, labelled float only.

The exact computations are bounded by `L = 32` (full window DP),
`L = 256` (`m = 4` window DP) and `L = 2048, 4096` (`e = 1` cycle DP).
Memory stayed far below the `3 GB` budget with at most one process.

## 2. Item 1: Lemma L1 (PASS with R-L4)

**Re-derivation.** Fix a window `b` (a rotation of `H_d` or of its
reverse complement) and a start. The noisy letters are independent with
`P(Y_i = a) = alpha + beta [b_i = a]`, `alpha = 1/60`, `beta = 14/15`.
Every pair `(i, i+e)` lies in one residue chain mod `e`, and different
chains use disjoint letters, so `C_e` is a sum of independent chain
counts. In the forward orientation `H_d` is `A` off `{0, d, d+1}`, so a
chain carrying none of `T, C, G` is all `A`; in the reverse orientation
`rc(H_d)` is `T` off `{L-1, L-d-1, L-d-2}`, so a chain carrying none of
`A, C, G` is all `T`. Hence, for each start, the joint law is the marker
product over the chains hit by the three marker letters, filled with
`gA_m` (forward) or `gT_m` (reverse) to `e` chains. Averaging over the
`L` starts and the two orientations gives
`P_d = (1/2)(u_d (x) gA_m^{e-3} + v_d (x) gT_m^{e-3})`.

**Hypotheses.** `L = m e` makes every chain exactly `m` positions
(`m-1` edges); `e >= 3` makes `e-3` non-negative (the fill is `3-k_t` in
the marker average plus `e-3` in the bulk, total `e-k_t`); `1 <= d <= L/2`
makes `d` and `d+1` distinct from `0` mod `L` and from each other, so
`H_d` has exactly the three stated markers and is primitive with
multiplicities `A*`. All are used, and the lemma is stated with exactly
them (it does not need `e <= L/4`; the use in Section 5 does).

**Independent exact tests.** Exact `Fraction` identity against my pooled
window DP for every `(L, e, d)` with `L` in
`{6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 32, 48, 64}`, `e` in
`{3, 4, 5, 6, 8}` with `e | L`, `d` in `{1, 2, e, D'}` clamped to
`d <= L/2`, plus marker-coincidence cases
`(12,3,2), (12,3,3), (12,3,5), (12,6,5), (24,6,5), (24,6,6), (24,6,11)`
and the `m = 1` boundary `(8,8,1), (8,8,4)`: 127 cases, no failure. I
also check the per-start marker identity (marker product times
`bulk^{e-k}` equals the full chain product) at
`(12,3,2), (16,4,5), (24,6,6)` for three starts each.

**R-L4.** The proof says `k_t = 3` forward and `3` reverse. `k_t` is
the number of distinct marker chains and can be `2` (e.g. `H_e` forward
with `e >= 2`; reverse when two markers share a residue class). The
note itself already hedges the forward case; the parenthetical is
narrowed to `k_t <= 3`, filled to `3`. The display and proof are
unaffected (all the exact tests above pass).

## 3. Item 2: the exact table and the anchors (PASS with R-L1)

**Table.** For every `(L, e)` of Section 3 (`L in {8,12,16,24,32}`,
`e <= L/4`) I compute the exact window laws of `H_{D'}` and `H_e` and a
rigorous `KL` bracket, then check that the whole bracket (not merely its
midpoint) lies within `+/-0.5*10^-5` of the printed 5-decimal value: all
`23` entries pass, `2.81625` (`L = 8, e = 1`) through `7.92312`
(`L = 32, e = 8`).

**Anchors.** At `L = 2048, e = 1` my own cycle DP plus the Lemma I1
mixture gives a rigorous `L*KL` interval containing `974.886250494`,
with width `1.3*10^-149` (160-digit fixed point). At `L = 256, e = 64`
the exact `m = 4` window DP gives `95.062268` (it rounds to the printed
six decimals).

**Extra exact values.** The audit also computes `L*KL = 1109.8428627876`
at `L = 4096, e = 1` (the value the note records as killed by the
resource limit), the exact zero atoms at `L = 1024, e = 1` for
`H_{D'}` (`0.729325` forward, `5.5146*10^-9` reverse, pooled `0.364662`,
re-confirming F-A5 exactly), and the reverse-orientation `L*KL =
4.36*10^-6` at `L = 64, e = 1` (the note's `4.4*10^-6`).

**R-L1.** Section 4 says "80-digit `Decimal` intervals with an explicit
`10^-70` margin" and prints width `8.2*10^-67`. The committed verifier
is `getcontext().prec = 60` with `MARGIN = 10^-50`, and its `L*KL`
interval width is `L * 4 * margin = 8.2*10^-47` (I checked
`hi - lo = 4 * MARGIN` on a generic pair through its own `kl_iv`). The
`8.2*10^-67` figure belongs to an 80-digit run that is not committed.
The value is confirmed independently, so only the precision sentence and
the width are narrowed.

## 4. Item 3: the float evidence and the peak (PASS with limits)

**Labelling.** Section 5's table is headed "computed float, validated
exactly to `L = 256`", Section 5's reading is marked "**computed float**
beyond `L = 256`", and Section 7 is headed "Computed (finite range; exact
at 2048, float elsewhere)". The labels are correct and no float is used
as a premise.

**Reproduction (float, own code).** `e = L/4` diagonal:
`95.0623, 187.8041, 313.2362, 447.1823, 541.8513, 564.8591` at
`L = 256..8192` (the note: `95.06, 187.80, 313.24, 447.18, 541.85,
564.86`), strictly rising. `e = 1`: `1109.84` at `4096` and `995.98` at
`8192` (the note: `1109.8`, `996.0`). Float against exact at
`L = 64, 128, 256` (`e = L/4`) deviates by `5.6*10^-16`, `6.7*10^-16`,
`1.3*10^-15` in the laws (the note claims `<= 1.4*10^-15`).

**The peak claim.** "The peak is real at the float level" claims no more
than the evidence shows: the margins (`11%` over `8192`, `14%` over the
exact `2048`) are far above float error, and the values are reproduced
by three independent implementations (the information note, the Fisher
note, and this audit). The exact `L = 4096` value `1109.8428627876 >
974.886250494` makes the rise exact; the decline after the peak is float
only (`995.98` at `8192`), so whether the maximum is exactly near `4096`
is not rigorous. The analytic "crossover transient" reading is correctly
labelled heuristic.

**Support or weaken (Info-Upper)?** Neither: the evidence is consistent
with (Info-Upper) with `U` of order `10^3` (the largest computed
`L*KL` is `1109.84`, exact), and no computed point violates it; the
`e = L/4` family is still rising (`565` at `8192`), so it does not
support a small constant either. A finite range cannot decide the
universally quantified statement. The evidence weakly supports the
conjecture and does not weaken it.

## 5. Item 4: scope (PASS with R-L2 and one limit)

* `(Info-Upper)` stays a conjecture (Status, Section 6, Ledger);
  `(Info-Off)` and Corollary 6.2 stay conditional. O4 stays **OPEN** and
  no leaf is upgraded.
* No earlier merged theorem is contradicted. The note imports Lemma I1
  only at `e = 1`, Lemma F3 only with its repaired hypothesis `L >= 5`,
  Lemma U1/U2 at their audited scopes, and uses the SEQ-TC steps only as
  conjectures.
* Failed approaches: the mean-shift/Fisher baseline (`U ~ 11.8`, not the
  mechanism), the chi-square bound (`3.78` down to `0.51`, blocked in
  order unless `O(1/L)`) and the naive chain telescoping (`0.66`-`0.91`
  of the target, no contraction) match the accepted notes. The
  projection-dual `L1` bound at `e = Theta(L)` is not recorded in any note
  on the branch; I could not verify it (its conclusion, decaying exact
  KL, is consistent with the computed diagonal). The killed exact
  `L = 4096` run is consistent with the resource limit (68 s for one of
  my cycle DPs there; the author's 2-state verifier is slower).
* Recommended next step: a uniform second-order local expansion at
  `lambda ~ 4-6`, or a rigorous `L*KL` at `L = 8192`. The audit supplies
  the exact `L = 4096` value, so only `8192` remains of the second half.

**R-L2.** The Status says the expansion is needed at
`lambda = L/3600 >= 5.5`. The bulk mean is `(L-e)/3600` and its worst
case on the range is `4.2` at `e = L/4`, `L = 20000`; Section 6 already
states exactly that. The Status is narrowed.

## 6. Item 5: the author's verifier (PASS with limits)

`python3 verify_506_x10_o4_law.py` prints `OK: 74 exact checks passed`
in 1 min 56 s on this machine. The blocks: `[A]` brute-force chain laws
and one full window at `L = 6`; `[B]` a pooled brute force at `L = 8`;
`[C]` Lemma L1 against the full window DP at
`(16,4), (32,4), (32,8), (48,4), (64,8), (64,16), (256,64)` for
`d = D'` and `d = e`; `[D]` Lemma I1 at `L = 8, 16, 32`; `[E]` the table
via rounded interval midpoints; `[F]` the `L = 256` anchor; `[G]` the
`L = 2048` anchor (about 2 min alone); `[H]` the orientation dominance at
`L = 32`; `[I]` the mean equality; `[J]` four text-presence checks.

**Mutations (16 tried, 12 caught).** Caught: wrong chain `T` weight,
moved `T`/`G` markers, wrong reverse bulk letter, wrong reverse marker
set, broken Lemma I1 mixture, a table digit, a halved window
normalisation, a broken `w0`, a wrong `H_d` in block `[E]`, and the
zero-atom direction. Survivors: `[G]`'s expected value changed in its
last digit (inside the `1e-6` tolerance - slack, not a gap); the
`C`/`G` wrap bookkeeping swap in `cycle_int` (equivalent on `H_d`, whose
first letter is `T`, so `w_C = w_G` there); dropping `d = e` from block
`[C]` and changing block `[B]`'s `e` (coverage reductions, still valid
checks).

**Recorded limits.** No float claim is checked (the float path is not
committed), block `[H]` does not check the split identity, block `[J]`
is text only, and the `8.2e-67` width is not what the verifier computes
(R-L1). The checks are not vacuous overall.

## 7. Repairs applied to the note

R-L1 (Section 4 precision and width), R-L2 (Status bulk mean), R-L3
(Section 2 "`O(1)`-support" marker laws), R-L4 (Lemma L1 proof `k_t`),
R-L5 (Section 5 "zero-atom split re-checked"). All five are narrowings of
wording; no value, theorem, conclusion or label changes. They are listed
in the note's Section 9.

## 8. Ledger

- **Question.** Is the O4 full-count-law packet correct: Lemma L1, the
  exact `L <= 32` table, the exact anchors at `L = 2048, e = 1` and
  `L = 256, e = 64`, the float diagonal, and the scope claims?
- **Result.** Yes after repairs R-L1-R-L5. Independently confirmed: Lemma
  L1 (60 exact cases), all 23 table entries, both anchors
  (`974.886250494`, `95.062268`), the float table and the `e = 1` floats,
  the zero-atom orientation split, the reverse-orientation KL, and the
  mean equality with the diagonal gap. New exact value: `L*KL =
  1109.8428627876` at `L = 4096, e = 1`.
- **Epistemic class.** Finite exact computation with rigorous log
  intervals, plus float evidence; Lemma L1 is a proof re-derived by
  hand and checked exactly on finitely many instances; not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`
  slice; `1 <= e <= D <= L/4`, `D' = L//4+1`; the `H_d` family; the
  accepted notes at their audited scopes.
- **Evidence.** [`verify_506_x10_o4_law_audit.py`](verify_506_x10_o4_law_audit.py)
  (`406` exact checks, 7 min 8 s, 85 MB); the author's verifier (`74`
  checks) rerun.
- **Failed approaches.** None new; the note's three recorded routes and
  the unrecorded projection-dual route are as above. The exact `L = 8192`
  KL remains out of reach in this packet (about 36 min with my DP).
- **Recommended next packet.** A uniform second-order local expansion at
  `lambda ~ 4-6`, or a rigorous `L*KL` at `L = 8192` to close the peak
  question; then a proof or refutation of (Info-Upper).
- **Branch and commit.** `research/506-s50-o4lawaudit-20261217`, based
  on `43c89e4d` with `origin/optimal-noisy` merged; signed commit per
  `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-L1-R-L5**
