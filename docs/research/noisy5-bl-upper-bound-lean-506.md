# #506 milestone 3: Lean concentration assembly for the audited `B = L` upper bound

Status: **research note plus kernel-checked Lean module** (independently
reviewed: PASS on build, axioms, fidelity and merge safety in
`noisy5-bl-upper-bound-lean-review-506.md`, `825bf84`; the per-query
tail `hper` stays an explicit hypothesis **of this module**). The `hper`
gap is now discharged for the concrete statistic in
`AssemblyP1/Noisy5BLStatistic.lean` (see
[noisy5-bl-upper-tail-506.md](noisy5-bl-upper-tail-506.md)). Session 49, 2026-12-11, branch
`research/506-s49-leanblub-20261211`, base `origin/optimal-noisy` at
`914a27ed`. It formalizes the numeric concentration assembly of the audited
full-read upper bound in `full-read-nstar-sharp-506.md` §4.1 — the exact
Bernstein constant, query count, log-threshold algebra, rounding step, and
the union-bound/simultaneous-success assembly — conditional on the per-query
Bernstein tail. It supplies **no estimator, no uniqueness theorem, no runtime
statement and no milestone completion**; milestone 2 remains open, and the
full `B = L` upper bound `N* ≤ 15000·L·(t + ln L)` is **not** proved here.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This packet does not change
the goal, considers no other noise rate, and claims no general lower bound.

Module: `AssemblyP1/Noisy5BLUpperConcentration.lean`, namespace
`AssemblyP1.Noisy5BLUpperConcentration`, registered in `AssemblyP1.lean`.
Finite verifier:
[verify_506_bl_upper_concentration.py](verify_506_bl_upper_concentration.py)
(exact `Fraction` arithmetic except where labelled numeric; it checks the
constants and finite grids, not the general proofs).

## 0. Result

The audited note proves (mathematical proof, independently audited in
`full-read-nstar-sharp-audit-506.md`)

```
10^-8 · L · (t + ln L) ≤ N*(L,L,δ) ≤ 15000 · L · (t + ln L),
t = log₂(1/δ),  L ≥ 2, 0 < δ ≤ 1/8.
```

The lower half is already kernel-checked (`Noisy5LowerBoundAssembly`:
`NstarLB ≤ n` for every feasible comparator, `10^-8·L·(t + ln L)` at
`B = L`). This packet kernel-checks the **concentration assembly** of the
upper half (§4.1 of the audited note), in conditional form:

**Theorem `simultaneous_success_of_per_query` (kernel-checked).** Let
`p` be a pmf on a finite read universe, `Q` a finite query type with
`|Q| ≤ Qcnt L = ∑_{r=1}^{9} 4^r L^{r-1}`, `G q r` the per-query good event,
and suppose every query satisfies the Bernstein tail

```
eventProb p n (fun r => ¬ G q r) ≤ 2 · exp (−n / (C_B · L)),
C_B = 8·V₉ + (8/3)·B₁,  B₁ = α⁹,  V₉ = 81·α¹⁸,  α = 59/56.
```

Then for `2 ≤ L`, `0 < δ ≤ 1/8`, and
`n ≥ 14000·L·(t + ln L)` (real inequality, `t = log₂(1/δ)`),

```
1 − δ ≤ eventProb p n (fun r => ∀ q, G q r).
```

Supporting kernel-checked pieces:

* `eight_bernCB_le`: `8·C_B ≤ 14000` (exact rational arithmetic,
  `α = 59/56`; `8·C_B ≈ 13296.36`).
* `Qcnt_le`, `Qcnt_pos`: `0 < Qcnt L ≤ 9·4⁹·L⁸`.
* `log_twoQ_le`: `ln(2Q) ≤ 23·ln 2 + 8·ln L` (via `2Q ≤ 2²³·L⁸`).
* `threshold_suffices`: `14000·L·(t + ln L) ≤ n` implies
  `C_B·L·(ln(2Q) + t·ln 2) ≤ n`.
* `frontEst_correct` / `round_count_eq`: deviation `< 1/(2L)` per query
  recovers the exact integer count by rounding (`frontEst L avg =
  round (L·avg)`).
* `X_ge_six`, `ceil_14000_le`: `X = L·(t + ln L) ≥ 6`, hence
  `⌈14000·X⌉₊ ≤ 15000·X` (the audited `14000 → 15000` rounding).
* `channel_expect_score`, `channel_expect_score_sq`, `M5R_abs_le`: exact
  per-position moments of the debiased score `M` (`E[M(c,Y)|clean=c]=1`,
  `0` otherwise; second moments `3307/3136` / `59/3136`; `|M| ≤ 59/56`),
  i.e. the per-position decoding identity `E[M(c,Y)|clean u] = 1[u=c]`
  and the bound `α = 59/56` used in `B₁, V₉`.

Every `#print axioms` line (20 endpoints in the module; 11 registered in
`AssemblyP1.lean`) reports only `propext`, `Classical.choice`,
`Quot.sound`. There is no `sorry`, `admit`, `axiom`, `native_decide`,
`opaque` or `unsafe` in the module.

## 1. Fidelity mapping to the audited note

| Note object (§4.1 unless stated) | Note statement | Lean object here | Status |
|---|---|---|---|
| Channel `M(a,a)=59/56`, `α=59/56` | debiasing score and its bound | `M5R`, `alpha5`, `M5R_abs_le`, `channel_expect_score(_sq)` | **proved** (exact rational cast of `Noisy5ChannelAlgebra.M5`) |
| `B₁ = α⁹` | `|T_{t,c}| ≤ α^r ≤ B₁` | `bernB1 := alpha5^9` (definition) | definition only; the bound for `T` itself is **remaining** (see §3) |
| `V₉ = 81α¹⁸`, `C_B = 8V₉ + (8/3)B₁` | Bernstein constants | `bernV9`, `bernCB`, `bernCB_pos`, `eight_bernCB_le` | **proved** |
| `Q = ∑_{r≤9} 4^r L^{r-1} ≤ 9·4⁹L⁸` | query count | `Qcnt`, `Qcnt_pos`, `Qcnt_le` | **proved** |
| `ln(2Q) + t·ln2 ≤ 8(t + ln L)` | log bound (`t ≥ 3`, `ln 18 + 9 ln 4 < 15.5`) | `t_ge_three`, `log_twoQ_le` (`≤ 23 ln2 + 8 ln L`), `threshold_suffices` | **proved** (via `ln 2 < 0.7` only; direct `ln(2Q) ≤ 23 ln 2 + 8 ln L`) |
| Per-query failure `≤ 2 exp(−n/(C_B L))` | Bernstein at `ε = 1/(2L)`, centred bound `2B₁`, variance `≤ V₉/L` | hypothesis `hper` of `simultaneous_success_of_per_query` | **assumed, remaining** (see §3) |
| Union bound ⇒ all counts exact w.p. `≥ 1−δ` at `n ≥ C_B L (ln(2Q) + t ln 2)` | (C) antecedent | `eventProb_exists_le`, `eventProb_compl`, `eventProb_congr`, `simultaneous_success_of_per_query` | **proved** from `hper` |
| Rounding `D̂` to exact integers | deviation `< ε = 1/(2L)` | `round_count_eq`, `frontEst`, `frontEst_correct` | **proved** |
| `14000X + 1 ≤ 15000X`, `X ≥ 6` | integer rounding to `15000` in §0 | `X_ge_six`, `ceil_14000_le` | **proved** |
| §4.2–§4.3 moments ⇒ word up to rotation | uniqueness theorem | — | **not formalized** (remaining) |
| §4.4 unrestricted search decoder | `N* ≤ ⌈14000X⌉ ≤ 15000X` | — | **not formalized** (remaining) |

Constants match the audited note exactly: `α = 59/56`,
`B₁ = α⁹`, `V₉ = 81α¹⁸`, `C_B = 8V₉ + (8/3)B₁`, `8·C_B ≤ 14000`,
threshold `14000·L·(t + ln L)`, rounding to `15000`. The log base is
`t = log₂(1/δ)` throughout, as in the audited note; `ln L` is the natural
log. Hypotheses of the main conditional theorem are exactly
`2 ≤ L`, `0 < δ ≤ 1/8`, `|Q| ≤ Qcnt L`, the per-query tail, and the
threshold inequality; nothing is hidden.

## 2. Estimator and running time (on paper)

The audited decoder (§4.4) is computationally **unrestricted**: enumerate
all `4^L` words, compute their order-`≤9` one-hot counts, output any word
matching the rounded estimates. No `O(nL)` claim is made in the audited
note, and none is made here. On paper, the audited procedure costs:

* per query `(t,c)` and per read, computing
  `T_{t,c}(Y) = (1/L)∑_x ∏_i M(c_i, Y_{x+t_i})` costs `O(L·r) = O(L)`
  score operations; over `n` reads, `O(nL)` per query;
* over all `Q ≤ 9·4⁹·L⁸` queries (naive evaluation): `O(n·L⁹)` word
  operations for the statistics;
* the §4.4 search over `4^L` words dominates and is exponential.

In particular the audited upper bound gives **no** `O(nL)` algorithm; a
fast (`O(nL)`) decoder at the same sample size is the open milestone-2
problem (cf. `linear-time-full-read-decoder-506.md` and audits). A Lean
step-count lemma is not stated for the search estimator: it is defined by
classical choice over a `4^L` search space and is not an executable
word-RAM procedure, so a step count would not faithfully formalize the
audited decoder. The only executable fragment formalized here is the
rounding rule `frontEst` (one rounding of an already-computed average),
whose correctness is proved (`frontEst_correct`); its arithmetic cost is
`O(1)` given the average.

## 3. Exact remaining gap

To upgrade §0 to a kernel-checked `N*(L,L,δ) ≤ 15000·L·(t + ln L)` (and
hence, with `Noisy5LowerBoundAssembly`, a kernel-checked
`Θ(L·(t + ln L))` at `B = L`), the following remain, in order:

1. **Per-query statistic identities in the repository read law.**
   For `T_{t,c}` under `noisy5Law S L` (`h = L`): conditional mean
   `D_{t,c}(S)/L` for every latent rotation, `|T| ≤ α^r`, and
   `Var(T | rotation) ≤ r²α^{2r}/L` (hence `Var ≤ V₉/L`). The
   per-position identity is proved here (`channel_expect_score`); the
   product/sum assembly over positions and rotations is not.
2. **Bernstein tail from the variance bound.** From (1), the per-query
   tail `2·exp(−n/(C_B·L))` at deviation `1/(2L)` in the repository's
   finite `eventProb` model — this is hypothesis `hper` above. Repository
   Hoeffding (`FiniteCategoricalHoeffding.eventProb_sum_ge`) gives only
   the `L²`-rate bound without the variance input, so a genuine
   Bernstein step (bounded-variable MGF with variance proxy) is needed.
3. **§4.3 uniqueness.** Order-`≤9` one-hot counts determine a length-`L`
   word up to rotation (unit-sum lemma, cocycle/local reconstruction,
   generalized-CRT alignment). Not formalized; this is the largest
   remaining mathematical formalization.
4. **§4.4 estimator assembly.** Define the search estimator in Lean,
   prove `Feasible5 L L n δ` for `n ≥ ⌈14000·L·(t + ln L)⌉` via (1)–(3)
   and this packet's simultaneous-success theorem, then
   `Nstar5 L L δ ≤ n` and the two-sided `Θ` corollary with
   `feasible5U_NstarLB_le`. The integer rounding
   (`ceil_14000_le`) is already proved here.
5. **Runtime.** Any `O(nL)` claim needs a new fast decoder (milestone 2);
   the audited search decoder is exponential (§2).

No part of (1)–(5) is claimed proved. In particular this packet does not
establish feasibility existence, does not evaluate `N*`, and does not
complete milestone 2 or 3.

## 4. Finite verifier

```
python3 docs/research/verify_506_bl_upper_concentration.py
OK: 33672 checks passed
```

Exact `Fraction` checks: channel moments `E[M]`, `E[M²]` over all
`(c,a) ∈ DNA²`; `8·C_B ≤ 14000` (`8·C_B ≈ 13296.36`);
`0 < Qcnt L ≤ 9·4⁹L⁸` and `2Q ≤ 2²³L⁸` for `2 ≤ L < 200`;
`23·(7/10) ≤ 7.3·3`; `X ≥ 6` surrogate grid; `⌈14000X⌉ ≤ 15000X` on a
rational grid `X ≥ 6`; rounding recovery on 1386 exact samples.
One float (labelled) grid check: `ln(2Q) + t·ln2 < 8(t + ln L)`.
The verifier supplements, and does not replace, the Lean proofs.

Build (targeted only): `lake build AssemblyP1.Noisy5BLUpperConcentration`;
see the ledger for the recorded outcome. A full-root build was not
attempted (shared disk nearly full); CI `lake build --wfail` on a complete
checkout remains the integrator's check.

## 5. Ledger

- **Question.** Which part of the audited `B = L` upper bound
  `N*(L,L,δ) ≤ 15000·L·(t + ln L)` at 5% noise is kernel-checked in Lean,
  and what precisely remains?
- **Result.** The §4.1 concentration assembly conditional on the
  per-query Bernstein tail: exact channel moments, `8·C_B ≤ 14000`,
  query count `Qcnt L ≤ 9·4⁹L⁸`, log-threshold domination at
  `n ≥ 14000·L·(t + ln L)`, rounding recovery, `14000 → 15000` integer
  rounding, and simultaneous all-query success with probability
  `≥ 1 − δ` (`simultaneous_success_of_per_query`). Not proved: the
  per-query tail itself, the §4.3 uniqueness theorem, the §4.4 search
  estimator, any `Θ` evaluation of `N*`, and any runtime bound.
- **Epistemic class.** Kernel-checked Lean (conditional assembly, with
  `hper` an explicit hypothesis); audited mathematical note for the
  surrounding argument; exact finite verifier as supplement. The module
  itself is not yet independently reviewed.
- **Assumptions.** `L ≥ 2`, `0 < δ ≤ 1/8`, `t = log₂(1/δ)`; finite query
  type with `|Q| ≤ Qcnt L`; per-query Bernstein tail `hper`. The 5%
  channel, `eventProb`/`tupleLikelihood` model, and `IsPmf` are the
  existing repository formalization; no new modelling assumption.
- **Evidence.** `AssemblyP1/Noisy5BLUpperConcentration.lean` (20
  `#print axioms`, all only `propext`, `Classical.choice`, `Quot.sound`);
  targeted build outcome in the commit history; verifier
  `33672 checks passed`.
- **Failed approaches.** (i) An earlier module draft formalizing the
  product-expectation/mean/variance identities for `T` in a `ZMod L`
  read law was replaced by the numeric assembly above: carrying the
  mean/variance assembly into the repository `noisy5Law` model (item 1
  of §3) proved larger than this packet, so it is recorded as remaining
  work rather than claimed. (ii) `import Mathlib` (whole library) made
  elaboration exceed available memory on this host; narrowed to targeted
  imports (`Log.Basic`, `Complex.ExponentialBounds`, `Algebra.Order.Round`,
  `Algebra.Order.Floor.Semiring`). (iii) Several `DecidablePred`
  instance mismatches between `eventProb` terms were repaired by making
  decidability instance arguments explicit.
- **Recommended next packet.** Independent Lean review of this module;
  then formalize §3 items (1)–(2) (statistic mean/variance in
  `noisy5Law`, then the Bernstein tail discharging `hper`), which alone
  upgrades §0 to “exact counts w.p. `≥ 1−δ`” kernel-checked; §4.3
  uniqueness remains the separate large formalization.
- **Branch and commit.** `research/506-s49-leanblub-20261211`; see branch
  history (signed commits, pushed; not merged into `main` or
  `optimal-noisy` by this packet).
