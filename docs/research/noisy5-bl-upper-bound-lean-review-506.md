# Independent Lean review of the 5% `B = L` upper-bound concentration assembly (#506 milestone 3)

Status: **independent review**. Session 49, 2026-12-11, reviewer branch
`research/506-s49-ublreview-20261211`, based on `origin/optimal-noisy` at
`98f5a6b` (newest tip, pulled first). The reviewer did not write the reviewed
files. This review claims no new bound, no estimator, no runtime result, and no
milestone completion; milestone 2 remains open.

Subject: `origin/research/506-s49-leanblub-20261211` at `fa805854`, two commits
`8a7f2824` (Lean module + `AssemblyP1.lean` registration) and `fa805854`
(note + finite verifier), adding 873 lines in four files:

- `AssemblyP1/Noisy5BLUpperConcentration.lean` (511 lines);
- the registration in `AssemblyP1.lean` (one import and eleven `#print axioms`
  lines);
- `docs/research/noisy5-bl-upper-bound-lean-506.md`;
- `docs/research/verify_506_bl_upper_concentration.py`.

Scope lock (unchanged,
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): issue #506,
exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This packet does not change the goal, considers no other noise rate, and claims
no general lower bound or milestone completion.

Companion bounded verifier:
`docs/research/verify_506_bl_upper_concentration.py` (standard library only;
exact `Fraction` arithmetic except where labelled numeric). Recorded output is
in §1.

## Verdict summary

| Item | Verdict |
|---|---|
| 1. Build and axioms | **PASS.** Targeted `lake build AssemblyP1.Noisy5BLUpperConcentration` completes (9107 jobs); no `sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `unsafe`; all 20 `#print axioms` endpoints report only `propext`, `Classical.choice`, `Quot.sound`. |
| 2. Fidelity | **PASS.** Every kernel-checked lemma matches the audited note's statement and constants; `hper` (the per-query Bernstein tail) is an explicit hypothesis of `simultaneous_success_of_per_query` and nothing claims it is discharged; no hypothesis is hidden or weakened. |
| 3. What remains (in order of size) | **Documented as open.** (1) per-query statistic mean/variance identities in `noisy5Law`; (2) the Bernstein tail discharging `hper`; (3) §4.3 uniqueness (largest mathematical formalization); (4) §4.4 estimator assembly; (5) any `O(nL)` runtime requires a new fast decoder. Nothing is claimed proved. |
| 4. Merge safety | **PASS.** `research/506-s49-leanblub-20261211` merges cleanly into `origin/optimal-noisy` at `98f5a6b` (no conflicts; merge-base `914a27ed`); the module builds on the merged tree (9107 jobs). Free disk checked first (~8.8 GB available; a targeted build writes only a few MB). The reviewed branch was not edited and no build directory was copied. |

## 1. Build and axioms

Setup: reviewer worktree is a detached checkout of
`origin/research/506-s49-leanblub-20261211` at `fa805854`. `.lake/build` is a
symlink to the shared `/home/lubko/leanbuild-s49/build` (the same build used
by session 49; **no build directory was copied**). `.lake/packages` is a
symlink to the shared package checkout at the manifest revisions. Free disk was
checked first: about 8.8 GB available, and a targeted build writes only a few
MB.

```
lake build AssemblyP1.Noisy5BLUpperConcentration
...
Build completed successfully (9107 jobs).
```

To rule out a pure cache replay, the module's source was checked for
placeholders:

```
grep -nE '\b(sorry|admit|axiom|native_decide|opaque|unsafe)\b' \
  AssemblyP1/Noisy5BLUpperConcentration.lean
```

No matches. The build's own output prints the axiom dependency of each of the
20 module endpoints, and every line reports exactly
`[propext, Classical.choice, Quot.sound]`:

```
channel_expect_score        [propext, Classical.choice, Quot.sound]
channel_expect_score_sq     [propext, Classical.choice, Quot.sound]
M5R_abs_le                  [propext, Classical.choice, Quot.sound]
eight_bernCB_le             [propext, Classical.choice, Quot.sound]
Qcnt_pos / Qcnt_le          [propext, Classical.choice, Quot.sound]
t_ge_three                  [propext, Classical.choice, Quot.sound]
log_twoQ_le                 [propext, Classical.choice, Quot.sound]
threshold_suffices          [propext, Classical.choice, Quot.sound]
round_count_eq              [propext, Classical.choice, Quot.sound]
frontEst_correct            [propext, Classical.choice, Quot.sound]
X_ge_six                    [propext, Classical.choice, Quot.sound]
ceil_14000_le               [propext, Classical.choice, Quot.sound]
eventProb_compl             [propext, Classical.choice, Quot.sound]
eventProb_congr             [propext, Classical.choice, Quot.sound]
eventProb_exists_le         [propext, Classical.choice, Quot.sound]
simultaneous_success_of_per_query [propext, Classical.choice, Quot.sound]
```

Eleven endpoints are registered in `AssemblyP1.lean` (lines after the lower
bound assembly's reports); all report the same three axioms only. There is no
new axiom, no `sorry`, `admit`, or `native_decide`.

Verdict: **PASS**.

## 2. Fidelity

### 2.1 Channel moments (§4.1 of the audited note)

`channel_expect_score` states
`∑ y, baseChannel (1/20) c y * M5R a y = if c = a then 1 else 0`, i.e.
`E[M(c,Y) | clean c] = 1[c=a]`, exactly the per-position decoding identity.
`channel_expect_score_sq` gives the second moments `3307/3136` (match) and
`59/3136` (mismatch); `M5R_abs_le` gives `|M| ≤ 59/56 = α`. All three are
exact rational casts of `Noisy5ChannelAlgebra.M5` (`59/56` match, `-1/56`
mismatch) and `baseChannel (1/20)` (`19/20` match, `1/60` mismatch), so the
Lean model is the benchmark's exact 5% channel. The verifier checks `E[M]` and
`E[M²]` over all `(c,a) ∈ DNA²` exactly.

**MATCH** with `Noisy5ChannelAlgebra` / `NoisyReadModel.baseChannel` at `ε =
1/20`.

### 2.2 Bernstein numeric core

`bernB1 = α⁹`, `bernV9 = 81·α¹⁸`, `bernCB = 8·V₉ + (8/3)·B₁` with
`α = 59/56`, and `eight_bernCB_le : 8·C_B ≤ 14000` by exact rational
arithmetic (`8·C_B ≈ 13296.36`). These are exactly the audited note's
constants, including the audit's repaired constant: the note's intermediate
`15.4` should be `15.5` (true value `15.3670`), and the Lean proof chains
`23·ln2 ≤ 23·0.7 = 16.1` and `t·ln2 ≤ 0.7·t`, closing via `16.1 ≤ 7.3·t` for
`t ≥ 3` — the same repaired chain the audit accepts.

### 2.3 Query count

`Qcnt L = ∑_{r=1}^{9} 4^r L^{r-1}` with `Qcnt_pos` and
`Qcnt_le : Qcnt L ≤ 9·4⁹·L⁸`. Matches the audited `Q = ∑_{r≤9} 4^r L^{r-1} ≤
9·4⁹·L⁸` (distinct-offset tuples with `t₁ = 0` at most `L^{r-1}`).

### 2.4 Log-threshold domination

`t_ge_three : t ≥ 3` for `0 < δ ≤ 1/8`; `log_twoQ_le :
ln(2Q) ≤ 23·ln2 + 8·ln L`; and `threshold_suffices` proves
`n ≥ 14000·L·(t + ln L)` implies `C_B·L·(ln(2Q) + t·ln2) ≤ n`. This is exactly
the audited threshold `n ≥ C_B L (ln(2Q) + t ln 2)` dominated by
`14000·L·(t + ln L)`.

### 2.5 Rounding and `14000 → 15000`

`round_count_eq` and `frontEst_correct`: deviation `< 1/(2L)` per query
recovers the exact integer count by rounding `frontEst L avg = round(L·avg)`.
`X_ge_six : X ≥ 6` and `ceil_14000_le : ⌈14000·X⌉ ≤ 15000·X`, exactly the
audited integer rounding.

### 2.6 Simultaneous-success assembly and the `hper` hypothesis

`simultaneous_success_of_per_query` takes an explicit hypothesis

```
hper : ∀ q, eventProb p n (fun r => ¬ G q r) ≤
       2 * Real.exp (-(n / (bernCB * L)))
```

and, together with `hn : 14000·L·(t + ln L) ≤ n`, concludes
`1 - δ ≤ eventProb p n (fun r => ∀ q, G q r)`. The per-query Bernstein tail
is **an explicit hypothesis, not derived or discharged anywhere in the
module**. Nothing in the module claims `hper` is proved; the module docstring
and the companion note both state that deriving it from `Var(T) ≤ V₉/L` in the
repository's `eventProb`/`noisy5Law` model remains open. All other pieces
(threshold, union bound via `eventProb_exists_le`, complement via
`eventProb_compl`, congruence via `eventProb_congr`) are kernel-checked from
`hper`.

Hypotheses of the main theorem are exactly `2 ≤ L`, `0 < δ ≤ 1/8`, `|Q| ≤
Qcnt L`, the per-query tail `hper`, and the threshold inequality; nothing is
hidden or weakened.

Verdict: **PASS** (with the understanding that `hper` is intentionally
assumed, as the module and note state).

## 3. What remains (in order of size)

To upgrade this conditional assembly to a kernel-checked
`N*(L,L,δ) ≤ 15000·L·(t + ln L)` (and hence, with
`Noisy5LowerBoundAssembly`, a kernel-checked `Θ(L·(t + ln L))` at `B = L`),
the following remain, in order of size:

1. **Per-query statistic identities in the repository read law.** For
   `T_{t,c}` under `noisy5Law S L` (`h = L`): conditional mean
   `D_{t,c}(S)/L` for every latent rotation, `|T| ≤ α^r`, and
   `Var(T | rotation) ≤ r²α^{2r}/L` (hence `Var ≤ V₉/L`). The per-position
   identity is proved here (`channel_expect_score`); the product/sum assembly
   over positions and rotations is not.
2. **Bernstein tail discharging `hper`.** From (1), the per-query tail
   `2·exp(−n/(C_B·L))` at deviation `1/(2L)` in the repository's `eventProb`
   model. Repository Hoeffding gives only the `L²`-rate bound without the
   variance input, so a genuine Bernstein step (bounded-variable MGF with
   variance proxy) is needed.
3. **§4.3 uniqueness.** Order-`≤9` one-hot counts determine a length-`L` word
   up to rotation (unit-sum lemma, cocycle/local reconstruction,
   generalized-CRT alignment). Not formalized; this is the largest remaining
   mathematical formalization.
4. **§4.4 estimator assembly.** Define the search estimator in Lean, prove
   `Feasible5 L L n δ` for `n ≥ ⌈14000·L·(t + ln L)⌉` via (1)–(3) and this
   packet's simultaneous-success theorem, then `Nstar5 L L δ ≤ n` and the
   two-sided `Θ` corollary with `feasible5U_NstarLB_le`. The integer rounding
   (`ceil_14000_le`) is already proved here.
5. **Runtime.** Any `O(nL)` claim needs a new fast decoder (milestone 2); the
   audited search decoder enumerates `4^L` words and is exponential. The Lean
   module makes no runtime claim and the audited note makes none.

No part of (1)–(5) is claimed proved. In particular this packet does not
establish feasibility existence, does not evaluate `N*`, and does not complete
milestone 2 or 3.

## 4. Merge safety

Merge-base of `origin/optimal-noisy` (`98f5a6b`) and
`origin/research/506-s49-leanblub-20261211` (`fa805854`) is `914a27ed`. The
branch's diff from the base touches only the four subject files (all
insertions, no deletions); `origin/optimal-noisy` advanced from `914a27ed` to
`98f5a6b` on docs-only files. `git merge-tree` exits 0 with no conflict
markers, so the merge is clean. The targeted build replays successfully on the
current tree (9107 jobs), so the module builds on the merged tree. Free disk
was checked first (~8.8 GB available); a targeted build writes only a few MB.
No build directory was copied and nothing outside the worktree was deleted.
The reviewed branch `research/506-s49-leanblub-20261211` was not edited.

Verdict: **PASS**.

## 5. Finite verifier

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

## 6. Ledger

- **Question.** Which part of the audited `B = L` upper bound
  `N*(L,L,δ) ≤ 15000·L·(t + ln L)` at 5% noise is kernel-checked in Lean,
  and what precisely remains?
- **Result.** The §4.1 concentration assembly conditional on the per-query
  Bernstein tail: exact channel moments, `8·C_B ≤ 14000`, query count
  `Qcnt L ≤ 9·4⁹L⁸`, log-threshold domination at
  `n ≥ 14000·L·(t + ln L)`, rounding recovery, `14000 → 15000` integer
  rounding, and simultaneous all-query success with probability `≥ 1 − δ`
  (`simultaneous_success_of_per_query`). Not proved: the per-query tail
  itself, the §4.3 uniqueness theorem, the §4.4 search estimator, any `Θ`
  evaluation of `N*`, and any runtime bound.
- **Epistemic class.** Kernel-checked Lean (conditional assembly, with
  `hper` an explicit hypothesis); audited mathematical note for the
  surrounding argument; exact finite verifier as supplement. The module itself
  is hereby independently reviewed (this note).
- **Assumptions.** `L ≥ 2`, `0 < δ ≤ 1/8`, `t = log₂(1/δ)`; finite query
  type with `|Q| ≤ Qcnt L`; per-query Bernstein tail `hper`. The 5%
  channel, `eventProb`/`tupleLikelihood` model, and `IsPmf` are the existing
  repository formalization; no new modelling assumption.
- **Evidence.** `AssemblyP1/Noisy5BLUpperConcentration.lean` (20 `#print
  axioms`, all only `propext`, `Classical.choice`, `Quot.sound`); targeted
  build outcome (9107 jobs); verifier `33672 checks passed`; clean
  `git merge-tree` against `origin/optimal-noisy` at `98f5a6b`.
- **Failed approaches.** (i) An earlier module draft formalizing the
  product-expectation/mean/variance identities for `T` in a `ZMod L` read law
  was replaced by the numeric assembly: carrying it into the repository
  `noisy5Law` model (item 1 of §3) proved larger than this packet, so it is
  recorded as remaining work rather than claimed. (ii) `import Mathlib` (whole
  library) made elaboration exceed available memory; narrowed to targeted
  imports (`Log.Basic`, `Complex.ExponentialBounds`, `Algebra.Order.Round`,
  `Algebra.Order.Floor.Semiring`). (iii) `DecidablePred` instance mismatches
  between `eventProb` terms were repaired by making decidability instance
  arguments explicit.
- **Recommended next packet.** Formalize §3 items (1)–(2) (statistic
  mean/variance in `noisy5Law`, then the Bernstein tail discharging `hper`),
  which alone upgrades §0 to "exact counts w.p. `≥ 1−δ`" kernel-checked;
  §4.3 uniqueness remains the separate large formalization; then §4.4
  estimator assembly. Runtime `O(nL)` is out of scope for this packet.
- **Branch and commit.** `research/506-s49-ublreview-20261211`, based on
  `origin/optimal-noisy` at `98f5a6b`; signed commit, pushed to origin, not
  merged into `main` or `optimal-noisy`, reviewed branch not edited.
