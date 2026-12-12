# #506 milestone 3: §4.3 uniqueness and the §4.4 estimator in Lean (packets 4–5)

Status: **research note plus kernel-checked Lean modules**. Session 49,
2026-12-12, branch `research/506-s49-leanbl5-20261212`, based on
`origin/research/506-s49-leanbl4-20261212` (commit `797c4fa6`), which is based on
`origin/optimal-noisy` and merged `origin/research/506-s49-leanbl3-20261212`.
Packet 4 formalized (a) the §4.3 uniqueness statement for `L ≤ 9` with the
general statement as an explicit hypothesis and (b) the §4.4 search estimator.
This packet (5) formalizes the §4.2 lemmas used by §4.3 (Lemma 4.1, Lemma 4.2),
the inverse-Fourier endgame, and support invariance under the Galois action, and
leaves the remaining phase reconstruction as one precise hypothesis
(`PhaseReconstruction`). No runtime claim is made: the estimator searches all
`4^L` words, as in the audited note.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)`). This packet does not change the goal, considers no
other noise rate, and claims no general lower bound. The `B = L` case is
`h = L`, where the promise is automatic (audited Lemma 1.1).

Modules (all registered in `AssemblyP1.lean`):

* `AssemblyP1/Noisy5BLUniqueness.lean`, namespace
  `AssemblyP1.Noisy5BLUniqueness` — order-`≤ 9` one-hot profile, shift
  invariance, uniqueness for `L ≤ 9`;
* `AssemblyP1/Noisy5BLDecoder.lean`, namespace `AssemblyP1.Noisy5BLDecoder` —
  the §4.4 estimator, `Feasible5`, `Nstar5`;
* `AssemblyP1/Noisy5BLMoments.lean`, namespace `AssemblyP1.Noisy5BLMoments` —
  Lemma 4.1 (one-hot counts to scalar moments);
* `AssemblyP1/Noisy5BLFourier.lean`, namespace `AssemblyP1.Noisy5BLFourier` —
  Lemma 4.2 (zero-sum Fourier products);
* `AssemblyP1/Noisy5BLPhase.lean`, namespace `AssemblyP1.Noisy5BLPhase` —
  Fourier inversion (a global character gives a rotation);
* `AssemblyP1/Noisy5BLSupport.lean`, namespace
  `AssemblyP1.Noisy5BLSupport` — `ω` primitive, cyclotomic conjugates, and
  support invariance under multiplication by a unit.

Finite verifier:
[verify_506_s49_bl_uniqueness.py](verify_506_s49_bl_uniqueness.py) (exact
integer/rational checks; it supplements, and does not replace, the Lean
proofs).

## 0. Result

### §4.2 and §4.3 uniqueness

For a circular word `w : Fin L → DNA`, let
`D_{t,c}(w) = #{x : w_{x+t_i} = c_i for all i}` (`DcountW`). The audited
hypothesis (`ProfileEq`) is equality of `D_{t,c}` for every order `1 ≤ r ≤ 9`,
every injective offset tuple `t`, and every pattern `c`; the normalized version
`ProfileEq0` additionally fixes `t 0 = 0`.

Kernel-checked in packet 4:

* `DcountW_shift`: `D_{t,c}` is invariant under a joint shift of all offsets,
  so `ProfileEq0` implies `ProfileEq` (`profileEq_of_profileEq0`);
* `uniqueProfile_of_le_nine`: for `L ≤ 9`, the audited profile determines the
  word up to rotation (`UniqueProfile L hL`). This is a proof for all words of
  length `L ≤ 9`, not a finite search: the order-`L` instance at `t = id` is
  part of the profile, and its count for pattern `w` is positive, so any
  `w'` with the same profile has a rotation equal to `w`.

Kernel-checked in this packet:

* `profileEq_imp_Dscal` (Lemma 4.1): equal order-`≤ 9` one-hot profiles imply
  equal scalar moments `D_r^scal(t) = ∑_x ∏_i g(S_{x+t_i})` of order `≤ 9` at
  arbitrary offsets, repetitions allowed. The proof groups the offsets by
  their image and expands over the distinct-offset patterns.
* `prod_Four_eq_sum_DscalZ` (Lemma 4.2): for `a : Fin (r+1) → ZMod L` with
  `∑ a_i = 0`, `∏_i F(a_i) = ∑_t D_{r+1}^scal(0,t) ω^{∑_j a_{j+1}t_j}`,
  where `F(a) = ∑_x g(S_x) ω^{ax}` and `ω^{ax}` is Mathlib's additive
  character `ZMod.stdAddChar`.
* `prod_Four_eq_of_profileEq`: every zero-sum Fourier product of order `≤ 9`
  is determined by the order-`≤ 9` one-hot profile.
* `Four_eq_zero_iff_unit_mul`: if `u` is a unit of `ZMod L`, then
  `F(u*a) = 0 ↔ F(a) = 0` (the Galois action on the cyclotomic values of `F`).
* `isRot_of_Four_character`: if `F'(a) = F(a) ω^{Ra}` for all frequencies and
  one global `R`, then `w'` is the rotation of `w` by `R` (Fourier inversion).

The general-`L` statement `UniqueProfile` is still **proved only for `L ≤ 9`**.
What remains is exactly the note's phase reconstruction, now isolated as
`PhaseReconstruction L`: equal profiles force one global `R` with
`F'(a) = F(a) ω^{Ra}` for all `a`. `uniqueProfile_of_phaseReconstruction`
derives `UniqueProfile` from it and the inverse-Fourier theorem above. No gap or
error was found in the audited §4.3 argument; the remaining work is
formalization, not repair.

### §4.4 estimator (`Noisy5BLDecoder`)

The normalized query family `Q0` (order `r`, injective offsets with
`t 0 = 0`, pattern) satisfies `card_Q0_le : |Q0| ≤ Qcnt L`, and
`simultaneous_success_of_query0` gives, with no `hper` and no query-count
hypothesis, at `n ≥ 14000·L·(t + ln L)` (`t = log₂(1/δ)`),

```
1 − δ ≤ eventProb (noisy5Law S L) n (fun R => ∀ q : Q0, GoodEvent S n q R).
```

The estimator `estimator hL n R` is the unrestricted search over all `4^L`
words: it returns a word `w` with `|L·avg(T_{t,c}) − D_{t,c}(w)| < 1/2` for
every query if one exists (`Matches`), otherwise the all-`A` word. Its output
always has length `L` and lies in the finite support `candidateSet`.

Kernel-checked:

* `goodEvent_imp_matches`: the truth matches on the good event;
* `matches_imp_counts`: every matching word has the truth's `D_{t,c}` (both
  scaled averages round to the same integer; this is the `|m − k| < 1 ⇒ m = k`
  step `nat_eq_of_abs_sub_lt_one`);
* `isRot_estimator_of_good` / `isRotation_estimator_of_good`: on the good
  event, the output is a rotation of the truth, assuming `UniqueProfile`;
* `estimator_success_prob`: `1 − δ ≤ Pr[estimator is correct up to rotation]`
  at the audited threshold, assuming `UniqueProfile`;
* `eventProb_not_isRotation_le`: the error probability is `≤ δ`;
* `deterministic_feasible5`: a deterministic estimator with error `≤ δ` gives
  a feasible noisy comparator (the noisy analogue of
  `CleanMinimaxDefinition.deterministic_feasible`);
* `feasible5_estimator`: `Feasible5 L L n δ` at the audited threshold,
  assuming `UniqueProfile`;
* `Nstar5_full_length_le`: for every `hex : ∃ n, Feasible5 L L n δ`,
  `(Nstar5 L L δ hex : ℝ) ≤ 15000·L·(t + ln L)`;
* `Nstar5_full_length_le_of_le_nine`: the same with **no uniqueness
  hypothesis** for `2 ≤ L ≤ 9`.

This is the §4.4 assembly of the audited note: on the exact-count event the
truth matches, so a match exists, and by Theorem 4.3 every match is a rotation
of the truth. The decoder assumes `h = L` (it is the `B = L` comparator, which
may know `B`); it is not length-blind.

### Build and axiom evidence

`AssemblyP1/Noisy5BLDecoder.lean` now carries the previously implicit `(n : ℕ)`
in `goodEvent_imp_matches` and `matches_imp_counts`, so it elaborates under the
package setting `autoImplicit = false`. The command

```
lake build --old AssemblyP1.Noisy5BLDecoder:olean
```

completed with `Build completed successfully (9154 jobs).` (The `:olean` facet
is used because the default facet additionally emits the C IR and this machine
has very little free disk; the Lean elaboration is the part that failed
before.)

Under the committed settings, all 15 endpoints listed for the decoder packet in
`AssemblyP1.lean` were checked with `lake env lean` on a file importing
`AssemblyP1.Noisy5BLDecoder` with `set_option autoImplicit false`; each reports
only `propext`, `Classical.choice`, `Quot.sound`. The new endpoints of this
packet were checked the same way. There is no `sorry`, `admit`, `axiom`,
`native_decide`, `opaque` or `unsafe` in these modules.

## 1. Fidelity mapping to the audited note

| Note object | Note statement | Lean object here | Status |
|---|---|---|---|
| §4.3 hypothesis | equal `D_{t,c}`, `r ≤ 9`, distinct offsets | `ProfileEq` | definition |
| §4.2 Lemma 4.1 | counts imply scalar moments | `profileEq_imp_Dscal` | **proved** |
| §4.2 Lemma 4.2 | moments imply zero-sum Fourier products | `prod_Four_eq_sum_DscalZ` | **proved** |
| §4.3 support | `σ_u(F(a)) = F(ua)` | `Four_eq_zero_iff_unit_mul` | **proved** |
| §4.3 Theorem 4.3 | `S'` is a rotation of `S` | `UniqueProfile` | **proved for `L ≤ 9`**; general case reduced to `PhaseReconstruction` |
| §4.3 endgame | inverse DFT | `isRot_of_Four_character` | **proved** |
| §4.3 phase reconstruction | cocycle + CRT give one global `R` | `PhaseReconstruction` | **hypothesis** |
| §4.1 query count | `Q = ∑_{r≤9} 4^r L^{r-1}` | `Q0`, `card_Q0_le` | **proved** |
| §4.1 all counts exact w.p. `≥ 1−δ` | event (C) | `simultaneous_success_of_query0` | **proved** |
| §4.4 decoder | enumerate `4^L` words, output any match | `estimator`, `candidateSet` | **defined** |
| §4.4 correctness | on (C) every match is a rotation | `isRotation_estimator_of_good` | **proved** from `UniqueProfile` |
| §4.4 error | `≤ δ` | `eventProb_not_isRotation_le` | **proved** from `UniqueProfile` |
| §4.4 sample bound | `N* ≤ ⌈14000X⌉ ≤ 15000X` | `Nstar5_full_length_le` | **proved** from `UniqueProfile`; unconditional `L ≤ 9` |
| Runtime | unrestricted `4^L` search; no `O(nL)` claim | — | not claimed |

Constants are exactly the audited ones: `ε = 1/20`, `α = 59/56`,
`B₁ = α⁹`, `V₉ = 81α¹⁸`, `C_B = 8V₉ + (8/3)B₁`, threshold
`14000·L·(t + ln L)`, rounding to `15000`.

## 2. What remains (exact)

`PhaseReconstruction L` for general `L`:

> for all words `w, w'` with equal order-`≤ 9` one-hot profiles, there is
> `R ∈ Z_L` with `F_{w'}(a) = F_w(a) ω^{Ra}` for every `a ∈ Z_L`.

This is the conclusion of the audited §4.3 phase reconstruction; its ingredients
in the note are: support invariance under the Galois action (now proved), the
unit-sum lemma, the cocycle on each order-`d` frequency class determined by
zero-sum products (Lemma 4.2 is now proved), and generalized-CRT alignment of
the per-order characters. Once `PhaseReconstruction` is proved,
`uniqueProfile_of_phaseReconstruction` gives `UniqueProfile` and the decoder
theorems become unconditional.

## 3. Finite verifier

```
python3 docs/research/verify_506_s49_bl_uniqueness.py
OK: 1973021 exact checks passed
```

Exact checks: shift invariance of `D_{t,c}` (all small words, offsets,
patterns, shifts); order-`≤ 9` profile uniqueness by grouping at small `L`
(binary/ternary alphabets); the integer rounding fact `|m−k| < 1 ⇒ m = k`;
the estimator consistency step on an exact rational grid; and the query-count
arithmetic: the Lean sum `Qcnt L = ∑_{r=1..9} 4^r L^{r-1}` equals its closed form
`4((4L)^9−1)/(4L−1)`, and the exact number of normalized queries
`∑_r 4^r · (L−1)!/(L−r)!` is at most `Qcnt L`. These are finite instances of
the general statements proved in Lean, not their proofs.

## 4. Ledger

- **Question.** Can the §4.3 uniqueness theorem and the §4.4 estimator of the
  audited `B = L` upper bound be formalized, and where exactly is the boundary?
- **Result.** Kernel-checked: the §4.3 profile machinery and Theorem 4.3 for
  `L ≤ 9`; the §4.2 count-to-moment and moment-to-Fourier-product lemmas; the
  inverse-Fourier endgame; support invariance under unit multiplication; the
  normalized query family with `|Q0| ≤ Qcnt L`; simultaneous success without
  `hper`; the `4^L` search estimator; its correctness up to rotation on the
  good event; `Feasible5` and `Nstar5 ≤ 15000·L·(t + ln L)` at the audited
  threshold, unconditionally for `L ≤ 9` and conditionally on `UniqueProfile`
  otherwise. Not proved: `PhaseReconstruction` for general `L`, i.e. the
  cocycle/CRT construction of the global phase from the zero-sum products.
- **Epistemic class.** Kernel-checked Lean (the general-`L` phase reconstruction
  is an explicit hypothesis, not a proved theorem); audited mathematical note
  for the surrounding argument; exact finite verifier as supplement.
- **Assumptions.** `B = L` (`h = L`), `L ≥ 2`, `0 < δ ≤ 1/8`,
  `t = log₂(1/δ)`, order `r ≤ 9`, injective offsets; the existing repository
  5% channel, `noisy5Law` and `eventProb` model. No new modelling assumption.
- **Evidence.** The Lean modules listed above; `lake build --old
  AssemblyP1.Noisy5BLDecoder:olean` completed successfully under
  `autoImplicit = false`; the 15 decoder endpoints and the new endpoints were
  checked under the committed settings, all only
  `propext, Classical.choice, Quot.sound`; the verifier's 1973021 exact checks.
- **Failed approaches / obstacles.** (i) Giving `Q0` the index
  `{r : ℕ // 1 ≤ r ∧ r ≤ 9}` failed `Fintype` synthesis for the dependent sigma;
  indexing by `Finset.Icc 1 9` supplies the instance. (ii) The direct
  monotonicity step on two independently elaborated `eventProb` terms caused a
  `whnf` heartbeat timeout; the step is inlined on the unfolded sums. (iii) A
  dependent `rw [hlen]` under the estimator failed its motive check; the genome
  is destructured instead. (iv) The decoder used an unbound `n` and did not
  elaborate under `autoImplicit = false`; the two signatures now bind it. (v)
  The query-count verifier check compared a sum with itself; it now checks a
  closed form and the exact query count. (vi) The general-`L` phase
  reconstruction is not yet formalized; it is recorded as the remaining gap.
- **Recommended next packet.** Prove `PhaseReconstruction`: formalize the
  unit-sum lemma, define the phase ratio on the support and extend it to a
  character of the subgroup generated by the support (well-definedness and
  multiplicativity use the now-proved zero-sum product equality), then solve
  the per-order congruences by generalized CRT. This discharges `UniqueProfile`
  and makes `Nstar5_full_length_le` unconditional via `feasible5_estimator`.
- **Branch and commit.** `research/506-s49-leanbl5-20261212`, based on
  `origin/research/506-s49-leanbl4-20261212` (`797c4fa6`); see branch history
  for the signed commits (no merge into `main` or `optimal-noisy`).
