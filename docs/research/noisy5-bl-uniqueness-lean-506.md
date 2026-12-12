# #506 milestone 3: §4.3 uniqueness and the §4.4 estimator in Lean (packets 4–6, 9)

Status: **research note plus kernel-checked Lean modules**. Session 49,
2026-12-12, branch `research/506-s49-leanbl6-20261212`, based on
`origin/research/506-s49-leanbl5-20261212` (commit `5af30243`), which is based on
`origin/research/506-s49-leanbl4-20261212` (commit `797c4fa6`) and, through it,
on `origin/optimal-noisy`. Packet 9 (continuation of the interrupted packet 6)
first merged the then-newest `origin/optimal-noisy` (`1bfe210f`, signed merge
`3d4cfddf`), then built and repaired the saved packet-6 draft; see the
packet-9 paragraph below and the build evidence in §0.
Packet 4 formalized (a) the §4.3 uniqueness statement for `L ≤ 9` with the
general statement as an explicit hypothesis and (b) the §4.4 search estimator.
Packet 5 formalized the §4.2 lemmas used by §4.3 (Lemma 4.1, Lemma 4.2),
the inverse-Fourier endgame, and support invariance under the Galois action.
**Correction (packet 6):** the packet-5 text of this note named
`PhaseReconstruction` and `uniqueProfile_of_phaseReconstruction` as Lean
objects, but neither existed in any committed Lean file on the leanbl5 branch
(they were only in the previous worker's uncommitted draft); the independent
review of leanbl5 flagged this. Packet 6 adds
`AssemblyP1/Noisy5BLCharacter.lean`, which *defines* `PhaseReconstruction`,
*proves* `uniqueProfile_of_phaseReconstruction`, and *proves*
`PhaseReconstruction` for every `L ≥ 2`, so the `B = L` decoder theorems are
now unconditional for all `L ≥ 2`. No runtime claim is made: the estimator
searches all `4^L` words, as in the audited note.
**Packet 9 (this continuation):** the packet-6 commit (`6f898ab1`) was an
unbuilt save of the previous worker's draft: its compile had been stopped
before reaching these files. Packet 9 merged `origin/optimal-noisy`, then
built module by module under the committed settings. The draft did not
elaborate as saved (about 35 errors in `Noisy5BLCharacter.lean`, mostly
Mathlib-name/API mismatches and dependent-subtype rewrite failures; two
unbound-`r` binders in the packet-5 `Noisy5BLMoments`/`Noisy5BLFourier`).
Those are repaired in place (commits `fcda08cb`, `966f47e8`; no statement
changed except binder renames), and every module and the `AssemblyP1` root
now pass `lake build --wfail` (§0). The packet-6 mathematical claims below
therefore now hold as kernel-checked statements, not merely as a draft
argument. The exact remaining-goal fallback of the packet instruction was
not needed: no step failed to go through after the API/proof-internal
repairs.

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
  support invariance under multiplication by a unit;
* `AssemblyP1/Noisy5BLCharacter.lean`, namespace
  `AssemblyP1.Noisy5BLCharacter` (packet 6) — the unit-sum lemma, the
  generalized CRT, the per-order phase homomorphism, `PhaseReconstruction`
  (defined and proved for every `L ≥ 2`), and `uniqueProfile_all`.

Finite verifiers:
[verify_506_s49_bl_uniqueness.py](verify_506_s49_bl_uniqueness.py) (packets
4–5; exact integer/rational checks) and
[verify_506_s49_bl_character.py](verify_506_s49_bl_character.py) (packet 6:
unit-sum instances, the gcd–lcm identity, generalized-CRT instances, and the
per-order rotation exponent, labelled numeric). They supplement, and do not
replace, the Lean proofs.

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

Kernel-checked in packet 5:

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

Kernel-checked in this packet (6), in `AssemblyP1/Noisy5BLCharacter.lean`:

* `PhaseReconstruction L hL` is **defined**: equal profiles force one global
  `R` with `F'(a) = F(a) ω^{Ra}` for all `a`;
  `uniqueProfile_of_phaseReconstruction` derives `UniqueProfile` from it via
  `isRot_of_Four_character` (both now exist as compiled Lean objects);
* `unit_sum_le_three`: every residue in `ZMod d` (`d ≥ 2`) is a sum of at most
  three units (CRT over the prime divisors; the even-`d`/odd-residue case is
  reduced to the even case by peeling off the unit `1`);
* `exists_coprime_congr_mod_dvd`: a residue class modulo `d ∣ L` contains a
  natural coprime to `L` (hence units lift `ZMod L → ZMod d`, and the whole
  order-`d` class `A_d` is supported iff its generator is);
* `phase_ratio_eq_of_sum_eq` (the cocycle equality): two representations by
  supported frequencies of the same sum, of total length `≤ 9`, have the same
  phase ratio between the two words — this is Lemma 4.2 applied to the
  zero-sum tuple `f ++ (−g)`, divided by the (profile-determined) magnitudes;
* `exists_phase_exponent` (per-order phase): for each supported order `d`
  there is one exponent `s` with every `A_d`-representation of `j·(L/d)` of
  length `≤ 6` having phase ratio `ζ_d^{s·j}`, where `ζ_d = ω^{L/d}` — the
  ratio is a homomorphism `H_d → ℂˣ` because the cocycles of the two words
  agree (zero-sum products), and a homomorphism of the cyclic group `H_d` is
  a power of `ζ_d`;
* `exists_modEq_finset` (generalized CRT): pairwise-compatible congruences
  `x ≡ t_d (mod d)` over a finite set are solvable, via the two-modulus CRT
  and `gcd (lcm of the moduli) e = lcm of the gcds` (proved by prime
  factorization);
* `phaseReconstruction_of_two_le`: `PhaseReconstruction L` for every
  `L ≥ 2`. The per-order exponents are compatible modulo `gcd d e` because
  both ratios at the common generator `L/gcd d e` equal the same
  cross-representation ratio (total length `≤ 6`); generalized CRT then
  gives one global `R ≡ s_d (mod d)` for all supported `d`, and
  `F'(a) = F(a) ω^{Ra}` on the support and `0 = 0` off it;
* `uniqueProfile_all`: `UniqueProfile L` for every `L ≥ 2`, unconditionally.

No gap or error was found in the audited §4.3 argument. One simplification
relative to the note's text: the note builds, for each word separately, a
reconstructed homomorphism `w̃_d` from the common cocycle by choosing a
`d`-th root and recursing; the Lean proof instead forms the *ratio*
`Φ_d = w'_d / w_d` directly, whose multiplicativity is exactly the equality
of the two cocycles, so no root choice or recursion is needed. The remaining
finite-CRT and cross-order compatibility steps are formalized as stated above.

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
  hypothesis** for `2 ≤ L ≤ 9`;
* `feasible5_estimator_unconditional` and
  `Nstar5_full_length_le_unconditional` (packet 6): the same with **no
  uniqueness hypothesis for every `L ≥ 2`**, discharging `UniqueProfile`
  through `uniqueProfile_all`.

This is the §4.4 assembly of the audited note: on the exact-count event the
truth matches, so a match exists, and by Theorem 4.3 every match is a rotation
of the truth. The decoder assumes `h = L` (it is the `B = L` comparator, which
may know `B`); it is not length-blind.

### Build and axiom evidence

`AssemblyP1/Noisy5BLDecoder.lean` carries the previously implicit `(n : ℕ)` in
`goodEvent_imp_matches` and `matches_imp_counts`, so it elaborates under the
package setting `autoImplicit = false`.

Packet 9 build evidence (billy-dev, `LEAN_NUM_THREADS=2`, one module target
at a time; Mathlib and packages hard-linked from the shared cache, project
`lib` copied from the check tree, no Mathlib build from source). After the
signed merge `3d4cfddf` of `origin/optimal-noisy`, the first full build of
`AssemblyP1.Noisy5BLCharacter` failed at the packet-5 module
`Noisy5BLMoments` (unbound `r` at line 46 under `autoImplicit = false`).
After the binder repairs (`fcda08cb`), each module was built in dependency
order with the default facet and `--wfail`:

```
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLMoments
  Build completed successfully (9154 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLFourier
  Build completed successfully (9155 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLPhase
  Build completed successfully (9156 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLSupport
  Build completed successfully (9157 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLCharacter
  Build completed successfully (9158 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLDecoder
  Build completed successfully (9159 jobs).
```

```
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
  Build completed successfully (10031 jobs).
```

The root build first rebuilt the cascade of modules depending on the four
upstream warning-fix files (copied `lib` traces from the check tree did not
match). One heavy module, `AssemblyP1.Issue94WitnessPair`, was OOM-killed
(Lean exit 137) when built in parallel with another heavy module on this
15 GB/no-swap machine; it was then built alone
(`LEAN_NUM_THREADS=1 lake build --wfail AssemblyP1.Issue94WitnessPair`,
520 s, 8937 jobs) and the root build resumed from cache to completion.
The root log's own `#print axioms` lines for the packet-6/9 endpoints in
`AssemblyP1.lean` (lines 1501–1507, 1520–1521) report only the three
standard axioms, as does the independent check below; there is no
`sorryAx` anywhere in the root log.

Under the committed settings, the endpoints listed for this packet in
`AssemblyP1.lean` (`unit_sum_le_three`, `exists_modEq_finset`,
`phase_ratio_eq_of_sum_eq`, `exists_phase_exponent`,
`phaseReconstruction_of_two_le`, `uniqueProfile_of_phaseReconstruction`,
`uniqueProfile_all`, `feasible5_estimator_unconditional`,
`Nstar5_full_length_le_unconditional`) were checked with `lake env lean` on
a file importing `AssemblyP1.Noisy5BLDecoder` with
`set_option autoImplicit false`; each of the nine reports only `propext`,
`Classical.choice`, `Quot.sound` (exit 0). There is no
`sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `unsafe` in these
modules (word-boundary scan).

## 1. Fidelity mapping to the audited note

| Note object | Note statement | Lean object here | Status |
|---|---|---|---|
| §4.3 hypothesis | equal `D_{t,c}`, `r ≤ 9`, distinct offsets | `ProfileEq` | definition |
| §4.2 Lemma 4.1 | counts imply scalar moments | `profileEq_imp_Dscal` | **proved** |
| §4.2 Lemma 4.2 | moments imply zero-sum Fourier products | `prod_Four_eq_sum_DscalZ` | **proved** |
| §4.3 support | `σ_u(F(a)) = F(ua)` | `Four_eq_zero_iff_unit_mul` | **proved** |
| §4.3 Theorem 4.3 | `S'` is a rotation of `S` | `UniqueProfile` | **proved for all `L ≥ 2`** (`uniqueProfile_all`, packet 6) |
| §4.3 endgame | inverse DFT | `isRot_of_Four_character` | **proved** |
| §4.3 phase reconstruction | cocycle + CRT give one global `R` | `PhaseReconstruction` | **proved for all `L ≥ 2`** (`phaseReconstruction_of_two_le`, packet 6); the reduction `uniqueProfile_of_phaseReconstruction` is also proved |
| §4.3 unit sums | `≤ 3` units per residue mod `d` | `unit_sum_le_three` | **proved** (packet 6) |
| §4.1 query count | `Q = ∑_{r≤9} 4^r L^{r-1}` | `Q0`, `card_Q0_le` | **proved** |
| §4.1 all counts exact w.p. `≥ 1−δ` | event (C) | `simultaneous_success_of_query0` | **proved** |
| §4.4 decoder | enumerate `4^L` words, output any match | `estimator`, `candidateSet` | **defined** |
| §4.4 correctness | on (C) every match is a rotation | `isRotation_estimator_of_good` | **proved** from `UniqueProfile`; unconditional via packet 6 |
| §4.4 error | `≤ δ` | `eventProb_not_isRotation_le` | **proved** from `UniqueProfile`; unconditional via packet 6 |
| §4.4 sample bound | `N* ≤ ⌈14000X⌉ ≤ 15000X` | `Nstar5_full_length_le` | **proved** from `UniqueProfile`; unconditional for all `L ≥ 2` (`Nstar5_full_length_le_unconditional`) |
| Runtime | unrestricted `4^L` search; no `O(nL)` claim | — | not claimed |

Constants are exactly the audited ones: `ε = 1/20`, `α = 59/56`,
`B₁ = α⁹`, `V₉ = 81α¹⁸`, `C_B = 8V₉ + (8/3)B₁`, threshold
`14000·L·(t + ln L)`, rounding to `15000`.

## 2. What remains (exact)

Nothing in the §4.3 uniqueness chain: `PhaseReconstruction` is proved for
every `L ≥ 2` (packet 6), `uniqueProfile_of_phaseReconstruction` is proved,
and `uniqueProfile_all` discharges `UniqueProfile` in the decoder theorems
(`feasible5_estimator_unconditional`,
`Nstar5_full_length_le_unconditional`).

What remains open in the wider programme is unchanged and out of scope here:
runtime of the estimator (it searches all `4^L` words; no `O(nL)` worst-case
word-RAM claim is made), the `B > L` cases, and milestone completion in
general.

## 3. Finite verifiers

```
python3 docs/research/verify_506_s49_bl_uniqueness.py
OK: 1973021 exact checks passed

python3 docs/research/verify_506_s49_bl_character.py
OK: 227431 checks passed
```

Packet-6 checks (exact integer arithmetic, except the last group which is
labelled numeric with tolerance `10⁻⁷`): the unit-sum lemma for every residue
modulo `d ≤ 60`; the identity `gcd(lcm(a,b),e) = lcm(gcd(a,e),gcd(b,e))` for
`a,b,e ≤ 60`; generalized-CRT solver instances on the divisor systems of
every `L ≤ 120` from five true solutions each; and, numerically, the
per-order rotation exponent `s_d ≡ k (mod d)` for binary words of length
`L ≤ 8` and every rotation by `k` (Lean rotation convention
`w'[x] = w[x−k]`). These are finite instances of the general statements
proved in Lean, not their proofs.

Exact checks: shift invariance of `D_{t,c}` (all small words, offsets,
patterns, shifts); order-`≤ 9` profile uniqueness by grouping at small `L`
(binary/ternary alphabets); the integer rounding fact `|m−k| < 1 ⇒ m = k`;
the estimator consistency step on an exact rational grid; and the query-count
arithmetic: the Lean sum `Qcnt L = ∑_{r=1..9} 4^r L^{r-1}` equals its closed form
`4((4L)^9−1)/(4L−1)`, and the exact number of normalized queries
`∑_r 4^r · (L−1)!/(L−r)!` is at most `Qcnt L`. These are finite instances of
the general statements proved in Lean, not their proofs.

## 4. Ledger (packet 6, continued as packet 9)

- **Question.** Can `PhaseReconstruction` be defined and proved in Lean for
  every `L ≥ 2`, discharging `UniqueProfile`, so that the `B = L` decoder
  theorem is unconditional?
- **Result.** Kernel-checked in `AssemblyP1/Noisy5BLCharacter.lean` (new):
  `PhaseReconstruction` defined; `uniqueProfile_of_phaseReconstruction`
  proved; `unit_sum_le_three`, `exists_coprime_congr_mod_dvd` (unit lifting),
  `phase_ratio_eq_of_sum_eq` (cocycle equality), `exists_phase_exponent`
  (per-order homomorphism), `exists_modEq_finset` (generalized CRT), and
  `phaseReconstruction_of_two_le` + `uniqueProfile_all` for every `L ≥ 2`.
  In `Noisy5BLDecoder`: `feasible5_estimator_unconditional` and
  `Nstar5_full_length_le_unconditional` for every `L ≥ 2`. Correction to the
  packet-5 note: it cited `PhaseReconstruction` and
  `uniqueProfile_of_phaseReconstruction` as Lean objects when neither existed
  in committed Lean (independent-review finding); both now exist and build.
  Not claimed: any runtime bound (the estimator enumerates `4^L` words).
- **Epistemic class.** Kernel-checked Lean; audited mathematical note
  (`full-read-nstar-sharp-506.md` §4.3) for the surrounding argument; exact
  finite verifiers as supplements.
- **Assumptions.** `B = L` (`h = L`), `L ≥ 2`, `0 < δ ≤ 1/8`,
  `t = log₂(1/δ)`, order `r ≤ 9`, injective offsets; the existing repository
  5% channel (`epsilon = 1/20` exactly), `noisy5Law` and `eventProb` model.
  No new modelling assumption.
- **Evidence.** The Lean modules listed above (build commands and axiom
  checks in §0 above); verifiers: 1973021 exact checks (packet 4–5 script)
  and 227431 checks (packet-6 script).
- **Failed approaches / obstacles.** (i) The packet-5 note's citation of
  nonexistent Lean names (above). (ii) The note's per-order construction
  (choose a `d`-th root of the cocycle product and recurse) was replaced by
  the ratio homomorphism `Φ_d = w'_d/w_d`, whose multiplicativity is the
  cocycle equality directly — this avoids root extraction entirely; no
  mathematical gap was found in the note's argument. (iii) Carried over from
  packets 4–5: the `Finset.Icc`-indexed query family, the inlined
  `eventProb` monotonicity step, and the explicit `(n : ℕ)` binders under
  `autoImplicit = false`.
- **Recommended next packet.** Runtime for the `B = L` estimator: replace the
  `4^L` enumeration by an `O(nL)` worst-case word-RAM decoder (the remaining
  milestone-3/milestone-2 gap), or integrate the now-unconditional sample
  bound into the manuscript. No further uniqueness hypothesis remains.
- **Branch and commit.** `research/506-s49-leanbl6-20261212`, based on
  `origin/research/506-s49-leanbl5-20261212` (`5af30243`); see branch history
  for the signed commits (no merge into `main` or `optimal-noisy`).
  Packet 9 adds, on top of `6f898ab1`: the signed merge `3d4cfddf` of
  `origin/optimal-noisy` (`1bfe210f`), the binder repairs `fcda08cb` and the
  draft repair `966f47e8`.

## 5. Ledger (packet 9)

- **Question.** Does the saved packet-6 draft (PhaseReconstruction for every
  `L ≥ 2` with exactly `epsilon = 1/20`) actually build under the committed
  settings, and does the branch tip build?
- **Result.** Yes. After merging `origin/optimal-noisy` (`3d4cfddf`), fixing
  two unbound-`r` binders in the packet-5 modules (`fcda08cb`) and repairing
  the saved draft's API/proof-internal errors (`966f47e8`, no statement
  changes except binder renames), `PhaseReconstruction` is defined and
  proved for every `L ≥ 2`, `uniqueProfile_all` holds unconditionally, and
  `feasible5_estimator_unconditional` /
  `Nstar5_full_length_le_unconditional` give the unconditional `B = L`
  decoder bound for every `L ≥ 2` at exactly `epsilon = 1/20`. No runtime
  claim (the estimator enumerates `4^L` words), no `B > L` claim, and no
  milestone-completion claim beyond this `B = L` uniqueness/decoder step.
- **Epistemic class.** Kernel-checked Lean; the mathematical argument is
  the audited note's §4.3; the finite verifiers are supplements, not proofs.
- **Assumptions.** As the packet-6 ledger above; no new modelling
  assumption. `B = L`, `L ≥ 2`, `0 < δ ≤ 1/8`.
- **Evidence.** `LEAN_NUM_THREADS=2 lake build --wfail` on each BL module in
  dependency order (9154–9159 jobs, §0), `LEAN_NUM_THREADS=2 lake build
  --wfail AssemblyP1` (10031 jobs, exit 0), `#print axioms` on all nine new
  endpoints (only `propext`, `Classical.choice`, `Quot.sound`), both verifier
  scripts reproduced (1973021 and 227431 checks), and
  `scripts/check-research-docs.py` passes.
- **Failed approaches / obstacles.** The draft as saved did not elaborate
  (~35 errors, mostly API/name mismatches and dependent-subtype rewrites);
  `Issue94WitnessPair` is an unusually heavy module that was OOM-killed when
  built in parallel with another heavy module (15 GB RAM, no swap), so it was
  built alone first. The packet-5 modules `Noisy5BLMoments`/`Noisy5BLFourier`
  also had unbound `r` binders.
- **Recommended next packet.** As packet 6: runtime of the `4^L` search
  estimator (no `O(nL)` claim), or manuscript integration of the
  unconditional `B = L` sample bound.
- **Branch and commit.** `research/506-s49-leanbl6-20261212`; packet-9
  commits `3d4cfddf` (merge), `fcda08cb`, `966f47e8`.

