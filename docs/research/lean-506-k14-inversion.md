# Lean formalization of the order-15 inversion core: the home class, `D_15` decoding, and the exact `1/20` tensor inversion (#506 milestone 2)

Status: **Lean formalization record.** Session 50, 2026-12-13, branch
`research/506-s50-leank14-20261213`, based on `origin/optimal-noisy` at
`2943c0b7`. Sources: `docs/research/x10-k14-506.md` and its independent
audit `docs/research/x10-k14-audit-506.md` (both read from
`origin/s50-integrate-126`, where the audited revision lives; they are not
on `origin/optimal-noisy`). Exactly `eps = 1/20`; no other noise rate is
considered. This is a Lean verification record, not a new decoder and not
a milestone completion.

Modules (both imported by the `AssemblyP1` root):

* `AssemblyP1/X10K14Inversion.lean` --- `H_10`, `D_k`, `k*`, the home class
  `H_inv`, the proved inclusion `H_inv -> {k* <= 15}`, the refutation of the
  converse, `D_15` determination, and a decoder on `D_15`;
* `AssemblyP1/X10K14Channel.lean` --- the 15-fold tensor power of the 5%
  channel, its explicit inverse, and the expected raw 15-mer count vector.

No `sorry`, `admit` or new axiom is introduced. `#print axioms` on every
endpoint listed below reports only `propext`, `Classical.choice` and
`Quot.sound` (the root's recorded output).

## 1. The audited equivalence `H_inv = H_10 cap {k* <= 15}` is false

The note defines `H_inv` as the `S in H_10` whose `15`-mer counts force the
successor map of the `14`-mer support and whose forced map is a single
`L`-cycle. The audit's Proposition, and the note's Lemma 4.2, assert

```
H_inv = H_10 cap {k* <= 15}.
```

**Kernel-checked, the `=>` direction.** `HInv_imp_windowsDistinct`
(`hInv_imp_windowsDistinct`): from `H_inv`, the forced map is a bijection
`Fin L -> {e : 0 < D_14(S)_e}` (the `SingleCycle` clause), hence every
`14`-mer occurs once and equal `15`-windows would repeat a `14`-prefix.
`hInv_imp_kStar_le` then gives `k* <= 15`, using `kStar_le_fifteen_iff`
(monotonicity of window distinctness in `k`).

**Kernel-checked, the converse is false.** The word
`S16 = 0000000000000001` of length `16` is primitive
(`S16_primitive`), has pairwise distinct cyclic `15`-windows
(`S16_windowsDistinct`), lies in `H_10 cap {k* <= 15}`
(`S16_mem_levelFifteen`, `levelFifteen_not_hInv`), but its `14`-mer
`0^14` has the two positive successors `0` and `1`, so the successor map is
not forced (`S16_not_forced`) and `S16` is not in `H_inv` (`S16_not_hInv`).
Hence `hInv_ne_levelFifteen : not (HInv S16 <-> H_10 S16 and k* <= 15)`.

The failure is exactly the step of the audited note's Lemma 4.2 proof which
says "the words `e z` are distinct and at most one occurs": distinct
`15`-windows `e z`, `e z'` with `z != z'` can both occur when the `14`-mer
`e` repeats. The exhaustive binary census
(`verify_506_lean_k14_inversion.py`, section [B]) agrees at `L = 15` and
finds 128 counterexamples among the 65280 primitive binary words at
`L = 16`, the first being `0000000000000001`; the audit's recorded
"agrees ... at length 15 and 16" is therefore not correct at 16.

So the honest L-endpoint is `HInv -> H10 and kStar <= 15`, strict. This
does not weaken the note's Theorem I (it is a theorem about `H_inv`), but
`H_inv` is a proper subset of the level-15 home class, not equal to it.

## 2. Deterministic decoding of `D_15`

`d15_determines` (kernel-checked): if `S in H_inv` and `T` is any word of
the same length with `D_15(T) = D_15(S)`, then `T` is a rotation of `S`
(`PopulationReduction.RotEquiv`). The proof reduces `H_inv` to the existing
kernel-checked complete-spectrum uniqueness
`OneSidedP2LengthWindow.complete_spectrum_unique`: `H_inv` gives distinct
`14`-windows (`hInv_imp_windows14Distinct`), which gives `P2` at read length
`15` (`p2_of_windows14Distinct`), and `S` is primitive.

`decode` (a Lean function of `D_15` only) returns the classically chosen
word with that `15`-mer vector, or `none`. `decode_correct` proves that for
`S in H_inv` its output `g` satisfies `RotEquiv g S`.

What is **not** formalized: the note's actual branch `out_inv`, i.e. the
`O(nL)` cycle traversal, the certificate format and the verifier
`check_inv`. `decode` is the determination map, not a runtime-bounded
algorithm; the `O(nL)` claim of Theorem V remains prose in the note.

## 3. Exact order-15 channel inversion at `1/20`

The one-nucleotide channel is `K5R a b = 19/20` if `a = b`, else `1/60`;
the inverse is `M5R a b = 59/56` if `a = b`, else `-1/56`. Kernel-checked:

* `K5R_mul_M5R`, `M5R_mul_K5R`: the `4 x 4` matrix identities;
* `tensorKR_mul_tensorMR`, `tensorMR_mul_tensorKR`: the two-sided inverse
  identities for the `m`-fold tensor powers, in particular `m = 15`;
* `applyMR_applyKR`, `applyKR_applyMR`: `applyMR 15` is an explicit
  two-sided inverse of `applyKR 15` on count vectors, so the linear map is
  invertible with the inverse given explicitly.

For the expected counts, `expect_inverse_count` specializes the
repository's `Noisy5BLStatistic.expect_T_noisy_self` to the `15`
consecutive positions: the expected inverse-channel statistic is
`D_15(S)_c / L`. `expect_raw_count` turns this around with the tensor
inverse and proves the exact expectation identity

```
E_{Y ~ noisy5Law (1/20)} [ raw 15-mer count at a ]
  = sum_c tensorKR 15 a c * D_15(S)_c.
```

`round_eq_of_abs_lt_half` records the rounding margin: if
`|x - n| < 1/2` for an integer `n`, then `round x = n`.

## 4. Sample bound: what is left

Kernel-checked: the exact mean identity and the explicit inverse above,
and the rounding margin.

**Open (not formalized):** the estimation-error tail for the inverted
`15`-mer spectrum at `r = 15` (the note's Lemma 4.1 variance
`V_15 = 225 alpha^30` and the Bernstein bound with `C_B`; the existing Lean
variance result `var_Tstat_noisy_le` is stated for `r <= 9` only), the
union bound over `4^15` coordinates, the `n >= T_inv(u,L)` gate, and the
final `C = 10^18` comparison with `N*`. The note's Theorem I as a whole is
therefore **not** formalized; this record covers its deterministic core and
the exact channel algebra, not the sample-complexity statement.

## 5. Build and axiom record

* `lake build --wfail AssemblyP1.X10K14Inversion` and
  `lake build --wfail AssemblyP1.X10K14Channel`: pass.
* `lake build` of the `AssemblyP1` root: passes.
* `lake build --wfail` of the root: fails on **pre-existing** warnings in
  unrelated modules (`StatisticalFano`, `Noisy5BLStatistic`,
  `Noisy5SameLengthSeparation`, `Noisy5TwoDefectLower`), all present on
  `origin/optimal-noisy`; none is in a module changed here. Fixing them
  would require editing out-of-scope files (or lakefile options, forbidden
  by the packet), so the failure is recorded rather than hidden.
* `#print axioms` (root, recorded): every endpoint of sections 1--3 depends
  only on `propext`, `Classical.choice`, `Quot.sound`.

## 6. Finite verifier

`python3 docs/research/verify_506_lean_k14_inversion.py` (standard library
and `Fraction` only, about eleven seconds, no floating point):

* [A] the `4 x 4` channel inverse and the tensor inverse at `m = 1, 2`;
* [B] the exhaustive binary census of `H_inv` versus distinct
  `15`-windows at `L = 15, 16`, finding `0000000000000001` at `L = 16`.

Recorded output:

```
[ok] [A] 4x4 channel inverse and tensor powers m=1,2
    L=15: primitive binary words 32730, agreements 32730, first mismatch none
    L=16: primitive binary words 65280, agreements 65152, first mismatch 0000000000000001
[ok] [B] H_inv vs distinct 15-windows; 0^15 1 is the L=16 counterexample
OK: x10-k14 inversion finite checks passed
```

## Ledger

- **Question.** Formalize the deterministic core of the X10 order-15
  inversion branch at exactly `eps = 1/20`: the home-class equivalence,
  `D_15` decoding, and the exact tensor channel inversion (#506 milestone
  3 packet).
- **Result.** (1) `H_inv -> H_10 cap {k* <= 15}` is kernel-checked and the
  converse is **refuted** by `0000000000000001` at `L = 16`; the audited
  equivalence is false. (2) `D_15` determines `H_inv` truths up to rotation,
  with a Lean decoder and correctness theorem. (3) The `15`-fold tensor
  channel is invertible with explicit inverse, and the expected raw `15`-mer
  count vector is exactly `tensorKR 15 (D_15(S))`. (4) Only the rounding
  margin is formalized; the variance/Bernstein/union-bound/sample gate is
  open.
- **Epistemic class.** Kernel-checked finite-dimensional statements
  (Lean 4, Mathlib) plus one analytical identity for the read expectation;
  the refutation is a kernel-checked counterexample. The `O(nL)` branch,
  Theorem I's sample bound and the `H_inv cap R_{>=14}` nonemptiness
  question remain prose/open as in the source notes.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `X10'`
  slice `h = L`; single-strand oriented reads; the note's definitions of
  `H_10`, `D_k`, `k*`, `H_inv`; the existing kernel-checked
  complete-spectrum uniqueness theorem and the existing `1/20` read-model
  library.
- **Evidence.** The two Lean modules named above, the root build record,
  the `#print axioms` output, and `verify_506_lean_k14_inversion.py`.
- **Failed approaches.** Proving the converse of the home-class
  equivalence: the kernel-checked counterexample shows it is false, and the
  audit's exhaustive binary check at `L = 16` is reproduced as 128
  disagreements rather than agreement. Formalizing the `O(nL)` traversal
  decoder was not attempted; the determination map is what is checked.
- **Recommended next packet.** (a) Repair the home-class statement, e.g.
  keep `H_inv` as the forced single-cycle class and study its exact level
  set, or add the missing forcedness hypothesis to the equivalence. (b)
  Formalize the `r = 15` variance and Bernstein tail to close Theorem I's
  sample bound. (c) Find a witness in `H_inv cap R_{>=14}` at `L >= 400`
  (open in the source note).
- **Branch and commit.** `research/506-s50-leank14-20261213` based on
  `origin/optimal-noisy` (no merge into `main`, no GitHub post). New
  modules `AssemblyP1/X10K14Inversion.lean`,
  `AssemblyP1/X10K14Channel.lean`; note and verifier under
  `docs/research/`.
