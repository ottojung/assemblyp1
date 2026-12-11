# #506 milestone 3, algorithm-independent part: 5% channel algebra and the adjacent one-C lower bound

Status: **kernel-checked Lean formalization** (this branch) plus a finite
exact verifier, for issue #506 milestone 3 at exactly `eps = 1/20`. This
packet does **not** discover or formalize the 5% algorithm (milestone 2 is
still open), does **not** prove a 5% upper bound or runtime bound, and does
**not** complete milestone 3. It formalizes exactly the two pieces that are
needed whatever the algorithm turns out to be: (1) the rational 5% channel
algebra behind the debiased count estimators, and (2) the accepted
adjacent-length lower bound for `B > L`.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Clean milestone endpoints and model conventions reused here:
[clean-operational-minimax-506.md](clean-operational-minimax-506.md).

## 1. Model conventions reused (no parallel definitions)

- Genome/read types: `DNAGenome`, `DNARead L` from `ResearchQuestions`
  (the same types as milestone 1).
- Promise class: `CleanBoundaryL.InClass B L S` (primitive,
  `L ≤ S.len ≤ B`, `spectrumFibreCard S L = 1`), reused verbatim.
- Noisy law: `NoisyReadModel.noisyLaw (1/20) S L`, specialized as
  `noisy5Law` in the new file. The general-`eps` model already in the tree
  (`AssemblyP1/NoisyReadModel.lean`) is reused, not duplicated.
- Randomized comparator: finite-output kernels `outputMass`/`errorMass`
  from `CleanBoundaryL`, and the noisy analogue `Feasible5` of
  `CleanMinimaxDefinition.Feasible` (same shape, noisy law). `Feasible5`
  is the finite-output analogue, exactly as milestone 1's `Feasible` is; a
  noisy unrestricted-kernel equivalence (cf. the clean
  `CleanUnrestrictedComparator.feasible_iff`) is not formalized here.
  `Nstar5` mirrors `CleanMinimaxDefinition.Nstar` and, like it, takes an
  existence proof of feasibility at some sample size as an argument
  (see §4).
- Information core reused: `CleanSharpLower.kl_le_chiSq` (KL ≤ chi-square)
  and `AssemblyMinimax.iid_binary_risk` (affinity form of binary risk).

## 2. Exact channel algebra over the rationals

Module: [Noisy5ChannelAlgebra](../../AssemblyP1/Noisy5ChannelAlgebra.lean).

With `K5 a b = 19/20` (`a = b`) else `1/60`, and
`M5 a b = 59/56` (`a = b`) else `-1/56`, over `ℚ` on `DNA = Fin 4`:

- `K5_cast_real` (line 51): `((K5 a b : ℚ) : ℝ) = baseChannel (1/20) a b`.
- `K5_mul_M5` (line 60) and `M5_mul_K5` (line 66): `K5 * M5 = M5 * K5 = I`
  entrywise, i.e. `∑ y, K5 a y * M5 y b = if a = b then 1 else 0`.
- `chanExp5_debias` (line 80): for one read position with clean letter
  `c`, `E[M5 a Y] = if c = a then 1 else 0` (debiased indicator
  unbiasedness).
- `chanExp5_debias_sq` (line 88): second moment `3307/3136` if `c = a`,
  else `59/3136` — the `V` and `U` of
  [dense-split-certificate-506.md](dense-split-certificate-506.md) §2 and
  [sparse-dense-audit-506.md](sparse-dense-audit-506.md) §1.
- `chanVar5_debias` (line 95): variance `171/3136` (match) / `59/3136`
  (differ); `debias5_abs_le` (line 102): `|M5 a y| ≤ 59/56`.
- Read-level product forms (lines 121, 152): for clean read `x` and target
  word `w`, `E[∏ i, M5 (w i) (Y i)] = if x = w then 1 else 0`, and the
  squared-score expectation factorises as `V^(#matches) U^(#diffs)`.

The inverse-channel formulas match
[single-placement-moments-506.md](single-placement-moments-506.md) §1 and
[moment-reconciliation-506.md](moment-reconciliation-506.md) §4 (Lemma G).
Note: the packet-named `monotone-lap-certificate-506.md` is not present
under that name on `main` in this checkout; `V` and `U` were taken from the
dense/sparse notes above, which state them identically.

## 3. Adjacent one-C lower bound for `B > L`

Module: [Noisy5AdjacentLower](../../AssemblyP1/Noisy5AdjacentLower.lean).

For `2 ≤ L ≤ g`, the truths are `runGenome (g-1)` (length `g`) and
`runGenome g` (length `g+1`), already proved primitive with singleton
fibres in the clean tree (`run_primitive`, `fibre_one_positive`, and the
`InClass` memberships `runGenome_mem_class_of_le(_')`).

- `noisy5Law_runGenome_eq` (line 135): with `P0` the all-`A` product law
  (`base5`) and `Z5 y = Σ_k (ratio5 (y k) - 1)`
  (`ratio5 ∈ {57, 1/57, 1}`), the noisy law of a length-`j` one-`C` genome
  is `P0 · (1 + Z5/j)`. This is the density form of
  [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7
  and [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §6.
- `one_add_Z5_div_ge` (line 162): `1 + Z5/j ≥ 1/57` for `j ≥ L`.
- `Z5_second_moment` (line 246): `E_{P0}[Z5²] = L · v5`,
  `v5 = 45472/855`, via the product-marginal lemmas
  `prod_expect_single`/`prod_expect_pair` (centred increments are
  independent under `P0`).
- `noisy5_adjacent_chiSq_le` (line 316) and `noisy5_adjacent_kl`
  (line 384): per-read
  `KL(q_g ‖ q_{g+1}) ≤ χ² ≤ 57 · L · v5 / (g² (g+1)²)`.
- `exp_neg_half_divergence_le_hellinger` (line 394) and
  `testing_lower_of_divergence_le` (line 441): `exp(-KL/2) ≤ ρ` by Jensen
  for `log`, hence `log(1/(4δ)) ≤ C·n` whenever `KL ≤ C`. This replaces
  the clean `kl_testing_lower`, whose `C ≤ 1` side condition fails here:
  the chi-square bound above exceeds `1` for small parameters (e.g.
  `L = g = 2` gives `22736/135`), so the clean lemma cannot be applied
  directly. The Jensen form needs no `C ≤ 1` side condition (both laws
  everywhere positive and `0 < δ` are still hypotheses, discharged for
  `noisy5Law` by `noisy5Law_pos`).
- `noisy5_randomized_testing_lower` (line 477) and
  `noisy5_randomized_minimax_lower` (line 542): every finitely supported
  randomized comparator with error `≤ δ ≤ 1/8` on `InClass (g+1) L` needs

      `((g+1 : ℝ))⁴ · log(1/δ) / (684 · v5 · L) ≤ n`.

  With `B = g+1` this is `N* ≥ c B⁴ t / L` for `t = log₂(1/δ)` and
  `c = (ln 2)/(684 v5)` (the statement uses `log(1/δ)`; `684·v5 = 181888/5`).
- `feasible5_lower` (line 647) / `Nstar5_lower` (line 663): the same bound
  for every `Feasible5 B L n δ` with `B > L`, and for the conditional
  threshold `Nstar5 B L δ h`.

## 4. The `B = L` bound: not formalized, and why

The packet asked for the `B = L` lower bound `N* = Ω(L (t + log L))` only
"if a note on main states it with a proof". On this `main` no such proved
unrestricted lower bound was found: the scale `L(t + log L)` appears as a
sufficient budget for subclasses (e.g.
[filtered-spectrum-506.md](filtered-spectrum-506.md),
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §2) and as a
benchmark expectation, not as a proved minimax lower bound. The
restricted-access coordinate bounds in
[sparse-offset-obstruction-506.md](sparse-offset-obstruction-506.md)
§§2–6 (reviewed in #532) bound partial-coordinate access models, not
unrestricted sample counts, so they do not supply the missing statement.
The clean
`B = L` threshold (exactly one read) does not transfer to 5% noise.
This piece is therefore recorded as **open**, not formalized from a
conjecture.

## 5. What remains for milestone 3

Precisely, after milestone 2 supplies the algorithm:

1. A `Feasible5` upper bound at the matching sample scale for the actual
   algorithm (this also discharges the existence argument `h` in
   `Nstar5` unconditionally), with worst-case `O(nL)` word-RAM runtime.
2. The `B = L` noisy lower bound (needs a proof first; see §4).
3. Manuscript integration (milestone 4).

## 6. Verifier and claim status

Finite verifier:
[verify_506_noisy5_algebra.py](verify_506_noisy5_algebra.py)
(rational arithmetic; run from the repository root). Recorded output:

    L=2 g=2: chi=2161670672/5048548875 <= bound=22736/135 (KL~0.312987)
    L=2 g=3: chi=105106372/1098451125 <= bound=5684/135 (KL~0.048776)
    L=3 g=3: chi=2020770571228346/7444494363673125 <= bound=2842/45 (KL~0.204452)
    L=3 g=4: chi=376926090528396698618/4843022266530916021125 <= bound=2842/125 (KL~0.041230)
    OK: 1247 checks passed

The verifier is a finite supplement only; generality rests on the Lean
proofs. Lean endpoint axiom reports (in the modules and in
`AssemblyP1.lean`) list only `propext`, `Classical.choice`, `Quot.sound`.

| Claim | Status |
|---|---|
| `K5 * M5 = M5 * K5 = I` over `ℚ`; cast to `baseChannel (1/20)` | **kernel-checked** (`K5_mul_M5`, `M5_mul_K5`, `K5_cast_real`) |
| Debiased indicator unbiased at one position; second moments `V`, `U`; variance | **kernel-checked** (`chanExp5_debias`, `chanExp5_debias_sq`, `chanVar5_debias`) |
| Read-level product unbiasedness and second-moment factorisation | **kernel-checked** (`read_debias_unbiased`, `read_debias_second_moment`) |
| Noisy one-C density `P0(1+Z/j)`, factor `≥ 1/57`, `E[Z²] = L·v5` | **kernel-checked** (`noisy5Law_runGenome_eq`, `one_add_Z5_div_ge`, `Z5_second_moment`) |
| Per-read `KL ≤ 57Lv5/(g²(g+1)²)` for the adjacent pair | **kernel-checked** (`noisy5_adjacent_kl`) |
| `log(1/(4δ)) ≤ C·n` testing form without `C ≤ 1` | **kernel-checked** (`testing_lower_of_divergence_le`) |
| Randomized/feasible lower bound `B⁴log(1/δ)/(684·v5·L) ≤ n`, `B > L` | **kernel-checked** (`noisy5_randomized_minimax_lower`, `feasible5_lower`) |
| `Nstar5 ≥ B⁴log(1/δ)/(684·v5·L)` | **kernel-checked conditional** on the existence argument `h` (`Nstar5_lower`); existence itself is milestone 2 |
| `B = L` lower bound `Ω(L(t+log L))` | **open** — no proved statement found on `main` (§4) |
| 5% upper bound / algorithm runtime | **open** — milestone 2, out of scope |
