# #506 milestone 3: independent review of the two-defect `B = L` lower bound

Status: **PASS with stated repairs** (documentation only; no mathematical
or kernel-checking defect found). I did not write the module under review.

Subject: `research/506-s49-leanfano2-20261211` at `4f63af1`, commits
`3e1bf29..4f63af1` (base `8de6ec0`, the reviewed statistical Fano layer),
11 commits, +1362 lines in two files:

- `AssemblyP1/Noisy5TwoDefectLower.lean` (1355 lines);
- `AssemblyP1.lean` (import and six `#print axioms` lines).

Scope lock unchanged ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
exactly `eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths, `h >= L >= 2`, branching allowed;
`n` iid uniform-start oriented reads of common length `L`; estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`. This packet is
only the `B = L` lower bound; it claims no algorithm, runtime or milestone
completion.

Source: `full-read-nstar-sharp-506.md` (SS3.3, SS3.4) with its independent
audit `full-read-nstar-sharp-audit-506.md` (claims 4 and 5 PASS), both on
`origin/optimal-noisy` and not in this branch. The plan for the missing Lean
items is in [noisy5-full-length-lower-506.md](noisy5-full-length-lower-506.md)
SS4 and [noisy5-statistical-fano-506.md](noisy5-statistical-fano-506.md) SS3.1.

## 1. Build, placeholders, axioms

- Disk check first: `df -h /home/lubko` reported 3.2 GB free, above the
  2 GB stop floor. Only the targeted build was run; `AssemblyP1` and the
  full project were not built.
- `lake build AssemblyP1.Noisy5TwoDefectLower` (dependencies only, against
  the existing shared build artifacts; no build directory was copied) ->
  `Build completed successfully (9208 jobs)`.
- To rule out a pure cache replay, the module was also elaborated from
  source: `lake env lean AssemblyP1/Noisy5TwoDefectLower.lean` -> exit 0
  after 34 s, with the same warnings and axiom reports.
- `grep -nE "\bsorry\b|\badmit\b|^axiom |[^#]axiom "` on the module finds
  nothing: no `sorry`, `admit` or new `axiom`. No `native_decide`,
  `implemented_by`, `extern`, `unsafe` or `opaque`.
- A scratch file importing the module and printing axioms for
  `twoDefect_primitive`, `twoDefect_fibre_card`, `twoDefect_mem_class`,
  `not_isRotation_twoDefect`, `quadZ5_expect`, `pairZ5_sq_expect`,
  `pairZ5_cross_expect`, `noisy5Law_twoDefect`, `twoDefectFactor5_ge`,
  `twoDefect_chiSq_le`, `twoDefect_kl_le`,
  `feasible5_full_length_log_term`, `feasible5_full_length_combined`,
  `feasible5U_full_length_combined`, `binEntropy_one_eighth_le` reports
  only `propext`, `Classical.choice`, `Quot.sound` for every one
  (`twoDefect_primitive` and `not_isRotation_twoDefect` need only
  `propext`, `Quot.sound`).
- Root registration, checked by reading `AssemblyP1.lean` (not by
  building the root): the import is at line 7, after the other Noisy5
  modules, and lines 1409-1414 contain the six `#print axioms` reports for
  `twoDefect_primitive`, `twoDefect_mem_class`, `twoDefect_kl_le`,
  `feasible5_full_length_log_term`, `feasible5_full_length_combined`,
  `feasible5U_full_length_combined`.
- All reviewed commits are GPG-signed by the configured Otto Jung key.

Verdict: **PASS** on build, placeholders and axioms.

## 2. Statement audit

| Source claim | Lean theorem | Verdict |
|---|---|---|
| Two-defect word `S_d`: `C` at `0,d`, `A` elsewhere | `twoDefect`, `twoDefect_sym` | **MATCH**. Length `L`; `d >= L` degenerates to one defect, and every theorem that needs two defects assumes `d < L`, `d != 0`. |
| `S_d` primitive: a repetition factor divides the `C`-count `2`, factor `2` forces antipodal `C`s | `twoDefect_primitive` (`d != 0`, `d < L`, `2d != L`) | **MATCH**. Proof: `U 0 = C` forces `C` at `H`; then `H = d`; `2H < L` would force `2H = d`, so `2H = L`, contradicting `2d != L`. |
| `S_d` is in the #506 class at `B = L` | `twoDefect_mem_class` -> `InClass L L` | **MATCH**. `InClass L L S` is `S.IsPrimitive ∧ L <= S.len ∧ S.len <= L ∧ spectrumFibreCard S L = 1`; the fibre is `twoDefect_fibre_card` via `isRotation_of_readCount_eq_ownLength`. |
| Distinct spacings in `1..(L-1)/2` are distinct rotation classes | `not_isRotation_twoDefect` | **MATCH**. The cyclic gap `min d (L-d) = d` is rotation invariant; the `C` positions force `d = e`. |
| `q_d / P0 = 1 + 2Z/L + U_d/L` | `noisy5Law_twoDefect`, `twoDefectFactor5_eq` | **MATCH**. Derived from the window factorization (`readChannel_twoDefect_window`, `noisy5Law_twoDefect_start_sum`) and a shift/negation reindexing. |
| `q_d/P0 >= (1/57)^2` | `twoDefectFactor5_ge` | **MATCH**. Each `ratio5 >= 1/57`. |
| `E[U_d^2] = L v^2`, `E[U_d U_e] = 0` | `pairZ5_sq_expect`, `pairZ5_cross_expect` (via `quadZ5_expect`, `pairZ5_mul_expect`) | **MATCH**. Fourth-moment orthogonality for distinct unordered pairs; transposed pair equality would force `d + e ≡ 0 (mod L)`, impossible for `0 < d+e < L`. |
| `E[(f_d-f_e)^2] = 2v^2/L` | `twoDefectFactor_sub_sq_expect` | **MATCH**. `E[(U_d-U_e)^2] = 2Lv^2` divided by `L^2`. |
| `KL(q_d‖q_e) <= K2/L`, `K2 = 57^2 2v^2` | `twoDefect_chiSq_le`, `twoDefect_kl_le` | **MATCH**. `1/f_e <= 57^2` and `KL <= chi^2` (`CleanSharpLower.kl_le_chiSq`, positivity of the noisy law). |
| Fano: `(7/8) ln M - h(1/8) <= n K2/L`, `M = floor((L-1)/2)` | `feasible5_full_length_log_term` | **MATCH**. The MAP decoder over the spacing family has error at most the comparator's average error (output masses over distinct spacing classes sum to at most 1), so `P_e <= delta`; `StatisticalFano.fano_of_pairwise_kl` is applied with `M > 0`, `P_e <= 1/8` and pairwise `KL <= K2/L`. |
| `h(1/8) <= (7/16) ln 4` | `binEntropy_one_eighth_le` | **MATCH**. Equivalent to `2^17 <= 7^7`; the source note writes the equivalent `8^8 <= 14^7`. |
| Combined `10^-8 L (t + ln L) <= n` | `feasible5_full_length_combined` | **MATCH**. `t = log(1/delta)/log 2`; cases `L <= 64`, `L > 64` with `t >= ln L`, and `L > 64` with `t < ln L`; the first two use the reviewed `t` term, the third the Fano term plus `K2 < 21875000`. |
| Same for unrestricted comparators | `feasible5U_full_length_combined` | **MATCH**. Immediately from `feasible5U_iff`. |

The generic Fano layer was reviewed at `8de6ec0`. Its use here matches
that review's statement table: `fano_of_pairwise_kl` is called with all
hypotheses discharged (`hM`, pmf and positivity of the noisy laws, the
explicit decoder, `hPe.trans hδ` and the pairwise KL bound), and no
reviewed qualification is violated.

## 3. Vacuity and hypothesis audit

- The final theorems assume `2 <= L`, `0 < delta`, `delta <= 1/8` and
  `Feasible5 L L n delta`. No hypothesis excludes small `L`: the `L <= 64`
  case uses only the two-point `t` term, whose theorem is stated for
  `L >= 2`; the Fano term is used only for `L > 64`, where `L >= 5` holds.
- `Feasible5 L L n delta` is exactly "there is a randomized comparator
  (finite support; `Feasible5U` allows countable support and is equivalent
  by `feasible5U_iff`) whose average error on every `InClass L L` truth is
  at most `delta`". The estimator is allowed to know `B = L`, matching
  `N*(L,L,delta)` in the source note. The theorem is an implication
  ("every feasible comparator needs at least ... samples"), the standard
  lower-bound form; it is not vacuous because the two-defect truths exist
  for every `L >= 5` (`M >= 2`) and are used in the decoder argument.
- The two-defect family `S_j`, `j : Fin M`, is proved to lie in
  `InClass L L` and to have pairwise distinct rotation classes; the
  `outputMass` sum argument uses the singleton fibre, not just primitivity.
- The theorem claims only `B = L`; it does not claim the uniform `B >= L`
  statement, an algorithm or a runtime bound.

## 4. Constants

Independently recomputed with exact rational arithmetic:

| Quantity | Value | Source note / audit |
|---|---|---|
| `v = E[(Z^C)^2]` | `45472/855` | same |
| `w = E[(Z^C-Z^G)^2]` | `1568/15` | same |
| `K1 = 57 w` | `29792/5` | same |
| `K2 = 57^2 * 2 v^2` | `4135405568/225` | same |
| `K2 < 21875000` | true | true |
| `b/4 = 7/(32 K2)` | `1.19018e-8 > 10^-8` | `1.190e-8` |
| `a = ln 2/(3 K1)` | `3.878e-5` | `3.878e-5` |
| `h(1/8)` vs `(7/16) ln 4` | `0.3768 <= 0.6065` | equivalent to `8^8 <= 14^7` |

The Lean constants are `v5 = 45472/855` (`Noisy5AdjacentLower.v5`),
`K1_5 = 57 w5` with `w5 = 1568/15`, and the Fano constant
`57^2 * 2 * v5^2`; the exact identity with `4135405568/225` follows from
`855 = 57 * 15`.

## 5. Finite verifiers

- `python3 docs/research/verify_506_full_length_lower.py` -> `OK: 5463 checks passed`.
- `python3 docs/research/verify_506_statistical_fano.py` -> `OK: 426 checks passed`.
- New independent verifier added by this review,
  [`verify_506_two_defect_review.py`](verify_506_two_defect_review.py):
  exact `Fraction` enumeration over all reads for `L = 5,6,7`, checking
  `E[U_d^2] = L v^2`, `E[U_d U_e] = 0`, `E[(U_d-U_e)^2] = 2Lv^2`,
  `E[(f_d-f_e)^2] = 2v^2/L`, the density-factor form, `f_d >= 1/57^2`,
  `K2 = 4135405568/225`, `K2 < 21875000`, `b/4 > 10^-8`,
  `2^17 <= 7^7` and the case split. Output: `OK: 118848 checks passed`.

The enumerations are finite supplements only; the general statements are
the kernel-checked Lean theorems.

## 6. Repairs and observations

1. **Missing module note and verifier (documentation).** The reviewed range
   adds only the Lean module and its registration. There is no
   `docs/research/*two-defect*` note or dedicated verifier in the branch;
   the plan is in `noisy5-full-length-lower-506.md` SS4 and
   `noisy5-statistical-fano-506.md` SS3.1. This review note plus
   `verify_506_two_defect_review.py` fill that gap; a short module note on
   the author's branch would still be the natural repair.
2. **Linter warnings (cosmetic).** Deprecated `if_pos`/`if_neg` at several
   lines and an unused `ring` in the `convert ... <;> field_simp <;> ring`
   at line 1313. None affects the kernel check.
3. **Scope.** The combined theorem is the `B = L` lower bound only; it does
   not claim the uniform `B >= L` bound, an algorithm or `O(nL)` runtime.

## 7. Verdict

- Build: **PASS**.
- No `sorry`/`admit`/new `axiom`: **PASS**.
- Axioms of the main theorems: only `propext`, `Classical.choice`,
  `Quot.sound`: **PASS**.
- Statement matches the audited source note and the scope lock: **PASS**.
- Constants: **PASS**.
- Repairs: documentation note/verifier for the module (non-blocking; the
  verifier is supplied here).

Overall: **PASS with stated repairs**.
