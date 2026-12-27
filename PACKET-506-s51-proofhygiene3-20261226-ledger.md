# Proof hygiene 3 rerun: sepgen per-comparison bound, explicit constants, quantified K_M (#506 M2, priority 5)

**Date:** 2026/12/27  
**Owner directive:** joint-input-linear-goal-506.md scope lock (ε=1/20, B=L, primitive circular singleton own-length L-spectrum fibre, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C_epsilon N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL))  
**Priority:** 5 (M2 rerun - proof hygiene)  

## 1. sepgen per-comparison bound every L

- **State:** PROVED. `sepgen-r4-506.md` closes R-SEPG-4: the per-comparison wrong-minimizer bound `p_cmp(L,D) <= 1/(1000 L)` holds for every integer `L >= 2` in scope.
  - Vacuous for `L <= 30` (tau_0(L) exceeds max possible minimum separation)
  - Exhaustive finite verification for `31 <= L <= 50000` (49970 cases, verifier `verify_506_sepgen_r4.py`)
  - Analytic Bernstein tail for `L >= 50000`
  - Result: `p_cmp(L, tau_0(L)) <= 1/(1000 L)` for all `L >= 2`

- **Reference:** `docs/research/sepgen-r4-506.md`, verifier `verify_506_sepgen_r4.py` (OK, --mutate 4/4)

## 2. Explicit constants rows 44-46 / row 29

- **Row R1 (separated length certificate, session-44/45):** `n >= 873814 * L^3 * u` suffices for guard + second-block guard; `c_q <= 873814 / c_B < 4.586 x 10^10` (replaces map's "about 2^20/c_B")

- **Row bounded-ambiguity length certificate (session-44/45):** Table of constants for Q=1..6, with `C_alg(Q)` and `c_q(Q) <= C_alg(Q)/c_B` explicit (Q=1: 3.579e9, Q=6: 4.384e10)

- **Row gap-elimination markers (session-46):** `n >= 225869826 * L^3 * u`; `c_q <= 225869826 / c_B < 1.186 x 10^13` (verifier `verify_506_row_constants.py` [C])

- **Row 29 (Lemma M / Guard M, tournament-bgl-506.md):** Quantified bounds:
  - `X <= 8*(h*log2(h) + 2*h) + 64` and `pi(X) <= 3*h + 20` for `h = 2..20000`
  - Modular operation count: `<= 33*h^4` for `2 <= h <= 20000` (checked), `<= 8*h^4` for `h >= 5`, `<= 3*h^4` for `h >= 100`
  - `K_M <= 33*C_word(c0)` as conservative coefficient (model-dependent through fixed word-arithmetic constant `C_word(c0)`)
  - The map's `K_M = 10^9` placeholder is safe but loose

- **Reference:** `docs/research/row-constants-506.md`, verifier `verify_506_row_constants.py` (OK)

## 3. Scope lock verification

- **Intact:** `joint-input-linear-goal-506.md` scope lock verified
- **No new theorem/closure claims:** The proof hygiene only extracts/explicitizes existing constants and proves the sepgen per-comparison bound for every L; no new mathematical claims or leaf labels are changed
- **Assumptions preserved:** exactly ε=1/20, B=L, h=L unknown, primitive circular singleton own-length L-spectrum fibre, branching allowed

## 4. Documentation integrity

- `python3 scripts/check-research-docs.py` → **passed** (all required files present, no broken links, no merge conflict markers)

## 5. Evidence

- `verify_506_sepgen_r4.py`: `OK sepgen-r4: ... exhaustive L=31..50000; worst p_cmp*L=0.000266 at L=35; analytic tail L>=50000; D-monotone sanity; vacuous L<=30.`
- `verify_506_sepgen_r4.py --mutate`: catches 4/4 mutations
- `verify_506_row_constants.py`: OK on all blocks [A]-[E]
- `check-research-docs.py`: research documentation integrity checks passed

## 6. Epistemic class

- Proved (elementary analysis + Bernstein inequality + finite exhaustion for sepgen; arithmetic extraction from audited notes for constants; finite verifier checks for row constants)
- No new axioms, sorry, or admits introduced
- No milestone 2 completion claimed (per-comparison bound for tau_0-separated class only; tau_* raw completeness open)

## 7. Ledger

**Branch:** `research/506-s51-proofhygiene3-20261226`  
**Commit:** (this proof-hygiene3 rerun commit)  
**Related packets:** sepgen-r4-506.md (R-SEPG-4 closure), row-constants-506.md (explicit constants/K_M), check-research-docs.py (documentation integrity)