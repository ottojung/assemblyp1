# Audit: `B > L` small-`d2` witness note (#506)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-blresidualwitness-20261225` at
`3a55ca933dd4e0d760e08a6acf2730d258a38b1e` - `docs/research/blgt-small-d2-witness-506.md`
and `docs/research/verify_506_blgt_small_d2_witness.py`. Audited from scratch on packet branch
`research/506-s51-blresidualwitnessaudit-20261225`, based on the target with `origin/optimal-noisy`
merged for merge cleanliness. Imports checked against the merged/audited notes:
`near-twin-residual-506.md`, `uniform-near-twin-contest-506.md`, `cross-length-near-twin-506.md`,
`tournament-bgl-506.md`, `near-twin-narrow-506.md`, `bounded-defect-all-lengths-506.md`,
`blgt-contest-residual-506.md`, and the scope lock `joint-input-linear-goal-506.md`.

## 0. Verdict

**PASS with repairs R-BSD-1 (applied).** The witness/obstruction statement is correct and in scope:
the adjacent one-`C` pair `S_B = A^{B-1}C`, `g_B = A^{B-2}C` has `g0 = 1`, first differing
level `k = 1`, singleton greedy separating set with diameter `d = 0` and `Nsep = L`, so the
equal-`(L-1)`-law tie is impossible and the span-guard branch of Theorem R is inapplicable;
the pair is a genuine near-twin for explicit large `B`, and it is resolved by the one-`C`
menu certificate rather than being a residual member. The verifier and its mutation check pass.
R-BSD-1 tightens the parameter regime under which the Corollary F' resolution claim is made
(`B >= L+2`, so the smaller length is at least `L+1`). No closure or milestone-2 claim is made.

## 1. Witness/obstruction statement correct and scoped - PASS with repair R-BSD-1

Scope. The note is explicitly scoped to #506 / exactly `epsilon = 1/20`, uses only imported
audited definitions, does not consider other noise rates, does not change any leaf label, and
does not claim lower bounds or milestone completion. In scope.

Witness structure. For `L >= 2`, `B >= L+1`:
- `S_B = A^{B-1}C` has length `B`; `g_B = A^{B-2}C` has length `B-1`. Both are primitive
  one-`C` words and lie in `C_506(L)` (imported from `bounded-defect-all-lengths-506.md` §7).
- `g0 = gcd(B, B-1) = 1` and `lcm = B(B-1)`.
- Level-1 laws differ: `p_{S_B}^{(1)}(A) = (B-1)/B`, `p_{S_B}^{(1)}(C) = 1/B`, while
  `p_{g_B}^{(1)}(A) = (B-2)/(B-1)`, `p_{g_B}^{(1)}(C) = 1/(B-1)`; hence `k = 1`.
- Lemma J's greedy separating set is the singleton `{L}`, with diameter `d = k-1 = 0` and
  shift count `Nsep = L - d = L`. Verified independently on sampled `(L, B)`.
- `p_{S_B}^{(L)} != p_{g_B}^{(L)}` (Lemma D no-tie; visible already at level 1).

No-tie impossible. The pair is not a tie in either relevant sense:
- Lemma D: `S_B, g_B in C_506(L)` are not rotations of each other (different lengths), so
  `p_{S_B} != p_{g_B}`.
- Equal-`(L-1)`-law tie is impossible because `g0 = 1 < L` for `L >= 2`; by Lemma K /
  Corollary N1, equal level-`(L-1)` laws would force `g0 >= L`. Thus `k = 1 <= g0`.

Small `d2` and span guard. `d = 0` is the smallest possible separating diameter. Theorem R's
span-guard branch needs a separating set spanning nearly the whole read (`Nsep` below
`L/10^7` under spread `O(1)`); here `Nsep = L > L(1 - 2 x 10^-9)`, so that branch cannot
fire and the only remaining Theorem R obstruction would be spread.

Near-twin property. For lengths `B-1, B` and read length `L <= B-1`,
`D_B(q_{g_B}, q_{S_B}) <= 57 L v5 / (2 (B-1)^2 B^2)`. The near-twin threshold is
`kappa L / B^3`. The sufficient condition
`57 v5 B / (2 (B-1)^2) < kappa` holds whenever `B >= B0 = 479,222,331,695`, since
`B/(B-1)^2 <= 1/(B-2)`. Thus for `B >= max(L+1, B0)` the pair is an explicit `B > L`
near-twin. The verifier checks `B0` and the bound on sampled large `B, L`.

Resolution (one-`C` menu). By Corollary F', one-`C` pairs have exponent
`e >= 0.205 L / lcm^2`, and under the promise
`n_2 >= (C c_B B^4 t / L - 1) / 2` this gives
`n_2 e >> 2.08 t >= ln(4k/delta) + 1/2`. Hence `TOUR5_B` resolves the pair.

R-BSD-1 (low, applied). Corollary F' requires the smaller length to be at least `L+1`
(`L+1 <= h < h'`). In this family the smaller length is `B-1`, so the resolution claim
needs `B >= L+2`, not merely `B >= L+1`. The near-twin property itself holds for
`B >= L+1`, but the resolution sentence originally read "for every `L`" without this
qualification. The note now states that `TOUR5_B` resolves the pair for `B >= L+2`, and that
the `B = L+1` boundary case is not claimed as resolved. This does not affect the
near-twin/obstruction claims, which hold for `B >= L+1`.

## 2. Verifier rerun + --mutate - PASS

Reran from scratch in this worktree on the repaired note:

- `python3 -I docs/research/verify_506_blgt_small_d2_witness.py` -> `OK`, exit 0.
- `python3 -I docs/research/verify_506_blgt_small_d2_witness.py --mutate` ->
  `MUTATION FAIL: MUT:g0-ge-L:2`, exit 1.

Blocks checked:
- [A] constants `kappa`, `G0`, `c_B`;
- [B] exact witness structure on sampled `(L, B)`: `g0 = 1`, `k = 1`, singleton greedy `J`,
  `d = 0`, `N = L`, Lemma-D no-tie, level-1 difference;
- [C] span-guard inapplicability (`N == L`, not below `L/10^7`);
- [D] explicit near-twin threshold `B0 = 479,222,331,695` and the full `D_B` upper bound below
  `kappa L / B^3` for sampled large `B, L`;
- [E] one-`C` menu resolution arithmetic (`n_2 e >> 2.08 t`);
- [F] Theorem R shape arithmetic (`g0 = 1 < L`, `k <= g0`, `N = L`);
- [G] mutation guard.

The verifier is stdlib-only, `python3 -I`-clean. `scripts/check-research-docs.py` passes.

## 3. Arithmetic checked - PASS with repair R-BSD-1

Independent re-derivation confirms:
- `g0 = gcd(B, B-1) = 1`, `lcm = B(B-1)`;
- level-1 laws differ for all `B >= 3`, so `k = 1`;
- greedy `J = {L}`, `d = 0`, `Nsep = L`;
- `B0 = ceil(57 v5 / (2 kappa) + 2) = 479,222,331,695`;
- `n_2 e ~ 1.76 x 10^9 >> 2.08 t ~ 6.24` in the admissible regime.

The only arithmetic/qualification slip was the Corollary F' resolution regime, corrected by
R-BSD-1 (`B >= L+2`). The `-1` in `n_2 e >= 0.1 C c_B t - 1` is the imported Corollary F'
form; the verifier checks the stronger numerical inequality `n_2 e > 2.08 t`.

## 4. No closure/milestone-2 claim - PASS

The note states "not Lean-checked; no milestone 2 closure claim" and §5 disclaims any claim
that `U_{B>L}` is empty or nonempty, any claim that every small-diameter / `g0 = 1`
near-twin is resolved, and any milestone-2 completion. The witness is explicitly resolved by
Corollary F' (for `B >= L+2`), not a residual member. The repairs add no closure claim.

## 5. Evidence / residual risk

- The obstruction is elementary cyclic counting and is directly checked by the verifier on
  sampled `(L, B)` plus the large-`B` regime.
- The note does not claim `C_506`/BEST membership verification beyond the imported one-`C`
  statement; row membership by any other mechanism remains open, as stated.
- Residual (already stated by the note): the general `g0 = 1, k = 1` different-composition
  case remains open; Corollary F' covers one-`C` pairs only.

## Ledger

- Question: Independent audit of `origin/research/506-s51-blresidualwitness-20261225`
  (`3a55ca9`), the `B > L` small-`d2` witness note.
- Result: Witness/obstruction statement correct and in scope; verifier and mutation pass;
  arithmetic passes with one qualification repair (R-BSD-1). No closure/milestone-2 claim.
- Epistemic class: audit of target note claims plus independent arithmetic recomputation and
  verifier rerun (`OK`) and mutation rerun (caught). Target claims remain `[proved]` /
  `[proved/imported]` as labelled.
- Assumptions: scope lock `joint-input-linear-goal-506.md` (#506, exactly `epsilon = 1/20`);
  imported lemmas (Lemma D, Lemma K/Corollary N1, Lemma J/GJ, Theorem R, Corollary F',
  X5(2)) taken at their audited scope; no Lean check performed.
- Evidence: target note and verifier at `3a55ca9`; local reruns shown above; arithmetic
  recomputation in shell.
- Failed approaches: none needed; no counterexample found.
- Recommended next packet: With R-BSD-1 applied, the note is merge-ready; proceed with the
  next #506 packet (e.g. the general `g0 = 1, k = 1` different-composition residual case
  or another audited proposer), not further revision of this witness.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-BSD-1 applied)**.
