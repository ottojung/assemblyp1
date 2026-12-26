# Audit: `o2-dominant-next-506.md` repair (R-O2N-1..R-O2N-3) — PASS

Date: 2026-12-26. Auditor: OpenCode iceman-free (packet `research/506-s51-o2dominantnextrepairaudit-20261226`). Scope: independent audit of the repair on `origin/research/506-s51-o2dominantnextrepair-20261226` (tip `834e18a6`, commits `60aed904` + `834e18a6`) against original audit `921051cd` (`o2-dominant-next-506-audit.md`, PASS with repairs R-O2N-1..R-O2N-3). Base context: `origin/optimal-noisy` tip `dd541aa7` at audit time; the target branch forked from `a80b2dad` (older optimal-noisy).

## Verdict

**PASS.** Repairs R-O2N-1..R-O2N-3 are addressed. No math regression, no closure claim, and the `epsilon=1/20` scope lock is intact. The note remains a non-audited/non-Lean-checked research narrowing note (no closure claim for O2/E13/LC-O2/milestone 2).

## Scope-lock check

- `epsilon = 1/20` only: yes (header and §0 state `epsilon = 1/20`; no other rates). **OK.**
- Primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`: inherited from cited #506 scope lock / RM framework; no contrary assumption added. **OK.**
- Target `N_A <= C N*(B,L,delta)` / worst-case word-RAM `O(nL)`: not claimed achieved; only variance/margin shape stated, read-cost constant explicitly not derived. **OK.**
- No closure claim for O2/E13/LC-O2/milestone 2; no other noise rates: explicit in header, §2, §4. **OK.**
- No leaf label changed, no merged note edited: target branch adds only `docs/research/o2-dominant-next-506.md` and `scripts/verify_o2_dominant_next_506.py`. **OK.**

## Merge / base check

- Target tip: `834e18a6 Repair o2-dominant-next-506 note per audit R-O2N-1..R-O2N-3 (#506)`.
- Original note commit: `60aed904 Add order-2 pair meter narrowing for dominant-run truths (#506)`.
- Original audit: `921051cd` (PASS with repairs R-O2N-1..R-O2N-3).
- `origin/optimal-noisy` at audit time: `dd541aa7` (advanced after the target branch was cut).
- Merge-base of target and current `origin/optimal-noisy`: `a80b2dad` (ancestor of both). `origin/optimal-noisy` is **not** an ancestor of `834e18a6` (not a fast-forward onto current optimal-noisy).
- Content conflict check: `git diff --name-only origin/optimal-noisy...834e18a6` yields only the two new files; neither exists on current `origin/optimal-noisy`. Content merge is clean; a rebase/merge onto current `origin/optimal-noisy` is required before integration. **Non-blocking integration note.**

## Repair check

### R-O2N-1 (PM(5) J=1 2-mer decomposition / winding-free delta^{(2)}) — addressed

Original issue: PM(5) used `C` known exactly as in Lemma LM(4) but did not state that `delta^{(2)}_{ab}` is computable without winding `w` for `J=1`.

Repair (834e18a6): PM(5) now states `J=1` winding `w`, `C = h-p*w`, defines `F^{(2)}_{ab}` as cyclic `ab`-occurrences whose two positions are not both inside the `P`-run body, and gives the decomposition `f_{ab}(S) = F^{(2)}_{ab} + w*n_{ab}(P)`, hence `delta^{(2)}_{ab} = p*F^{(2)}_{ab} - n_{ab}(P)*C`, independent of `w` (computable from `G_S`/boundary phases, as `C` is by Lemma LM(4)). It justifies winding-freeness by the same complete-period insertion argument: increasing `w` inserts complete `P`-periods inside the run body and leaves boundary-crossing pairs unchanged.

Math check: for a single contiguous `P`-periodic run block of winding `w`, the `w` complete cyclic periods contribute exactly `w*n_{ab}(P)` contiguous pairs wholly inside the block; all remaining cyclic pairs touch the non-run graph or a run/non-run boundary, so their count `F^{(2)}_{ab}` is determined by `G_S`/boundary phases and is independent of `w`. Therefore `delta^{(2)}_{ab}=p*f_ab-n_ab*h=p*(F^{(2)}_{ab}+w*n_{ab}(P))-n_{ab}(P)*(C+p*w)=p*F^{(2)}_{ab}-n_{ab}(P)*C`. This mirrors Lemma LM(4) (`f_b=F_b+n_b*w`, `delta_b=p*F_b-n_b*C`) and is correct. The margin algebra after this decomposition is unchanged. **OK.**

### R-O2N-2 (stray LaTeX `$` markers) — addressed

Original issue: PM(4)/(5)/(6) proof contained stray `$...$` / `$Y_i, Y_{i+1}$` / `$X_j$` etc.

Repair: the repaired note contains no `$` characters (`grep` over the repaired note returns none). The affected lines now use plain markdown/backtick math consistent with surrounding style. **OK.**

### R-O2N-3 (O2-DOM label/wording) — addressed

Original issue: O2-DOM tagged as "[proved from Lemma PM and the BAL witness; numerical witness values]" while the general paragraph was a reduction sketch depending on RM hypotheses and decomposition.

Repair: O2-DOM is relabeled "[proved for the BAL witness and the PM identities/margins; general route P-A/P-D reduction sketch given Theorem RM hypotheses and PM(5) decomposition; numerical witness values]". The body now says "at the level of a reduction sketch given the RM hypotheses and the PM(5) `J=1` decomposition, the exact-graph + winding-by-meter argument of Theorem RM carries over..." and "this note does not package that instantiation as a theorem-level branch." This prevents promotion to a theorem-level branch claim. **OK.**

## Regression / claim check

- PM(1)-(4),(6) mathematical statements unchanged (only notation cleanup in (4)/(6)).
- PM(5) margin formulas unchanged (`h_hat=h/(1+u)`, `|u|<=p/(3h)`, `2p/5` / `4p/11` bounds); only the winding-free decomposition was added.
- BAL witness values unchanged and reproduced by verifier.
- No new closure claim introduced; §4 still states "No closure claim for O2, E13, LC-O2, or milestone 2" and "No new theorem-level branch is added...".
- Scope lock unchanged (`epsilon=1/20` only).

## Evidence run

Commands (independent reproduction):

- `python3 /tmp/opencode/o2repair/verify_o2_dominant_next_506.py` (target-branch script) -> `OK: o2-dominant-next-506 verifier passed` (A: 960 cases, B: 3360 cases, C homopolymer bound, D BAL witness, E DOM4/TWO, F mutation).
- `python3 /tmp/opencode/o2repair/verify_o2_dominant_next_506.py --mutate` -> `MUTATION FAIL: BAL is 1-mer balanced but has 2-mer delta 26` (exit 1, intended).
- `python3 scripts/check-research-docs.py` on `origin/optimal-noisy` base -> `research documentation integrity checks passed`.
- `python3 scripts/check-research-docs.py` in a detached worktree at `834e18a6` -> `research documentation integrity checks passed`.

## Residual risks / notes (non-blocking)

- The note remains "not audited; not Lean-checked" by its own header; this audit covers the repair only and does not promote it to a theorem-level closure.
- The branch is content-clean but not fast-forward onto current `origin/optimal-noisy`; integrator should rebase/merge onto current optimal-noisy.
- PM(5) assumes the J=1 single-run-block structure (as does LM(4)); this is explicit in the hypothesis and matches the RM framework.

## Ledger

- Question: Are repairs R-O2N-1..R-O2N-3 from audit `921051cd` correctly applied on `origin/research/506-s51-o2dominantnextrepair-20261226` (`834e18a6`) with no math regression, no closure claim, and scope lock intact?
- Result: PASS. R-O2N-1/R-O2N-2/R-O2N-3 addressed; verifier/check-research-docs pass; no math regression; no closure claim; epsilon=1/20 scope lock intact.
- Epistemic class: audit (mathematical/proof check + finite verifier reproduction of repaired note). No new theorem-level closure.
- Assumptions: #506 scope lock (`epsilon=1/20` only, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, branching allowed, common `L`, estimator gets neither `h` nor `B`, `O(nL)` target); imports audited medium-and-dominant-runs-506 / Lemma S,V as cited.
- Evidence: diff audit of `834e18a6` vs `60aed904`; proof-step check of PM(5) decomposition against Lemma LM(4); `python3 /tmp/opencode/o2repair/verify_o2_dominant_next_506.py` (OK) and `--mutate` (expected FAIL); `python3 scripts/check-research-docs.py` PASS on base and on `834e18a6` worktree; merge-base/content-conflict check against `origin/optimal-noisy`.
- Failed approaches: none (audit packet).
- Recommended next packet: rebase/merge the content-clean branch onto current `origin/optimal-noisy` and integrate after normal review; then continue the O2 dominant-run gap with the next statistic (order-3 / triple meter) only if it targets the named #506 milestone gap.
