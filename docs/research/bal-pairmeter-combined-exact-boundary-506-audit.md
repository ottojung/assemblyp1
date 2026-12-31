# Independent audit: BAL pair-meter combined AA+CC exact Bernstein boundary (#506 M2)

**Date:** 2026-12-31
**Audit target:** `docs/research/bal-pairmeter-combined-exact-boundary-506.md` and
`docs/research/verify_506_bal_pairmeter_combined_exact_boundary.py`
(source commit `63ef2bfdc` in worktree
`blbalanced_bal_followup9_506`; audited against current `origin/optimal-noisy`
working base).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
Only the BAL (pair meter) residual inside XREP-RM / BL-balanced is in scope.
No closure claim, no leaf-label change, no theorem, no paper/note edits.

## 0. Verdict

**PASS (no repairs required).** The audited note and verifier are materially
accurate on constants, formulas, arithmetic, scope, and no-closure status.
Independent recomputation confirms:

- `rho = 3307/3136`, `R = 59/56`, `c_B = 1/52500`, `m = 998`,
  `H_floor = 18*ln8192*L/(m*c_B) = 8532377.868916761`.
- `V2({AA,CC}) = 1.1130441254945858` (finite channel evaluation,
  independently recomputed).
- `D(8532377) <= 0 < D(8532378)` (floor obstruction boundary).
- Exact boundary `t_star_comb(10^7) = 6967`, with `t=6966` failing and
  `t=6967` passing the Lemma-CMB combined inequality; minimal scan `T_comb`
  agrees (`6967`).
- `t_star_comb(17064756) = 3775 < 7546 = t_star_single(17064756)`.
- `t_star_comb(8532378) = 21532630 > 8532378/2 - 1` (empty BAL-AC range
  just above the floor).
- `t_star_comb(10^7)=6967 < 13927 = t_star_single(10^7)`.
- Quadratic/original (CT) equivalence on all sampled cases; monotone upper
  tail confirmed.

No issue requiring repair was found. The packet verifier's `--mutate` exits 1
and all mutation cases are detected.

## 1. Checks performed

- Read the audited note and verifier (commit `63ef2bfdc`).
- Independently recomputed `V2({AA,CC})` from the channel definition
  (`M`, `chan`) over all 16 true pairs; matches stored value to 1e-15.
- Independently recomputed `H_floor`, `D`, `A_comb`, `B_comb`,
  `t_star_comb`, `t_star_single` with the documented formulas.
- Independently recomputed the minimal `t` satisfying the combined inequality
  by upward scan; agrees with `t_star_comb` and with the packet's scan.
- Verified BAL-AC family identities (length, primitivity, letter counts,
  cyclic pair counts) for five `(w,t)` instances including `(5000000,6967)`.
- Verified floor obstruction: `D <= 0` and no `t` satisfies the inequality for
  `h in {5000, 8532377, 1000, 100000}`.
- Verified quadratic/original equivalence on 11 sampled `(h,t)` pairs and the
  monotone tail at three scales.
- Verified scope-lock text and the "No closure claim for milestone 2" marker
  are present in the note.
- Verified all relative markdown links in the note resolve in the worktree.
- Ran the packet verifier (`exit 0`) and its `--mutate` (`exit 1`).
- Ran `python3 scripts/check-research-docs.py` (`passed`).

## 2. Claim audit (summary)

| Claim family | Result | Notes |
|---|---|---|
| Constants `rho,R,c_B,m,H_floor` | PASS | Recomputed; `H_floor = 8532377.868916761`. |
| `V2({AA,CC})` finite channel evaluation | PASS | Independent recomputation `1.1130441254945858`. |
| `D,A_comb,B_comb` formulas | PASS | Match Lemma CMB with `f_Q=2t`, `|Q|=2`. |
| Floor obstruction equivalence | PASS | `D<=0` iff `h<=H_floor`; no `t` passes. |
| Exact quadratic boundary / unique positive root | PASS | Algebra verified. |
| Boundary-tight witness `6966/6967` at `h=10^7` | PASS | `6966` fails, `6967` passes. |
| Scan agreement `T_comb = 6967` | PASS | Independent minimal-`t` scan. |
| `2*H_floor`: `3775 < 7546` (combined below single-AA) | PASS | Recomputed. |
| Just-above-floor emptiness `21532630 > w-1` | PASS | Recomputed. |
| Combined improves single-AA at `10^7` (`6967 < 13927`) | PASS | Recomputed. |
| Quadratic/original equivalence and monotone tail | PASS | Sampled + tail checks. |
| Scope lock (epsilon=1/20, primitive circular, etc.) | PASS | Text present; matches scope lock. |
| No closure / no Lean proof / no M2 closure | PASS | Marker present; no closure claim. |
| Local links | PASS | All resolve. |
| Packet verifier normal / mutate | PASS | Exit 0 / exit 1. |

## 3. Repairs applied

None. No defect requiring repair was found in the audited note or verifier.

## 4. Evidence

- `python3 -I docs/research/verify_506_bal_pairmeter_combined_exact_boundary.py`
  -> `[ok]` A/B/C/D/L, exit 0.
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_exact_boundary.py --mutate`
  -> `OK: mutation checks caught (A,B,C,D,L)`, exit 1.
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_exact_boundary_audit.py`
  -> `[ok] AUDIT: all blocks passed`, exit 0.
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_exact_boundary_audit.py --mutate`
  -> `OK: audit mutation checks caught (...)`, exit 1.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity
  checks passed`.

## 5. Failed approaches / residual risks

- The audit is a finite numerical instantiation; it does not prove the
  analytical boundary for all `L` or all `h` beyond the documented formulas.
- The cited notes `bal-pairmeter-combined-certified-subclass-506.md`,
  `bal-pairmeter-aa-exact-boundary-506.md`, and
  `bal-pairmeter-combined-placement-506.md` are referenced as merged packets
  and are not present in this worktree; their claims are taken as imported
  premises (Lemma PM/CMB, BAL-AC, Lemma PI) per the audited note's source
  list. This audit does not independently re-derive those imported lemmas.
- No M2 closure claim is made; milestone 2 remains open.

**Epistemic class.** Proved algebraic equivalence (boundary formula) plus
finite numerical instantiation at the displayed scales; audit verdict PASS
with no repairs.
