# Independent audit: `bl-proof-hygiene-506.md` and verifier (M2 #506, exactly `epsilon = 1/20`)

**Audit branch:** `research/506-s51-blas-proof-hygiene2-audit-20261229` (based on the target branch, itself based on `origin/optimal-noisy`)  
**Target audited:** `origin/research/506-s51-blas-proof-hygiene2-20261229` at `b2bb2ddfb8dac60c3d2283ec2a149b3928fac412`  
**Target parent / base:** `93cbd0d692d9487fcc2791de6fae4d8a59a29bbd` (= current `origin/optimal-noisy`)  
**Date:** 2026-12-29  
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): issue #506 milestone 2 only; exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. No other noise rates, no general lower bound, no milestone-closure claim.

---

## Verdict

**PASS with repairs R-BLH-1..R-BLH-4.** The target adds only the two claimed files, does not overwrite existing notes, uses only `epsilon = 1/20`, and makes no closure claim. The numerical inequalities inherited from the merged sources are true and the source claims check out. However, the target note mislabels the session-44/45/46 constants as **map rows 44/45/46** (those map rows are different branches/constants in `const-rows-44-46-506.md`), calls the algorithmic budget coefficients `c_q` instead of `C_alg`, gives a table of looser/oddly rounded per-`Q` ceilings, and the verifier does not report the promised check count and overstates its sampled large-`L` checks as an analytic tail. All are labelling/reporting repairs, applied below on the audit branch; no mathematical theorem or source constant was changed.

---

## Checklist

| # | Check | Result | Evidence |
|---:|---|---|---|
| 1 | Fetch/commit/parent integrity and branch setup | **PASS** | `git remote get-url origin` = `git@github.com:ottojung/assemblyp1.git`; fetched commit `b2bb2ddf...`; `git rev-parse FETCH_HEAD^` = `93cbd0d6...` (= current `optimal-noisy`); audit branch created from `FETCH_HEAD`. |
| 2 | Target touches only the two claimed files, no existing-note overwrite | **PASS** | `git diff --name-status 93cbd0d6..b2bb2ddf` = `A docs/research/bl-proof-hygiene-506.md`, `A docs/research/verify_506_bl_proof_hygiene.py` (only additions). |
| 3 | Target verifier execution | **PASS with repair R-BLH-4** | Target output: `OK bl-proof-hygiene: all claims verified; exit 0.` plus `passes: 8`; it does **not** print `~70037 checks` (the packet's expected count) at all. Repaired verifier prints exact assertion count `checks: 130078` (49,970 `L` cases + 19,999 `h` cases with 4+ assertions each; see below). |
| 4 | R-SEPG-4 claim `p_cmp <= 1/(1000 L)` for every `L >= 2` | **PASS** | Matches [sepgen-r4-506.md](sepgen-r4-506.md) §§2-5: vacuous `L <= 30`; exhaustive `L = 31..50000`; analytic tail `L >= 50000`; worst `p_cmp*L = 0.000266...` at `L = 35`. Source verifier `verify_506_sepgen_r4.py` rerun: `OK sepgen-r4: 150725 checks; ... worst p_cmp*L=0.000266 at L=35; analytic tail L>=50000; ...`; `--mutate` caught `4/4`. Repaired target verifier labels its 3 large-`L` points as sampled checks referring to `sepgen-r4-506.md`, not as the analytic proof. |
| 5 | Map rows 44/45/46 constants correct and honestly labelled | **FAIL on target; repaired R-BLH-1** | Per [const-rows-44-46-506.md](const-rows-44-46-506.md) and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.1: map row 44 = `XREP-RMs` and row 45 = `XREP-RMm` (from `medium-and-dominant-runs-506.md`), each `c_q = 6 x 10^10`; map row 46 = `FMARK` (from `full-length-marker-proposer-506.md`), `c_q = 1.25 x 10^12`. The target instead headed map row 44 as separated-length certificate, row 45 as bounded-ambiguity certificate, row 46 as gap-elimination markers. Those three are session-44/45/46 source notes = **map rows 17, 18-23, 24** per [row-constants-506.md](row-constants-506.md), not map rows 44-46. Repaired note adds a row-number disambiguation section and the actual map-row 44/45/46 constants. |
| 6 | Session-row constants and `c_q`/`C_alg` distinction | **FAIL on target; repaired R-BLH-2** | Sources: [row-constants-506.md](row-constants-506.md) §§2-4; `verify_506_row_constants.py` rerun `OK: 768168 checks passed`. Separated: `C_alg = 873814` (budget coefficient), `c_q <= 873814/c_B < 4.586 x 10^10` (exact `4.585931...e10`); target called `c_q = 873814` and gave `< 4.590e10`. Bounded-ambiguity: `C_Q(Q)=2^28(Q+1)^2`, certification budget `2*(C_Q+1/8)*(5/3)*L^3*u`; target values `1.881/4.230/...` were true but looser and not source ceilings; repaired to `1.879, 4.227, 7.514, 1.174, 1.691, 2.302` (`e14`/`e15`), all strict ceilings verified. Gap markers: `C_alg = 225869826`, `c_q <= 225869826/c_B < 1.186 x 10^13` (exact `1.185405...e13`); target called `c_q = 225869826` and gave `< 1.187e13`. Repaired note also states `L >= 2`, `u >= 3`, `Q in 1..6`, and carries the source's `[judgement, cited]` caveat on the bounded-ambiguity generator-guard domination. |
| 7 | Row 29 explicit constant | **PASS with clarification R-BLH-3** | Formula `C_Q(Q) = 160000*(8 Q^2 16^Q + 2)` matches [monotone-lap-cq-506.md](monotone-lap-cq-506.md) R-MLC-1 exactly (`Q=1` gives `20,800,000`; source's `Q=4` decimal line is a source-side display typo, not copied here). Repaired note marks it as source-side explicit only, notes list-completeness map v2 still has "absolute"/"sufficiently large" wording per [km-hygiene-row29-506.md](km-hygiene-row29-506.md), and distinguishes it from the bounded-ambiguity `C_Q`. |
| 8 | `K_M <= 20 h^4` and quantification labels | **PASS with repairs R-BLH-3/R-BLH-4** | Matches [km-quantified-506.md](km-quantified-506.md): `K_M^{res}(h) <= 20*h^4` for all `h >= 2`; word-RAM `20*C_word(c0)*h^4`; finite `h=2..20000` check with max `T/h^4 = 11.875` at `h=2`; `h >= 20000` branch uses imported Rosser-Schoenfeld envelope (`P(h)/h <= 15`, total `<= 16h^4`). Source `verify_506_km_quantified.py` rerun: `OK: K_M quantified (... max T/h^4=11.875000 at h=2 ...)`. Target note's vague `max T/h^4 < threshold` repaired to exact value and imported-envelope label. |
| 9 | B-independence, word-RAM target, scope lock, no-closure labels | **PASS** | Note states estimator gets neither `h` nor `B`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output; `n` iid uniform-start oriented reads of common length `L`; no other noise rates; explicit no milestone closure; no leaf label changed. Repairs preserve all of these. |
| 10 | Source verifiers rerun and docs integrity | **PASS** | `python3 -I docs/research/verify_506_sepgen_r4.py` (`OK ... 150725 checks`; `--mutate` `4/4 caught`); `verify_506_row_constants.py` (`OK: 768168 checks passed`); `verify_506_km_quantified.py` (`OK: K_M quantified ...`); `verify_506_monotone_lap_cq.py` (`OK`); `verify_506_const_rows_44_46.py` (`OK: ... 5 blocks: A-E`); repaired `verify_506_bl_proof_hygiene.py` (`OK bl-proof-hygiene: all claims verified; checks: 130078; exit 0.`); `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`). |

---

## Repairs applied (audit branch)

| ID | Location | Repair |
|---|---|---|
| **R-BLH-1** | `bl-proof-hygiene-506.md`; `verify_506_bl_proof_hygiene.py` | Added explicit row-number disambiguation: map rows 44/45/46 are `XREP-RMs`/`XREP-RMm` (`c_q = 6 x 10^10`) and `FMARK` (`c_q = 1.25 x 10^12`) per `const-rows-44-46-506.md`; the three existing blocks are session-44/45/46 constants = map rows 17 (retired), 18-23 (row 18 retired, 19-23 kept), 24. Relabelled section headings accordingly and added verifier checks for the actual map-row 44/45/46 constants. |
| **R-BLH-2** | `bl-proof-hygiene-506.md`; `verify_506_bl_proof_hygiene.py` | Corrected `c_q` vs `C_alg`: separated budget constant `C_alg^{sep} = 873814`, `c_q^{sep} <= 873814/c_B < 4.586 x 10^10`; gap-marker `C_alg^{gap} = 225869826`, `c_q^{gap} <= 225869826/c_B < 1.186 x 10^13`; bounded-ambiguity budget `2*(C_Q+1/8)*(5/3)*L^3*u` and per-`Q` ceilings aligned to source-consistent strict ceilings (1.879, 4.227, 7.514, 1.174, 1.691, 2.302 × `e14`/`e15`); added `L >= 2`, `u >= 3`, `1 <= Q <= 6` and generator-guard `[judgement, cited]` caveat. |
| **R-BLH-3** | `bl-proof-hygiene-506.md` | Row 29: marked source-side explicit only and noted stale map v2 wording (`km-hygiene-row29-506.md`); distinguished row-29 `C_Q` from bounded-ambiguity `C_Q`. `K_M`: replaced vague `max T/h^4 < threshold` by exact `11.875` at `h=2`; stated residue vs word normalization and labelled the `h >= 20000` branch as imported Rosser-Schoenfeld envelope evidence. Added source links. |
| **R-BLH-4** | `verify_506_bl_proof_hygiene.py`; `bl-proof-hygiene-506.md` | Added `CHECKS` counter and exact check-count output (target printed only `passes: 8`, not the packet's expected `~70037 checks`; repaired output reports `checks: 130078`). Replaced misleading "analytic tail" claim in verifier docstring/print for the 3 sampled large-`L` points with explicit reference to the `sepgen-r4-506.md` analytic tail. Added source-consistency checks (map-row constants, tight ceilings, row-29 formula, max K_M ratio pinned to `11.875` at `h=2`). |

No two-sided ambiguity remains: after repair the note's blocks are labelled by their true map rows, actual map rows 44/45/46 constants are present, and every `c_q` is a raw-completeness constant obtained by dividing the algorithmic budget coefficient by `c_B`.

---

## Check-count note

The packet expected `~70037 checks`. On the target commit `verify_506_bl_proof_hygiene.py` printed only:

```text
OK bl-proof-hygiene: all claims verified; exit 0.
  passes: 8
```

It had no assertion counter despite looping over `L=31..50000` (49,970 cases), vacuous `L=2..30` (29 cases), and `h=2..20000` (19,999 cases). The repaired verifier counts every `require` assertion (multiple per `L`/`h` case) and reports `checks: 130078`; the underlying loop-case count is about 70k (`~49970 + 29 + 3 + 19999 + 4 + constant checks`), consistent with the packet's approximate figure. Non-vacuousness remains: every inequality is asserted per case (`require` raises on failure; failures exit 1).

---

## Ledger

- **Question.** Independent audit of target branch `research/506-s51-blas-proof-hygiene2-20261229` at `b2bb2ddfb8dac60c3d2283ec2a149b3928fac412` (two added docs on `optimal-noisy`): does its proof-hygiene synthesis state, label and verify correctly the R-SEPG-4 per-comparison bound, the session-44/45/46 and map-row 44/45/46 constants, row 29 `C_Q`, and `K_M <= 20 h^4`, under the #506 M2 scope lock without closure claims?
- **Result.** **PASS with repairs R-BLH-1..R-BLH-4.** All mathematical claims match the merged audited sources (with corrected row labelling and `c_q`/`C_alg` distinction), the branch does not overwrite existing notes, source verifiers pass, and the repaired target verifier passes (`checks: 130078`) with docs integrity passing. Target commit was left in history; repairs are applied on the audit branch copies of the target files.
- **Epistemic class.** Audit judgment + executed arithmetic/source cross-checks (finite verifiers and reruns of cited source verifiers); not Lean-checked, not a new mathematical proof, no milestone closure.
- **Assumptions.** Scope lock (exactly `epsilon = 1/20`, `h >= L >= 2`, `B >= L`, `0 < delta <= 1/8`, `O(nL)` word-RAM); the cited merged notes at their audited scopes; `X5(2)` lower bound constant `c_B = ln 2/(684 v5)`; imported Rosser-Schoenfeld envelope for the `K_M` asymptotic branch as in `km-quantified-506.md`; arithmetic performed in Python standard library (float/Decimal as in source verifiers).
- **Evidence.** Git: `git diff --name-status 93cbd0d6..b2bb2ddf` (two additions); `git rev-parse FETCH_HEAD` = `b2bb2ddf...`, parent `93cbd0d6...`. Commands/outputs: target verifier before repair (`OK bl-proof-hygiene...`, `passes: 8`); repaired verifier (`OK bl-proof-hygiene: all claims verified; checks: 130078; exit 0.`); `verify_506_sepgen_r4.py` (`150725 checks`, `--mutate` `4/4`), `verify_506_row_constants.py` (`768168 checks`), `verify_506_km_quantified.py` (`OK`), `verify_506_monotone_lap_cq.py` (`OK`), `verify_506_const_rows_44_46.py` (`OK`), `scripts/check-research-docs.py` (`passed`).
- **Failed approaches.** Trusting the target's `Row 44/45/46` headings without checking map v2 row numbers; accepting `c_q = 873814`/`225869826` without separating `C_alg` from `c_q = C_alg/c_B`; treating the target verifier output as a check count when it printed only `passes: 8`; treating its three sampled large-`L` points as the analytic tail proof (that proof is in `sepgen-r4-506.md`).
- **Recommended next packet.** Review/apply R-BLH-1..R-BLH-4 on the target branch (or merge this audit branch), then optionally propagate the corrected map-row/session-row labels and actual rows 44/45/46 constants into map-v2 hygiene edits; no new mathematical packet is needed for this hygiene fix.
- **Branch / commit.** `research/506-s51-blas-proof-hygiene2-audit-20261229` / (this audit commit; signed on push; verify with `git ls-remote origin refs/heads/research/506-s51-blas-proof-hygiene2-audit-20261229`).
