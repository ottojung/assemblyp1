# Audit: `B = L` balanced residual status map (exactly `epsilon = 1/20`)

Status: **independent audit note (research-doc check; verifier rerun + case-table
cross-check against cited merged notes). Not Lean-checked. No milestone 2 closure
claim.** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-residual-map-audit-20261229` (based on
`origin/research/506-s51-bl-balanced-residual-map-20261229` @ `f9075e39`).
Target packet: `origin/research/506-s51-bl-balanced-residual-map-20261229` @
`f9075e39d0d534fc9a10079da77fae2f145e681f`
(`bl-balanced-residual-map-506.md`,
`verify_506_bl_balanced_residual_map.py`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Task note: the audit request named commit
`f9075e39b1a3e71fb992762456f1b1e9647bb043`; the fetched branch tip / target is
`f9075e39d0d534fc9a10079da77fae2f145e681f` (same 8-char prefix, different full
hash). Audit is performed on the actual branch tip shown by
`git ls-remote origin refs/heads/research/506-s51-bl-balanced-residual-map-20261229`.

## Verdict

**PASS with repairs (R-BLRM-1).** The map is a conservative status summary: it
keeps source facts, finite checks, and open items distinct; it makes no closure
claim; it leaves open-set labels unchanged; and it stays within the
`epsilon=1/20` `B=L` balanced scope. The verifier is non-vacuous and
mutation-sensitive (`OK: 108689 checks passed`; `--mutate` exits 1). The case
table matches the cited merged notes on the checked points (E1-E7, CE2, FP, D2,
D2-obs), with one disclosed precision difference (FP thresholds sharper than the
coarser source-note statement, explicitly noted in the map). One factual repair
is required: the note claimed mutation output `MUTATION FAIL`, but the script
reports `FAIL: ...` and exits 1.

## Checklist

1. **Verifier rerun / mutation?** **PASS.**
   - `python3 -I docs/research/verify_506_bl_balanced_residual_map.py`
     prints `OK: 108689 checks passed (5 blocks: A B C D E)`; exit 0.
   - `python3 -I docs/research/verify_506_bl_balanced_residual_map.py --mutate`
     prints `FAIL: 1 failures / 108689 checks` with `A sum e_rho L=4`; exit 1.
   - The mutation is deterministic (flips check 37) and is detected. The script
     is stdlib-only and uses the note's own formulas/values.

2. **`python3 scripts/check-research-docs.py` passes?** **PASS.**
   `research documentation integrity checks passed` (after adding this audit
   note and applying R-BLRM-1).

3. **Case table against cited merged notes?** **PASS.**
   - **E1-E7 (balanced residual):** match [bl-balanced-residual-506.md](bl-balanced-residual-506.md).
     E1 imported same-length near-twin exclusion (Cor. 1); E2 imported cheap/SEP*
     closure; E3 imported log-close necessary condition (`e1<d_log`, `e2<d2_log`,
     `O(log L)` near-periodic); E4 direct C-e2 contrapositive (`e2>=d2_log =>
     beta <= f+0.115 < 0.40`); E5 arithmetic trigger false for `L>=8` (`Q=L^2/4`,
     small-Q trigger unavailable); E6 orbit/Lipschitz/deficit necessary only; E7
     finite sanity ranges (`L=4` exhaustive all balanced-word pairs; `L=8`
     exhaustive 2520 balanced words against 40 reps + 5000 random pairs; `L=12`
     sampled 4000; `L=20` sampled 2000) with no non-SEP* witness.
   - **CE2-P1/P2/scan/O:** match [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md).
     CE2-P1 is the same sufficiency implication as E4. CE2-P2 witnesses match
     exactly (`L=4` `ACGT/ATGC` profile `[2,2,4,4]`, `e2=2 < d2_log(4)=2.5988`,
     beta `0.1756377`; `L=8` `AACGTTCG/ACGATCGT` profile
     `[2,2,6,6,8,8,8,8]`, `e2=2 < d2_log(8)=3.2739`, beta `0.1636894`).
     CE2-scan matches (`L=4` 3 canonical failing pairs, max beta 0.1756377;
     `L=8` 510/48516, max beta 0.1692583; `L=12` sampled 19900, no `beta>0.40`
     and no C-e2-premise failure at integer threshold). CE2-O matches the
     orbit-sum/Lipschitz+polarization non-forcing obstruction.
   - **FP:** matches [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
     on the sandwich, `e1>=2` balanced-composition consequence, no feasible
     forced non-SEP* profile, and the remaining small-candidate structure. The
     map gives mechanically checked thresholds `(2,3)` from `L>=60`, `(3,3)`
     from `L>=72`, `(2,4)` at `L>=196`, while the source states coarser
     `L>=80`/`L>=200` boundaries; the map discloses this ("Thresholds are the
     full-profile upper-bound cutoffs as checked mechanically; the source note
     states the coarser `L>=80`/`L>=200` boundaries."). Verifier confirms the
     sharper thresholds. This is an explicit, conservative disclosure, not a
     contradiction.
   - **D2:** matches [bl-balanced-d2-orbit-506.md](bl-balanced-d2-orbit-506.md).
     `D>=2` first real case, `R_full(2,e1)` closed form (`(q-1)^2` if `L-e1`
     odd, else `q(q-1)`), `B2(L,1)=4` giving `e2>=3` at `e1=1`, and
     `B2(L,e1)-e1<=4-L/2<=0` for `e1>=2` on balanced `L>=8` (vacuous) are all
     consistent.
   - **D2-obs:** matches [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md).
     Witness `S=ACGATCGT, g=AACGTTCG`, `L=8`, profile `[2,2,6,6,8,8,8,8]`,
     `D=4`, `beta=0.1636894`, exactly two alignments at distance 2, `m=2` corner
     vacuous. Checked ranges in source are `L=8` exhaustive; `L=12,16` sampled;
     `L=20` sampled; the map row states `L=8` exhaustive; `L=12,16` sampled
     (omits `L=20` sampled). This is a harmless omission (map is weaker than
     source) and is not a closure claim; no repair required.
   - **Imported boundary claims:** E1-E3/E6 references to bl-contest-residual,
     tournament-bl-logsep, bl-logclose-profile/orbit/orbitnext, and
     near-twin-narrow are presented as imported and are consistent with the cited
     notes' stated roles. The map does not upgrade them to new proofs.

4. **Numeric thresholds?** **PASS.**
   `f=(sqrt(57)+1)/30`, `ln(1/f)>=1.255`, `f+0.115<0.40`, `d_log`, `d2_log`,
   `tau_*`, balanced `Q=L^2/4`, `sum e_rho=3L^2/4`, and D2 closed-form/B2 values
   are reproduced by the verifier (block A/B/C/D) and match the cited source
   notes.

5. **Open-set label claims (should be none)?** **PASS.**
   The note states "No open-set labels change" and explicitly keeps
   `U_BL(n,delta;k,C)`, `U(a)`, and `U(b)(n,delta)` as defined in the cited
   contest/list-completeness notes. No leaf label is changed. The "O1/O2/O3" and
   "O-Ce2-universal" entries are open questions inside the existing balanced
   residual, not open-set label changes.

6. **Scope lock / no closure claim?** **PASS.**
   The note cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
   fixes `epsilon=1/20`, `B=L>=4`, `4|L`, balanced equal-composition, and states
   "not Lean-checked" / "No open-set labels change and milestone 2 is not claimed."
   It does not consider other noise rates, does not claim a general lower bound,
   and does not claim milestone completion.

## Repair

- **R-BLRM-1 (factual, required):** the note claimed mutation output
  `MUTATION FAIL`, but `verify_506_bl_balanced_residual_map.py --mutate` actually
  prints `FAIL: ...` and exits 1. Repaired in the audited note to describe the
  actual mutation behavior (`flips one boundary check and exits 1 (reports
  \`FAIL\`)`).

## Ledger

**Question:** Independent audit of `research/506-s51-bl-balanced-residual-map-20261229` at the fetched branch tip (task named `f9075e39b1a3e71fb992762456f1b1e9647bb043`; actual tip `f9075e39d0d534fc9a10079da77fae2f145e681f`): is the balanced residual status map accurate against cited merged notes, with correct numeric thresholds, no open-set label changes, and scope lock respected?

**Result:** PASS with repairs (R-BLRM-1). The status map accurately summarizes the cited E1-E7/CE2/FP/D2/D2-obs results, keeps proved/imported/finite-checked/open classes distinct, discloses the FP threshold precision difference versus the source's coarser statement, and makes no closure or label-change claim. Verifier `OK: 108689 checks passed`; `--mutate` exits 1. R-BLRM-1 corrected the note's mutation-output wording to match the script.

**Epistemic class:** independent audit (research-doc cross-check + verifier rerun). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition; cited merged notes on `origin/optimal-noisy` as sources of record.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_residual_map.py` (`OK: 108689 checks passed`); `python3 -I docs/research/verify_506_bl_balanced_residual_map.py --mutate` (exit 1, `FAIL: 1 failures / 108689 checks`, `A sum e_rho L=4`); `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`); manual case-table cross-check against `bl-balanced-residual-506.md`, `bl-balanced-ce2-506.md`, `bl-balanced-fullprofile-polar-506.md`, `bl-balanced-d2-orbit-506.md`, `bl-balanced-d2-obstruction-506.md`.

**Failed approaches:** none (audit packet).

**Recommended next packet:** follow the target note's conservative recommendation: prove/refute `D=4` for all balanced `(2,2)` pairs, or run a targeted non-SEP* witness search over FP-remaining candidates with orbit/deficit constraints; no closure claim.

**Branch/commit:** `research/506-s51-bl-balanced-residual-map-audit-20261229` / (this commit)
