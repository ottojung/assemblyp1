# Paper Section 8 part 4: merged M2 support refs for the noisy draft (#506, M4)

Status: research note; **paper draft extension**, not a closure claim.
Milestones 2, 3 and 4 of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are not claimed
complete by this note. Scope lock: exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other
noise rates, no general lower bound, no milestone completion claim.

## 1. What was added

- A small subsection in `paper/sections/08-algorithmic-complexity.tex`
  (`\subsection{Merged M2 support notes and Lean support modules}`,
  label `subsec:noisy-m2-support-notes`) referencing only merged/audited
  content: the BAL/TWO meters synthesis and the two Lean support modules.
- Two ledger rows in `paper/sections/b-epistemic-ledger.tex`:
  `bal-two-meters-synthesis` (partial, audited note/verifier, no XREP-RM
  closure) and `lean-m3-support-modules` (kernel for the stated module
  declarations only).

## 2. Merged/audited content referenced

BAL/TWO meters synthesis (merged/audited on `origin/optimal-noisy`):
- `docs/research/bal-two-meters-506.md` (BAL pair meter + TWO weighted
  multi-run meter synthesis; HIGH-P case; residual decomposition). Audit
  PASS with repairs R-BT-1/R-BT-2 as recorded in
  `docs/research/bal-two-meters-506-integrate.md`.
- Verifier: `docs/research/verify_506_bal_two_meters.py`.

Lemma PC Lean module (merged on `origin/optimal-noisy`):
- `AssemblyP1/leanm3lemma-pc-506.lean`, namespace
  `AssemblyP1.leanm3lemmaPC506`.
- Exact declaration labels: `positions_N`, `positions_c`,
  `aClosed_eq_aBrute`, `count_formula`, `necessity_no_gap`,
  `end_patterns`, `start_patterns`.
- Source/review: `docs/research/lemma-pc-periodic-window-counts-506.md`,
  `docs/research/leanm3lemma-pc-506-review.md`,
  `docs/research/leanm3lemma-pc-506-merge-prep.md`.

Lemma UNIT Euler half Lean module (merged on `origin/optimal-noisy`):
- `AssemblyP1/LeanM3UnitEuler506.lean`, namespace
  `AssemblyP1.LeanM3UnitEuler506`.
- Exact declaration label:
  `AssemblyP1.LeanM3UnitEuler506.lemma_UNIT_euler_circuit_half`
  (`\LeanProof{LeanM3UnitEuler506}{lemma_UNIT_euler_circuit_half}` in the
  paper).
- Source/review: `docs/research/lemma-unit-euler-506.md`,
  `docs/research/lemma-unit-euler-506-review.md`,
  `docs/research/leanm3unit-euler-506-merge-prep.md`.

## 3. What this does not claim

- No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), `h==L`, or
  high-period instances; no XREP-RM branch added.
- No claim that the BAL pair meter closes BAL at the `c_B h^4/L` budget.
- No claim that Lemma WM closes any `J>=2` case beyond stated witness
  arithmetic.
- No algorithm, noisy-read model, sample-complexity bound, `O(nL)` runtime
  claim, or full Lemma UNIT / milestone 2/3/4 completion from the cited
  Lean modules.
- No general lower bound; no other noise rate.

## 4. Evidence / commands

- `python3 scripts/verify_506_paper_section8.py`
- `python3 scripts/verify_506_paper_section8_part2.py`
- `python3 scripts/verify_506_paper_section8_part3.py`
- `python3 scripts/verify_506_paper_section8_part4.py`
- `python3 scripts/check-research-docs.py`
- Paper build not run (no LaTeX toolchain claim).

## Ledger

**Question.** Extend the paper Section 8 noisy draft with merged BAL/TWO
meters and Lemma PC/UNIT Lean module references (#506 M4), with exact
labels and no closure claim.

**Result.** Added a small subsection/ledger rows in the paper referencing
only merged/audited content: BAL/TWO meters synthesis
(`docs/research/bal-two-meters-506.md`, verifier
`docs/research/verify_506_bal_two_meters.py`) and Lean modules
`AssemblyP1.leanm3lemma-pc-506` (namespace
`AssemblyP1.leanm3lemmaPC506`, declarations `positions_N`, `positions_c`,
`aClosed_eq_aBrute`, `count_formula`, `necessity_no_gap`, `end_patterns`,
`start_patterns`) and `AssemblyP1.LeanM3UnitEuler506`
(`lemma_UNIT_euler_circuit_half`).

**Epistemic class.** [imported] for the cited merged/audited notes and
modules; [proved/kernel-checked] only for the cited Lean module
declarations as established by their merge-prep notes; [judgement] for
paper placement. No new mathematical claim and no closure claim.

**Assumptions.** Scope lock in
`docs/research/joint-input-linear-goal-506.md` (`epsilon = 1/20` only,
unknown length `h >= L >= 2`, singleton fibre, branching, length-blind,
`O(nL)`). Cited modules/notes are the merged artifacts named above.

**Evidence.** Paper subsection
`paper/sections/08-algorithmic-complexity.tex`
(`subsec:noisy-m2-support-notes`); ledger rows in
`paper/sections/b-epistemic-ledger.tex`; this note; verifier
`scripts/verify_506_paper_section8_part4.py`; verifier commands listed
above.

**Failed approaches.** None (documentation/reference extension only).

**Recommended next packet.** Continue M2 residual work (BAL budget-feasible
statistic, TWO `D_v`/`Nbad` certification, R-2M-1 5% instantiation,
remaining (R5)/(R6+)/`h==L`/high-period gaps) and continue M3 Lean
assembly; do not claim closure.

**Branch and commit.** `research/506-s51-papersec8part4-20261226` (based on
`origin/optimal-noisy`); commit recorded after verification.
