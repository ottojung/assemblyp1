# Audit: paper Section 8 part 4 M2 support refs (#506 M4)

**Verdict: PASS.**

**Audited target.** `origin/research/506-s51-papersec8part4-20261226` at
`8382f236617e495bbc0c2887169938098a5525a5` ("research: add paper Section 8
part 4 M2 support refs (#506)"), signed by Otto Jung (`08AF2726...D7B1BA2B`,
good signature) with co-author
`OpenCode Iceman Free <opencode-iceman-free@antonina.local>`.

**Audit base / merge-cleanliness.** Target is a fast-forward child of
`origin/optimal-noisy` (`7e79ee4f4cf6416077e2e722b8aa84bdb057524f`):
`git merge-base --is-ancestor origin/optimal-noisy 8382f236` is true. Delta
is 4 files, 235 insertions, no deletions:
`docs/research/paper-section8-noisy-part4-506.md`,
`paper/sections/08-algorithmic-complexity.tex`,
`paper/sections/b-epistemic-ledger.tex`,
`scripts/verify_506_paper_section8_part4.py`. No conflict with current
`origin/optimal-noisy`.

**Scope lock (unchanged).** `epsilon = 1/20` only; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates, no general
lower bound, no milestone-2/3/4 completion claim. The note and paper
subsection both state this lock.

## Checks performed

- Read HANDOVER.md context (not present in worktree; HANDOVER context taken
  from packet + controlling plan) and
  `docs/research/joint-input-linear-goal-506.md` (scope lock).
- Read target commit diff and all four changed files.
- Cross-checked cited merged/audited artifacts on `origin/optimal-noisy`:
  - `docs/research/bal-two-meters-506.md` and
    `docs/research/bal-two-meters-506-integrate.md` (audit PASS with repairs
    R-BT-1/R-BT-2 recorded; source commits `d91357c8`/`fb3d52a1`/`bc0dcfd5`).
  - `docs/research/verify_506_bal_two_meters.py` present.
  - `AssemblyP1/leanm3lemma-pc-506.lean` present; namespace
    `AssemblyP1.leanm3lemmaPC506`; declaration names claimed by paper/note
    found in file (`positions_N`, `positions_c`, `aClosed_eq_aBrute`,
    `count_formula`, `necessity_no_gap`, `end_patterns`, `start_patterns`).
    Merge-prep note `docs/research/leanm3lemma-pc-506-merge-prep.md` records
    clean compile / axiom print for these declarations.
  - `AssemblyP1/LeanM3UnitEuler506.lean` present; declaration
    `lemma_UNIT_euler_circuit_half` found. Merge-prep
    `docs/research/leanm3unit-euler-506-merge-prep.md` present.
- Verified verifiers/checks on target-branch content:
  - `python3 scripts/verify_506_paper_section8.py` -> PASS.
  - `python3 scripts/verify_506_paper_section8_part2.py` -> PASS.
  - `python3 scripts/verify_506_paper_section8_part3.py` -> PASS.
  - `python3 scripts/verify_506_paper_section8_part4.py` -> PASS.
  - `python3 docs/research/verify_506_bal_two_meters.py` -> `OK: 347 checks passed (blocks A B C H L)`.
  - `python3 scripts/check-research-docs.py` -> PASS.

## Claim audit

- **Only merged/audited content referenced.** The paper subsection and note
  cite BAL/TWO synthesis note+verifier and the two Lean modules/merge-prep
  artifacts that exist on `origin/optimal-noisy`. No unmerged source-branch
  claim is presented as merged result.
- **No closure claim.** Paper states "do not close milestones~2--4", "proves
  no XREP-RM closure", "BAL remains obstructed at the current $c_B h^4/L$
  budget", "TWO remains in $R_{\mathrm{meter}}$ (obstructions
  O-TWO-LCM/O-TWO-BAL)", and residual cases in $R_{\mathrm{struct}}$ and
  $R_{\mathrm{meter}}$ remain open. Note/ledger repeat the no-closure and
  no-milestone-completion caveats. This matches the cited BAL/TWO synthesis
  and merge-prep records.
- **No new theorem claims.** The subsection is a documentation/reference
  extension. Lean claims are limited to "kernel-checked ... support modules"
  / "kernel for the stated module declarations only"; no algorithm, noisy-read
  model, sample-complexity bound, `O(nL)` runtime claim, or full Lemma UNIT /
  milestone 2/3 closure is claimed.
- **Epsilon=1/20 scope lock intact.** Explicit in note and paper.
- **LaTeX/ledger consistency.** Subsection label
  `subsec:noisy-m2-support-notes` is consistent; ledger rows
  `bal-two-meters-synthesis` (partial) and `lean-m3-support-modules` (kernel
  for stated declarations only) match the subsection's artifacts and caveats.
  No epistemic-status promotion.

## Issues / repairs

None required.

## Ledger

**Question.** Is
`origin/research/506-s51-papersec8part4-20261226` (`8382f236`) an honest,
scope-locked, merge-clean paper/ledger extension referencing only
merged/audited BAL/TWO and Lemma PC/UNIT-Euler support content for #506 M4?

**Result.** PASS. The branch is merge-clean on `origin/optimal-noisy`, all
named verifiers/checks pass, cited artifacts/declaration labels exist, and
the paper/note/ledger claims are limited to merged/audited support content
with explicit no-closure/no-milestone-completion caveats at `epsilon=1/20`.

**Epistemic class.** [operational/audit]: command outputs and artifact/label
cross-checks recorded here. No new mathematical claim.

**Assumptions.** Scope lock in
`docs/research/joint-input-linear-goal-506.md`; audit is against
`origin/optimal-noisy` at `7e79ee4f` and target `8382f236`; Lean kernel/axiom
status is taken from cited merge-prep notes (not rebuilt here).

**Evidence.** This note; `git merge-base`/diff; target commit signature;
`python3 scripts/verify_506_paper_section8.py`,
`python3 scripts/verify_506_paper_section8_part2.py`,
`python3 scripts/verify_506_paper_section8_part3.py`,
`python3 scripts/verify_506_paper_section8_part4.py`,
`python3 docs/research/verify_506_bal_two_meters.py`,
`python3 scripts/check-research-docs.py` (all PASS as recorded above).

**Failed approaches.** None.

**Recommended next packet.** Integrate `8382f236` into `origin/optimal-noisy`
after owner/orchestrator review if desired; continue M2 residual work
(BAL budget-feasible statistic, TWO `D_v`/`Nbad` certification, R-2M-1 5%
instantiation, remaining (R5)/(R6+)/`h==L`/high-period gaps) and M3 Lean
assembly. No closure claim.

**Branch and commit.** `research/506-s51-papersec8part4audit-20261226` (this
audit commit), based on audited target `8382f236`.
