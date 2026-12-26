# Paper build verification (#506, M4)

Status: verification note. This note does **not** claim that milestone 4 (or
milestones 2/3) of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
is complete. It records an independent check that the paper builds, that
Section 8 presents the `epsilon = 1/20` result with Lean links, and that
references resolve.

## 1. Scope and inputs

- Base branch: `origin/optimal-noisy` (commit `1fe7df28`).
- Candidate changes: merged `origin/research/506-s51-papersec8-20261225`
  (paper Section 8 noisy subsection at `epsilon = 1/20`, ledger rows,
  `scripts/verify_506_paper_section8.py`).
- Files inspected: `paper/main.tex`, `paper/sections/08-algorithmic-complexity.tex`,
  `paper/sections/b-epistemic-ledger.tex`, `paper/build.sh`, `paper/Makefile`
  (absent; build driver is `paper/build.sh`), `scripts/check-research-docs.py`.
- Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
  (exactly `epsilon = 1/20` symmetric substitution; no other noise rate).

## 2. Build result

Command: `cd paper && ./build.sh` (Guix profile + latexmk pdflatex + biber).

- Exit status: success (latexmk reported all targets up to date).
- Output: `paper/main.pdf`, 124 pages, 1,116,872 bytes.
- Fatal TeX errors (`! ` at start of line): none.
- Undefined references / citations: none
  (`main.log` contains no "undefined" and no "Reference/Citation ... undefined").
- Non-fatal warnings only: 3 hyperref "Token not allowed in a PDF string"
  (Unicode in PDF metadata) and underfull/overfull hbox layout warnings.
  These do not affect correctness.
- Bibliography: `references.bib` resolved via biber without missing entries.

## 3. Section 8 epsilon = 1/20 result

`paper/sections/08-algorithmic-complexity.tex` contains the subsection

```
\subsection{Input-linear optimal reconstruction at $\varepsilon=1/20$ substitution noise}
```

with conditional theorem `thm:noisy-linear-optimal-conditional`
(M2-C guarantee: for `L>=2`, `B>=L`, `0<delta<=1/8`, primitive singleton-fibre
truths with `|S|<=B` outside `U_a cup U_b(n,delta)`; length-ordered tournament
over `F_min` (39 proposers) outputs a rotation of `S` with probability at least
`1-delta`, worst-case `O(nL)`, length-blind, constant `C >= 18*2^4140+1`).

Lean links present in the subsection (all resolve to declarations in the repo):

- `LengthOrderedRule.shortest_unbeaten_eq_truth`
- `LengthOrderedRule.equiv_of_unbeaten_minimal`
- `LengthOrderedErrorBound.good_imp_truth`
- `LengthOrderedErrorBound.error_le_sum`
- `LikelihoodRatioMarkov.lr_markov`
- `MainResults.noisy_maximum_likelihood_optimal`
- `MainResults.noisy_maximum_likelihood_optimal_randomized`
- `CleanRAMResults.clean_length_blind_linear_competitive`

## 4. Epistemic ledger

`paper/sections/b-epistemic-ledger.tex` contains two rows:

- `thm-clean-linear-baseline` (partial) for the clean input-linear baseline.
- `thm-noisy-linear-optimal-conditional` (conditional) for the noisy
  conditional theorem, with the combinatorial/Markov links plus the noisy
  ML optimality links.

Status labels are `partial` / `conditional`; no closure claim is made.

## 5. References

- Local markdown links in `docs/` checked by
  [scripts/check-research-docs.py](../../scripts/check-research-docs.py): pass.
- LaTeX cross-references and citations: no undefined entries (see Section 2).
- Lean symbol resolution: all listed symbols exist in the repository
  (verified by text search over `*.lean`).

## 6. Merge hygiene

- `origin/optimal-noisy` is an ancestor of this branch, so merging this
  branch into `origin/optimal-noisy` is a fast-forward and is merge-tree clean.
- No merge of `main` was performed.

## 7. Non-claims

- Milestones 2, 3, and 4 of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) are **not**
  claimed complete.
- `U_a`, `U_b` remain nonempty (named members: SPREAD2 at `h=L`; SHADOW,
  SAMECTX, BAL, TWO, O2, HIGH-P at `2L <= h < K`).
- No general lower bound; no equality/improvement of the noisy constant
  relative to the clean one.
- Finite computations are not promoted to proofs beyond the cited notes.

## Verifier

- [scripts/verify_506_paper_section8.py](../../scripts/verify_506_paper_section8.py)
  (section + ledger + research-docs checks): pass.
- [scripts/verify_506_paper_build.py](../../scripts/verify_506_paper_build.py)
  (adds build artifact + log checks): pass.

## Ledger

**Question.** Does the paper on `origin/optimal-noisy` (with the Section 8
noisy draft) build successfully, does Section 8 present the `epsilon = 1/20`
result with Lean links, and do all references resolve?

**Result.** PASS. `paper/main.pdf` builds (124 pages); Section 8 contains the
`epsilon = 1/20` subsection and conditional theorem with all listed Lean links;
no undefined references or citations; ledger rows present with
`partial`/`conditional` status. No milestone completion is claimed.

**Epistemic class.** Kernel-checked (Lean endpoints) + mechanically verified
(build, reference resolution) + documented draft (conditional theorem).

**Assumptions.** Guix profile installable from the pinned manifest; build run
on the same tree as the merged candidate; `origin/optimal-noisy` remains the
base; no `main` merge.

**Evidence.** `paper/main.pdf` (124 pages), `paper/main.log` (no undefined,
no fatal errors), `scripts/verify_506_paper_section8.py` output OK,
`scripts/verify_506_paper_build.py` output OK,
`scripts/check-research-docs.py` output OK.

**Failed approaches.** None in this packet; the only non-fatal items are
hyperref Unicode metadata warnings and layout hbox warnings.

**Recommended next packet.** Integrate the Section 8 draft into `origin/optimal-noisy`
via the compliant reviewed route (fast-forward available), then re-run this
verification on the integrated commit; keep milestones 2-4 open.

**Branch.** `research/506-s51-paperbuild-20261225`
**Commit.** (filled after commit)
