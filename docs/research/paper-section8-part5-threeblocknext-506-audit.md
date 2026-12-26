# Audit: paper Section 8 part 5 three-block-next O3 narrowing reference (#506, M4)

Status: independent audit note (no merge). 2026-12-26, audited against
`origin/research/506-s51-papersec8part5-20261226` at
`1cbf7ebbc38cbe06990cbc6f0d5adfc52c4bf036`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
does not change the goal, does not consider other noise rates, and does not
claim general lower bounds or milestone completion.

## Audited artifact

- `docs/research/paper-section8-part5-threeblocknext-506.md`
- `paper/sections/08-algorithmic-complexity.tex`
- `paper/sections/b-epistemic-ledger.tex`
- `scripts/verify_506_paper_section8_part5.py`

Related context read (as requested): `HANDOVER.md` (absent in this
worktree/base and absent from the target branch), `docs/research/joint-input-linear-goal-506.md`,
target diff at `1cbf7ebb`, merged three-block-next notes on
`origin/optimal-noisy` (`docs/research/three-block-next-506.md`,
`docs/research/three-block-next-506-repair-audit.md`), and referenced
`docs/research/list-completeness-map-506.md`,
`docs/research/paper-section8-noisy-draft-506.md`.

## Verdict

**PASS.**

The paper/ledger reference is small, factual, and merge-clean. It references the
merged PASS-audited three-block-next note with exact labels, keeps the
epsilon=1/20 scope lock intact, and makes no closure/lower-bound/milestone
claim.

## Checks performed

| Check | Result |
|---|---|
| Target branch / commit | `origin/research/506-s51-papersec8part5-20261226` at `1cbf7ebb` (`research: reference three-block-next O3 narrowing in Section 8 (#506)`); confirmed. |
| Base / merge-clean | Merge-base with `origin/optimal-noisy` is `c134a5a5` (target parent); `origin/optimal-noisy` tip is `a80b2dad` but the 4 changed files are untouched on optimal-noisy since merge-base (`git diff --name-only c134a5a5..origin/optimal-noisy -- <4 files>` empty); `git merge-tree` shows no `changed in both`. Merge-clean. |
| Delta scope | Exactly 4 files: the paper-section8-part5 note, Section 8 paragraph, epistemic-ledger row, and part5 verifier. No unrelated files. |
| References factual / merged | All referenced artifacts exist on `origin/optimal-noisy` and on target: `docs/research/three-block-next-506.md`, `docs/research/three-block-next-506-repair-audit.md`, `docs/research/list-completeness-map-506.md`, `docs/research/paper-section8-noisy-draft-506.md`, `docs/research/joint-input-linear-goal-506.md`, `docs/research/verify_506_three_block_next.py` (checked via `git cat-file -e`). |
| Exact labels match merged note | Paper/ledger/note match merged `three-block-next-506.md`: Lemma 3 (3-block inherited-row count `C(N+2,2)=Theta(L^2)` new placements per vertex/head), Proposition 3C (`Full_3(H)` XREP-2 relay-accounting affordability obstruction, far above 2-block `Full(H)` regime), Lemma 4 (affordable `O(L)` doubly-anchored 3-block subfamily), Lemma 5 (obstruction of that doubly-anchored subfamily on O3-type windows whose extreme variant columns avoid the fixed end anchors; O3 checked exhaustively over all splits and positions). Consistent with PASS-audited repair audit `three-block-next-506-repair-audit.md`. |
| No closure / no lower bound / no milestone claim | Intact. Note states "No theorem claim is added. Milestones 2, 3 and 4 remain open" and "No new theorem, no closure claim, no change to `U_a`/`U_b`, and no scope change"; section states "merged $\varepsilon=1/20$ research note..." and "makes no milestone-2 closure, no lower-bound claim, and no change to $\mathcal U_a$ or $\mathcal U_b$"; ledger states "partial; audited PASS ... no milestone-2 closure and no lower-bound claim". |
| Scope lock | Intact. Exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N^*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8` for sufficiently large sample sizes; worst-case word-RAM `O(nL)`. No other noise rates, no fixed-L extension, no known-length-only algorithm, no heterogeneous read lengths, no practical/benchmark claim, no exact-leading-constant claim, no general lower bound, no completion claim. |
| U_a / U_b unchanged | Confirmed by diff: only an appended paragraph in Section 8 support-notes subsection and one appended ledger row; no edits to `U_a`/`U_b` definitions/usages. |
| Verifiers (target worktree) | `python3 scripts/verify_506_paper_section8.py` -> OK; `python3 scripts/verify_506_paper_section8_part2.py` -> OK; `python3 scripts/verify_506_paper_section8_part3.py` -> OK; `python3 scripts/verify_506_paper_section8_part4.py` -> OK; `python3 scripts/verify_506_paper_section8_part5.py` -> OK; `python3 -I docs/research/verify_506_three_block_next.py` -> OK (`[A] OK: 19 exact gap cases (r=2,3)`, `[B] OK: Full first=8000 Full3 first=32768000 two_new=961 three_new=462241 ratio=481.00`, `[C] OK: checked=675583 all_missed=True structural_end_miss_splits=703 cP3=1 cF=1`, `[L] OK: links ok`); `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| New axioms/sorry/admit | None (diff is docs/tex/python only; no Lean changes). |
| HANDOVER.md | Not present in base or target branch; audit proceeded from named target and related notes (same as prior audits). |

## Scope-lock confirmation

- Exactly `epsilon = 1/20` only: yes.
- Primitive circular singleton own-length L-spectrum fibre truths, unknown `h>=L>=2`: yes.
- Branching allowed; `n` iid uniform-start oriented reads of common length `L`: yes.
- Estimator gets neither `h` nor `B`: yes.
- Target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, sufficiently large sample sizes: yes.
- Worst-case word-RAM `O(nL)`: stated as scope context only.
- No other noise rates / fixed-L extension / known-length-only / heterogeneous lengths / practical-benchmark / exact-leading-constant / general-lower-bound / completion claim: yes.
- No closure / no milestone completion claim: explicit.

## Evidence

- Target commit: `1cbf7ebbc38cbe06990cbc6f0d5adfc52c4bf036` on `origin/research/506-s51-papersec8part5-20261226`.
- Commands run on a temp detached worktree of `1cbf7ebb` (cleaned up after):
  - `python3 scripts/verify_506_paper_section8.py` -> OK
  - `python3 scripts/verify_506_paper_section8_part2.py` -> OK
  - `python3 scripts/verify_506_paper_section8_part3.py` -> OK
  - `python3 scripts/verify_506_paper_section8_part4.py` -> OK
  - `python3 scripts/verify_506_paper_section8_part5.py` -> OK
  - `python3 -I docs/research/verify_506_three_block_next.py` -> OK
  - `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
- Merge/reference checks:
  - `git merge-base origin/optimal-noisy origin/research/506-s51-papersec8part5-20261226` = `c134a5a5`
  - `git diff --name-only c134a5a5..origin/optimal-noisy -- <4 target files>` = empty
  - `git merge-tree <base> origin/optimal-noisy origin/research/506-s51-papersec8part5-20261226` contains no `changed in both`
  - `git cat-file -e` confirms all referenced note/verifier paths on `origin/optimal-noisy` and target.

## Ledger

- Question: Independent audit of paper Section 8 part 5 branch
  `origin/research/506-s51-papersec8part5-20261226` at `1cbf7ebb` (#506 M4):
  are references factual/merged, is there no closure claim, is epsilon=1/20
  scope lock intact, do relevant verifiers pass, and is the branch merge-clean
  vs `origin/optimal-noisy`?
- Result: PASS. References are factual and present on `origin/optimal-noisy`;
  exact Lemma 3 / Proposition 3C / Lemma 4 / Lemma 5 labels match the merged
  PASS-audited three-block-next note; no closure/lower-bound/milestone claim and
  no `U_a`/`U_b` change; scope lock intact; all relevant section 8 verifiers,
  the referenced three-block-next verifier, and `check-research-docs.py` pass;
  merge-clean (4-file delta, no conflicts against current `origin/optimal-noisy`).
- Epistemic class: audit judgement over a [judgement] paper/ledger reference to
  an imported [proved + numerical] merged research note; no new mathematical
  claim proved here.
- Assumptions: #506 M2 scope lock as above; audit relies on the merged
  three-block-next note and its PASS repair audit as the referenced upstream
  artifacts, and does not re-audit their mathematical substance beyond label/
  verifier consistency checks.
- Evidence: commands/results listed above.
- Failed approaches: none (audit packet).
- Recommended next packet: this reference is suitable for independent review
  toward integration over `origin/optimal-noisy`. Substantive next research
  remains the three-block-next recommendation: a data-chosen `O(L)` 3-block
  placement rule for O3-type candidate heads/windows with a proved
  fixed-family/sample-union event, or a proof/obstruction that no
  `O(L)`-candidate 3-block family is complete for all O3-type truths in
  `C_506(L)`.
- Branch and commit: `research/506-s51-papersec8part5audit-20261226` (this commit) (audit note only; no merge; target branch unchanged).
