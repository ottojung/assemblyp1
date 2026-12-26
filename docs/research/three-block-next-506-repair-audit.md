# Audit: three-block-next-506 repair (O3-type 3-block narrowing) (#506, exactly `epsilon = 1/20`)

Status: independent audit note (no merge). 2026-12-26, audited against `origin/research/506-s51-threeblocknextrepair-20261226` at `d7f30c6dcd010d55f2fe1f4acd280cce45e80444` (`acf930fa` + `d7f30c6d`), which is a repair/recreation of the original target `1fc2e68813438bff4e668ff8b1a73740b7397f23` (`origin/research/506-s51-threeblocknext-20261226`) on top of `origin/optimal-noisy` tip `e57703ea`. Original audit: `932cd0da3c0c55c2ba4b6c42a2e3dbade04fc60a` (PASS with minor repairs). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit does not change the goal, does not consider other noise rates, and does not claim general lower bounds or milestone completion.

## Audited artifact

- `docs/research/three-block-next-506.md`
- `docs/research/verify_506_three_block_next.py`

Related context read (as requested): `HANDOVER.md` (absent in this worktree/base and absent from the target branch), `docs/research/joint-input-linear-goal-506.md`, original audit `932cd0da` (`docs/research/three-block-next-506-audit.md`), original target `1fc2e688`, and target branch commits `acf930fa` + `d7f30c6d`.

## Verdict

**PASS.**

The two minor repairs requested by `932cd0da` are addressed. The repaired content is mathematically equivalent/correct in substance, the finite witness is exhaustively verified, the note makes no closure claim, and scope lock is intact. The branch is merge-clean and content-complete over `origin/optimal-noisy`.

## Checks performed

| Check | Result |
|---|---|
| Target branch / commits | `origin/research/506-s51-threeblocknextrepair-20261226` at `d7f30c6d` (tip) over `acf930fa`; confirmed. |
| Base / merge-clean | `e57703ea` (`origin/optimal-noisy` tip) is an ancestor of `d7f30c6d`; merge-base = `e57703ea`; delta is exactly 2 files (`three-block-next-506.md`, `verify_506_three_block_next.py`). Merge-clean. |
| Content-complete / recreation | `acf930fa` recreates the original target content on top of `e57703ea` (different base than original `1fc2e688`, which was based on `7e79ee4f`): `acf930fa` note content is identical to `1fc2e688`; verifier is identical to `1fc2e688` at `d7f30c6d`. The only content delta from original target is the two repair hunks in `three-block-next-506.md`. |
| Repair 1 (Prop 3C display arithmetic) | Addressed. Replaced `4V * C(N+2,2) * 3 >= 12 H * (L-k)^2 / 2` (spurious `/2`) with `4V * C(N+2,2) * 3 = 12H * (L-k+1) * (L-k) >= 12H * (L-k)^2` and shows exact factorization `V=2H`, `C(N+2,2)=(N+2)(N+1)/2=(L-k+1)(L-k)/2`. Arithmetic checks: `4*2H*((L-k+1)(L-k)/2)*3 = 12H*(L-k+1)*(L-k)`. Correct. |
| Repair 2 (Lemma 5(1) ordering/exposition) | Addressed. States `k <= beta` (so `b2 <= k <= beta`) explicitly as hypothesis; makes ordering consequence explicit (`a_i >= a_1 >= b1` and `a_i <= a_{r+1} < lambda-b3` for all `i`, so both fixed end blocks miss every variant column); makes the single-middle-block separation argument explicit (`b2 <= beta`, distinct variant columns separated by `>= beta`, so covers at most one variant column); for $r=2$ concludes at least two of three variant columns lie outside the whole pattern. Proof paragraph updated consistently. Correct. |
| Mathematical substance | Unchanged. Lemma 3 counting/row decomposition, Proposition 3C threshold shape/algebra, Lemma 4 affordability/soundness, Lemma 5 obstruction and O3 exhaustive witness remain the same claims; only the two display/exposition issues flagged by `932cd0da` are repaired. |
| No closure claim | Intact. Note states "No closure claim." / "milestone 2 is not claimed" / "No such family is constructed here" and labels the threshold as an affordability obstruction in XREP-2 accounting sense, not a lower bound against all possible algorithms. |
| Scope lock | Intact. Exactly `epsilon = 1/20` only; primitive circular singleton own-length L-spectrum fibre truths, unknown `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8` (sufficiently large sample sizes); worst-case word-RAM `O(nL)`. No other noise rates, no fixed-L extension, no known-length-only algorithm, no heterogeneous read lengths, no practical/benchmark claim, no exact leading-constant claim, no general lower bound, no completion claim. |
| New axioms/sorry/admit | None (diff scanned). |
| Verifier | `python3 -I docs/research/verify_506_three_block_next.py` on target-branch worktree (`d7f30c6d`) -> `OK` (`[A] OK: 19 exact gap cases (r=2,3)`, `[B] OK: Full first=8000 Full3 first=32768000 two_new=961 three_new=462241 ratio=481.00`, `[C] OK: checked=675583 all_missed=True structural_end_miss_splits=703 cP3=1 cF=1`, `[L] OK: links ok`). |
| Verifier mutation | `python3 -I docs/research/verify_506_three_block_next.py --mutate` -> `MUTATE: FAIL (A,B,C,L)`. |
| Research-doc integrity | `python3 scripts/check-research-docs.py` on target-branch worktree -> `research documentation integrity checks passed`. |
| HANDOVER.md | Not present in base or target branch; audit proceeded from named target and related notes (same as original audit). |

## Mathematical spot-check (repairs)

- **Prop 3C repair:** with `V=2H`, `N=lambda-k`, `C(N+2,2)=(N+2)(N+1)/2=(L-k+1)(L-k)/2`, the per-read relay term for `<=4V` vertices/heads is `4V * C(N+2,2) * 3 = 24H * (L-k+1)(L-k)/2 = 12H*(L-k+1)*(L-k) >= 12H*(L-k)^2`. The repaired display is exact; the original `/2` on the final lower bound was a harmless-direction display error.
- **Lemma 5(1) repair:** assumes `a_1>=b1`, `a_{r+1}<lambda-b3`, `k<=beta`. By ordering of variant columns, `b1 <= a_1 <= a_i` and `a_i <= a_{r+1} < lambda-b3`, so no variant column lies in left end block `[0,b1)` or right end block `[lambda-b3,lambda)`. Middle block has length `b2 <= k <= beta`; distinct variant columns are separated by `>=beta`, so one length-`b2` interval contains at most one variant column. For $r=2$ (three variant columns) at least two are outside the union of all three blocks, hence $c(P)>=2$ by the column-miss principle ($F^{(i)}$ agrees with $F$ on $P$ when $a_i$ is outside $P$). This is the same argument as Lemma 1 / Proposition MB, applied with fixed end anchors; the repair makes the previously implicit ordering/uncoverage steps explicit.

## Scope-lock confirmation

- Exactly `epsilon = 1/20` only: yes.
- Primitive circular singleton own-length L-spectrum fibre truths, unknown `h>=L>=2`: yes.
- Branching allowed; `n` iid uniform-start oriented reads of common length `L`: yes.
- Estimator gets neither `h` nor `B`: yes.
- Target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`, sufficiently large sample sizes: yes (as stated by scope lock / note assumptions).
- Worst-case word-RAM `O(nL)`: stated as accounting context / obstruction sense.
- No other noise rates / fixed-L extension / known-length-only / heterogeneous lengths / practical-benchmark / exact-leading-constant / general-lower-bound / completion claim: yes.
- No closure / no milestone completion claim: explicit.

## Evidence

- Target note: `docs/research/three-block-next-506.md` on `origin/research/506-s51-threeblocknextrepair-20261226` (`d7f30c6d`).
- Verifier: `docs/research/verify_506_three_block_next.py` on same branch.
- Commands run (on temp detached worktree of `d7f30c6d`, cleaned up after):
  - `python3 -I docs/research/verify_506_three_block_next.py` -> `OK`.
  - `python3 -I docs/research/verify_506_three_block_next.py --mutate` -> `MUTATE: FAIL (A,B,C,L)`.
  - `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- Content/base checks:
  - `git merge-base --is-ancestor e57703ea d7f30c6d` -> yes.
  - `git diff --name-only e57703ea..d7f30c6d` -> the two files only.
  - `diff` of `1fc2e688:three-block-next-506.md` vs `acf930fa:three-block-next-506.md` -> identical.
  - `diff` of `1fc2e688:verify_506_three_block_next.py` vs `d7f30c6d:verify_506_three_block_next.py` -> identical.
  - `git diff 1fc2e688:docs/research/three-block-next-506.md d7f30c6d:docs/research/three-block-next-506.md` -> exactly the two repair hunks.

## Ledger

- Question: Independent audit-first review of the repaired `three-block-next-506` branch `origin/research/506-s51-threeblocknextrepair-20261226` (`acf930fa` + `d7f30c6d`) for #506 M2: are the two minor repairs from `932cd0da` addressed, is the content mathematically equivalent/correct, is there no closure claim, is scope lock intact, and is the recreated branch merge-clean/content-complete over `origin/optimal-noisy`?
- Result: PASS. Both requested repairs are applied (Prop 3C display arithmetic; Lemma 5(1) ordering/`k<=beta` exposition) and are mathematically correct; content is otherwise identical to the original target (verifier identical, note differs only by the two repair hunks); no closure claim; scope lock intact; no axioms/sorry/admit; merge-clean and content-complete over `origin/optimal-noisy` (`e57703ea` ancestor).
- Epistemic class: audit judgement over a [proved + numerical] research note; no new mathematical claim proved here.
- Assumptions: #506 M2 scope lock as above; audit reads the target note/verifier, the original audit, original target, and cited context notes but does not re-audit imported upstream notes beyond spot consistency checks.
- Evidence: commands/results listed above; concrete O3 exhaustive check = 703 splits x 961 positions = 675583 DA patterns, all missed a variant column and all count >=2; O3 certificate count 1; `Full` first 8000, `Full_3` first 32768000.
- Failed approaches: none (audit packet).
- Recommended next packet: the repaired note is suitable for independent review toward integration over `origin/optimal-noisy`. Substantive next research remains the note's own recommendation: a data-chosen $O(L)$ 3-block placement rule for O3-type candidate heads/windows with a proved fixed-family/sample-union event, or a proof/obstruction that no $O(L)$-candidate 3-block family is complete for all O3-type truths in $C_506(L)$.
- Branch/commit: `research/506-s51-threeblocknextrepairaudit-20261226` / (this commit) (audit note only; no merge; target branch unchanged).
