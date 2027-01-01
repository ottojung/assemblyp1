# Independent audit: O3 one-end-hit-left 3-block certificate followup3 (#506 M2)

Status: **independent audit; PASS**. No Lean. No merge. No milestone-2 closure claim. 2027-01-01, branch `audit/506-o3-three-block-cert3-20261231`, based on `origin/optimal-noisy` tip `6950bc2d8` (descendant of `3fc2ac915a`). Audited object: commit `5e18303b8ca0e2f0167492e23976cc0f1cf3efc4` (`research: O3 three-block cert followup3 (#506 M2)`) adding `docs/research/o3-three-block-cert3-506.md` and `docs/research/verify_506_o3_three_block_cert3.py`.

Scope lock (audited): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion independent verifier (own code, stdlib only): [verify_506_o3_three_block_cert3_audit.py](verify_506_o3_three_block_cert3_audit.py). It independently reconstructs Witness W1 from seed `random.Random(50661)`, re-derives `k_S`, primitivity, `c(F)`, exact diffs/gaps, the one-end-hit-left geometry, the DA exhaustive obstruction (961 positions) with independent cyclic counting, the explicit LMR certificate and admissibility inequalities, and the Lemma A arithmetic. It also statically checks scope/overclaim markers in this note and resolves relative links.

## 0. Verdict

| Check | Verdict | Note |
|---|---|---|
| 1. Scope lock (`epsilon=1/20`, M2 class, no other rates/closure) | **PASS** | Note states scope lock, cites controlling plan, says "milestone 2 is not claimed", no closure/lower-bound claim. |
| 2. Witness/constants (W1) | **PASS** | Independently reproduced: `L=1000,h=7000,k_S=39`, primitive, `c(F)=1`, diffs `[[10],[450],[700]]`, gaps `[440,250]`, split `(20,13,6)`, `d_cover=703`, `P*` count 1, `M=537<=1000`. |
| 3. Lemma D (DA fail-closed on one-end-hit-left) | **PASS** | Geometry/proof check: left end covers only `a1`; `a2,a3` missed by both fixed DA blocks; exhaustive DA over 961 positions gives count>=2 and leaves a variant uncovered. |
| 4. Lemma E (LMR certificate) | **PASS** | Explicit member covers all three variant columns; admissibility inequalities hold; `c(P*)=1`; family size `M=537<=L`; fixed-two-anchor affordable shape matches Lemma A accounting. |
| 5. Lemma A arithmetic | **PASS** | `family <= 6HL`, `family*2*2^12 <= 8192*H*L^2`, `3L+3M <= 6L` for representative cases. |
| 6. No closure/overclaim | **PASS** | Explicit non-claims: no data-selection rule, no all-O3 coverage, no band closure, no lower bound, no milestone-2 completion, no C_506 recheck beyond imported construction. |
| 7. Candidate verifier run from worktree root | **PASS** | Extracted candidate files from commit `5e18303b8` into worktree root, ran `python3 -I docs/research/verify_506_o3_three_block_cert3.py`: `[A]-[L] OK`, `OK`. `--mutate`: `MUTATE: FAIL (6/6 blocks failed as expected)`, exit 1. Candidate files then removed. |
| 8. Packaging/links on claimed base | **PASS** | Markdown-linked deps `three-block-o3-506.md`, `three-block-next-506.md`, `o3-three-block-affordable-obstruction-506.md`, `joint-input-linear-goal-506.md` resolve on `origin/optimal-noisy`. Backtick-mentioned unmerged notes are context only, not required links. |

Overall: **PASS**. No blocking mathematical, scope, constant, or packaging defect found.

## 1. What was rerun

Candidate verifier (extracted from commit `5e18303b8` into worktree root, executed, then removed):

```text
python3 -I docs/research/verify_506_o3_three_block_cert3.py
[A] OK
[B] OK
[C] OK
[D] OK
[E] OK
[L] OK
OK

python3 -I docs/research/verify_506_o3_three_block_cert3.py --mutate
[A] FAIL ...
...
MUTATE: FAIL (6/6 blocks failed as expected)
exit 1
```

Independent audit verifier (this packet):

```text
python3 -I docs/research/verify_506_o3_three_block_cert3_audit.py
[A] OK
[B] OK
[C] OK
[D] OK
[E] OK
[F] OK
[L] OK
OK

python3 -I docs/research/verify_506_o3_three_block_cert3_audit.py --mutate
MUTATE: FAIL (7/7 blocks failed as expected)
exit 1
```

## 2. Mathematical/witness audit

- **Witness construction** matches the note: Random(50661), length 7000, prefix `Z=S[0:999)` copied to positions 2000/3500/5000 with offsets 10/450/700 advanced cyclically in `A,C,G,T`. Independent check confirms exact single-column diffs at those offsets and no other diffs.
- **Constants**: `klog(7000)=39` (so `k_S=min(klog(h),L/2)=39`), `h=7000`, `L=1000`, `lambda=999`, gaps `[440,250]`, `min gap 250 >= 39`. Primitivity confirmed independently.
- **Primitivity/count**: `S` primitive; `c(F)=1` (independent cyclic-anchor count).
- **Lemma D**: for `(b1,b2,b3)=(20,13,6)`, `a1=10 < 20` and `a3=700 < 993=lambda-b3`; fixed blocks `[0,20)` and `[993,999)` cover only `a1`; `a2=450` is outside both by the gap inequalities (`a2>=a1+beta>=k>b1`, `a2<=a3-beta<lambda-k<lambda-b3`). Lemma B application justified by imported obstruction-note statement. Exhaustive DA over `d=33..993` (961 positions): every member has count `>=2` and leaves at least one variant column uncovered.
- **Lemma E**: fixed middle `[444,457)` covers `a2`; `d_cover=a3+(b3-floor(b3/2))=703` is admissible (`463 <= 703 <= 999`), right block `[697,703)` covers `a3`, blocks ordered/disjoint, `c(P*)=1`. Family size `M=537<=L`. All three variant columns covered.
- **Lemma A arithmetic**: imported accounting shape is numerically consistent (`<=6HL` patterns, union bound `<=2^-12`, `3L+3M<=6L`).

## 3. Scope/overclaim audit

PASS. The note is explicit that it is not independently audited, not Lean-checked, no merged note edited, no leaf label changed, and milestone 2 not claimed. Non-claims exclude data-selection rule, all-O3 coverage, band closure, lower bound, milestone-2 completion, and C_506 recheck beyond imported construction. No forbidden closure language found. The independent verifier's static block [F] re-checks these markers in this audit note.

## 4. Evidence

- Candidate commit: `5e18303b8ca0e2f0167492e23976cc0f1cf3efc4`.
- Candidate verifier run from worktree root: PASS (`[A]-[L] OK`), `--mutate` fails all 6 blocks as expected.
- Independent audit verifier: [verify_506_o3_three_block_cert3_audit.py](verify_506_o3_three_block_cert3_audit.py).

## 5. Recommended next action

Mathematical/content audit passes. Any merge decision remains separate (do not merge in this packet). Next research packet should follow the note's own recommendation: symmetric one-end-hit-right LMR/MLR certificate with an explicit witness, or the harder gap where neither extreme is end-hit but some fixed non-end two-anchor placement covers two variant columns, or a data-chosen rule for placing the middle/right anchor in `O(nL)`.

## Ledger

- **Question.** Independently audit the O3 one-end-hit-left 3-block certificate followup3 packet (commit `5e18303b8`): verify scope lock, witness/constants, Lemma D (DA fail-closed), Lemma E (LMR certificate), Lemma A arithmetic, and absence of closure/overclaim.
- **Result.** PASS. Independent recomputation reproduces all stated constants and counts; DA exhaustive obstruction (961 positions) and LMR certificate (`P*=F[0,20) U F[444,457) U F[697,703)`, `c(P*)=1`, `M=537`) confirmed; no scope or overclaim defect.
- **Epistemic class.** [proved] Lemmas D,E and admissibility/coverage argument (imported from cited notes). [numerical] Witness W1 counts/exhaustive DA obstruction independently recomputed. [imported] Lemma C2, Lemma 2(1), Lemma A/B. [judgement] audit verdict.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert3_audit.py` (`OK`, `--mutate` fails all 7 blocks); candidate verifier PASS; cited notes.
- **Failed approaches.** None found in this audit; candidate's own "failed approach" (DA on one-end-hit-left) is confirmed obstructed.
- **Recommended next packet.** Symmetric one-end-hit-right LMR/MLR certificate with explicit witness, or the harder gap where neither extreme is end-hit but a fixed non-end two-anchor placement covers two variant columns, or a data-chosen rule for placing the middle/right anchor in `O(nL)`.
- **Branch/commit.** `audit/506-o3-three-block-cert3-20261231` (this commit).
