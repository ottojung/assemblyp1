# Independent audit: O3 three-block cert followup4 (#506 M2)

Status: **independent audit; PASS**. No Lean. No merge. No milestone-2 closure claim. 2027-01-01, branch `audit/506-s51-o3-three-block-cert4-20261231`, based on `origin/optimal-noisy` tip `6950bc2d8`. Audited object: commit `8f0d406d810e613f7d7744d07b0d84a16650bd2b` (`research: O3 three-block cert followup4 (#506 M2)`) adding `docs/research/o3-three-block-cert4-506.md` and `docs/research/verify_506_o3_three_block_cert4.py`.

Scope lock (audited): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion independent verifier (own code, stdlib only): [verify_506_o3_three_block_cert4_audit.py](verify_506_o3_three_block_cert4_audit.py). It independently reconstructs Witness `O3G4` from seed `random.Random(50661)`, re-derives `k_S`, primitivity, `c(F)`, exact diffs/gaps, the fourth-near-copy geometry, the distance argument, the exhaustive obstruction over `749398` one-per-column placements, the structural 1/2-block gap argument, and the 3-point control counts. It also statically checks scope/overclaim markers in this note and resolves relative links.

## 0. Verdict

| Check | Verdict | Note |
|---|---|---|
| 1. Scope lock (`epsilon=1/20`, M2 class, no other rates/closure) | **PASS** | Note states scope lock, cites controlling plan, says "milestone 2 is not claimed", no closure/lower-bound claim. |
| 2. Witness/constants (`O3G4`) | **PASS** | Independently reproduced: `L=1000,h=7000,k_S=39`, primitive, `c(F)=1`, diffs `F1=[100]`, `F2=[450]`, `F3=[800]`, `G4=[600]`, gaps `[350,350]`, `beta=350`, positions `1500,3000,4500,5800` pairwise separated by at least `1300`. |
| 3. Lemma 4 (fourth-near-copy obstruction) | **PASS** | Distance argument: every one-per-column small block misses column `600`; exhaustive obstruction over all `749398` one-per-column split/placement choices of total length `39` is matched by `G4`. |
| 4. 1/2-block structural gap | **PASS** | `k_S-1=38 < beta=350`; no interval of length `<=k_S` covers two variant columns separated by `>=beta`; no 1-block pattern covers all three variant columns. |
| 5. 3-point control | **PASS** | Three variant points alone have count `94 >= 2` and are matched by `G4`; adding column `600` excludes `G4` and gives count `34`. |
| 6. No closure/overclaim | **PASS** | Explicit non-claims: no 3-block certificate at larger/non-contiguous budget, no affordable 3-block family, no lower bound, no band closure, no milestone-2 completion, no `C_506` compacted-BEST recheck beyond properties checked. |
| 7. Candidate verifier run from worktree root | **PASS** | Extracted candidate files from commit `8f0d406d8` into worktree root, ran `python3 -I docs/research/verify_506_o3_three_block_cert4.py`: `[A]-[E],[L] OK`, `OK`. `--mutate`: all 6 blocks fail, exit 1. Candidate files then removed. |
| 8. Packaging/links on claimed base | **PASS** | Markdown-linked deps [three-block-o3-506.md](three-block-o3-506.md), [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md), [three-block-next-506.md](three-block-next-506.md), [two-block-certificates-506.md](two-block-certificates-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) resolve on `origin/optimal-noisy`. Backtick-mentioned unmerged notes are context only, not required links. |

Overall: **PASS**. No blocking mathematical, scope, constant, or packaging defect found.

## 1. What was rerun

Candidate verifier (extracted from commit `8f0d406d8` into worktree root, executed, then removed):

```text
python3 -I docs/research/verify_506_o3_three_block_cert4.py
[A witness structure / O3-type + 4th near-copy] OK
[B distance argument: G4 column outside every one-per-column small block] OK
[C exhaustive one-per-column obstruction (total=749398, G4 matches=749398)] OK
[D 1/2-block impossibility (structural gap argument, total length <= kS)] OK
[E 3-point control (c(3pts)=94, c(3pts+col600)=34, G4 matches 3pts=True)] OK
[L relative links present in note] OK
OK: o3-three-block-cert4-506 checks passed

python3 -I docs/research/verify_506_o3_three_block_cert4.py --mutate
[A] FAIL ...
...
FAIL: o3-three-block-cert4-506 checks failed
exit 1
```

Independent audit verifier (this packet):

```text
python3 -I docs/research/verify_506_o3_three_block_cert4_audit.py
[A] OK
[B] OK
[C] OK
[D] OK
[E] OK
[F] OK
[L] OK
OK

python3 -I docs/research/verify_506_o3_three_block_cert4_audit.py --mutate
MUTATE: FAIL (7/7 blocks failed as expected)
exit 1
```

## 2. Mathematical/witness audit

- **Witness construction** matches the note: `Random(50661)` fill of length `7000`, prefix `Z=S[0:1000)`, copies placed at positions `1500,3000,4500,5800` with offsets `600,100,450,800` advanced cyclically in `A,C,G,T`. Independent check confirms exact single-column diffs at those offsets and no other diffs in the `lambda=999` windows. Copy positions are pairwise separated by at least `1300`, so the four `L`-windows do not overlap.
- **Constants**: `klog(7000)=39`, so `k_S=min(klog(h),L/2)=39`; `h=7000`, `L=1000`, `lambda=999`, variant columns `a1=100,a2=450,a3=800`, gaps `[350,350]`, `beta=350`, extra near-copy column `g4=600`. Primitivity confirmed independently.
- **Primitivity/count**: `S` primitive; `c(F)=1` (independent cyclic-anchor count).
- **Lemma 4 distance argument**: for a one-per-column 3-block pattern of total length `39`, the block covering `a_i` lies within `[a_i-(b_i-1), a_i+(b_i-1)]`. With `b_i <= 37` (because the other two blocks have positive length), these intervals are `[64,136]`, `[414,486]`, and `[764,836]`, all disjoint from `600`. Independent exhaustive check over all positive splits `b1+b2+b3=39` and all `b1*b2*b3` placements confirms no small one-per-column block covers column `600`.
- **Exhaustive obstruction**: all `749398` one-per-column placements of total length `39` are matched by `G4` (anchor `1500`), so each has count at least `2`. None misses a variant column, so the named near-copies are not the matching witness for these placements; `G4` is.
- **1/2-block gap**: `k_S-1=38 < beta=350`, and variant gaps are `350 >= beta`, so a contiguous block of length `<=k_S` covers at most one variant column. Hence every 1-block or 2-block pattern of total length `<=k_S` misses at least one variant column, and the corresponding named near-copy matches it.
- **3-point control**: the three variant points alone have cyclic count `94` and are matched by `G4`; adding column `600` gives count `34` and is not matched by `G4`. Thus the three variant points are not a certificate, while including column `600` excludes `G4` but still has count `>=1`.

## 3. Scope/overclaim audit

PASS. The note is explicit that it is not independently audited, not Lean-checked, no merged note edited, no leaf label changed, and milestone 2 not claimed. Non-claims exclude a larger-budget or non-contiguous certificate, an affordable 3-block family for this witness or for O3-type truths in `C_506(L)`, any lower bound, band closure, milestone-2 completion, and a `C_506` compacted-BEST membership check for `O3G4` beyond the properties checked here. No forbidden closure language found. The independent verifier's static block [F] re-checks these markers in this audit note.

## 4. Evidence

- Candidate commit: `8f0d406d810e613f7d7744d07b0d84a16650bd2b`.
- Candidate verifier run from worktree root: PASS (`[A]-[E],[L] OK`), `--mutate` fails all 6 blocks as expected.
- Independent audit verifier: [verify_506_o3_three_block_cert4_audit.py](verify_506_o3_three_block_cert4_audit.py).

## 5. Recommended next action

Mathematical/content audit passes. Any merge decision remains separate (do not merge in this packet). Next research packet should follow the note's own recommendation: either certify a concrete O3-type subfamily where a 3-block one-per-column certificate is provably forced (a no-other-window-matching condition, with explicit constants), or show a 4-block small-certificate for `O3G4` / characterize when an extra near-copy defeats all 3-block budget certificates.

## Ledger

- **Question.** Independently audit the O3 three-block cert followup4 packet (commit `8f0d406d8`): verify scope lock, witness/constants, Lemma 4 (fourth-near-copy obstruction), 1/2-block gap, 3-point control, and absence of closure/overclaim.
- **Result.** PASS. Independent recomputation reproduces all stated constants and counts; exhaustive obstruction over `749398` one-per-column placements is matched by `G4`; distance and structural gap arguments confirmed; no scope or overclaim defect.
- **Epistemic class.** [proved] Lemma 4 obstruction argument from Lemma 1/coverage normal form + G4 distance argument. [numerical] `O3G4` witness structure, `c(F)=1`, primitivity, exhaustive `749398`-placement G4 match. [imported] Lemma C2, Lemma 2(1), one-per-column normal form, Lemma A/B. [judgement] audit verdict.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert4_audit.py` (`OK`, `--mutate` fails all 7 blocks); candidate verifier PASS; cited notes.
- **Failed approaches.** None found in this audit; candidate's own "failed approach" (no affordable 3-block selector for `O3G4`) is confirmed obstructed.
- **Recommended next packet.** Certify a concrete O3-type subfamily where a 3-block one-per-column certificate is provably forced (no-other-window-matching condition with explicit constants), or show a 4-block small-certificate for `O3G4` / characterize when an extra near-copy defeats all 3-block budget certificates.
- **Branch/commit.** `audit/506-s51-o3-three-block-cert4-20261231` (this commit).
