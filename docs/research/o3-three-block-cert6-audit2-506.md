# Independent audit (2): O3 three-block cert followup6 (#506 M2)

Status: **independent audit; PASS**. No Lean. No merge. No milestone-2 closure claim. 2027-01-01, branch `audit/506-o3-three-block-cert6-audit2-20261231`, based on `origin/optimal-noisy` tip `12713e71c`. Audited object: commit `1e57d22c8` (`research: O3 three-block cert followup6 (#506 M2)`) adding `docs/research/o3-three-block-cert6-506.md` and `docs/research/verify_506_o3_three_block_cert6.py`.

Scope lock (audited): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion independent verifier (own code, stdlib only): [verify_506_o3_three_block_cert6_audit2.py](verify_506_o3_three_block_cert6_audit2.py). It independently reconstructs Witness W from seed `random.Random(50661)`, re-derives `k_S`, primitivity, `c(F)`, exact diffs/gaps, the neither-end-hit condition, the DA fixed-end coverage, the exhaustive DA obstruction over `961` middle positions, the ITL covering member `P* = F[290,310) U F[647,653) U F[894,907)` with `c(P*) = 1`, the family size `M = 628 <= L`, and the Lemma A accounting. Counts are cross-checked by a direct cyclic scan distinct from the candidate's bitmask implementation. It also statically checks scope/overclaim markers in this note and resolves relative links.

## 0. Verdict

| Check | Verdict | Note |
|---|---|---|
| 1. Scope lock (`epsilon=1/20`, M2 class, no other rates/closure) | **PASS** | Note states scope lock, cites controlling plan, says "milestone 2 is not claimed", no closure/lower-bound claim. |
| 2. Witness/constants (W) | **PASS** | Independently reproduced: `L=1000,h=7000,k_S=39`, primitive, `c(F)=1`, diffs `[[300],[650],[900]]`, gaps `[350,250]`, `beta=250 >= k_S=39`, positions `2000,3500,5000`. |
| 3. Lemma H (DA fail-closed on neither-end-hit) | **PASS** | General geometric check (3 representative cases) plus witness: DA fixed ends `[0,20)` and `[986,999)` cover none of `{300,650,900}`; Lemma B applies. |
| 4. Lemma I (ITL certificate on neither-end-hit + two interior hits) | **PASS** | Fixed middle block `[647,653)` covers `a_2=650`; fixed right block `[894,907)` covers `a_3=900`; explicit allowed left block `[290,310)` covers `a_1=300`; blocks ordered/disjoint; `c(P*)=1`; `M=628 <= L=1000`. |
| 5. DA exhaustive obstruction | **PASS** | All `961` allowed DA middle positions `d=26..986` give count `>=2` (observed minimum 3) and leave at least one variant column uncovered. |
| 6. Lemma A accounting | **PASS** | Arithmetic checks: `M <= L`, family `<= 6 H L`, union bound `family*2*2^12 <= 8192 H L^2`, and `3L+3M <= 6L` for representative `(L,H)` cases. |
| 7. No closure/overclaim | **PASS** | Explicit non-claims: no data-selection rule, no universal O3 coverage, no band/closure/lower-bound/milestone-2 claim, no `C_506` membership recheck beyond checked properties. |
| 8. Packaging/links on claimed base | **PASS** | Markdown-linked deps [three-block-o3-506.md](three-block-o3-506.md), [three-block-next-506.md](three-block-next-506.md), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) resolve on `origin/optimal-noisy`. Backtick-mentioned unmerged notes (`o3-three-block-cert6-506.md`, `verify_506_o3_three_block_cert6.py`) are context only, not required links. |

Overall: **PASS**. No blocking mathematical, scope, constant, or packaging defect found.

## 1. What was rerun

Candidate verifier (run from a temporary extraction of commit `1e57d22c8`, then removed):

```text
python3 -I docs/research/verify_506_o3_three_block_cert6.py
[A] OK
[B] OK
[C] OK
[D] OK
[E] OK
[L] OK
OK

python3 -I docs/research/verify_506_o3_three_block_cert6.py --mutate
MUTATE: FAIL (6/6 blocks failed as expected)
exit 1
```

Independent audit verifier (this packet):

```text
python3 -I docs/research/verify_506_o3_three_block_cert6_audit2.py
[A] OK
[B] OK
[C] OK
[D] OK
[E] OK
[F] OK
[G] OK
[L] OK
OK

python3 -I docs/research/verify_506_o3_three_block_cert6_audit2.py --mutate
MUTATE: FAIL (8/8 blocks failed as expected)
exit 1
```

## 2. Mathematical audit notes

- **Epistemic classes preserved.** Lemma H and Lemma I are marked `[proved]` in the packet and their proof shapes are checked here only as logical implications under the stated geometric conditions; the witness checks are `[numerical]`; Lemma C2, Lemma 2(1), Lemma A, Lemma B are `[imported]`. No imported result is promoted to a proof.
- **Neither-end-hit condition.** For split `(b1,b2,b3)` with `beta >= k`, the condition `a_1 >= b_1` and `a_3 < lambda - b_3` indeed forces the two DA fixed end blocks `[0,b1)` and `[lambda-b3,lambda)` to contain none of the three variant columns: `a_1` and `a_2` lie below `lambda - b_3` and `a_3` is below the right end block, while `a_2` and `a_3` are above `b_1`. The exhaustive witness check confirms `fixed_miss = {a_1,a_2,a_3}`.
- **DA obstruction.** With fixed ends covering no variant column, Lemma B applies: every DA middle block of length `b_2` leaves at least one variant column uncovered, so every DA member has cyclic count `>= 2 > c(F) = 1`. The independent exhaustive loop over `961` middle positions confirms minimum count `3` and an uncovered variant column in every case (direct cyclic scan, independent of the candidate's bitmask implementation).
- **ITL certificate.** Placing the fixed middle block on `a_2` and the fixed interior right block on `a_3`, then sliding the left block, yields an affordable family of size `M = 628 <= L`. The explicit member at `d = 290` contains all three variant columns and has `c(P*) = 1`; by Lemma 2(1) it is a certificate iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. The affordability accounting matches Lemma A (two fixed blocks, one sliding block, `M <= L`).
- **No data rule.** The packet does not provide, and this audit does not verify, a read-driven `O(nL)` rule for locating variant columns or anchors. That remains an explicit non-claim.

## 3. Scope and overclaim check

The packet note explicitly disclaims: a data-selection rule, universal coverage of all O3-type truths, closure of the O3/band gap, any lower bound, milestone-2 completion, and `C_506` membership beyond the checked properties. It also restricts to `epsilon = 1/20` and the stated primitive circular singleton own-length `L`-spectrum fibre class. No unchecked proof placeholder appears. The audit note's static check (block F) enforces the required ledger headings and forbids closure/overclaim phrases.

## Ledger

- **Question.** Independent audit (2) of `research/506-s51-o3-three-block-cert-followup6` (commit `1e57d22c8`): is the O3 three-block cert followup6 packet (neither-end-hit DA obstruction + ITL certificate) a valid, scope-locked, numerically supported step?
- **Result.** **PASS**. Witness W reproduced (`L=1000,h=7000,k_S=39`, primitive, `c(F)=1`, cols `300,650,900`, `beta=250`). Lemma H DA obstruction holds on all `961` positions (min count `3`). Lemma I ITL certificate member `P*=F[290,310) U F[647,653) U F[894,907)` has `c(P*)=1` with `M=628 <= L`. Lemma A accounting checks pass. No closure or overclaim found.
- **Epistemic class.** [proved] Lemma H/I proof shapes under stated geometric conditions. [numerical] Witness W and exhaustive DA obstruction. [imported] Lemma C2, Lemma 2(1), Lemma A, Lemma B.
- **Assumptions.** Scope lock #506 M2; witness parameters `L=1000,h=7000`; split `(20,6,13)`; fixed blocks as in packet.
- **Evidence.** Candidate verifier run (all 6 blocks OK; mutate fails); independent audit verifier (all 8 blocks OK; mutate fails); cited notes and scope lock.
- **Failed approaches.** None found that invalidate the packet; DA on neither-end-hit is the documented failed approach (obstructed).
- **Recommended next packet.** (a) a data-chosen rule for placing fixed interior anchors in `O(nL)` without geometric side conditions; (b) a 4-block certificate for an O3-type witness with an extra near-copy (e.g. `O3G4`); or (c) an affordability/cost lemma for an `r`-block inherited-row family specialized to `r=3`.
- **Branch/commit.** `audit/506-o3-three-block-cert6-audit2-20261231` (this commit).