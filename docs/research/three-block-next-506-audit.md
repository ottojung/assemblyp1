# Audit: three-block-next-506 (O3-type 3-block narrowing) (#506, exactly `epsilon = 1/20`)

Status: independent audit note (no merge). 2026-12-26, audited against `origin/research/506-s51-threeblocknext-20261226` at `1fc2e68813438bff4e668ff8b1a73740b7397f23` (single-commit delta over `origin/optimal-noisy` `7e79ee4f`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit does not change the goal, does not consider other noise rates, and does not claim general lower bounds or milestone completion.

## Audited artifact

- `docs/research/three-block-next-506.md`
- `docs/research/verify_506_three_block_next.py`

Related context read (as requested): `HANDOVER.md` (absent in this worktree/base and absent from the target branch), `docs/research/joint-input-linear-goal-506.md`, `docs/research/three-block-o3-506.md`, `docs/research/two-block-certificates-506.md`, `docs/research/two-block-band-506.md`, `docs/research/band-end-anchor-506.md`, `docs/research/medium-and-dominant-runs-506.md`.

## Verdict

**PASS with repairs (minor).**

The mathematical claims checked are correct in substance, the finite witness is exhaustively verified, the note makes no closure claim, and scope lock is intact. Two small exposition/arithmetic-display repairs are recommended before integration (they do not invalidate the result).

## Checks performed

| Check | Result |
|---|---|
| Target branch / commit | `origin/research/506-s51-threeblocknext-20261226` at `1fc2e688` (confirmed). |
| Delta vs `origin/optimal-noisy` | Exactly 2 files added (`three-block-next-506.md`, `verify_506_three_block_next.py`); merge-base = `origin/optimal-noisy` (`7e79ee4f`); merge-clean, no merge. |
| New axioms/sorry/admit | None (`git diff` scanned; no `axiom`/`sorry`/`admit`). |
| Verifier (target content) | `python3 -I docs/research/verify_506_three_block_next.py` -> `OK` (blocks A,B,C,L). |
| Verifier mutation | `python3 -I docs/research/verify_506_three_block_next.py --mutate` -> `MUTATE: FAIL (A,B,C,L)` (all blocks caught). |
| Research-doc integrity | `python3 scripts/check-research-docs.py` passed on target-branch worktree and on base worktree. |
| Scope lock / no closure claim | Intact. Note states #506 M2 scope (`epsilon=1/20`, primitive circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case `O(nL)`) and explicitly says "no closure claim" / "No such family is constructed here" / "milestone 2 is not claimed". No other noise rates, no general lower bound, no completion claim. |
| HANDOVER.md | Not present in base or target branch; audit proceeded from the named target and related notes. |

## Mathematical audit

### Lemma 3 (3-block placement count and row inheritance) — [proved]
- Gap bijection is correct: `(g0,g1,g2,g3) = (s, d2-b2-s-b1, d3-d2-b3, lambda-s-d3)` is a bijection between valid `(s,d2,d3)` placements and nonnegative integer solutions of `g0+g1+g2+g3 = N = lambda-k`, giving `C(N+3,3)`.
- New-placement condition is correct: shifting `G' = G[1,lambda)b` gives the old pattern at `(s+1,d2,d3)` when `g3>=1`; new only when `g3==0`, hence `g0+g1+g2=N` and count `C(N+2,2)`.
- Row decomposition is correct: fixed `s=g0`, `g3==0` gives `g1+g2=N-s`, count `N-s+1`; sum `sum_{s=0}^{N}(N-s+1)=C(N+2,2)`.
- The `Theta(L^2)` per-vertex relay consequence is a correct counting consequence (not an algorithmic lower bound). Consistent with Lemma INH / Proposition COST import.

### Proposition 3C (full 3-block cost threshold) — [proved arithmetic; numerical]
- The `~L/2` factor vs 2-block is right: 2-block new patterns per vertex/head are `N+1 = L-k` (<=L), 3-block are `C(N+2,2) = (L-k+1)(L-k)/2 ~ L^2/2`, ratio `(L-k+1)/2 ~ L/2` (verifier reports 961 vs 462241, ratio 481.00 for `L=1000,k=39`).
- The `Full_3(H)` threshold shape is the correct XREP-2-accounting analogue of `Full(H)` with per-vertex count `L` replaced by `L^2/2` (and a larger union family by factor `L`, conservatively absorbed into the same sample constant). The note labels it as an affordability obstruction in the XREP-2 accounting sense, not a lower bound against all possible algorithms — appropriate.
- Numerical table is reproduced: `Full` first true at `H=8000` (`j=3`), `Full_3` false through `H=16,384,000` (`j=14`) and first true at `H=32,768,000` (`j=15`), factor 4096 = 12 doublings. Verifier confirms.

### Lemma 4 (doubly-anchored family affordable and sound) — [proved]
- Size `N+1 = lambda-k+1 <= L-k` is correct.
- Union bound is sound: `<= 3V (N+1) <= 6HL` patterns, Bernstein sample `m_2 = B(k,e_2,8192HL^2)` gives per-member failure `2/(8192HL^2)` and total `<= 12HL/(8192HL^2)=3/(2048L) <= 3/819200 < 2^-12` for `L>=400`.
- Work count matches Proposition COST / EA-cost form: `3L + 3(N+1)` per read per head, `<=36HL` over `<=3V` heads.
- Soundness-by-minimizer/refuter on the uniform event follows Lemma C2(1)-(4) exactly as in EA-select; the reference is appropriate.

### Lemma 5 (doubly-anchored obstruction on O3-type windows) — [proved + numerical]
- The column-miss principle is correct (Lemma 1 / Proposition MB): if variant column `a_i` lies outside every block of pattern `P`, the near-copy `F^(i)` agrees with `F` on `P`, so `c(P) >= 2`.
- For (1), under `a_1 >= b1` and `a_{r+1} < lambda-b3`, ordering gives `a_i >= a_1 >= b1` and `a_i <= a_{r+1} < lambda-b3` for all `i`, so both fixed end blocks miss every variant column. A middle block of length `b2 <= k <= beta` can cover at most one variant column because variant columns are separated by `>=beta`. Hence for `r=2` at least two of the three variant columns are uncovered by the whole DA pattern and `c(P)>=2`. The stated conclusion is correct.
- For (2), the O3 witness parameters are consistent with the imported O3 note: `L=1000, h=7000, lambda=999, k_S=39`, variant columns `100,450,800`, split `b1=20,b2=6,b3=13`, `a1=100>=20`, `a3=800 < 986=999-13`. The exhaustive verifier checks all `C(38,2)=703` splits and all admissible middle positions (`675583` cases total), confirms every doubly-anchored 3-block pattern misses some element of `{100,450,800}` and has cyclic count `>=2`, and confirms the actual O3 3-block certificate `P3` has count 1 while `c(F)=1`.

### Verifier coverage
- [A] numerically confirms the Lemma 3 identities for representative `(lam,k)` cases (r=2 and r=3). This supports, not replaces, the bijection proof in text.
- [B] confirms the `Full`/`Full_3` threshold table and the 2-block/3-block new-placement ratio.
- [C] exhaustively checks the concrete Lemma 5(2) O3 obstruction over all splits/positions and confirms the positive O3 certificate.
- [L] confirms relative links.
- Not directly machine-checked: the prose derivation of the XREP-2 relay work constant and the Bernstein union-bound formula (both standard and easy to audit by hand; see above).

## Minor repairs recommended (non-blocking)

1. **Proposition 3C display arithmetic:** `4V * C(N+2,2) * 3 >= 12 H * (L-k)^2 / 2` is algebraically muddled. Since `V=2H` and `C(N+2,2)=(N+2)(N+1)/2=(L-k+1)(L-k)/2`, the left side is `24H*C(N+2,2)=12H*(L-k+1)(L-k) >= 12H*(L-k)^2`. The written `/2` on the rightmost expression makes the lower bound off by a factor 2 in display (harmless direction, but confusing). Suggested fix: write `4V * C(N+2,2) * 3 = 12H*(L-k+1)(L-k) >= 12H*(L-k)^2`.
2. **Lemma 5(1) exposition:** the sentence "block 1 misses `a_1` and block 3 misses `a_{r+1}`; ... can cover at most one of the remaining `r+1` (or $r-1$ uncovered) variant columns ..." is garbled. The proof paragraph gives the correct $r=2$ argument, but should also note the ordering consequence used implicitly: `a_1>=b1` implies all `a_i >= b1` (all outside block 1), and `a_{r+1}<lambda-b3` implies all `a_i < lambda-b3` (all outside block 3). Then the middle block covers at most one variant column (since `b2 <= k <= beta` and separation is `>=beta`), so for $r=2$ at least two are uncovered. Also state the `k <= beta` / `b2 <= beta` hypothesis explicitly rather than as "natural choice".

These do not change the result.

## Scope-lock confirmation

- Exactly `epsilon = 1/20` only: yes.
- Primitive circular singleton own-length L-spectrum fibre truths, unknown `h>=L>=2`: yes.
- Branching allowed; `n` iid uniform-start oriented reads of common length `L`: yes.
- Estimator gets neither `h` nor `B`: yes.
- Target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8` (sufficiently large sample sizes): referenced by scope-lock note; shorthand in assumptions omits the uniformity/large-sample qualifiers but does not weaken them.
- Worst-case word-RAM `O(nL)`: stated as accounting context / obstruction sense.
- No other noise rates, no fixed-L extension, no known-length-only algorithm, no heterogeneous read lengths, no practical/benchmark claim, no exact leading constant claim.
- No closure / no milestone completion claim: explicit.

## Evidence

- Target note: `docs/research/three-block-next-506.md` on `origin/research/506-s51-threeblocknext-20261226` (`1fc2e688`).
- Verifier: `docs/research/verify_506_three_block_next.py` on same branch.
- Commands run:
  - `python3 -I docs/research/verify_506_three_block_next.py` (target content, temp extraction) -> `OK`.
  - `python3 -I docs/research/verify_506_three_block_next.py --mutate` -> `MUTATE: FAIL (A,B,C,L)`.
  - `python3 scripts/check-research-docs.py` (target worktree) -> `research documentation integrity checks passed`.
  - `python3 scripts/check-research-docs.py` (base worktree) -> `research documentation integrity checks passed`.
  - `git diff --name-only origin/optimal-noisy..origin/research/506-s51-threeblocknext-20261226` -> two files only.
  - `git merge-base origin/optimal-noisy origin/research/506-s51-threeblocknext-20261226` == `origin/optimal-noisy`.

## Ledger

- Question: Independent audit-first review of `three-block-next-506` (branch `origin/research/506-s51-threeblocknext-20261226`, `1fc2e688`) for #506 P3: are the 3-block row-inheritance / `Full_3(H)` / doubly-anchored obstruction claims precise, finite-checked, scope-locked, and merge-clean?
- Result: PASS with repairs (minor). Lemma 3, Lemma 4, Lemma 5 and the `Full_3(H)` obstruction are mathematically correct in substance and supported by the verifier/exhaustive O3 check; no closure claim; scope lock intact; no axioms/sorry/admit; merge-clean over `origin/optimal-noisy`.
- Epistemic class: audit judgement over a [proved + numerical] research note; no new mathematical claim proved here.
- Assumptions: #506 M2 scope lock as above; audit reads the target note/verifier and cited context notes but does not re-audit imported upstream notes beyond spot consistency checks.
- Evidence: commands and results listed above; concrete O3 exhaustive check = 703 splits x 961 positions = 675583 DA patterns, all missing a variant column and all count >=2; O3 certificate count 1; `Full` first 8000, `Full_3` first 32768000.
- Failed approaches: none (audit packet).
- Recommended next packet: apply the two minor display/exposition repairs on the target note (Prop 3C arithmetic display; Lemma 5(1) ordering/`k<=beta` exposition), then re-run verifier/check-research-docs; after repair, the note is suitable for independent review toward integration. Substantive next research remains the note's own recommendation: a data-chosen $O(L)$ 3-block placement rule for O3-type candidate heads/windows with a proved fixed-family/sample-union event, or a proof/obstruction that no $O(L)$-candidate 3-block family is complete for all O3-type truths in $C_506(L)$.
- Branch/commit: `research/506-s51-threeblocknextaudit-20261226` / (this commit) (audit note only; no merge; target branch unchanged).
