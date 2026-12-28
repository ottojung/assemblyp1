# Audit: O3 three-block certificate packet (#506)

**Packet (audited as-is):** `origin/o3threeblock506` @ `2daf5c37013c6c42d5a4ad922a39f1e79988d9a0` (content commit `54aa31cad2e95c7ac7fc8252bc77e47be482d467`, "research: three-block O3-type certificate lemma/obstruction (#506)").
**Audit branch:** `research/506-s51-o3threeblockaudit-20261225` (based on target; `origin/optimal-noisy` merged in, merge-tree clean).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2, exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case `O(nL)`). No other noise rates. No closure/milestone claim.

## Files reviewed

- `docs/research/three-block-o3-506.md`
- `docs/research/verify_506_three_block_o3.py`
- Context (read, not modified): `docs/research/two-block-certificates-506.md` (+ review), `docs/research/medium-and-dominant-runs-506.md`, `docs/research/list-completeness-map-v2-506.md`, `docs/research/periodic-run-counts-506.md`, `docs/research/joint-input-linear-goal-506.md`.

## Checklist

### 1. Three-block certificate/test definition exact and certifies the stated O3-type condition?

**PASS (with R-3BCA-1).** Definitions are exact: `c(Q)` is the cyclic-anchor count of a sub-pattern; certificate means `c(P)=c(F)` with Lemma C2 giving `c(P)>=c(F)` (imported, audited in two-block note). The O3-type/`(r,beta)`-spread near-copy definition fixes `c(F)=1`, `r+1` other `lambda`-windows differing from `F` at exactly one column `a_i` with gap `a_{i+1}-a_i>=beta`; this matches Proposition MB's setup. Lemma 2(1) is exact: a sub-pattern containing the three variant-column points excludes the named near-copies and is a certificate iff no other `lambda`-window matches `F` at those three columns (proved from C2 + one-column disagreement). The concrete O3 witness is fully specified (`Random(50661)`, `h=7000`, `L=1000`, copies at 2000/3500/5000 with offsets 100/450/800 advanced cyclically in `A,C,G,T`, `k_S=39`, `b_3=13`, `P_3` at offsets 0/350/700 around columns 100/450/800) and verifier confirms `c(F)=1`, `c(P_3)=1`, diffs `[[100],[450],[800]]`, W1, primitivity, `k_S`-mer min 3, and the negative control `c(points)=100`.

**R-3BCA-1 (note, minor, applied):** make variant-column order `a_1 < ... < a_{r+1}` explicit in the definition (Lemma 1 uses it). Also split Corollary 1 so the proved obstruction is not phrased as universal existence for `r>2` (only `r=2` is witnessed; `r>2` is judgement).

### 2. Cost argument O(L) per read / O(nL) total justified?

**PASS as a counting obstruction; no O(nL) three-block algorithm claimed.** The stars-and-bars count is correct: for `r` contiguous blocks of fixed total length `k` in a window of length `lam`, with `N=lam-k` free slots and variables `x_0,...,x_r>=0` (left slack, internal gaps, right slack) summing to `N`, total placements are `C(N+r,r)=Theta(L^r)` and incremental placements with the last block ending at `lam` (`x_r=0`) are `C(N+r-1,r-1)=Theta(L^{r-1})` for fixed `r`. For `r=3` this is `Theta(L^2)` new placements per inherited row/vertex, a factor `Theta(L)` above the two-block full regime (matching two-block COST context). The note correctly labels affordability as judgement, states no row-inheritance scheme, no `Full_3(H)`-style threshold, no band-only family, and no O(nL) claim. This is an obstruction/counting argument, not a runtime algorithm.

### 3. Verifier: run it; confirm non-vacuous finite checks.

**PASS (after R-3BCA-2).** Independent rerun in this worktree (`python3 -I`):

| Command | Result |
| --- | --- |
| `python3 -I docs/research/verify_506_three_block_o3.py` | `OK: 4 blocks passed` (`[A] 86 combinatorial cases, 20 word cases (r=1,2)`, `[B] h=7000 L=1000 kS=39 b3=13 prim=True cF=1 W1=True diffs=[[100],[450],[800]] kmer_min=3 one_fail=True two_fail=True cP3=1 c_points=100`, `[C] 9 exact cases; r=2 total=C(N+2,2),inc=C(N+1,1); r=3 total=C(N+3,3),inc=C(N+2,2)`, `[L] links/text OK`) |
| `python3 -I docs/research/verify_506_three_block_o3.py --mutate` | `MUTATE: caught 4/4` (exit 1) |
| `python3 scripts/check-research-docs.py` | `research documentation integrity checks passed` (exit 0) |

Non-vacuity: `[A]` checks the Lemma-1 cover/counting obstruction on 86 combinatorial cases and 20 constructed word cases where a missed near-copy anchor is directly confirmed; `[B]` exhaustively confirms the O3 witness facts including exhaustive 1-block/2-block failure and the 3-block certificate/negative control; `[C]` checks exact count identities for 9 concrete `(lam,k)` cases and the `r=3` asymptotic ratio. Mutations are caught.

**R-3BCA-2 (verifier, minor, applied):** Block A's word-case construction could not realize near-copy anchors (constructed `h` too small), so it silently produced `0 word cases` while its description claimed random/constructed spread-near-copy windows. Repaired by sizing `h` to fit `r+1` separated copies and checking exact one-column differences; Block A now reports 20 word cases.

### 4. Proved vs finite-checked distinguished; no closure claim.

**PASS.** The note labels claims as [proved], [numerical], [imported, audited], [judgement]. Proved: definition, Lemma 1, Lemma 2(1), Corollary 1 obstruction clause, placement-count formula. Numerical/finite-checked: O3 witness facts and `c(P_3)=1`. Imported/audited: Lemma C2/Proposition MB/O3 context from `two-block-certificates-506.md`. Judgement: affordability interpretation and `r>2` existence expectation. No M2 closure, no claim that three blocks cover all O3-type truths in `C_506(L)`, no affordable three-block proposer, no general lower bound, no other noise rates.

### 5. `python3 scripts/check-research-docs.py` passes.

**PASS.** Exit 0 (`research documentation integrity checks passed`).

## Repairs applied

- **R-3BCA-1 (note):** explicit variant-column order in definition; Corollary 1 split into proved obstruction + `r=2` numerical witness + `r>2` judgement.
- **R-3BCA-2 (verifier):** Block A now constructs/checks actual word cases (20), matching its description.

(These correspond to R-3BO3-1..R-3BO3-3 in `three-block-o3-506-review.md`; same audit pass, requested deliverable name.)

## Residual risks (non-blocking)

- `C_506(1000)` membership for O3 is imported from the two-block verifier/note, not recomputed here (disclaimed).
- No affordable `r=3` row-inheritance scheme / band-specific family; cost is counting-only.
- `r>2` spread-near-copy existence is judgement/unconstructed (explicit).
- `--mutate` uses in-verifier forced-failure toggles, not an independent semantic mutation harness.

## Verdict

**PASS with repairs R-3BCA-1..R-3BCA-2 applied (R-3BCA-1 covers the two note repairs).** The certificate/obstruction statements are exact at the stated scope, the cost obstruction is a correct counting argument (not an O(nL) claim), the verifier is non-vacuous and passes, proved vs finite-checked claims are distinguished, and no milestone closure is claimed.
