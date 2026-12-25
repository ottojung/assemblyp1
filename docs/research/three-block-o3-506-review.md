# Independent audit: three-block O3 witness note (#506)

**Target (audited as-is):** `origin/research/506-s51-o3threeblock-20261225` at `54aa31cad2e95c7ac7fc8252bc77e47be482d467` ("research: three-block O3-type certificate lemma/obstruction (#506)", 2026-12-25).  
**Audit branch:** `research/506-s51-o3threeblockaudit-20261225` (based on target; `origin/optimal-noisy` merged in, merge-tree clean).  
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (M2, exactly `epsilon=1/20`, primitive circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case `O(nL)`). No closure/milestone claim.

## Files reviewed

- `docs/research/three-block-o3-506.md`
- `docs/research/verify_506_three_block_o3.py`
- Referenced context: `docs/research/two-block-certificates-506.md` (Lemma C2, Proposition MB, O3 witness; audited PASS R-TBC-1..5), `docs/research/two-block-certificates-506-review.md`, `docs/research/periodic-run-counts-506.md` (read; no O3/three-block claim used), `docs/research/medium-and-dominant-runs-506.md`, `docs/research/list-completeness-map-v2-506.md`, `docs/research/joint-input-linear-goal-506.md`.

## Reruns (independent)

Commands run in this worktree (`python3 -I`):

| Command | Result |
| --- | --- |
| `python3 -I docs/research/verify_506_three_block_o3.py` | `OK: 4 blocks passed` (`[A] 86 combinatorial cases, 0 word cases (r=1,2)` before repair; see R-3BO3-2; `[B] h=7000 L=1000 kS=39 b3=13 prim=True cF=1 W1=True diffs=[[100],[450],[800]] kmer_min=3 one_fail=True two_fail=True cP3=1 c_points=100`; `[C] 9 exact cases, r=2 total=C(N+2,2),inc=C(N+1,1); r=3 total=C(N+3,3),inc=C(N+2,2); inc3/N^2=0.5075`; `[L] links/text OK`) |
| `python3 -I docs/research/verify_506_three_block_o3.py --mutate` | `MUTATE: caught 4/4` (exit 1) |
| `python3 -I scripts/check-research-docs.py` | `OK: research docs look consistent` |

After R-3BO3-2 repair: `python3 -I docs/research/verify_506_three_block_o3.py` => `OK: 4 blocks passed` with `[A] 86 combinatorial cases, 20 word cases (r=1,2)`; `--mutate` => `MUTATE: caught 4/4`.

## Item (1): statement/proof/obstruction correctness

1. **Definition (spread near-copy, O3-type).** Matches the MB setup in `two-block-certificates-506.md` §7: `c(F)=1`, `r+1` other `lambda`-windows differing from `F` at exactly one column `a_i`, with gap `a_{i+1}-a_i >= beta`. The `r=2` O3-type naming matches the O3 witness. *Minor repair R-3BO3-3:* make the order `a_1 < ... < a_{r+1}` explicit in the definition (Lemma 1 already used it).
2. **Lemma 1 (block lower bound).** Correct. A contiguous block of length `<=beta` covers an interval of width `<=beta-1`, so it cannot contain two variant columns separated by `>=beta`; `r` blocks cover at most `r` of `r+1` columns; the missed near-copy `F^(i)` agrees with `F` on the whole pattern, hence `c(P) >= 2 > c(F)=1`. This is the same argument as Proposition MB (imported, audited) specialized to the named O3-type window; the proof is reproduced and local. Scope is correctly contiguous blocks.
3. **Corollary 1.** The obstruction clause is proved by Lemma 1. *Repair R-3BO3-1:* the target stated universal existence ("For every fixed `r>=1` there exist...") as part of the corollary without a general construction; only `r=2` is witnessed (O3). Reworded to separate the proved obstruction from the `r=2` numerical witness and the `r>2` judgement/expectation. No universal closure claim added.
4. **Lemma 2(1) (variant-column exclusion criterion).** Correct. `c(P) >= c(F)` by Lemma C2(1) (imported, audited). `F^(i)` disagrees with `P` at `(a_i,F[a_i])`, so named near-copies are excluded. Any anchor of `P` agrees with `F` at `a_1,a_2,a_3`; `F` is such an anchor; therefore `c(P)=c(F)=1` iff no other window matches those three columns. The "iff" is exact.
5. **Lemma 2(2) (O3 concrete witness).** Checked against the two-block note and verifier: same construction (`Random(50661)`, `h=7000`, `Z=S[0,999)`, copies at 2000/3500/5000 with offsets 100/450/800 advanced cyclically in `A,C,G,T`), `L=1000`, `lambda=999`, `k_S=klog(7000)=39` (`5^39 <= 4^39*7000 < 5^40`), `b_3=ceil(39/3)=13`. Verifier confirms `prim`, `c(F)=1`, `W1` (all 7000 `lambda`-windows distinct), exact diffs `[[100],[450],[800]]`, min `k_S`-mer count 3, no 1-block and no 2-block certificate in the full two-block family `T_{k_S}^{D_full(k_S)}(F)`, explicit 3-block pattern `P_3` at offsets 0/350/700 (blocks `F[94,107),F[444,457),F[794,807)`) has `c(P_3)=1`, and the negative control (three single points) has count 100. The C_506(1000) membership is imported from the two-block note/verifier as stated; this note's verifier does not recompute BEST count (explicitly disclaimed in §5).
6. **Cost obstruction.** The stars-and-bars count is right: `r` contiguous blocks of fixed total length `k` in a window of length `lam`, with `N=lam-k` free slots, give `C(N+r,r)` total placements and `C(N+r-1,r-1)` new placements with the last block ending at `lam`. Verifier checks exact identities for `r=2,3` over 9 cases. Asymptotic `Theta(L^r)`/`Theta(L^{r-1})` follows for fixed `k` (or `k=o(L)`). The affordability conclusion is correctly labelled judgement and does not claim a lower bound.
7. **No closure/milestone claim.** Present throughout ("not audited; not Lean-checked", "no closure claim" in summary, "no affordable three-block proposer and no closure claim", "does not construct an affordable three-block proposer..." §4, ledger recommends next packet only).

## Item (2): verifier + mutate

- Default verifier passes (`OK: 4 blocks passed`).
- `--mutate` fails as required (`MUTATE: caught 4/4`, exit 1).
- *Repair R-3BO3-2 (minor, verifier):* Block A's word-case construction could not place near-copy anchors (the constructed `h=lam+20` was too small for anchors at `lam+2 + i*(lam+2)`), so it silently produced `0 word cases` while claiming "random/constructed (r,beta)-spread near-copy windows". Fixed by sizing `h` to fit `r+1` separated copies and by constructing explicit `F`/near-copy anchors; added an exact-difference check. After repair Block A reports `86 combinatorial cases, 20 word cases (r=1,2)`.
- Mutation mechanism is the existing in-verifier forced-failure style (not an independent semantic mutation harness); it does exercise every block's failure path. Not a correctness blocker.

## Item (3): no closure/milestone claim

No claim of M2 closure, no claim that three blocks cover all O3-type truths in `C_506(L)`, no claim of an affordable three-block proposer, no claim of general lower bound. Ledger next packet is a local follow-up only.

## Repairs applied (this audit)

- **R-3BO3-1 (note):** Corollary 1 split into proved obstruction + `r=2` numerical existence + `r>2` judgement (non-constructed), removing the unsupported universal existence phrasing.
- **R-3BO3-2 (verifier):** fixed Block A so word cases are actually constructed/checked (20 cases), matching the block description.
- **R-3BO3-3 (note):** made variant-column order explicit in the O3-type definition.

## Residual risks / non-blocking

- C_506(1000) membership for O3 is imported (two-block verifier), not recomputed here; explicitly disclaimed.
- The note gives no affordable `r=3` row-inheritance scheme and no band-specific family; cost section is counting-only, as stated.
- General `r>2` spread-near-copy existence remains judgement/unconstructed (now explicit).

Overall for merge into `optimal-noisy`: **PASS with repairs R-3BO3-1..R-3BO3-3 (repairs applied on this audit branch; rerun+mutate pass).**
