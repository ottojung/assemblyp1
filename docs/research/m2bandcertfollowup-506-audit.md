# Audit: O3-type affordable 3-block obstruction packet (#506 M2)

Status: independent audit note (read-only review). 2026-12-27.

Target: `origin/research/506-s51-m2bandcertfollowup-20261226` at
`2c546217d98f252dfcf9e0664c2429c41a895395` ("Add O3-type affordable 3-block
obstruction packet note (#506 M2)"). Audited against base
`origin/optimal-noisy` (`f91c8183` as stated by the note; target commit is a
descendant of `origin/optimal-noisy`, merge-clean/fast-forward).

Audited files (on target commit):
- `docs/research/o3-three-block-affordable-obstruction-506.md`
- `docs/research/verify_506_o3_three_block_affordable_obstruction.py`

Context read: `docs/research/joint-input-linear-goal-506.md`, merged
[two-block-certificates-506.md](two-block-certificates-506.md),
[three-block-o3-506.md](three-block-o3-506.md),
[three-block-next-506.md](three-block-next-506.md), and
[twoblockcertsband-506.md](twoblockcertsband-506.md). `HANDOVER.md` was
requested by the packet but is not present in this worktree or on
`origin/optimal-noisy`; no audit claim depends on it.

## Scope-lock check

PASS. The note is scoped to milestone 2 / issue #506 only: exactly
`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`, common variable read length `L`,
`n` iid uniform-start oriented reads, estimator receives neither `h` nor `B`,
target `N_A <= C N^*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`,
worst-case word-RAM `O(nL)`. No other noise rate, no fixed-`L` extension, no
known-length-only claim, no heterogeneous lengths, no practical-engineering
claim, and no exact leading constant claim. Section 3 gives explicit
non-claims (no affordable 3-block family for all O3-type heads, no
data-chosen-anchor impossibility, no band closure, no proposer row, no lower
bound, no milestone-2 completion, no result outside the stated class).

## Claim-precision / epistemic labels

PASS. The note distinguishes `[proved]`, `[numerical]`, `[judgement]`, and
`[imported]` (including imported/audited provenance). Lemma A is marked
[proved] (prefix-sum accounting + Bernstein-union argument, with C2 soundness
imported). Lemma B is marked [proved] (variant-column gap/pigeonhole argument).
Corollary C is marked [proved + numerical] and separates the imported numerical
O3 facts / `Full_3` arithmetic from the logical obstruction. The ledger repeats
the split. "Open"/"not constructed here" is used for the data-chosen anchor
direction; no theorem/closure is claimed.

## Mathematical spot checks

- Lemma A(1)-(3): family size `M <= L` gives per-read per-head `O(L+M)` after
  one `3L` prefix-sum pass; over `<=3V` heads this is `O(VL)=O(HL)` per read,
  matching the imported two-block/DA accounting shape. The fixed-family union
  bound is `<= (6HL)*2/(8192*H*L^2) = 12/(8192*L) <= 3/819200` for `L>=400`,
  which is far below `2^-12` (the note's stated bound is loose but true). The
  certificate/refutation consequence is correctly delegated to Lemma C2.
- Lemma B: contiguous block of length `b2 <= beta` spans width `b2-1 <= beta-1`,
  so it can cover at most one point from any set with spacing `>=beta`; this
  justifies the "at most one remaining variant column" step. The proof uses only
  spacing and `k<=beta`.
- Corollary C / O3 instance: for `L=1000, h=7000, k_S=39`, endpoints give
  `b1<=37`, `b3<=37`, so fixed DA end blocks `[0,b1)` and `[999-b3,999)` miss
  all three variant columns `(100,450,800)` for every split; the middle block
  cannot cover two columns separated by 350. This matches Lemma B(3).
- Cost witness: `N = lambda-k_S = 960`, `C(N+2,2)=462241`, and the
  `Full`/`Full_3` first-hold values `H=8000` / `H=32,768,000` at `L=1000`
  match the imported three-block-next/verify_506_three_block_next result and
  the verifier's exact integer comparison.

No mathematical error found.

## Verifier audit

PASS. I ran the target verifier from the target commit (files extracted into a
clean check context alongside existing `docs/research` references):

- `python3 -I docs/research/verify_506_o3_three_block_affordable_obstruction.py`
  -> `OK` (blocks A-E/L all pass).
- `python3 -I docs/research/verify_506_o3_three_block_affordable_obstruction.py --mutate`
  -> all 5 blocks failed as expected, exit 1.

Block coverage is appropriate for the claimed finite/numerical parts:
- A: O3 witness facts (`h,L,k_S,b3`, primitivity, `c(F)=1`, diffs, `c(P_3)=1`).
- B: Lemma A union-bound arithmetic and per-head op bound.
- C: exhaustive DA splits/positions on O3 (`675583` checks) confirming every
  middle position leaves a variant column uncovered and `count >= 2`; positive
  control `c(P_3)=1`.
- D: `C(N+2,2)` and `Full`/`Full_3` threshold comparison.
- L: relative links resolve.

Minor transparency nit (not a correctness failure): block C enforces
`all_count_ge2` and `all_miss` (some uncovered column for every checked case)
and checks the structural `misses_all_three => middle covers <=1` implication,
but it does not separately report/assert the stronger prose claim "fixed end
blocks miss all three variant columns for every split" as a named boolean. The
claim is arithmetically immediate from `b1,b3 <= 37` and is consistent with the
exhaustive count result.

## Merge cleanliness

PASS. `2c546217` is a descendant of `origin/optimal-noisy`
(`git merge-base --is-ancestor origin/optimal-noisy 2c546217` true). The commit
adds only the two new research files; no existing file is modified.

## Verdict

PASS (no blocking repairs).

Recommended non-blocking nits:
- In Lemma A(2), "Lemma 4 of the imported notes" is slightly ambiguous; naming
  `three-block-next-506.md` Lemma 4 explicitly would be clearer.
- In verifier block C, optionally emit/assert `fixed_ends_miss_all_three` for
  every split to mirror Corollary C(2) more directly.
