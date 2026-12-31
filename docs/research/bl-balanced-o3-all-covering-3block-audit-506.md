# Audit: all variant-covering (13,13,13) O3 three-block obstruction (#506 M2, exactly `epsilon = 1/20`)

Status: independent audit note (not Lean-checked). 2026-12-31.
Audited target: commit `b38d5fce1` ("research: add all-covering O3 3-block
obstruction for #506 M2") in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family2_506`,
files
`docs/research/bl-balanced-o3-all-covering-3block-obstruction-506.md` and
`docs/research/verify_506_bl_balanced_o3_all_covering_3block_obstruction.py`.
No M2 closure, no proposer, no lower bound, no other noise rate.

Scope lock (inherited): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum
fibre truth of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates.

## Verdict

PASS (defensible, scoped). The audited claim is correct within its stated
scope: for the O3a-parameter O3-type witness, no variant-covering `(13,13,13)`
three-block subpattern is an unconditional O3-type family certificate. The
original verifier passes and its `--mutate` mode catches all 4 blocks (exit 1).
An independent audit verifier reproduces the key claims and its `--mutate`
mode exits 1.

## What was checked

- [finite-checked] Independent reconstruction of `O3a` (`S_50661`, `L=1000`,
  `h=7000`, `lambda=999`, `k_S=39`, columns `100,450,800`, anchors
  `2000,3500,5000`, `Q=1001`): primitive, `c_{O3a}(F)=1` for `F=S[0:999)`,
  named near-copy windows differ from `F` only at `100,450,800` respectively
  and each has cyclic count 1.
- [proved/finite-checked] Variant-covering `(13,13,13)` structure: exactly
  `13^3=2197` one-per-block covering patterns `s_j in {a_j-B+1,...,a_j}`,
  spacing `350>13` forces one-per-block coverage, centred pattern
  `(94,444,794)` present.
- [finite-checked, exhaustive] For every covering pattern `P`, the explicit
  stranger-anchor modification `O3a*_P` (copy `F[s+i]` to `S[Q+s+i]` for
  `s in {s1,s2,s3}`, `i=0..12`, 39 positions in `[1089,1813]`) is primitive,
  has `c_{O3a*_P}(F)=1`, keeps the three named near-copy windows singleton and
  differing from `F` only at `100,450,800`, excludes named near-copies as
  P-anchors (variant columns covered), and makes `Q=1001` a P-anchor. Hence
  `c_{O3a*_P}(P) >= 2 > 1 = c_{O3a*_P}(F)`.
- [finite-checked, sample] `min_{0 <= s <= lambda-k_S} c(F[s:s+k_S]) >= 3`
  for O3a baseline and three representative `O3a*_P` instances (min, centred,
  max offset), matching the original note's sample claim.
- [proved/finite-checked] Non-covering exclusion: example pattern
  `(0,444,794)` misses `a1=100` and is matched by named near-copy anchor
  `p1=2000` while covered-column near-copy `p2=3500` is excluded. The
  one-line proof in the note is sound (named near-copy differs from `F` only
  at `a_j`).
- [judgement] Scope/label hygiene: the note is marked not audited / not
  Lean-checked, does not claim M2 closure, does not claim no other 3-block
  certificate for a particular `O3a*_P`, does not claim C_506 membership for
  `O3a*_P` by compacted BEST, and does not generalise outside `epsilon=1/20`.

## Findings

- No false claim found in the audited scope.
- Minor scope note (no repair required): "O3-type instance `O3a*_P`" is used
  structurally (the checked O3 witness invariants hold). `S in C_506(1000)` for
  `O3a*_P` is explicitly listed as not checked; this prevents promoting the
  construction to a C_506-membership claim but does not affect the stated
  all-covering (13,13,13) obstruction.
- Minor reproducibility note (no repair required): the audited note names
  merged-context files (`bl-balanced-o3-witness-cert-506.md`,
  `bl-balanced-o3-family-obstruction-506.md`) that are not present in this
  worktree; the original verifier distinguishes text references from required
  local files and passes here.

## Evidence

- Original note: `docs/research/bl-balanced-o3-all-covering-3block-obstruction-506.md`
  (commit `b38d5fce1`).
- Original verifier:
  `python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_obstruction.py`
  (PASS, in source worktree).
- Original verifier mutation:
  `python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_obstruction.py --mutate`
  (exit 1, `4/4` blocks caught).
- Independent audit verifier:
  `python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_audit.py`
  (PASS).
- Independent audit verifier mutation:
  `python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_audit.py --mutate`
  (exit 1, all blocks caught).

## Non-claims

No M2 closure. No complete O3 family. No length-blind affine proposer. No
claim that any particular `O3a*_P` has no other 3-block certificate. No C_506
compacted-BEST membership check for `O3a*_P`. No other noise rate. No lower
bound.
