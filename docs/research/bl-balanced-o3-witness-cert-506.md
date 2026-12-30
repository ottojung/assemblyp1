# Finite three-block certificate witness for explicit O3-type truths (#506, exactly `epsilon = 1/20`)

Status: small research note; not audited; not Lean-checked. 2026-12-30, written
against `origin/optimal-noisy`. No leaf label is changed, no merged note is
edited, and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim
carries one of the labels [proved], [finite-checked] or [judgement].

Question (HANDOVER priority 3, #506 M2). Produce one precise, checkable finite
three-block certificate/witness result for an explicit O3-type truth instance
(or a small explicit family), with exact counts/cost and a verifier. This note
does not claim a complete family, no milestone-2 completion, and no general
lower bound.

## 0. Conventions and imported context

[imported, audited] As in [three-block-o3-506.md](three-block-o3-506.md) and
[two-block-certificates-506.md](two-block-certificates-506.md) (audit PASS,
[two-block-certificates-506-review.md](two-block-certificates-506-review.md)).
Read length `L >= 2`, `lambda = L - 1`. `S` is a primitive circular word of
length `h > L` over `{A,C,G,T}`. For a string/sub-pattern `P`, `c_S(P)` is the
number of cyclic anchors `y in Z_h` with `S[y+t] = P_t` at every point of `P`.
A sub-pattern `P` of a window `F` is a certificate of `F` when `c_S(P)=c_S(F)`.
Lemma C2 (two-block note) gives monotonicity `c_S(P) >= c_S(F)` and the
certificate property [imported, audited]. The O3-type obstruction (Proposition
MB / Lemma 1 of `three-block-o3-506.md`) is imported as context: an
`(r,beta)`-spread near-copy window has no certificate made of at most `r`
contiguous blocks of length at most `beta` [proved in source note].

Scope lock: exactly `epsilon=1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates.

## 1. Explicit O3-type witness family (two instances)

[finite-checked] Fix `L=1000`, `lambda=999`, `h=7000`,
`k_S = k_S(h) = min(klog(h), floor(L/2)) = 39` (since `5^39 <= 4^39 * 7000 < 5^40`),
`b = ceil(k_S/3) = 13`. The variant columns are
`a1,a2,a3 = 100,450,800` with separations `350,350 >= b`, and the near-copy
anchors are `p1,p2,p3 = 2000,3500,5000`.

For a seed `sigma`, define `S_sigma` deterministically:
- draw `S_sigma[0..6999]` from `Random(sigma)` over `A,C,G,T`;
- let `Z = S_sigma[0..998]`;
- for `(p,a) in {(2000,100),(3500,450),(5000,800)}` set `S_sigma[p .. p+998] = Z`
  and then advance `S_sigma[p+a]` by one step cyclically in `A,C,G,T`.

The two explicit instances are
`O3a := S_50661` and `O3b := S_50662`.

For `i in {a,b}` let `F_i = O3i[0,999)` and let `F_i^(j)` be the
`lambda`-window of `O3i` starting at `p_j` (`j=1,2,3`). The verifier confirms
for both instances [finite-checked]:
- `O3i` is primitive and has length `7000`;
- `c_{O3i}(F_i) = 1`;
- `F_i^(j)` differs from `F_i` only at column `a_j`, with the intended changed
  letter, so `F_i` is an O3-type (`(r,beta)=(2,350)`) spread near-copy window
  (Definition in `three-block-o3-506.md`);
- `c_{O3i}(F_i^(j)) = 1` for `j=1,2,3` (named near-copies are singleton windows);
- `min_{0 <= s <= lambda-k_S} c_{O3i}(F_i[s:s+k_S]) = 3` (every contiguous
  `k_S`-mer of `F_i` occurs at least 3 times in `O3i`).

## 2. Finite three-block certificate witness

[finite-checked certificate; criterion imported/proved in source note] Define
the explicit three-block pattern
`P_i := {(94, F_i[94,107)), (444, F_i[444,457]), (794, F_i[794,807])}`,
i.e. three contiguous 13-letter blocks of `F_i` at window offsets
`s_j = a_j - floor(b/2) = 94,444,794` (centred on `a1,a2,a3`). The same
39-letter shape has natural offsets `(0,350,700)` relative to window start `94`;
the certificate claim is for this absolute-offset sub-pattern of `F_i` (anchor
`0` in `O3i`).

**Witness result (finite).** For both `i in {a,b}`:
1. `c_{O3i}(P_i) = 1 = c_{O3i}(F_i)`, hence `P_i` is a three-block certificate
   of `F_i` (by Lemma C2 / T3-CERT(1)-(2), imported).
2. `P_i` contains the variant columns `a1,a2,a3`, therefore it excludes the
   named near-copy anchors `p1,p2,p3` (Lemma T3-CERT(3) / Lemma 2(1) of
   `three-block-o3-506.md`, imported).
3. No contiguous `k_S`-mer of `F_i` is a certificate (`min k_S`-mer count is 3,
   not 1).
4. No two-block sub-pattern of `F_i` in the full two-block family
   `T_{k_S}^{D_full(k_S)}(F_i)` is a certificate: exhaustive check over all
   admissible spans `d` and offsets `s` finds minimum two-block count `2`
   (and therefore no count-1 certificate) for both instances.

This is a finite witness for these two explicit O3-type instances only. It does
not assert that the same fixed column choice certifies every O3-type truth, and
it does not assert that three blocks close the O3 branch in general.

## 3. Exact counts and cost

[finite-checked arithmetic/counts]

Parameters (`O3a/O3b`): `L=1000, lambda=999, h=7000, k_S=39, b1=b2=b3=13`.

Two-block full family (for comparison, `k=39`, strict gap `d >= k+1` as in `D_full`):
- total placements in one `lambda`-window: `C(lambda-k+1, 2) = C(961,2) = 461,280`;
- placements whose last block ends at the window end `lambda`: `lambda-k = 960`.

Three-block full family (`k=39`, three contiguous blocks in order, nonnegative gaps):
- total placements in one `lambda`-window: `C(lambda-k+3,3) = C(963,3) = 148,379,361`;
- placements whose last block ends at the window end `lambda`: `C(lambda-k+2,2) = C(962,2) = 462,241`.

Fixed-span three-block family containing the explicit witness (adapted spans
`d1=a2-a1+b2=363`, `d2=a3-a1+b3=713`, block lengths `13,13,13`):
- offsets per window: `lambda-d2+1 = 287` (one pattern per offset).

Per-read cost model for the fixed-span test (word-RAM; standard prefix-sum
accounting, as in Proposition COST of the two-block note) [proved arithmetic /
judgement on implementation form]:
- preprocess three contiguous block-region mismatch prefix sums against a read:
  `O(L)` time, `O(L)` words;
- evaluate one fixed-span offset: `O(1)` (three prefix-sum differences);
- all `287 <= L` offsets for one read: `O(L)`;
- `n` reads: `O(nL)` time and `O(L)` workspace, which matches the scope-lock
  budget. The full three-block family would be `O(L^2)` new placements per end
  column and is not claimed affordable.

The explicit single witness pattern `P_i` itself is a 39-letter equality check
per candidate anchor; this note does not claim a complete proposer that finds
such anchors within the full M2 algorithm.

## 4. Verifier

[finite-checked] [verify_506_bl_balanced_o3_witness_cert.py](verify_506_bl_balanced_o3_witness_cert.py)
(stdlib only, deterministic, `python3 -I`) prints `OK: ...` and exits 0. `--mutate`
makes each block fail (exits 1, prints caught mutation count).

Blocks:
- `[W]` constructs `O3a/O3b`, checks primitivity, `c(F)=1`, one-column
  near-copy differences, near-copy singleton counts, min `k_S`-mer count >= 3,
  and `c(P_i)=1`.
- `[X]` exhaustively checks that no two-block full-family pattern certifies
  `F_i` (minimum count 2) and that the named near-copies are excluded by `P_i`.
- `[C]` checks exact placement/cost counts (combinatorial identities and the
  concrete O3 numbers above).
- `[L]` checks relative links resolve from `docs/research/`.

Not checked: `S in C_506(1000)` by the compacted BEST certificate (imported from
the two-block note/verifier), any affine/proposer claim, any general O3-family
closure claim, and any claim outside `epsilon=1/20`.

## 5. Scope / non-claims

[proved/judgement boundary] This note does not claim: a complete O3 family, a
length-blind affine proposer, a full M2 algorithm, any other noise rate, any
lower bound, or milestone-2 completion. It gives only the finite witness
certificate above for two explicit O3-type instances.

## Ledger

**Question.** Give one precise, checkable finite three-block certificate/witness
result for an explicit O3-type truth instance (or a small explicit family), with
exact counts/cost and a verifier (#506 M2).

**Result.** Two explicit O3-type instances `O3a,O3b` (`L=1000,h=7000,k_S=39`,
variant columns `100,450,800`, seeds `50661,50662`) are constructed
deterministically. For each, the explicit 3-block 39-letter pattern
`P_i = F_i[94,107) union F_i[444,457) union F_i[794,807)` has
`c(P_i)=c(F_i)=1` (certificate), excludes the three named near-copies, while
every contiguous `k_S`-mer has count >=3 and no two-block full-family pattern
certifies (exhaustive minimum count 2). Exact family counts: 2-block full (`D_full`, strict gap)
`C(961,2)=461280` total / `960` at window end; 3-block full (nonnegative gaps)
`C(963,3)=148379361` total / `C(962,2)=462241` at window end; adapted fixed-span
test `287` offsets, `O(L)` per read, `O(nL)` for `n` reads.

**Epistemic class.** [finite-checked] instance construction, counts, certificate,
two-block exhaustion, cost arithmetic. [imported, audited/proved] Lemma C2,
T3-CERT/MB context from two-/three-block notes. [judgement] implementation-form
cost wording only.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular
singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`,
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000,h=7000`.

**Evidence.** `docs/research/bl-balanced-o3-witness-cert-506.md`;
`python3 -I docs/research/verify_506_bl_balanced_o3_witness_cert.py` (OK);
`python3 -I docs/research/verify_506_bl_balanced_o3_witness_cert.py --mutate`
(all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Did not attempt an affordable complete three-block
proposer, a general O3-family closure, or a band-specific family; the full
three-block family is cost-obstructed (`462241` new placements per end column
at this instance).

**Recommended next packet.** A small exact affordability/cost lemma for an
`r`-block inherited-row family specialized to `r=3` with an explicit
`Full_3(H)`-style threshold, or a band-only three-block placement family for
O3/SHADOW-type heads with an `O(nL)` accounting proof/obstruction.

**Branch/commit.** `research/506-s51-bl-balanced-o3-witness-cert-20261230` / see
git log on this branch.
