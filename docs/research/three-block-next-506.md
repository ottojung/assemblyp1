# Three-block row inheritance, `Full_3(H)` cost, and a doubly-anchored obstruction for O3-type truths (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-26, written against `origin/optimal-noisy`. It uses [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1), O3 witness, cost obstruction), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma INH, Proposition COST, `Full(H)`), [band-end-anchor-506.md](band-end-anchor-506.md) (affordable end-anchored 2-block family for candidate heads), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

`three-block-o3-506.md` shows that O3-type (`(2,beta)`-spread near-copy) windows need a 3-block certificate (Lemma 1) and that the concrete O3 witness has one (Lemma 2), but the full 3-block family has `Theta(L^2)` new placements per vertex. The small next step here is: make the 3-block inherited-row count and its `Full_3(H)`-style affordability threshold explicit, then test the natural affordable restriction (doubly-anchored, `O(L)` per vertex/head) against O3-type windows. This is a narrowing step: it gives one exact affordable 3-block subfamily and one exact obstruction showing that subfamily does not cover O3-type truths whose variant columns avoid the fixed anchors.

## 0. Conventions

As in [three-block-o3-506.md](three-block-o3-506.md) and [two-block-certificates-506.md](two-block-certificates-506.md) [imported, audited]. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. `k = k(H) = min(klog(H), floor(L/2))`, `V = 2H`, `rho = 3307/3136`, `m_2 = B(k, e_2, 8192 H L^2)`, `e_2 = 1/(5H)`.

A contiguous 3-block shape of total length `k = b1+b2+b3` is
`Sigma_{d2,d3}(k) = [0,b1) U [d2-b2,d2) U [d3-b3,d3)`,
valid when `b1+b2 <= d2 <= d3-b3` and `d3 <= lambda`. The `(k,d2,d3)`-pattern of a string `F` at offset `s` is `F|_{s + Sigma_{d2,d3}(k)}` (natural placement), valid when `s + d3 <= lambda`. Write `N := lambda-k >= 0`.

## 1. Three-block row inheritance and placement counts

**Lemma 3 (3-block placement count and row inheritance).** [proved; verifier [A]] Let `N=lambda-k`.

1. *Total placements in one window.* The valid `(s,d2,d3)` placements are in bijection with nonnegative integer gaps `(g0,g1,g2,g3)` with `g0+g1+g2+g3 = N` by `g0=s`, `g1=d2-b2-s-b1`, `g2=d3-d2-b3`, `g3=lambda-s-d3`; hence there are `C(N+3,3)` of them.
2. *New placements under a one-column shift.* For `G' = G[1,lambda)b`, the pattern of `G'` at `(s,d2,d3)` equals the pattern of `G` at `(s+1,d2,d3)` whenever `s+d3 <= lambda-1` (`g3 >= 1`), and is new only when `s+d3 == lambda` (`g3 == 0`). The new placements are in bijection with `g0+g1+g2 = N`, hence are `C(N+2,2)`.
3. *Row decomposition.* For fixed offset `s` (`0 <= s <= N`), the new patterns are those with `d3=lambda-s` and `b1+b2 <= d2 <= lambda-s-b3`, i.e. `g1+g2 = N-s`, count `N-s+1`; and `sum_{s=0}^{N} (N-s+1) = C(N+2,2)`.
4. *Per-vertex work form.* Therefore a 3-block row-minimum relay (the `r=3` analogue of Lemma INH of the two-block note) needs `C(N+2,2) = Theta(L^2)` new pattern estimates per vertex/head, distributed as `N-s+1` over row `s`, in contrast to `C(N+1,1)=N+1 = Theta(L)` for two blocks.

*Proof.* (1)-(3) are the gap bijection; the displayed sum is the standard identity `sum_{j=1}^{N+1} j = C(N+2,2)`. (4) is (2)-(3) plus the same inheritance argument as Lemma INH [imported, audited]: a pattern that does not use the new last column is identical (after shifting) to a pattern of the previous window, so only `g3==0` placements are new. ∎

## 2. `Full_3(H)` affordability threshold (obstruction)

**Proposition 3C (3-block full-family cost threshold).** [proved arithmetic; numerical table; verifier [B]] Assume the XREP-2 prefix-sum relay accounting (Proposition COST of the two-block note, imported). A 3-block full-family row test at scale `H` has `C(N+2,2)` new patterns per vertex/head, so the per-read relay term for `<= 4V` vertices/heads (the same vertex budget shape as XREP-2) is at least
`4V * C(N+2,2) * 3 = 12H * (L-k+1) * (L-k) >= 12H * (L-k)^2` operations per read (using `V=2H` and `C(N+2,2)=(N+2)(N+1)/2=(L-k+1)(L-k)/2`; 3 operations per pattern), before class tables and exact arithmetic. With the same sample family size bound as (G_2) but with 3-block patterns (`h L^3/6 + ... <= h L^3` for `L>=400`), a Bernstein sample `m_3 = B(k, e_2, 8192 H L^3)` (fixed-family event over all natural 3-block placements) has failure `<= 2^-12`. This gives the explicit normalized threshold shape
`Full_3(H):  (L^2/2) * rho^{k(H)} * bitlen(H L) <= kappa * H`,
the same as `Full(H)` (`L * rho^{k(H)} * bitlen(H L) <= kappa * H`) with the 2-block per-vertex count `L` replaced by the 3-block count `L^2/2` (and the sample union size larger by one `L` factor, which only strengthens the obstruction).

For `kappa=32` (the 2-block normalization) at `L=1000`, on the grid `H = L*2^j` (`j>=1`), `Full(H)` first holds at `H=8000` (`j=3`) while `Full_3(H)` is false through `H=16,384,000` (`j=14`) and first holds at `H=32,768,000` (`j=15`) [numerical, verifier [B]]. Thus the 3-block full family becomes affordable 12 doublings (a factor 4096 in `H`) above the 2-block full family at this `L`. For $L>=400$ the same $L/2$ factor makes `Full_3(H)` strictly stronger than `Full(H)`. Consequently the full 3-block inherited-row family is not affordable in the band and is far beyond the 2-block full regime.

*Proof/calculation.* The count is Lemma 3. Replacing the 2-block per-vertex new-pattern count `|D| <= L` by `C(N+2,2) ~ L^2/2` in Proposition COST(1) multiplies the relay term by `~L/2`; replacing the fixed-family union size `hL^2` by `hL^3` multiplies the sample by one `L` factor. The threshold is the same algebraic comparison with these two `L` factors. Verifier [B] evaluates the exact normalized inequality for representative `(L,H)` and confirms failure in the stated range. ∎

[The threshold is an affordability obstruction in the XREP-2 accounting sense; it is not a lower bound against all possible algorithms.]

## 3. Affordable doubly-anchored 3-block subfamily and O3 obstruction

**Definition (doubly-anchored 3-block family).** [definition] Fix a split `k=b1+b2+b3` with `b_i>=1`. For a `lambda`-window `F`, let
`DA_{k,b1,b2,b3}(F) := { F|_{[0,b1) U [d-b2,d) U [lambda-b3,lambda)} : b1+b2 <= d <= lambda-b3 }`.
The left and right blocks are fixed at the window ends; only the middle block moves. Its size is `N+1 = lambda-k+1 <= L-k`.

**Lemma 4 (doubly-anchored 3-block family: affordable and sound).** [proved] `|DA_{k,b1,b2,b3}(F)| = N+1`. The same prefix-sum/union-bound argument as Lemma EA-cost of [band-end-anchor-506.md](band-end-anchor-506.md) applies: a fixed family of size `<= 3V (N+1) <= 6HL` over all candidate heads has Bernstein-union failure `<= 2^-12` at sample `m_2 = B(k,e_2,8192HL^2)`, and costs `3L + 3(N+1)` word operations per read per head (`<= 36HL` per read over `<=3V` heads). On that uniform event, a minimizer/refuter selected from `DA` is a certificate/refutation by Lemma C2 exactly as in Lemma EA-select.

*Proof.* Count: `d` ranges over `N+1` values. Cost/failure: identical to EA-cost with the same per-head family size bound `L-k+1 <= L` and the same `k`-point patterns; the right block is fixed so the prefix-sum pass is unchanged. Soundness is Lemma C2(4). ∎

**Lemma 5 (doubly-anchored obstruction for O3-type windows).** [proved; verifier [C]] Let `F` be an `(r,beta)`-spread near-copy window with variant columns `a_1 < ... < a_{r+1}` (`r>=2`). A 3-block sub-pattern `P` of `F` is matched by some near-copy `F^(i)` (hence has `c(P) >= 2 > c(F)=1`) whenever some variant column `a_i` lies outside the union of the three blocks of `P`. In particular, for the doubly-anchored family `DA_{k,b1,b2,b3}(F)`:

1. if `a_1 >= b1`, `a_{r+1} < lambda-b3`, and `k <= beta` (so `b2 <= k <= beta`), then by ordering `a_i >= a_1 >= b1` and `a_i <= a_{r+1} < lambda-b3` for all `i`, so block 1 and block 3 miss every variant column. The single middle block has length `b2 <= beta` while distinct variant columns are separated by `>= beta`, so it can cover at most one variant column; hence for $r=2$ at least two of the three variant columns lie outside the whole pattern, and every member of `DA` misses some variant column and has count `>=2`;
2. for the concrete O3 witness (`r=2`, `a_1=100,a_2=450,a_3=800`, `lambda=999`, `k=b1+b2+b3=39`, $b_1=20,b_2=6,b_3=13$ as in the note's split) we have $a_1=100 >= 20=b_1$ and $a_3=800 < 986=lambda-b_3$, and no middle block of length $6$ can cover any $a_i$ simultaneously with another; moreover even allowing the best split and best middle position, every doubly-anchored 3-block pattern misses at least one of $100,450,800$ and has count $>=2$ [numerical exhaustive check over all splits and middle positions].

*Proof.* If $a_i$ is outside every block of $P$, then $F^{(i)}$ agrees with $F$ on $P$ because $F^{(i)}$ differs from $F$ only at $a_i$; hence $c(P)>=2$. For (1), $a_1>=b_1$ and ordering give $a_i >= a_1 >= b_1$ for all $i$, while $a_{r+1}<\lambda-b_3$ and ordering give $a_i <= a_{r+1} < \lambda-b_3$ for all $i$; thus both fixed end blocks miss every variant column. Since distinct variant columns are separated by $>=\beta$ and $b_2 <= k <= \beta$, the single middle block can cover at most one variant column. For $r=2$ this leaves at least two of the three variant columns uncovered (equivalently, the middle block cannot cover both $a_1$ and $a_3$ because $a_3-a_1 >= 2\beta > b_2$, and $a_2$ may or may not be covered). This is the same column-miss argument as Lemma 1, applied to the fixed end anchors. (2) is the finite verification: for every split $b_1+b_2+b_3=39$ and every admissible middle position, the union of the three blocks misses some element of $\{100,450,800\}$; the verifier also confirms the resulting cyclic count $>=2$ on O3. ∎

## 4. Consequence / narrowing

[proved + numerical] Combining Lemma 3/Proposition 3C with Lemma 5:

- The 3-block **full inherited-row** family is strong enough in shape to contain the O3 certificate (Lemma 2 gives an explicit member), but it is not affordable by the XREP-2 relay accounting below the `Full_3` threshold (Proposition 3C), which is far beyond the 2-block full regime and false in the checked band/large range.
- The 3-block **doubly-anchored** family is affordable (`O(L)` per vertex/head, Lemma 4) but is obstructed on O3-type windows whose extreme variant columns lie away from both ends (Lemma 5; O3 is an explicit witness).

This narrows the O3-type next step to a search for an affordable 3-block family that is neither full-row nor fixed-end-anchored in this way: e.g. a data-chosen anchor/placement rule with a provably small candidate set, or a band-specific family using the run/head structure. No such family is constructed here.

## 5. Verifier

[verify_506_three_block_next.py](verify_506_three_block_next.py) (stdlib, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim, prints `MUTATE: FAIL`, exits 1.

Blocks:
- **[A]** Lemma 3 gap identities and row-decomposition counts for $r=2,3$.
- **[B]** `Full_3(H)`/cost arithmetic: 2-block vs 3-block new-pattern counts and threshold checks.
- **[C]** Lemma 5 on O3: every doubly-anchored 3-block split/position misses a variant column and has count >=2; the actual O3 certificate remains count 1.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

**Question.** Give one precisely stated next step narrowing O3-type truths by a 3-block certificate or obstruction (after three-block-o3-506).

**Result.** Lemma 3 gives the exact 3-block row-inheritance count: $C(N+2,2)=\Theta(L^2)$ new placements per vertex/head (`N=lambda-k`). Proposition 3C gives the corresponding `Full_3(H)` affordability obstruction (full 3-block row relay is $~L/2$ times the 2-block relay and fails far above `Full(H)`). Lemma 4 gives an affordable doubly-anchored 3-block subfamily ($O(L)$ per vertex/head). Lemma 5 shows this affordable subfamily is obstructed on O3-type windows whose extreme variant columns avoid the two fixed end anchors (O3 verified exhaustively over all splits/positions).

**Epistemic class.** [proved] Lemma 3, Lemma 4, Lemma 5(1), cost-form algebra. [numerical] `Full_3(H)` range checks and O3 exhaustive split/position check. [judgement] affordability interpretation / no-lower-bound caveat.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length spectrum fibre, unknown $h>=L>=2$, common $L$, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case $O(nL)$). The O3 witness uses $L=1000$, $h=7000$.

**Evidence.** `docs/research/three-block-next-506.md`; `python3 -I docs/research/verify_506_three_block_next.py` (`OK`); `python3 -I docs/research/verify_506_three_block_next.py --mutate` (fails); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** No affordable full 3-block inherited-row family below `Full_3(H)`; no doubly-anchored (start+end fixed) 3-block certificate for O3-type windows with extreme variant columns away from ends.

**Recommended next packet.** A data-chosen 3-block placement rule for O3-type candidate heads/windows that selects $O(L)$ candidate (anchor, middle) positions from the reads (e.g. from rare $k$-mer/2-block witnesses or from variant-column localization) with a proved fixed-family/sample-union event; or a proof/obstruction that no $O(L)$-candidate 3-block family is complete for all O3-type truths in $C_506(L)$.

**Branch/commit.** `research/506-s51-threeblocknext-20261226` (this commit).
