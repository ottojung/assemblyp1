# O3 three-block certificate followup4: a 4th-near-copy obstruction for small 3-block certs (#506, exactly `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy`. It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md) (one-per-column normal form), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) and [three-block-next-506.md](three-block-next-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical]. Links are relative to `docs/research/`.

## Question

Give a concrete O3-type subfamily/gap not yet certified: either a small exact three-block certificate with explicit witness/constants, or a fail-closed obstruction.

## 0. Imports

As in [three-block-o3-506.md](three-block-o3-506.md) / [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md) [imported, audited where stated there]. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F` [imported from [two-block-certificates-506.md](two-block-certificates-506.md)]. An `(r,beta)`-spread near-copy window `F` has `c(F)=1` and `r+1` other `lambda`-windows differing from `F` at exactly one variant column each, with variant columns separated by `>=beta`; O3-type means `r=2`.

## 1. Witness O3G4

[definition + numerical] Let `L=1000`, `lambda=999`, `h=7000`, `k_S = k_S(h,L)=min(klog(h), L/2)=39`, `beta=350`. Define `S = O3G4` as the length-`7000` word over `{A,C,G,T}`: start from `Random(50661)` fill, set `Z=S[0,1000)`, then for each `(pos,off) in {(1500,600),(3000,100),(4500,450),(5800,800)}` place a copy of `Z` at `pos` and advance `S[pos+off]` cyclically in `A,C,G,T`. The copy positions are pairwise separated by at least 1300, so the four `L`-windows do not overlap. Let `F = S[0,999)`.

Verified facts [numerical, verifier [A]]:
- `S` is primitive, `c(F)=1`.
- `F1=S[3000,3999)` differs from `F` only at column `a1=100`; `F2=S[4500,5499)` only at `a2=450`; `F3=S[5800,6799)` only at `a3=800`. Thus `F` is O3-type (`r=2`) with variant columns `(100,450,800)` and gap `beta=350 >= k_S`.
- `G4=S[1500,2499)` differs from `F` only at column `g4=600`. `G4` is not one of the named near-copies `F1,F2,F3` (it differs at 600, not at 100/450/800).

This is the same O3 mechanism as [three-block-o3-506.md](three-block-o3-506.md) plus one extra one-column near-copy at column 600.

## 2. Small 3-block obstruction

**Lemma 4 (fourth-near-copy obstruction for small contiguous 3-block certificates).** [proved + numerical] Let `F` be an O3-type window in a primitive circular word `S` with variant columns `a1<a2<a3`, gap parameter `beta`, and suppose `S` has another `lambda`-window anchor `G` with `G != F` and `G` differing from `F` only at a column `g` not equal to `a1,a2,a3`. Let `P` be any 3-contiguous-block sub-pattern of `F` of total length `k <= beta` whose support does not contain `g`. Then `c(P) >= 2`.

For the explicit witness `O3G4` (`a1,a2,a3,g4 = 100,450,800,600`, `beta=350`, `k_S=39`):
1. Every contiguous 1- or 2-block sub-pattern of `F` of total length `<= k_S` has count `>=2` (Lemma 1 of [three-block-o3-506.md](three-block-o3-506.md): a contiguous block of width `<=k_S-1 < beta` covers at most one variant column, so 1 or 2 blocks miss a variant column and the corresponding named near-copy matches). [proved; structural gap check in verifier [D]]
2. Every one-per-column 3-contiguous-block sub-pattern of `F` of total length `k_S=39` misses `g4=600`, hence is matched by `G4`: for any split `b1+b2+b3=39` and any block covering `a2=450` with length `b2 <= 37`, the block lies within `[a2-(b2-1), a2+(b2-1)] subset [414,486]`, which is disjoint from `600` (distance `114`); similarly a block covering `a3=800` lies within `[764,836]` (distance `164`), and a block covering `a1=100` lies within `[64,136]`. [proved; arithmetic verified in [B]]
3. Exhaustively over all positive splits `b1+b2+b3=39` and all `b1*b2*b3` one-per-column placements (`C(41,5)=749398` placements total), `G4` matches every placement. [numerical, verifier [C]]
4. Therefore no 1-, 2-, or 3-contiguous-block certificate of `F` of total length `<= k_S` exists. [proved from (1)-(3) and the one-per-column normal form]

*Proof.* For (1), Lemma 1 / coverage normal form: a block of width `<=k_S-1 < beta <= a_{i+1}-a_i` covers at most one variant column. For a 3-block pattern of total length `<=k_S`, if it misses a variant column `a_i` then named near-copy `F^(i)` matches it. If it covers all three variant columns, the one-per-column normal form applies (Lemma 1(3) of [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md)); by (2),(3) the support misses `g4` and `G4` differs from `F` only at `g4`, so `G4` agrees with `F` on the whole pattern and is an anchor. In all cases `c(P) >= c(F)+1 = 2`. QED.

## 3. What this does and does not show

[proved scope] The obstruction is local to contiguous 3-block patterns of total length `<= k_S` (the XREP/EA budget regime). It shows the Lemma 2(1) "no other window matches the chosen variant columns" condition is not automatic for O3-type windows: an extra one-column near-copy outside the three variant columns can defeat every small one-per-column 3-block certificate without defeating the O3-type classification.

It does **not** claim:
- no 3-block certificate exists at all (a larger-budget or non-contiguous pattern might include column 600 and exclude G4);
- no affordable 3-block family exists for this witness or for O3-type truths in `C_506(L)`;
- any lower bound, band closure, or milestone-2 completion;
- C_506 membership of `O3G4` beyond the properties checked here (primitivity and `c(F)=1` are checked; the full C_506 compacted-BEST condition is not checked by this verifier).

## 4. Verifier

[verify_506_o3_three_block_cert4.py](verify_506_o3_three_block_cert4.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim per block and exits 1.

Blocks:
- **[A]** Witness structure: `h,L,k_S,c(F)=1`, primitivity, exact one-column diffs for F1/F2/F3/G4.
- **[B]** Distance argument: for every split `b1+b2+b3=39`, every one-per-column block lies away from column 600.
- **[C]** Exhaustive obstruction: all `749398` one-per-column placements of total length 39 are matched by G4.
- **[D]** Structural 1/2-block gap argument (`k_S-1 < beta`, variant gaps `>=beta`).
- **[E]** 3-point control: the three variant points alone are matched by G4; adding column 600 excludes G4.
- **[L]** Relative links resolve.

## Ledger

- **Question.** Give a concrete O3-type subfamily/gap not yet certified by a small exact three-block certificate, with explicit witness/constants or a fail-closed obstruction.
- **Result.** Fail-closed obstruction. Explicit witness `O3G4` (`L=1000,h=7000,k_S=39,beta=350`) is O3-type with variant columns `100,450,800` and an extra one-column near-copy `G4` at column `600`. Every 1-/2-contiguous-block pattern of total length `<=k_S` misses a variant column (gap argument), and every 3-contiguous-block one-per-column pattern of total length `<=k_S` misses column `600` and is matched by `G4`; exhaustively all `749398` one-per-column split/placement choices for total length 39 are matched by `G4`. Therefore no 1/2/3-contiguous-block certificate of total length `<=k_S` exists for this O3-type witness.
- **Epistemic class.** [proved] obstruction argument from Lemma 1/coverage normal form + G4 distance argument. [numerical] O3G4 witness structure, `c(F)=1`, primitivity, exhaustive 749398-placement G4 match.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre context, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$); witness parameters `L=1000,h=7000`.
- **Evidence.** `docs/research/o3-three-block-cert4-506.md`; `python3 -I docs/research/verify_506_o3_three_block_cert4.py` (`OK`); `python3 -I docs/research/verify_506_o3_three_block_cert4.py --mutate` (fails). `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No affordable 3-block selector constructed; no C_506 compacted-BEST membership check for O3G4 in this verifier.
- **Recommended next packet.** Either (a) certify a concrete O3-type subfamily where a 3-block one-per-column certificate is provably forced (a no-other-window-matching condition, with explicit constants), or (b) show a 4-block small-certificate for `O3G4` / characterize when an extra near-copy defeats all 3-block budget certificates.
- **Branch/commit.** `research/506-o3-three-block-cert4-20261231` (this commit).
