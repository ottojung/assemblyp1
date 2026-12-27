# Variant-column coverage constraint for O3-type 3-block certificates (#506, exactly `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-27, written against `origin/optimal-noisy`. It sharpens the merged obstruction [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) and builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2) and [three-block-next-506.md](three-block-next-506.md) (Lemma 3). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [judgement]. Links are relative to `docs/research/`.

## Question

State one precise 3-block placement/certificate constraint for O3-type candidate windows in `C_506` (`epsilon = 1/20`), with a finite witness. The target is a small narrowing step: which 3-block placements can possibly certify an O3-type window?

## 0. Imports

As in [three-block-o3-506.md](three-block-o3-506.md) and [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) [imported, audited where stated there]. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. The O3 witness is `S=O3` (`L=1000`, `h=7000`, `k_S=39`, `lambda=999`), primitive and in `C_506(1000)` [numerical, imported], with window `F=S[0,999)` of O3-type: `c(F)=1`, variant columns `(a_1,a_2,a_3)=(100,450,800)`, gap `beta=350 >= k_S`, and explicit 3-block certificate `P_3` of count 1 [numerical, imported].

## 1. Coverage constraint

**Lemma 1 (variant-column coverage constraint).** [proved] Let `F` be an `(r,beta)`-spread near-copy window of `S` with `c(F)=1` and variant columns `a_1 < ... < a_{r+1}`, `r>=1`. Let `P` be any sub-pattern of `F`.

1. *Necessity.* If `c(P)=c(F)` (i.e. `P` is a certificate), then `P` contains every variant column point `(a_i, F[a_i])`, `1 <= i <= r+1`. Equivalently, if some `a_i` lies outside the support of `P`, then `c(P) >= 2 > c(F)`.
2. *Named-near-copy exclusion.* If `P` contains every `(a_i, F[a_i])`, then no named near-copy `F^(i)` is an anchor of `P`. Consequently `c(P)=c(F)=1` iff no `lambda`-window anchor of `S` other than `F` agrees with `P`.
3. *O3 three-block normal form.* Let `r=2` and let `P` be a 3-contiguous-block sub-pattern of `F` of total length `k <= beta`, with blocks `B_1, B_2, B_3` in left-to-right order. Then `c(P)=1` only if each block contains exactly one variant column and, in order, `a_1 in B_1`, `a_2 in B_2`, `a_3 in B_3`. Conversely, any one-per-column placement excludes all three named near-copies.

*Proof.* (1) If `a_i` is outside the support of `P`, then `F^(i)` agrees with `F` at every point of `P` because `F^(i)` differs from `F` only at `a_i` (Definition, [three-block-o3-506.md](three-block-o3-506.md)). Hence the anchor of `F^(i)` is an anchor of `P`, and `c(P) >= c(F) + 1 >= 2` by Lemma C2(1) and distinctness of the named near-copies from `F`. The contrapositive is the certificate condition.
(2) If `P` contains `(a_i,F[a_i])`, then `F^(i)` disagrees with `P` at `a_i`, so `F^(i)` is not an anchor of `P`. The remaining equivalence is Lemma C2(1) plus the definition of certificate.
(3) By (1), a certificate covers all three variant columns. A contiguous block of length `b` covers an interval of width `b-1 <= k-1 <= beta-1`, while `a_{i+1}-a_i >= beta`, so one block cannot cover two variant columns. Three blocks cover three columns, hence each covers exactly one. Since `B_1,B_2,B_3` are disjoint intervals in left-to-right order and `a_1<a_2<a_3`, the only assignment is `a_i in B_i`. The converse is (2). ∎

## 2. Placement count (small finite witness)

**Corollary 2 (one-per-column placement count).** [proved] Under the hypotheses of Lemma 1(3), fix a split `k=b1+b2+b3`, `b_i>=1`, and write `N=lambda-k`.
1. The 3-block placements of this split covering all three variant columns in order are exactly the choices of a start position for `B_i` in `[a_i-b_i+1, a_i] ∩ [0, lambda-b_i]` (`b_i` choices unless clipped by the window boundary), with the other two blocks placed arbitrarily but disjointly and in order around the remaining two columns; equivalently, in gap coordinates, they are exactly placements with `a_1 in B_1, a_2 in B_2, a_3 in B_3`.
2. When every `a_i` is at distance at least `b_i-1` from the window boundary (the O3 witness satisfies this), the number of covering placements for split `(b1,b2,b3)` is `b1*b2*b3`, and the total over all positive splits is
   `sum_{b1+b2+b3=k, b_i>=1} b1*b2*b3 = C(k+2,5)`.
3. This is a strict subset of all `C(N+3,3)` 3-block placements of the same split family (Lemma 3 of [three-block-next-506.md](three-block-next-506.md)), but its selection requires knowing the variant-column locations.

*Proof.* (1) `B_i` covers `a_i` iff its start `s_i` satisfies `s_i <= a_i <= s_i+b_i-1`. (2) Under the boundary condition there are `b_i` starts for `B_i`. The three column intervals are pairwise separated by at least `beta - (b_i-1) - (b_j-1) >= beta - (k-2) >= 2`, so one-per-column blocks are automatically disjoint and ordered. The identity is the standard composition identity `sum_{x1+x2+x3=n, x_i>=1} x1*x2*x3 = C(n+2,5)` (proof: stars-and-bars generatingfunction coefficient; checked in the verifier for the relevant range). (3) is the Lemma 3 count and the fact that the columns are properties of the unknown truth/window, not of the read/estimator input. ∎

## 3. O3 finite witness

[proved + numerical] For the O3 witness (`L=1000`, `lambda=999`, `k_S=39`, `N=lambda-k_S=960`, `(a_1,a_2,a_3)=(100,450,800)`, `beta=350`):
- the boundary condition holds (for `k_S=39` every block length is <=37, while `a_1=100>=36` and `lambda-a_3-1=198>=36`);
- for a fixed split `(b1,b2,b3)`, total 3-block placements are `C(N+3,3)=C(963,3)=148,379,361` and one-per-column placements are `b1*b2*b3` (for the `P_3` split `(13,13,13)` this is `13^3=2197`);
- over all `C(38,2)=703` positive splits, one-per-column placements total `C(k_S+2,5)=C(41,5)=749,398` out of `703*C(963,3)=104,310,690,783` total split-placement pairs;
- `P_3` is one of those one-per-column placements and has `c(P_3)=1` [numerical, imported];
- by Lemma 1(1), every placement that misses at least one variant column is matched by the corresponding named near-copy and therefore cannot be a certificate of `F`; this is the complement of the one-per-column placements within each split.

This does not assert that every one-per-column placement is a certificate: Lemma 1(2) leaves open other windows matching the placement. It gives only the exact necessary placement constraint and its finite count.

## 4. Scope and non-claims

[proved] No claim is made that any one-per-column placement is affordable to select from reads, that variant columns are identifiable in `O(nL)`, that all O3-type truths admit an affordable 3-block certificate family, or that milestone 2 is complete. No other noise rate is considered.

[judgement] Lemma 1(3) sharpens the next-step obstruction: an affordable 3-block rule for O3-type windows would need, on top of fixed-family/sample-union accounting, a data-dependent way to localize or cover all three unknown variant columns with `O(L)` total candidates.

## 5. Verifier

[verify_506_o3_variant_column_coverage.py](verify_506_o3_variant_column_coverage.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim and exits 1.

Blocks:
- **[A]** O3 witness facts: `c(F)=1`, variant columns/spacing, `c(P_3)=1`, `k_S=39`.
- **[B]** Lemma 1(3) finite normal-form witness: for all splits of 39, one-per-column placements are exactly `b1*b2*b3` and disjointness/order are forced by `beta`; total `C(41,5)`.
- **[C]** Lemma 1(1)/(2) structural witness on O3: named near-copies differ only at variant columns; deterministic sample of non-covering placements is matched by the corresponding named near-copy (direct match check), and a deterministic corner/center sample of one-per-column placements excludes the named near-copies (general exclusion by Lemma 1(2); `covering_checked` reported by the verifier) while `P_3` has count 1.
- **[D]** Placement-count arithmetic: `C(N+3,3)` per split, `703` splits, `C(k+2,5)` covering.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give one precise 3-block placement/certificate constraint for O3-type candidate windows in `C_506`, with a finite witness.
- **Result.** Lemma 1: any certificate of an O3-type spread-near-copy window must cover every variant column; covering every variant column excludes the named near-copies and is equivalent to certification exactly when no other window matches. For 3 contiguous blocks of total length `<=beta` on an O3-type window (`r=2`), this forces the one-per-column normal form `a_1 in B_1, a_2 in B_2, a_3 in B_3`. Corollary 2: for a fixed split this gives `b1*b2*b3` covering placements (`C(k+2,5)=749,398` over all splits of `k_S=39`) inside `C(N+3,3)=148,379,361` per-split placements (`703*C(963,3)=104,310,690,783` total split-placement pairs). O3 witness: `P_3` is one-per-column with count 1; every placement missing a variant column is a non-certificate by Lemma 1.
- **Epistemic class.** [proved] Lemma 1, Corollary 2, composition identity check. [numerical] O3 witness facts and $P_3$ count. [imported] Lemma C2, O3 witness construction/membership, Lemma 3 count.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case $O(nL)$); O3 witness parameters $L=1000,h=7000$.
- **Evidence.** `python3 -I docs/research/verify_506_o3_variant_column_coverage.py` (`OK`, `--mutate` fails); cited merged notes; `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No affordable data-chosen one-per-column selector is constructed; the note does not turn the necessary condition into a certificate family.
- **Recommended next packet.** Either (a) a data-dependent candidate-generation rule that provably produces an $O(L)$ superset of one-per-column 3-block placements for O3-type candidate heads/windows from read evidence with a fixed-family/sample-union event, or (b) a precise obstruction showing that any complete O3-type 3-block certificate family requires $\omega(L)$ candidates under the $O(nL)$ accounting constraints.
- **Branch/commit.** `research/506-s51-m2threeblockcert-20261226` (this commit).
