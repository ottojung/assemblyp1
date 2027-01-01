# No-end-hit interior O3 subfamily: interior-extremes-fixed 3-block certificate and DA obstruction (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-01, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert9-20270101`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2, O3 witness), [three-block-next-506.md](three-block-next-506.md) (DA family, Lemma 4, Lemma 5), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B, Corollary C), [o3-three-block-cert2-506.md](o3-three-block-cert2-506.md) (end-hit DA certificate), [o3-three-block-cert6-506.md](o3-three-block-cert6-506.md) (interior middle+right fixed, left sliding), and [o3-three-block-cert8-506.md](o3-three-block-cert8-506.md) (interior left+middle fixed, right sliding). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Give a concrete O3-type subfamily/gap not yet certified after the obstruction/end-hit/one-end-hit and interior-two-hit notes: the no-end-hit case where the two fixed interior anchors cover the two extreme variant columns `a_1,a_3` and the middle block slides to cover `a_2` (a certificate shape distinct from cert6 ITL and cert8 ILMR), with an exact 3-block certificate and explicit witness/constants or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a 3-block sub-pattern containing `(a_1,F[a_1]),(a_2,F[a_2]),(a_3,F[a_3])` certifies `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. Lemma A (obstruction note): any fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` for `<=6HL` fixed patterns). Lemma B: if the two fixed blocks cover at most one variant column, every member of that fixed-two-anchor family has count `>=2`. Cert6 (ITL): fixed middle+right cover `a_2,a_3`, left slides. Cert8 (ILMR): fixed left+middle cover `a_1,a_2`, right slides.

## 1. No-end-hit geometric gap

**Definition (no-end-hit for a split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b1+b2+b3` (`b_i>=1`). The window is *no-end-hit* for split `(b1,b2,b3)` when
`a_1 >= b_1` and `a_3 < lambda - b_3`.
Equivalently neither extreme variant column is covered by the corresponding DA end block: `a_1` is not in `[0,b1)` and `a_3` is not in `[lambda-b3,lambda)`.

**Lemma J (DA fail-closed on no-end-hit).** [proved] If `F` is no-end-hit for `(b1,b2,b3)`, then:

1. The DA fixed end blocks `[0,b1)` and `[lambda-b3,lambda)` cover no variant column: the uncovered set is `{a_1,a_2,a_3}` before placing the middle block.
2. Therefore Lemma B applies (the two fixed blocks cover zero variant columns): for every admissible DA middle block `A2(d)`, `c(F|_{[0,b1) U A2(d) U [lambda-b3,lambda)}) >= 2 > c(F)`. No member of `DA_{k,b1,b2,b3}(F)` is a certificate of `F`.

*Proof.* (1) `a_1 >= b1` means `a_1` is not in `[0,b1)`; `a_2 >= a_1+beta >= b1+beta > b1` so `a_2` is not in `[0,b1)`; `a_3 >= a_2+beta > b1` so `a_3` is not in `[0,b1)`. `a_3 < lambda-b3` means `a_3` is not in `[lambda-b3,lambda)`; `a_2 <= a_3-beta < lambda-b3-beta < lambda-b3` so `a_2` is not in `[lambda-b3,lambda)`; `a_1 < a_2 < lambda-b3` so `a_1` is not in `[lambda-b3,lambda)`. (2) is Lemma B(3) [imported]: the two fixed blocks cover zero variant columns, and the one sliding middle block has width `b2-1 <= beta-1 < beta <= a_{i+1}-a_i`, so it covers at most one variant column, leaving at least two uncovered; hence `c(P)>=2` for every DA member.  QED.

## 2. Interior-extremes-fixed / middle-sliding certificate family

**Definition (ILRM family).** [definition] Fix a split `k=b1+b2+b3`, `b_i>=1`, a fixed interior left block `A1=[p1,p1+b1)` and a fixed interior right block `A3=[p3,p3+b3)` with `0 <= p1`, `p1+b1 <= p3-b2`, `p3+b3 <= lambda`. Let the middle block slide: `A2(d)=[d,d+b2)`, for integer `d` with `p1+b1 <= d <= p3-b2`. Define
`ILRM_{b1,b2,b3,p1,p3}(F) := { F|_{A1 U A2(d) U A3} : d admissible }`.

This is the interior-anchor analogue of DA (same fixed-extremes / sliding-middle shape), but the fixed anchors are placed at interior positions covering `a_1,a_3` rather than at the window ends.

**Lemma K (ILRM certificate on a no-end-hit interior-extremes-hit window).** [proved] Let `F` be O3-type with `beta>=k=b1+b2+b3`. Assume the no-end-hit condition `a_1>=b1`, `a_3 < lambda-b3`, and in addition that fixed interior blocks cover `a_1` and `a_3`: `p1 <= a_1 < p1+b1`, `p3 <= a_3 < p3+b3` (with `A1,A3` admissible as above).

1. `A1` covers `a_1`, `A3` covers `a_3`, and there exists an admissible middle block `A2(d)` covering `a_2`; explicitly `d := a_2 - floor(b_2/2)` is admissible.
2. The member `P* = F|_{A1 U A2(d) U A3} in ILRM_{b1,b2,b3,p1,p3}(F)` contains all three variant columns. Therefore `c(P*) >= c(F)=1`, and `P*` is a certificate of `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1), imported).
3. `ILRM_{b1,b2,b3,p1,p3}(F)` has `M = p3-b2-(p1+b1)+1 <= L` admissible positions (in the witness `M=578`) and is `O(nL)`-affordable by the same prefix-sum / Bernstein-union accounting as Lemma A [imported proof shape: two fixed contiguous blocks, one contiguous sliding block, `M<=L`, fixed family before sampling, `m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` over `<=6HL` patterns]. On that event a count-1/refuter selected from `ILRM` is a certificate/refutation by Lemma C2.

*Proof.* (1) `A1` covers `a_1` and `A3` covers `a_3` by hypothesis. For `d=a_2-floor(b_2/2)`, `A2(d)=[d,d+b2)` contains `a_2`. Admissibility: `d >= p1+b1` because `a_2 >= a_1+beta >= p1+beta >= p1+k >= p1+b1+floor(b_2/2)`. For the upper bound, `d+b2 = a_2 + (b2-floor(b_2/2)) <= a_3-beta + ceil(b_2/2) <= p3+b3-1-beta + ceil(b_2/2) <= p3` since `beta >= k = b1+b2+b3 >= b2+b3 >= ceil(b_2/2)+b3`. (2) is Lemma 2(1). (3) The family is fixed before sampling (positions depend on `p1,p3,b1,b2,b3`, not on reads) and has `M = p3-b2-(p1+b1)+1 <= p3 <= lambda < L`; the Lemma A accounting applies.  QED.

## 3. Concrete witness

**Witness W9 (no-end-hit, interior-extremes-fixed, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `200,500,800` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns `200,500,800`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, `F` is O3-type with `(a_1,a_2,a_3)=(200,500,800)`, `beta=min(300,300)=300 >= k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- Choose split `(b1,b2,b3)=(20,6,13)`, `k=39`. No-end-hit holds: `a_1=200 >= 20=b1` and `a_3=800 < 986 = lambda-b3` (neither extreme is end-hit).
- **DA obstruction (fail-closed, numerical):** DA fixed blocks are `[0,20)` and `[986,999)`, which cover no variant column (`uncovered_fixed={200,500,800}`). Exhaustively over all admissible DA middle positions `d=26..986` (`961` positions), every DA member has count `>=2` and leaves a variant column uncovered.
- **ILRM certificate (positive, numerical):** fix interior left block `A1=[190,210)` (covers `a_1=200`) and interior right block `A3=[793,806)` (covers `a_3=800`), slide middle block `A2(d)=[d,d+6)`, `d=210..787`. The explicit member `d=497`, i.e.
  `P* = F[190,210) U F[497,503) U F[793,806)`,
  covers `a_1,a_2,a_3` and has `c(P*)=1` [numerical].
- Control: the middle block at the left end of the range, `A2(210)=[210,216)`, misses `a_2` and gives count `>=2` [numerical].

This certifies the no-end-hit interior-extremes-hit subfamily witness. It does not certify any window where no fixed two-anchor placement covers two variant columns, and it does not give a data-chosen rule.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding variant columns or fixed anchors from reads in `O(nL)`;
- that every O3-type truth in `C_506(L)` is no-end-hit for the chosen split or has a fixed interior two-anchor placement covering `a_1,a_3`;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of Witness W9 beyond the imported construction pattern (checked: primitivity, `c(F)=1`, O3-type columns, certificate/count);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is a no-end-hit interior-extremes-hit case complementary to cert6/cert8: when neither extreme is end-hit, DA is obstructed because its fixed end blocks cover no variant column; but a fixed interior-left + sliding-middle + fixed interior-right affordable family (the interior-anchor analogue of DA) contains a certificate when those two fixed interior blocks cover `a_1,a_3`.

## 5. Verifier

[verify_506_o3_three_block_cert9.py](verify_506_o3_three_block_cert9.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** Witness W9: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`.
- **[B]** ILRM family: fixed interior left/right cover `a_1,a_3`, explicit admissible middle covers `a_2`, `c(P*)=1`, `M<=L`; control middle-at-range-start misses `a_2` and has count `>=2`.
- **[C]** DA fail-closed: fixed DA ends cover no variant column; exhaustive over 961 middle positions gives count `>=2` and an uncovered variant column.
- **[D]** Lemma-A accounting arithmetic for `6HL` patterns, union failure `<=2^-12`, `3L+3M <= 6L`.
- **[E]** Finite geometric sanity checks for the no-end-hit condition and admissible interior covering positions.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give a concrete O3-type subfamily/gap not yet certified after the obstruction/end-hit/one-end-hit and interior-two-hit notes, with an exact 3-block certificate or fail-closed obstruction, for the case where neither extreme is end-hit but fixed interior anchors cover the two extreme variant columns `a_1,a_3` and the middle block slides.
- **Result.** No-end-hit interior-extremes-hit subfamily (exact small step). For an O3-type window with `a_1>=b1` and `a_3 < lambda-b3` (`k<=beta`), DA is fail-closed: its two fixed end blocks cover no variant column, so every DA member has count `>=2` (Lemma J, proved; exhaustive on Witness W9). If in addition fixed interior left and right blocks cover `a_1,a_3`, the interior-left/right-fixed/middle-sliding family `ILRM` is `O(nL)`-affordable (Lemma A accounting shape) and contains an explicit member covering all three variant columns, hence a certificate iff no other anchor agrees at `a_1,a_2,a_3` (Lemma K, proved). Witness W9 (`L=1000,h=7000`, cols `200,500,800`, split `20,6,13`) is no-end-hit: DA fails on all 961 positions; ILRM gives `P*=F[190,210) U F[497,503) U F[793,806)` with `c(P*)=1`; the range-start middle control misses `a_2` and gives count `>=2`.
- **Epistemic class.** [proved] Lemmas J,K and admissibility/coverage argument. [numerical] Witness W9/counts/exhaustive DA obstruction. [imported] Lemma C2, Lemma 2(1), Lemma A/B.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert9.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** DA (end anchors) on no-end-hit: obstructed because both fixed end blocks miss all three variant columns (Lemma B / exhaustive witness check). Middle block at range start misses `a_2` (control count `>=2`).
- **Recommended next packet.** Either (a) a data-chosen rule for placing two fixed interior anchors in `O(nL)` without geometric side conditions (or an explicit fail-closed obstruction), (b) a small 4-block certificate/obstruction for an O3G4-style extra-near-copy witness (cert4 gap), or (c) an affordability/cost lemma for an `r`-block inherited-row family specialized to `r=3` in a remaining no-fixed-two-anchor-hit case.
- **Branch/commit.** `research/506-o3-three-block-cert9-20270101` (this commit).
