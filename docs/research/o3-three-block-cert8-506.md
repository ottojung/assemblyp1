# No-end-hit interior O3 subfamily: interior-left-middle-fixed 3-block certificate and DA obstruction (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert8-20261231`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2, O3 witness), [three-block-next-506.md](three-block-next-506.md) (DA family, Lemma 4, Lemma 5), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B, Corollary C), [o3-three-block-cert2-506.md](o3-three-block-cert2-506.md) (end-hit DA certificate), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy obstruction), and [o3-three-block-cert5-506.md](o3-three-block-cert5-506.md) (one-end-hit-right RML certificate). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Give a concrete O3-type subfamily/gap not yet certified after the obstruction/end-hit/one-end-hit notes: the harder gap where neither extreme is end-hit but some fixed non-end two-anchor placement covers two variant columns (certificate or fail-closed obstruction), with an exact 3-block certificate and explicit witness/constants.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a 3-block sub-pattern containing `(a_1,F[a_1]),(a_2,F[a_2]),(a_3,F[a_3])` certifies `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. Lemma A (obstruction note): any fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` for `<=6HL` fixed patterns). Lemma B: if the two fixed blocks cover at most one variant column, every member of that fixed-two-anchor family has count `>=2`. Cert2: end-hit gives a DA certificate. Cert5: one-end-hit-right obstructs DA but a right-middle-fixed/left-sliding family certifies when the middle covers `a_2`.

## 1. No-end-hit geometric gap

**Definition (no-end-hit for a split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b1+b2+b3` (`b_i>=1`). The window is *no-end-hit* for split `(b1,b2,b3)` when
`a_1 >= b_1` and `a_3 < lambda - b_3`.
Equivalently neither extreme variant column is covered by the corresponding DA end block: `a_1` is not in `[0,b1)` and `a_3` is not in `[lambda-b3,lambda)`.

**Lemma H (DA fail-closed on no-end-hit).** [proved] If `F` is no-end-hit for `(b1,b2,b3)`, then:

1. The DA fixed end blocks `[0,b1)` and `[lambda-b3,lambda)` cover no variant column: the uncovered set is `{a_1,a_2,a_3}` before placing the middle block.
2. Therefore Lemma B applies (the two fixed blocks cover zero variant columns): for every admissible DA middle block `A2(d)`, `c(F|_{[0,b1) U A2(d) U [lambda-b3,lambda)}) >= 2 > c(F)`. No member of `DA_{k,b1,b2,b3}(F)` is a certificate of `F`.

*Proof.* (1) `a_1 >= b1` means `a_1` is not in `[0,b1)`; `a_2 >= a_1+beta >= b1+beta > b1` so `a_2` is not in `[0,b1)`; `a_3 >= a_2+beta > b1` so `a_3` is not in `[0,b1)`. `a_3 < lambda-b3` means `a_3` is not in `[lambda-b3,lambda)`; `a_2 <= a_3-beta < lambda-b3-beta < lambda-b3` so `a_2` is not in `[lambda-b3,lambda)`; `a_1 < a_2 < lambda-b3` so `a_1` is not in `[lambda-b3,lambda)`. (2) is Lemma B(3) [imported]: the two fixed blocks cover zero variant columns, and the one sliding middle block has width `b2-1 <= beta-1 < beta <= a_{i+1}-a_i`, so it covers at most one variant column, leaving at least two uncovered; hence `c(P)>=2` for every DA member.  ∎

## 2. Interior-left-middle-fixed / right-sliding certificate family

**Definition (ILMR family).** [definition] Fix a split `k=b1+b2+b3`, `b_i>=1`, a fixed interior left block `A1=[p1,p1+b1)` and a fixed middle block `A2=[p2,p2+b2)` with `0 <= p1`, `p1+b1 <= p2`, `p2+b2 <= lambda-b3`. Let the right block slide: `A3(d)=[d-b3,d)`, for integer `d` with `p2+b2+b3 <= d <= lambda+1`. Define
`ILMR_{b1,b2,b3,p1,p2}(F) := { F|_{A1 U A2 U A3(d)} : d admissible }`.

This is the same fixed-two-anchor/one-sliding shape as Lemma A (and as cert3's LMR/cert5's RML), except the left anchor is placed at an interior position `p1` rather than at the end `0`.

**Lemma I (ILMR certificate on a no-end-hit interior-two-hit window).** [proved] Let `F` be O3-type with `beta>=k=b1+b2+b3`. Assume the no-end-hit condition `a_1>=b1`, `a_3 < lambda-b3`, and in addition that fixed interior blocks cover `a_1` and `a_2`: `p1 <= a_1 < p1+b1`, `p2 <= a_2 < p2+b2` (with `A1,A2` admissible as above).

1. `A1` covers `a_1`, `A2` covers `a_2`, and there exists an admissible right block `A3(d)` covering `a_3`; explicitly `d := a_3 + (b_3 - floor(b_3/2))` is admissible.
2. The member `P* = F|_{A1 U A2 U A3(d)} in ILMR_{b1,b2,b3,p1,p2}(F)` contains all three variant columns. Therefore `c(P*) >= c(F)=1`, and `P*` is a certificate of `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1), imported).
3. `ILMR_{b1,b2,b3,p1,p2}(F)` has `M = lambda - p2-b2-b3+2 <= L` admissible positions (in the witness `M=435`) and is `O(nL)`-affordable by the same prefix-sum / Bernstein-union accounting as Lemma A [imported proof shape: two fixed contiguous blocks, one contiguous sliding block, `M<=L`, fixed family before sampling, `m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` over `<=6HL` patterns]. On that event a count-1/refuter selected from `ILMR` is a certificate/refutation by Lemma C2.

*Proof.* (1) `A1` covers `a_1` and `A2` covers `a_2` by hypothesis. For `d=a_3+(b_3-floor(b_3/2))`, `A3(d)=[d-b3,d)` contains `a_3`. Admissibility: the upper window bound follows from `a_3 <= lambda-1`, hence `d = a_3 + (b_3-floor(b_3/2)) <= lambda-1 + ceil(b_3/2) <= lambda-1+b_3 <= lambda+b_3` is loose; the actual used bound is `d <= lambda+1` (endpoint at most `lambda`). Moreover the no-end-hit condition gives the tighter `d <= a_3 + ceil(b_3/2) <= lambda-b_3-1 + ceil(b_3/2) <= lambda-1`. The lower bound is `d >= p2+b2+b3`: since `p2 <= a_2` and `a_3 >= a_2+beta >= p2+beta >= p2+k`, we get `d = a_3+(b_3-floor(b_3/2)) >= p2+k+1 >= p2+b2+b3`. (2) is Lemma 2(1). (3) The family is fixed before sampling (positions depend on `p1,p2,b1,b2,b3,lambda`, not on reads) and has `M = lambda-p2-b2-b3+2 <= L`; the Lemma A accounting applies.  ∎

## 3. Concrete witness

**Witness W3 (no-end-hit, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `200,550,800` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns `200,550,800`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, `F` is O3-type with `(a_1,a_2,a_3)=(200,550,800)`, `beta=min(350,250)=250 >= k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- Choose split `(b1,b2,b3)=(20,6,13)`, `k=39`. No-end-hit holds: `a_1=200 >= 20=b1` and `a_3=800 < 986 = lambda-b3` (neither extreme is end-hit).
- **DA obstruction (fail-closed, numerical):** DA fixed blocks are `[0,20)` and `[986,999)`, which cover no variant column (`uncovered_fixed={200,550,800}`). Exhaustively over all admissible DA middle positions `d=26..986` (`961` positions), every DA member has count `>=2` and leaves a variant column uncovered.
- **ILMR certificate (positive, numerical):** fix interior left block `A1=[190,210)` (covers `a_1=200`) and middle block `A2=[547,553)` (covers `a_2=550`), slide right block `A3(d)=[d-13,d)`, `d=566..1000`. The explicit member `d=807`, i.e.
  `P* = F[190,210) U F[547,553) U F[794,807)`,
  covers `a_1,a_2,a_3` and has `c(P*)=1` [numerical].
- Control: the DA-style left end block `[0,20)` with the same middle/right misses `a_1` and gives count `2 >= 2` [numerical].

This certifies the no-end-hit interior-two-hit subfamily witness. It does not certify any window where no fixed non-end two-anchor placement covers two variant columns, and it does not give a data-chosen rule.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding variant columns or fixed anchors from reads in `O(nL)`;
- that every O3-type truth in `C_506(L)` is no-end-hit for the chosen split or has a fixed interior two-anchor placement covering two variant columns;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of Witness W3 beyond the imported construction pattern (checked: primitivity, `c(F)=1`, O3-type columns, certificate/count);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is the cert5-recommended no-end-hit case: when neither extreme is end-hit, DA is obstructed because its fixed end blocks cover no variant column; but a fixed interior-left + fixed-middle + sliding-right affordable family contains a certificate when those two fixed interior blocks cover `a_1,a_2`.

## 5. Verifier

[verify_506_o3_three_block_cert8.py](verify_506_o3_three_block_cert8.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** Witness W3: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`.
- **[B]** ILMR family: fixed interior left/middle cover `a_1,a_2`, explicit admissible right block covers `a_3`, `c(P*)=1`, `M<=L`; control DA-left-end + same middle/right has count `>=2`.
- **[C]** DA fail-closed: fixed DA ends cover no variant column; exhaustive over 961 middle positions gives count `>=2` and an uncovered variant column.
- **[D]** Lemma-A accounting arithmetic for `6HL` patterns, union failure `<=2^-12`, `3L+3M <= 6L`.
- **[E]** Finite geometric sanity checks for the no-end-hit condition and admissible interior covering positions.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give a concrete O3-type subfamily/gap not yet certified after the obstruction/end-hit/one-end-hit notes, with an exact 3-block certificate or fail-closed obstruction, for the case where neither extreme is end-hit but some fixed non-end two-anchor placement covers two variant columns.
- **Result.** No-end-hit interior-two-hit subfamily (exact small step). For an O3-type window with `a_1>=b1` and `a_3 < lambda-b3` (`k<=beta`), DA is fail-closed: its two fixed end blocks cover no variant column, so every DA member has count `>=2` (Lemma H, proved; exhaustive on Witness W3). If in addition fixed interior left and middle blocks cover `a_1,a_2`, the interior-left-middle-fixed/right-sliding family `ILMR` is `O(nL)`-affordable (Lemma A accounting shape) and contains an explicit member covering all three variant columns, hence a certificate iff no other anchor agrees at `a_1,a_2,a_3` (Lemma I, proved). Witness W3 (`L=1000,h=7000`, cols `200,550,800`, split `20,6,13`) is no-end-hit: DA fails on all 961 positions; ILMR gives `P*=F[190,210) U F[547,553) U F[794,807)` with `c(P*)=1`; the DA-left-end control gives count 2.
- **Epistemic class.** [proved] Lemmas H,I and admissibility/coverage argument. [numerical] Witness W3/counts/exhaustive DA obstruction. [imported] Lemma C2, Lemma 2(1), Lemma A/B.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert8.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** DA (end anchors) on no-end-hit: obstructed because both fixed end blocks miss all three variant columns (Lemma B / exhaustive witness check). Left-end anchor with same middle/right also fails (control count 2) because it misses `a_1`.
- **Recommended next packet.** Either (a) the remaining no-end-hit gap where no fixed two-anchor placement is assumed to cover two variant columns but a data-chosen rule might (or an obstruction), (b) a symmetric interior-right-middle case recorded only if it adds a distinct geometric condition, or (c) a data-chosen rule for placing two anchors in `O(nL)` without geometric side conditions, with an explicit fail-closed obstruction if impossible.
- **Branch/commit.** `research/506-o3-three-block-cert8-20261231` (this commit).
