# One-end-hit-left O3 subfamily: end-left / interior-right-fixed 3-block certificate and DA obstruction (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert10-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2, O3 witness), [three-block-next-506.md](three-block-next-506.md) (DA family, Lemma 4, Lemma 5), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B), [o3-three-block-cert2-506.md](o3-three-block-cert2-506.md) (end-hit DA certificate), the one-end-hit-left LMR packet note `o3-three-block-cert3-506.md` (middle-hit certificate; referenced by cert5/cert6, file not present on this branch), [o3-three-block-cert5-506.md](o3-three-block-cert5-506.md) (one-end-hit-right), [o3-three-block-cert8-506.md](o3-three-block-cert8-506.md) (interior left+middle fixed) and [o3-three-block-cert9-506.md](o3-three-block-cert9-506.md) (interior left+right fixed). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Give a concrete remaining O3-type gap not yet certified after the obstruction/end-hit/one-end-hit and interior-two-hit notes: a one-end-hit-left window where the cert3 middle-hit condition is not assumed, but a fixed interior right block covers `a_3` and the middle block slides (a certificate or fail-closed obstruction), with exact witness/constants.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a 3-block sub-pattern containing `(a_1,F[a_1]),(a_2,F[a_2]),(a_3,F[a_3])` certifies `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. Lemma A (obstruction note): any fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` for `<=6HL` fixed patterns). Lemma B: if the two fixed blocks cover at most one variant column, every member of that fixed-two-anchor family has count `>=2`. Cert3 (one-end-hit-left): when `a_1<b1` and a fixed middle covers `a_2`, the LMR family certifies; DA is fail-closed because the fixed end pair covers only `a_1`.

## 1. One-end-hit-left / interior-right-hit gap

**Definition (one-end-hit-left for a split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b1+b2+b3` (`b_i>=1`). The window is *one-end-hit-left* for split `(b1,b2,b3)` when
`a_1 < b_1` and `a_3 < lambda - b_3`.
This is the cert3 geometry: the left end block covers `a_1`, the right end block does not cover `a_3`.

**Lemma L (DA fail-closed on one-end-hit-left, restated).** [proved] If `F` is one-end-hit-left for `(b1,b2,b3)`, then:

1. The DA fixed end blocks `[0,b1)` and `[lambda-b3,lambda)` cover only `a_1`: the uncovered set is `{a_2,a_3}`.
2. Therefore Lemma B applies (the two fixed blocks cover exactly one variant column): for every admissible DA middle block `A2(d)`, `c(F|_{[0,b1) U A2(d) U [lambda-b3,lambda)}) >= 2 > c(F)`. No member of `DA_{k,b1,b2,b3}(F)` is a certificate of `F`.

*Proof.* (1) `a_1 < b1` gives `a_1` in `[0,b1)`. `a_2 >= a_1+beta >= beta >= k > b1` so `a_2` is not in `[0,b1)`; `a_3 > a_2 > b1` so `a_3` is not in `[0,b1)`. `a_3 < lambda-b3` gives `a_3` not in `[lambda-b3,lambda)`; `a_2 < a_3 < lambda-b3` and `a_1 < a_2 < lambda-b3` give the same for `a_1,a_2`. (2) is Lemma B(3) [imported].  QED.

This is the same obstruction as cert3 Lemma D; it is restated to make this note self-contained on the chosen geometry.

## 2. End-left / interior-right-fixed / middle-sliding certificate family

**Definition (ELIRM family).** [definition] Fix a split `k=b1+b2+b3`, `b_i>=1`, and a fixed interior right block `A3=[p3,p3+b3)` with `b1+b2 <= p3` and `p3+b3 <= lambda`. Let the left anchor be the end block `A1=[0,b1)` and let the middle block slide: `A2(d)=[d,d+b2)`, for integer `d` with `b1 <= d <= p3-b2`. Define
`ELIRM_{b1,b2,b3,p3}(F) := { F|_{A1 U A2(d) U A3} : d admissible }`.

This is the one-end-hit-left analogue of cert9's ILRM: the left anchor is the end block (which covers `a_1` by the one-end-hit-left condition) rather than an interior block, the right anchor is an interior block covering `a_3`, and the middle block slides.

**Lemma M (ELIRM certificate on a one-end-hit-left interior-right-hit window).** [proved] Let `F` be O3-type with `beta>=k=b1+b2+b3`. Assume the one-end-hit-left condition `a_1<b1`, `a_3 < lambda-b3`, and in addition that a fixed interior right block covers `a_3`: `p3 <= a_3 < p3+b3` (with `A3` admissible as above).

1. `A1=[0,b1)` covers `a_1`, `A3` covers `a_3`, and there exists an admissible middle block `A2(d)` covering `a_2`; explicitly `d := a_2 - floor(b_2/2)` is admissible.
2. The member `P* = F|_{A1 U A2(d) U A3} in ELIRM_{b1,b2,b3,p3}(F)` contains all three variant columns. Therefore `c(P*) >= c(F)=1`, and `P*` is a certificate of `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1), imported).
3. `ELIRM_{b1,b2,b3,p3}(F)` has `M = p3-b2-b1+1 <= L` admissible positions (in the witness `M=768`) and is `O(nL)`-affordable by the same prefix-sum / Bernstein-union accounting as Lemma A [imported proof shape: two fixed contiguous blocks, one contiguous sliding block, `M<=L`, fixed family before sampling, `m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` over `<=6HL` patterns]. On that event a count-1/refuter selected from `ELIRM` is a certificate/refutation by Lemma C2.

*Proof.* (1) `A1` covers `a_1` by one-end-hit-left. `A3` covers `a_3` by hypothesis. For `d=a_2-floor(b_2/2)`, `A2(d)=[d,d+b2)` contains `a_2`. Admissibility: `d >= b1` because `a_2 >= a_1+beta >= beta >= k >= b1+floor(b_2/2)`. For the upper bound, `d+b2 = a_2 + (b2-floor(b_2/2)) <= a_3-beta + ceil(b_2/2) <= p3+b3-1-beta + ceil(b_2/2) <= p3` since `beta >= k = b1+b2+b3 >= b2+b3 >= ceil(b_2/2)+b3`. (2) is Lemma 2(1). (3) The family is fixed before sampling (positions depend on `p3,b1,b2,b3,lambda`, not on reads) and has `M = p3-b2-b1+1 <= p3 <= lambda < L`; the Lemma A accounting applies.  QED.

## 3. Concrete witness

**Witness W10 (one-end-hit-left, interior-right-hit, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `10,450,800` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns `10,450,800`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, `F` is O3-type with `(a_1,a_2,a_3)=(10,450,800)`, `beta=min(440,350)=350 >= k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- Choose split `(b1,b2,b3)=(20,6,13)`, `k=39`. One-end-hit-left holds: `a_1=10 < 20=b1` and `a_3=800 < 986 = lambda-b3` (left end hit, right end not hit).
- **DA obstruction (fail-closed, numerical):** DA fixed blocks are `[0,20)` and `[986,999)`, which cover only `a_1` (`uncovered_fixed={450,800}`). Exhaustively over all admissible DA middle positions `d=26..986` (`961` positions), every DA member has count `>=2` and leaves a variant column uncovered.
- **ELIRM certificate (positive, numerical):** fix left end block `A1=[0,20)` (covers `a_1=10`) and interior right block `A3=[793,806)` (covers `a_3=800`), slide middle block `A2(d)=[d,d+6)`, `d=20..787`. The explicit member `d=447`, i.e.
  `P* = F[0,20) U F[447,453) U F[793,806)`,
  covers `a_1,a_2,a_3` and has `c(P*)=1` [numerical].
- Control: the middle block at the left end of the range, `A2(20)=[20,26)`, misses `a_2` and gives count `>=2` [numerical].

This certifies the one-end-hit-left interior-right-hit subfamily witness. It does not certify a one-end-hit-left window where no fixed interior right block covers `a_3` and no fixed middle block covers `a_2`, and it does not give a data-chosen rule.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding variant columns or fixed anchors from reads in `O(nL)`;
- that every one-end-hit-left O3-type truth in `C_506(L)` has a fixed middle block covering `a_2` or a fixed interior right block covering `a_3`;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of Witness W10 beyond the imported construction pattern (checked: primitivity, `c(F)=1`, O3-type columns, certificate/count);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is complementary to cert3 inside the one-end-hit-left geometry: cert3 certifies when a fixed middle covers `a_2` (LMR, covering `a_1,a_2`); this note certifies when a fixed interior right covers `a_3` (ELIRM, covering `a_1,a_3`). Both use the left end as the `a_1` anchor and are obstructed as DA because the DA right end misses `a_3`.

## 5. Verifier

[verify_506_o3_three_block_cert10.py](verify_506_o3_three_block_cert10.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** Witness W10: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`.
- **[B]** ELIRM family: left end covers `a_1`, fixed interior right covers `a_3`, explicit admissible middle covers `a_2`, `c(P*)=1`, `M<=L`; control middle-at-range-start misses `a_2` and has count `>=2`.
- **[C]** DA fail-closed: left end covers only `a_1`, right end covers no variant column; exhaustive over 961 middle positions gives count `>=2` and an uncovered variant column.
- **[D]** Lemma-A accounting arithmetic for `6HL` patterns, union failure `<=2^-12`, `3L+3M <= 6L`.
- **[E]** Finite geometric sanity checks for the one-end-hit-left condition and admissible interior covering positions.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give a concrete remaining O3-type gap not yet certified after the obstruction/end-hit/one-end-hit and interior-two-hit notes, with an exact 3-block certificate or fail-closed obstruction, for a one-end-hit-left window where the cert3 middle-hit condition is not assumed but a fixed interior right block covers `a_3` and the middle block slides.
- **Result.** One-end-hit-left interior-right-hit subfamily (exact small step). For an O3-type window with `a_1<b1` and `a_3 < lambda-b3` (`k<=beta`), DA is fail-closed: its two fixed end blocks cover only `a_1`, so every DA member has count `>=2` (Lemma L, proved; exhaustive on Witness W10). If in addition a fixed interior right block covers `a_3`, the end-left / interior-right-fixed / middle-sliding family `ELIRM` is `O(nL)`-affordable (Lemma A accounting shape) and contains an explicit member covering all three variant columns, hence a certificate iff no other anchor agrees at `a_1,a_2,a_3` (Lemma M, proved). Witness W10 (`L=1000,h=7000`, cols `10,450,800`, split `20,6,13`) is one-end-hit-left: DA fails on all 961 positions; ELIRM gives `P*=F[0,20) U F[447,453) U F[793,806)` with `c(P*)=1`; the range-start middle control misses `a_2` and gives count `>=2`.
- **Epistemic class.** [proved] Lemmas L,M and admissibility/coverage argument. [numerical] Witness W10/counts/exhaustive DA obstruction. [imported] Lemma C2, Lemma 2(1), Lemma A/B.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert10.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** DA (end anchors) on one-end-hit-left: obstructed because the right end misses `a_3` and the fixed pair covers only `a_1` (Lemma B / exhaustive witness check). Middle block at range start misses `a_2` (control count `>=2`).
- **Recommended next packet.** Either (a) the symmetric one-end-hit-right / interior-left-hit / middle-sliding case (end-right + interior-left fixed, middle slides), or (b) a one-end-hit-left case where neither a fixed middle covers `a_2` nor a fixed interior right covers `a_3` (fail-closed obstruction or different family), or (c) a data-chosen rule for placing two fixed anchors in `O(nL)` without geometric side conditions.
- **Branch/commit.** `research/506-o3-three-block-cert10-20270102` (this commit).
