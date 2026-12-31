# One-end-hit O3 subfamily: left-middle-fixed 3-block certificate and DA obstruction (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-s51-o3-three-block-cert3-20261231`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2, O3 witness), [three-block-next-506.md](three-block-next-506.md) (DA family, Lemma 4, Lemma 5), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B, Corollary C), and the unmerged packet notes `o3-three-block-cert-followup-506.md` (O3a* placement-specific gap) and `o3-three-block-cert2-506.md` (end-hit DA certificate; same geometric point restated locally below). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Give a concrete O3-type subfamily/gap not yet certified after the fixed-two-anchor obstruction and end-hit DA certificate notes: an exact 3-block certificate with explicit witness/constants or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a 3-block sub-pattern containing `(a_1,F[a_1]),(a_2,F[a_2]),(a_3,F[a_3])` certifies `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. Lemma A (obstruction note): any fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` for `<=6HL` fixed patterns). Lemma B: if the two fixed blocks cover at most one variant column, every member of that fixed-two-anchor family has count `>=2`. Cert2 Lemma C: end-hit (`a_1<b1`, `a_3>=lambda-b3`) gives a DA certificate.

## 1. One-end-hit-left geometric gap

**Definition (one-end-hit-left for a split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b1+b2+b3` (`b_i>=1`). The window is *one-end-hit-left* for split `(b1,b2,b3)` when
`a_1 < b1` and `a_3 < lambda - b3`.
(Symmetric one-end-hit-right: `a_1 >= b1` and `a_3 >= lambda-b3`.) This is the case where exactly one extreme variant column is end-hit and the other extreme is not.

**Lemma D (DA fail-closed on one-end-hit-left).** [proved] If `F` is one-end-hit-left for `(b1,b2,b3)`, then:

1. The DA fixed end blocks `[0,b1)` and `[lambda-b3,lambda)` cover `a_1` and cover no other variant column: the uncovered set is `{a_2,a_3}`.
2. Therefore Lemma B applies (the two fixed blocks cover exactly one variant column): for every admissible DA middle block `A2(d)`, `c(F|_{[0,b1) U A2(d) U [lambda-b3,lambda)}) >= 2 > c(F)`. No member of `DA_{k,b1,b2,b3}(F)` is a certificate of `F`.

*Proof.* (1) `a_1<b1` gives `a_1` in `[0,b1)`. `a_2 >= a_1+beta >= beta >= k > b1`, so `a_2` is not in `[0,b1)`; `a_2 <= a_3-beta <= lambda-1-beta < lambda-k < lambda-b3`, so `a_2` is not in `[lambda-b3,lambda)`. `a_3 < lambda-b3` by hypothesis, so `a_3` is not in the right end block and not in the left end block. (2) is Lemma B(3) [imported].  ∎

## 2. Left-middle-fixed / right-sliding certificate family

**Definition (LMR family).** [definition] Fix a split `k=b1+b2+b3`, `b_i>=1`, a fixed left block `A1=[0,b1)`, and a fixed middle block `A2=[p2,p2+b2)` with `b1 <= p2` and `p2+b2 <= lambda-b3`. Let the right block slide: `A3(d)=[d-b3,d)`, for integer `d` with `p2+b2+b3 <= d <= lambda`. Define
`LMR_{b1,b2,b3,p2}(F) := { F|_{A1 U A2 U A3(d)} : d admissible }`.

**Lemma E (LMR certificate on one-end-hit-left + middle-hit).** [proved] Let `F` be O3-type with `beta>=k=b1+b2+b3`. Assume the one-end-hit-left condition `a_1<b1`, `a_3 < lambda-b3`, and in addition that the fixed middle block covers `a_2`: `p2 <= a_2 < p2+b2` (with `A2` admissible as above).

1. `A1` covers `a_1`, `A2` covers `a_2`, and there exists an admissible right block `A3(d)` covering `a_3`; explicitly `d := a_3 + (b3 - floor(b3/2))` is admissible.
2. The member `P* = F|_{A1 U A2 U A3(d)} in LMR_{b1,b2,b3,p2}(F)` contains all three variant columns. Therefore `c(P*) >= c(F)=1`, and `P*` is a certificate of `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1), imported).
3. `LMR_{b1,b2,b3,p2}(F)` has `M <= lambda-(p2+b2+b3)+1 <= L` positions and is `O(nL)`-affordable by the same prefix-sum / Bernstein-union accounting as Lemma A [imported proof shape: two fixed contiguous blocks, one contiguous sliding block, `M<=L`, fixed family before sampling, `m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` over `<=6HL` patterns]. On that event a count-1/refuter selected from `LMR` is a certificate/refutation by Lemma C2.

*Proof.* (1) `A1` covers `a_1` and `A2` covers `a_2` by hypothesis. For `d=a_3+(b3-floor(b3/2))`, `A3(d)=[d-b3,d)` contains `a_3`. Admissibility: `d >= a_3+1 >= a_2+beta+1 >= a_2+k+1 >= p2+b2+b3+1` (since `a_2>=p2` and `beta>=k`), and `d <= a_3+b3 <= lambda-1-b3+b3 = lambda-1` (using the one-end-hit-left condition `a_3 <= lambda-b3-1` gives `d <= lambda-1`, and also `d <= lambda` is enough). (2) is Lemma 2(1). (3) The family is fixed before sampling (positions depend on `p2,b1,b2,b3,lambda`, not on reads) and has size `M<=L`; the Lemma A accounting applies verbatim with the right block as the sliding block.  ∎

## 3. Concrete witness

**Witness W1 (one-end-hit-left, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `10,450,700` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns `10,450,700`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, `F` is O3-type with `(a_1,a_2,a_3)=(10,450,700)`, `beta=min(440,250)=250 >= k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- Choose split `(b1,b2,b3)=(20,13,6)`, `k=39`. One-end-hit-left holds: `a_1=10 < 20`, while `a_3=700 < 993 = lambda-b3` (right end not hit).
- **DA obstruction (fail-closed, numerical):** DA fixed blocks are `[0,20)` and `[993,999)`, which cover only `a_1` and miss `{a_2,a_3}={450,700}`. Exhaustively over all admissible DA middle positions `d=33..993` (`961` positions), every DA member has count `>=2` and leaves a variant column uncovered.
- **LMR certificate (positive, numerical):** fix middle block `A2=[444,457)` (covers `a_2=450`) and slide right block `A3(d)=[d-6,d)`, `d=463..999` (`537<=1000` positions). The explicit member `d=703`, i.e.
  `P* = F[0,20) U F[444,457) U F[697,703)`,
  covers `a_1,a_2,a_3` and has `c(P*)=1` [numerical].

This certifies the one-end-hit-left + middle-hit subfamily witness. It does not certify any window where no fixed middle block covers `a_2`, and it does not give a data-chosen rule.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding variant columns or fixed anchors from reads in `O(nL)`;
- that every O3-type truth in `C_506(L)` is one-end-hit-left or has a fixed middle block covering `a_2`;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of Witness W1 beyond the imported construction pattern (checked: primitivity, `c(F)=1`, O3-type columns, certificate/count);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is one geometric case between cert2 (both ends hit, DA works) and the obstruction note (<=1 variant covered by the two fixed blocks, fixed-two-anchor obstructed): when exactly one end is hit and a fixed middle block is placed on `a_2`, DA is obstructed but the left-middle-fixed/right-sliding affordable family contains a certificate.

## 5. Verifier

[verify_506_o3_three_block_cert3.py](verify_506_o3_three_block_cert3.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** Witness W1: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`.
- **[B]** LMR family: fixed left/middle cover `a_1,a_2`, explicit admissible right block covers `a_3`, `c(P*)=1`, `M<=L`.
- **[C]** DA fail-closed: fixed DA ends cover only `a_1`; exhaustive over 961 middle positions gives count `>=2` and an uncovered variant column.
- **[D]** Lemma-A accounting arithmetic for `6HL` patterns, union failure `<=2^-12`, `3L+3M <= 6L`.
- **[E]** Finite geometric sanity checks for the one-end-hit-left condition and admissible covering positions.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give a concrete O3-type subfamily/gap not yet certified after the obstruction/end-hit notes, with an exact 3-block certificate or fail-closed obstruction.
- **Result.** One-end-hit-left subfamily (exact small step). For an O3-type window with `a_1<b1` but `a_3 < lambda-b3` (`k<=beta`), DA is fail-closed: its two fixed end blocks cover only `a_1`, so every DA member has count `>=2` (Lemma D, proved; exhaustive on Witness W1). If in addition a fixed middle block covers `a_2`, the left-middle-fixed/right-sliding family `LMR` is `O(nL)`-affordable (Lemma A accounting shape) and contains an explicit member covering all three variant columns, hence a certificate iff no other anchor agrees at `a_1,a_2,a_3` (Lemma E, proved). Witness W1 (`L=1000,h=7000`, cols `10,450,700`, split `20,13,6`) is one-end-hit-left: DA fails on all 961 positions; LMR gives `P*=F[0,20) U F[444,457) U F[697,703)` with `c(P*)=1`.
- **Epistemic class.** [proved] Lemmas D,E and admissibility/coverage argument. [numerical] Witness W1/counts/exhaustive DA obstruction. [imported] Lemma C2, Lemma 2(1), Lemma A/B.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case $O(nL)$); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert3.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** DA (left+right fixed) on one-end-hit-left: obstructed because the right end misses `a_3` and the fixed pair covers only one variant column (Lemma B / exhaustive witness check).
- **Recommended next packet.** Either (a) symmetric one-end-hit-right LMR/MLR certificate with an explicit witness, or (b) the harder gap where neither extreme is end-hit but some fixed non-end two-anchor placement covers two variant columns (certificate or obstruction), or (c) a data-chosen rule for placing the middle/right anchor in `O(nL)` without geometric side conditions.
- **Branch/commit.** `research/506-s51-o3-three-block-cert3-20261231` (this commit).
