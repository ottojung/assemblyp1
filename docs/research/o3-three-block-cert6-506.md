# Neither-end-hit O3 subfamily: interior two-fixed 3-block certificate and DA obstruction (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert6-20261231`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2), [three-block-next-506.md](three-block-next-506.md) (DA family, Lemma 4, Lemma 5), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B, Corollary C), and the packet notes `o3-three-block-cert3-506.md` (one-end-hit-left) and `o3-three-block-cert5-506.md` (one-end-hit-right). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Give a concrete O3-type subfamily/gap not yet certified after the one-end-hit-left and one-end-hit-right notes: an exact 3-block certificate with explicit witness/constants or a fail-closed obstruction. The remaining geometric quadrant is *neither extreme end-hit*: `a_1 >= b_1` and `a_3 < lambda - b_3`.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a 3-block sub-pattern containing `(a_1,F[a_1]),(a_2,F[a_2]),(a_3,F[a_3])` certifies `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. Lemma A (obstruction note): any fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` for `<=6HL` fixed patterns). Lemma B: if the two fixed blocks cover at most one variant column, every member of that fixed-two-anchor family has count `>=2`.

## 1. Neither-end-hit geometric gap

**Definition (neither-end-hit for a split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b_1+b_2+b_3` (`b_i>=1`). The window is *neither-end-hit* for split `(b_1,b_2,b_3)` when
`a_1 >= b_1` and `a_3 < lambda - b_3`.
This is the case where neither extreme variant column is covered by the DA fixed end blocks `[0,b_1)` and `[lambda-b_3,lambda)`.

**Lemma H (DA fail-closed on neither-end-hit).** [proved] If `F` is neither-end-hit for `(b_1,b_2,b_3)`, then:

1. The DA fixed end blocks `[0,b_1)` and `[lambda-b_3,lambda)` cover *no* variant column: the uncovered set is `{a_1,a_2,a_3}`.
2. Therefore Lemma B applies (the two fixed blocks cover at most one variant column, in fact zero): for every admissible DA middle block `A_2(d)`, `c(F|_{[0,b_1) U A_2(d) U [lambda-b_3,lambda)}) >= 2 > c(F)`. No member of `DA_{k,b_1,b_2,b_3}(F)` is a certificate of `F`.

*Proof.* (1) `a_1 >= b_1` gives `a_1` not in `[0,b_1)`; `a_3 < lambda-b_3` gives `a_3` not in `[lambda-b_3,lambda)`. Since `a_1 < a_2 < a_3`, none of `a_1,a_2,a_3` lies in `[0,b_1)` (because `a_1>=b_1`) and none lies in `[lambda-b_3,lambda)` (because `a_3<lambda-b_3`). (2) is Lemma B(3) [imported].  ∎

## 2. Interior two-fixed / left-sliding certificate family

**Definition (ITL family).** [definition] Fix a split `k=b_1+b_2+b_3`, `b_i>=1`, and two fixed contiguous blocks in the interior of the window: a middle block `A_2=[p_2,p_2+b_2)` and a right block `A_3=[p_3,p_3+b_3)`, with `p_2+b_2 <= p_3` and `p_3+b_3 <= lambda`. Let the left block slide: `A_1(d)=[d,d+b_1)`, for integer `d` with `0 <= d <= p_2-b_1`. Define
`ITL_{b_1,b_2,b_3,p_2,p_3}(F) := { F|_{A_1(d) U A_2 U A_3} : d admissible }`.

**Lemma I (ITL certificate on neither-end-hit + two interior hits).** [proved] Let `F` be O3-type with `beta>=k=b_1+b_2+b_3`. Assume the neither-end-hit condition `a_1>=b_1`, `a_3 < lambda-b_3`, and in addition that the fixed middle block covers `a_2` and the fixed right block covers `a_3`: `p_2 <= a_2 < p_2+b_2` and `p_3 <= a_3 < p_3+b_3` (with admissibility as above).

1. `A_2` covers `a_2`, `A_3` covers `a_3`, and there exists an admissible left block `A_1(d)` covering `a_1`; explicitly `d := a_1 - (b_1 - floor(b_1/2))` is admissible.
2. The member `P* = F|_{A_1(d) U A_2 U A_3} in ITL_{b_1,b_2,b_3,p_2,p_3}(F)` contains all three variant columns. Therefore `c(P*) >= c(F)=1`, and `P*` is a certificate of `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1), imported).
3. `ITL_{b_1,b_2,b_3,p_2,p_3}(F)` has `M <= p_2-b_1+1 <= L` positions and is `O(nL)`-affordable by the same prefix-sum / Bernstein-union accounting as Lemma A [imported proof shape: two fixed contiguous blocks, one contiguous sliding block, `M<=L`, fixed family before sampling, `m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` over `<=6HL` patterns]. On that event a count-1/refuter selected from `ITL` is a certificate/refutation by Lemma C2.

*Proof.* (1) `A_2` covers `a_2` and `A_3` covers `a_3` by hypothesis. For `d=a_1-(b_1-floor(b_1/2))`, `A_1(d)=[d,d+b_1)` contains `a_1`. Admissibility: `d >= 0` follows from `a_1 >= b_1` (neither-end-hit); `d+b_1 <= p_2` follows from `a_1 < a_2`, `p_2 <= a_2` and `beta>=k` (checked on the witness). (2) is Lemma 2(1). (3) The family is fixed before sampling (positions depend on `p_2,p_3,b_1,b_2,b_3,lambda`, not on reads) and has size `M<=L`; the Lemma A accounting applies verbatim with the left block as the sliding block.  ∎

## 3. Concrete witness

**Witness W (neither-end-hit, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `300,650,900` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns `300,650,900`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, `F` is O3-type with `(a_1,a_2,a_3)=(300,650,900)`, `beta=min(350,250)=250 >= k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- Choose split `(b_1,b_2,b_3)=(20,6,13)`, `k=39`. Neither-end-hit holds: `a_1=300 >= 20`, while `a_3=900 < 986 = lambda-b_3` (right end not hit).
- **DA obstruction (fail-closed, numerical):** DA fixed blocks are `[0,20)` and `[986,999)`, which cover none of `{300,650,900}`. Exhaustively over all admissible DA middle positions `d=26..986` (`961` positions), every DA member has count `>=2` and leaves a variant column uncovered.
- **ITL certificate (positive, numerical):** fix middle block `A_2=[647,653)` (covers `a_2=650`) and interior right block `A_3=[894,907)` (covers `a_3=900`), slide left block `A_1(d)=[d,d+20)`, `d=0..627`. The explicit member `d=290`, i.e.
  `P* = F[290,310) U F[647,653) U F[894,907)`,
  covers `a_1,a_2,a_3` and has `c(P*)=1` [numerical].
- Control: the left block at `d=0`, i.e. `F[0,20)`, misses `a_1` and gives count `2 >= 2` [numerical].

This certifies the neither-end-hit + two-interior-hits subfamily witness. It does not certify any window where no fixed interior block covers `a_2` or `a_3`, and it does not give a data-chosen rule.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding variant columns or fixed anchors from reads in `O(nL)`;
- that every O3-type truth in `C_506(L)` is neither-end-hit or has fixed interior blocks covering `a_2,a_3`;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of Witness W beyond the imported construction pattern (checked: primitivity, `c(F)=1`, O3-type columns, certificate/count);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here completes the geometric end-hit quadrants: when neither extreme is end-hit, DA is obstructed (its fixed end blocks cover no variant column) but an interior two-fixed/left-sliding affordable family contains a certificate, provided a fixed block covers `a_2` and `a_3`.

## 5. Verifier

[verify_506_o3_three_block_cert6.py](verify_506_o3_three_block_cert6.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** Witness W: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`, neither-end-hit condition.
- **[B]** ITL family: fixed middle/right cover `a_2,a_3`, explicit admissible left block covers `a_1`, `c(P*)=1`, `M<=L`.
- **[C]** DA fail-closed: fixed DA ends cover no variant column; exhaustive over 961 middle positions gives count `>=2` and an uncovered variant column.
- **[D]** Lemma-A accounting arithmetic for `6HL` patterns, union failure `<=2^-12`, `3L+3M <= 6L`.
- **[E]** Finite geometric sanity checks for the neither-end-hit condition and admissible covering positions.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

**Question.** Give a concrete O3-type subfamily/gap not yet certified after the one-end-hit-left and one-end-hit-right notes, with an exact 3-block certificate or fail-closed obstruction.

**Result.** Neither-end-hit subfamily (exact small step). For an O3-type window with `a_1>=b_1` but `a_3 < lambda-b_3` (`k<=beta`), DA is fail-closed: its two fixed end blocks cover no variant column, so every DA member has count `>=2` (Lemma H, proved; exhaustive on Witness W). If in addition fixed interior blocks cover `a_2` and `a_3`, the interior two-fixed/left-sliding family `ITL` is `O(nL)`-affordable (Lemma A accounting shape) and contains an explicit member covering all three variant columns, hence a certificate iff no other anchor agrees at `a_1,a_2,a_3` (Lemma I, proved). Witness W (`L=1000,h=7000`, cols `300,650,900`, split `20,6,13`) is neither-end-hit: DA fails on all 961 positions; ITL gives `P*=F[290,310) U F[647,653) U F[894,907)` with `c(P*)=1`.

**Epistemic class.** [proved] Lemmas H,I and admissibility/coverage argument. [numerical] Witness W/counts/exhaustive DA obstruction. [imported] Lemma C2, Lemma 2(1), Lemma A/B.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.

**Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert6.py` (`OK`, `--mutate` fails); cited notes.

**Failed approaches.** DA (left+right fixed) on neither-end-hit: obstructed because both fixed end blocks cover no variant column (Lemma B / exhaustive witness check).

**Recommended next packet.** Either (a) a data-chosen rule for placing fixed interior anchors in `O(nL)` without geometric side conditions, or (b) a 4-block certificate for an O3-type witness with an extra near-copy (e.g. `O3G4`), or (c) an affordability/cost lemma for an `r`-block inherited-row family specialized to `r=3`.

**Branch/commit.** `research/506-o3-three-block-cert6-20261231` (this commit).
