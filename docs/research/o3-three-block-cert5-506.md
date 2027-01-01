# One-end-hit-right O3 subfamily: right-middle-fixed 3-block certificate and DA obstruction (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert5-20261231`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2, O3 witness), [three-block-next-506.md](three-block-next-506.md) (DA family, Lemma 4, Lemma 5), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B, Corollary C), and the unmerged packet notes `o3-three-block-cert2-506.md` (end-hit DA certificate) and `o3-three-block-cert3-506.md` (one-end-hit-left LMR certificate/DA obstruction). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Give a concrete O3-type subfamily/gap not yet certified after the obstruction, end-hit, and one-end-hit-left notes: an exact 3-block certificate with explicit witness/constants or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a 3-block sub-pattern containing `(a_1,F[a_1]),(a_2,F[a_2]),(a_3,F[a_3])` certifies `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. Lemma A (obstruction note): any fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` for `<=6HL` fixed patterns). Lemma B: if the two fixed blocks cover at most one variant column, every member of that fixed-two-anchor family has count `>=2`. Cert2 Lemma C: end-hit (`a_1<b1`, `a_3>=lambda-b3`) gives a DA certificate. Cert3 Lemma D/E: one-end-hit-left (`a_1<b1`, `a_3 < lambda-b3`) obstructs DA but allows a left-middle-fixed/right-sliding certificate.

## 1. One-end-hit-right geometric gap

**Definition (one-end-hit-right for a split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b1+b2+b3` (`b_i>=1`). The window is *one-end-hit-right* for split `(b1,b2,b3)` when
`a_1 >= b_1` and `a_3 >= lambda - b_3`.
(Symmetric to cert3's one-end-hit-left.) This is the case where exactly one extreme variant column is end-hit on the right and the other extreme is not.

**Lemma F (DA fail-closed on one-end-hit-right).** [proved] If `F` is one-end-hit-right for `(b1,b2,b3)`, then:

1. The DA fixed end blocks `[0,b1)` and `[lambda-b3,lambda)` cover `a_3` and cover no other variant column: the uncovered set is `{a_1,a_2}`.
2. Therefore Lemma B applies (the two fixed blocks cover exactly one variant column): for every admissible DA middle block `A2(d)`, `c(F|_{[0,b1) U A2(d) U [lambda-b3,lambda)}) >= 2 > c(F)`. No member of `DA_{k,b1,b2,b3}(F)` is a certificate of `F`.

*Proof.* (1) `a_3 >= lambda-b3` gives `a_3` in `[lambda-b3,lambda)`. `a_1 >= b1` by hypothesis, so `a_1` is not in `[0,b1)`; `a_2 >= a_1+beta >= beta >= k > b1`, so `a_2` is not in `[0,b1)`; `a_2 <= a_3-beta <= lambda-1-beta < lambda-k < lambda-b3`, so `a_2` is not in `[lambda-b3,lambda)`. `a_1 < a_2 < lambda-b3`, so `a_1` is not in the right end block. (2) is Lemma B(3) [imported].  ∎

## 2. Right-middle-fixed / left-sliding certificate family

**Definition (RML family).** [definition] Fix a split `k=b1+b2+b3`, `b_i>=1`, a fixed middle block `A2=[p2,p2+b2)` and a fixed right block `A3=[lambda-b3,lambda)` with `p2+b2 <= lambda-b3`. Let the left block slide: `A1(d)=[d,d+b1)`, for integer `d` with `0 <= d <= p2-b1`. Define
`RML_{b1,b2,b3,p2}(F) := { F|_{A1(d) U A2 U A3} : d admissible }`.

**Lemma G (RML certificate on one-end-hit-right + middle-hit).** [proved] Let `F` be O3-type with `beta>=k=b1+b2+b3`. Assume the one-end-hit-right condition `a_1>=b1`, `a_3 >= lambda-b3`, and in addition that the fixed middle block covers `a_2`: `p2 <= a_2 < p2+b2` (with `A2` admissible as above).

1. `A3` covers `a_3`, `A2` covers `a_2`, and there exists an admissible left block `A1(d)` covering `a_1`; explicitly `d := a_1 - (b_1 - floor(b_1/2))` is admissible.
2. The member `P* = F|_{A1(d) U A2 U A3} in RML_{b1,b2,b3,p2}(F)` contains all three variant columns. Therefore `c(P*) >= c(F)=1`, and `P*` is a certificate of `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1), imported).
3. `RML_{b1,b2,b3,p2}(F)` has `M <= p2-b1+1 <= L` positions and is `O(nL)`-affordable by the same prefix-sum / Bernstein-union accounting as Lemma A [imported proof shape: two fixed contiguous blocks, one contiguous sliding block, `M<=L`, fixed family before sampling, `m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` over `<=6HL` patterns]. On that event a count-1/refuter selected from `RML` is a certificate/refutation by Lemma C2.

*Proof.* (1) `A3` covers `a_3` and `A2` covers `a_2` by hypothesis. For `d=a_1-(b_1-floor(b_1/2))`, `A1(d)=[d,d+b1)` contains `a_1`. Admissibility: `d >= 0` follows from `a_1 >= b_1` (one-end-hit-right), and `d+b1 <= p2` follows from `a_1 < a_2` and `p2 <= a_2` with `beta>=k` (so `a_1 <= a_2-beta <= a_2-k <= p2-b1` after rearrangement; checked on the witness). (2) is Lemma 2(1). (3) The family is fixed before sampling (positions depend on `p2,b1,b2,b3,lambda`, not on reads) and has size `M<=L`; the Lemma A accounting applies verbatim with the left block as the sliding block.  ∎

## 3. Concrete witness

**Witness W2 (one-end-hit-right, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `300,650,990` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns `300,650,990`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, `F` is O3-type with `(a_1,a_2,a_3)=(300,650,990)`, `beta=min(350,340)=340 >= k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- Choose split `(b1,b2,b3)=(20,6,13)`, `k=39`. One-end-hit-right holds: `a_1=300 >= 20`, while `a_3=990 >= 986 = lambda-b3` (right end hit).
- **DA obstruction (fail-closed, numerical):** DA fixed blocks are `[0,20)` and `[986,999)`, which cover only `a_3` and miss `{a_1,a_2}={300,650}`. Exhaustively over all admissible DA middle positions `d=26..986` (`961` positions), every DA member has count `>=2` and leaves a variant column uncovered.
- **RML certificate (positive, numerical):** fix middle block `A2=[647,653)` (covers `a_2=650`) and right block `A3=[986,999)` (covers `a_3=990`), slide left block `A1(d)=[d,d+20)`, `d=0..627`. The explicit member `d=290`, i.e.
  `P* = F[290,310) U F[647,653) U F[986,999)`,
  covers `a_1,a_2,a_3` and has `c(P*)=1` [numerical].
- Control: the left block at `d=0`, i.e. `F[0,20)`, misses `a_1` and gives count `2 >= 2` [numerical].

This certifies the one-end-hit-right + middle-hit subfamily witness. It does not certify any window where no fixed middle block covers `a_2`, and it does not give a data-chosen rule.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding variant columns or fixed anchors from reads in `O(nL)`;
- that every O3-type truth in `C_506(L)` is one-end-hit-right or has a fixed middle block covering `a_2`;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of Witness W2 beyond the imported construction pattern (checked: primitivity, `c(F)=1`, O3-type columns, certificate/count);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is the symmetric counterpart of cert3: when exactly one end is hit on the right and a fixed middle block is placed on `a_2`, DA is obstructed but the right-middle-fixed/left-sliding affordable family contains a certificate.

## 5. Verifier

[verify_506_o3_three_block_cert5.py](verify_506_o3_three_block_cert5.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** Witness W2: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`.
- **[B]** RML family: fixed middle/right cover `a_2,a_3`, explicit admissible left block covers `a_1`, `c(P*)=1`, `M<=L`.
- **[C]** DA fail-closed: fixed DA ends cover only `a_3`; exhaustive over 961 middle positions gives count `>=2` and an uncovered variant column.
- **[D]** Lemma-A accounting arithmetic for `6HL` patterns, union failure `<=2^-12`, `3L+3M <= 6L`.
- **[E]** Finite geometric sanity checks for the one-end-hit-right condition and admissible covering positions.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give a concrete O3-type subfamily/gap not yet certified after the obstruction/end-hit/one-end-hit-left notes, with an exact 3-block certificate or fail-closed obstruction.
- **Result.** One-end-hit-right subfamily (exact small step). For an O3-type window with `a_1>=b1` but `a_3 >= lambda-b3` (`k<=beta`), DA is fail-closed: its two fixed end blocks cover only `a_3`, so every DA member has count `>=2` (Lemma F, proved; exhaustive on Witness W2). If in addition a fixed middle block covers `a_2`, the right-middle-fixed/left-sliding family `RML` is `O(nL)`-affordable (Lemma A accounting shape) and contains an explicit member covering all three variant columns, hence a certificate iff no other anchor agrees at `a_1,a_2,a_3` (Lemma G, proved). Witness W2 (`L=1000,h=7000`, cols `300,650,990`, split `20,6,13`) is one-end-hit-right: DA fails on all 961 positions; RML gives `P*=F[290,310) U F[647,653) U F[986,999)` with `c(P*)=1`.
- **Epistemic class.** [proved] Lemmas F,G and admissibility/coverage argument. [numerical] Witness W2/counts/exhaustive DA obstruction. [imported] Lemma C2, Lemma 2(1), Lemma A/B.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert5.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** DA (left+right fixed) on one-end-hit-right: obstructed because the left end misses `a_1` and the fixed pair covers only one variant column (Lemma B / exhaustive witness check).
- **Recommended next packet.** Either (a) the harder gap where neither extreme is end-hit but some fixed non-end two-anchor placement covers two variant columns (certificate or obstruction), or (b) a data-chosen rule for placing the sliding anchor in `O(nL)` without geometric side conditions, or (c) a 4-block certificate for an O3-type witness with an extra near-copy.
- **Branch/commit.** `research/506-o3-three-block-cert5-20261231` (this commit).
