# Neither-end-hit O3 subfamily with no fixed interior hits: DA fail-closed obstruction (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-01, written against `origin/optimal-noisy` in a detached worktree (packet branch `cert7-followup`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2), [three-block-next-506.md](three-block-next-506.md) (DA family, Lemma 4, Lemma 5), o3-three-block-cert6-506.md (neither-end-hit with interior hits, Lemma H, Lemma I), and [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Give a concrete O3-type subfamily/gap not yet certified after the one-end-hit-left/right and neither-end-hit-with-interior-hits notes: an exact 3-block certificate with explicit witness/constants or a fail-closed obstruction. The remaining geometric quadrant is *neither-end-hit without fixed interior hits*: `a_1 >= b_1` and `a_3 < lambda - b_3`, but no fixed contiguous block covers `a_2` or `a_3`.

## 0. Imports

[imported] Scope is exactly #506 milestone 2: `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n>=1`. No other noise rates.

[imported, audited where stated in source notes] Conventions as in [three-block-o3-506.md](three-block-o3-506.md), [three-block-next-506.md](three-block-next-506.md), o3-three-block-cert6-506.md. Read length `L>=2`, `lambda=L-1`. `S` is a primitive circular word of length `h>L` over `{A,C,G,T}`. `c_S(Q)` is the number of cyclic anchors `y in Z_h` with `S[y+t]=Q_t` at every point of `Q`. A sub-pattern `P` of `F` is a certificate of `F` when `c_S(P)=c_S(F)`. Lemma C2 gives `c_S(P) >= c_S(F)`. Lemma 1(3) of the variant-column coverage note gives the necessary one-per-column normal form for any 3-contiguous-block certificate of an O3-type window when total block length `k <= beta`.

An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506).

## 1. Geometric gap: neither-end-hit without fixed interior hits

**Definition (neither-end-hit for a split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b_1+b_2+b_3` (`b_i>=1`). The window is *neither-end-hit* for split `(b_1,b_2,b_3)` when `a_1 >= b_1` and `a_3 < lambda - b_3`. This is the case where neither extreme variant column is covered by the DA fixed end blocks `[0,b_1)` and `[lambda-b_3,lambda)`.

**Gap definition.** Within the neither-end-hit case, the *without-fixed-interior-hits* subcase when no fixed contiguous block covers `a_2` or `a_3`: i.e., for any fixed block `B` within the window with `|B| <= beta`, `a_2 notin B` and `a_3 notin B`. This is the quadrant not addressed by Lemma I of cert6, which requires a fixed middle block covering `a_2` and a fixed right block covering `a_3`.

## 2. DA fail-closed obstruction on neither-end-hit without fixed interior hits

**Lemma 1 (DA fail-closed on neither-end-hit, imported).** [proved] If `F` is neither-end-hit for `(b_1,b_2,b_3)`, then:

1. The DA fixed end blocks `[0,b_1)` and `[lambda-b_3,lambda)` cover *no* variant column: the uncovered set is `{a_1,a_2,a_3}`.
2. Therefore Lemma B applies (the two fixed blocks cover at most one variant column, in fact zero): for every admissible DA middle block `A_2(d)`, `c(F|_{[0,b_1) U A_2(d) U [lambda-b_3,lambda)}) >= 2 > c(F)`. No member of `DA_{k,b_1,b_2,b_3}(F)` is a certificate of `F`.

*Proof.* (1) `a_1 >= b_1` gives `a_1` not in `[0,b_1)`; `a_3 < lambda-b_3` gives `a_3` not in `[lambda-b_3,lambda)`. Since `a_1 < a_2 < a_3`, none of `a_1,a_2,a_3` lies in `[0,b_1)` (because `a_1>=b_1`) and none lies in `[lambda-b_3,lambda)` (because `a_3<lambda-b_3`). (2) is Lemma B(3) [imported]. ∎

**Corollary 2 (DA obstructed on neither-end-hit without fixed interior hits).** [proved + numerical] Let `F` be O3-type with `beta >= k = b_1+b_2+b_3`, neither-end-hit holds (`a_1 >= b_1`, `a_3 < lambda-b_3`), and no fixed contiguous block of length `<= beta` covers `a_2` or `a_3`. Then for the doubly-anchored family `DA_{k,b_1,b_2,b_3}(F)`: every member has count `>= 2` and leaves at least one of `a_2, a_3` uncovered. No member of `DA` is a certificate of `F`.

*Proof.* Lemma 1(1) gives that the two fixed end blocks cover no variant column. Lemma 1(2) / Lemma B(3) gives that for every admissible middle block position, the three-block pattern has count `>= 2 > c(F)=1`. The additional condition that no fixed block covers `a_2` or `a_3` is automatically satisfied by the DA structure (fixed end blocks cover nothing, and the single middle block has length `b_2 <= k <= beta`, so by variant-column spacing `a_{i+1}-a_i >= beta` it can cover at most one of `a_2, a_3`; hence at least one of `a_2, a_3` remains uncovered). ∎

## 3. ITL certificate not available without fixed interior hits

**Lemma 3 (ITL requires fixed interior hits — gap).** [imported/judgement] The interior two-fixed/left-sliding certificate family `ITL_{b_1,b_2,b_3,p_2,p_3}(F)` from cert6 Lemma I requires: (a) the fixed middle block covers `a_2` (`p_2 <= a_2 < p_2+b_2`), and (b) the fixed right block covers `a_3` (`p_3 <= a_3 < p_3+b_3`). In the *without-fixed-interior-hits* subcase, neither condition (a) nor (b) holds by definition. Therefore the ITL certificate construction does not apply, and no certificate is guaranteed by this route.

*Judgement.* This note does not claim that no 3-block certificate exists in the without-fixed-interior-hits subcase — only that the ITL certificate route (cert6 Lemma I) is not available without the fixed-interior-hits condition.

## 4. Concrete witness (fail-closed obstruction instance)

**Witness W7 (neither-end-hit without fixed interior hits, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `200,650,850` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns `200,650,850`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, `F` is O3-type with `(a_1,a_2,a_3)=(200,650,850)`, `beta=min(450,200)=200 >= k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- Choose split `(b_1,b_2,b_3)=(20,6,13)`, `k=39`. Neither-end-hit holds: `a_1=200 >= 20`, while `a_3=850 < 986 = lambda-b_3` (right end not hit).
- **DA obstruction (fail-closed, numerical):** DA fixed blocks are `[0,20)` and `[986,999)`, which cover none of `{200,650,850}`. Exhaustively over all admissible DA middle positions `d=26..986` (`961` positions), every DA member has count `>=2` and leaves at least one of `a_2=650, a_3=850` uncovered.
- **No ITL certificate available:** Any fixed middle block of length `6` can cover at most one of `{650,850}` (since `850-650=200 > 6`), and any fixed right block of length `13` starting at position `p_3` with `p_3+b_3 <= 986` cannot cover `a_3=850` without violating `a_3 < lambda-b_3 = 986`. The ITL certificate conditions (fixed middle block covering `a_2`, fixed right block covering `a_3`) are not satisfied.
- **Control:** the left block at `d=0`, i.e. `F[0,20)`, misses `a_1` and gives count `2 >= 2` [numerical].

This certifies the neither-end-hit without fixed interior hits subfamily as having DA fail-closed obstruction and no ITL certificate available. No 3-block certificate is available through the certified routes.

## 5. Scope / non-claims

[proved/judgement] This note does **not** claim:
- that no 3-block certificate exists at all in the without-fixed-interior-hits subcase (a different proposer rule or data-chosen anchor might still certify);
- a data-selection rule for finding fixed interior anchors from reads in `O(nL)`;
- that every O3-type truth in `C_506(L)` is neither-end-hit or has fixed interior blocks covering `a_2,a_3`;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here completes the geometric quadrant analysis: when neither-end-hit holds but no fixed interior block covers `a_2` or `a_3`, DA is fail-closed (Lemma 1, proved; exhaustive on Witness W7), and the ITL certificate route (cert6 Lemma I) is not available. The remaining O3-type subfamilies are: one-end-hit-left (cert3), one-end-hit-right (cert5), neither-end-hit with fixed interior hits (cert6 Lemma I), and neither-end-hit without fixed interior hits (this note — DA obstructed, ITL not applicable).

## 6. Verifier

[verify_506_o3_three_block_cert7.py](verify_506_o3_three_block_cert7.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** Witness W7: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`, neither-end-hit condition, variant columns `200,650,850`.
- **[B]** DA fail-closed: fixed DA end blocks cover no variant column; exhaustive over 961 middle positions gives count `>=2` and an uncovered variant column (`a_2` or `a_3`).
- **[C]** ITL not applicable: verification that the ITL certificate conditions (fixed middle block covering `a_2`, fixed right block covering `a_3`) are not satisfied for this witness.
- **[D]** Geometric sanity checks for the neither-end-hit condition and variant-column positions.
- **[E]** Control checks: left block at `d=0` gives count `>=2`.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

**Question.** Give a concrete O3-type subfamily/gap not yet certified after the one-end-hit-left and one-end-hit-right notes, with an exact 3-block certificate or fail-closed obstruction.

**Result.** Neither-end-hit without fixed interior hits subfamily (exact small step). For an O3-type window with `a_1>=b_1` and `a_3 < lambda-b_3` (`k<=beta`) but no fixed contiguous block covers `a_2` or `a_3`: DA is fail-closed — its two fixed end blocks cover no variant column, so every DA member has count `>=2` (Lemma 1, proved; exhaustive on Witness W7). The ITL certificate route (cert6 Lemma I) is not available because it requires fixed interior blocks covering `a_2` and `a_3`, which by definition are absent in this subcase. Witness W7 (`L=1000,h=7000`, cols `200,650,850`, split `20,6,13`) is neither-end-hit: DA fails on all 961 positions; ITL conditions not met; no certified 3-block certificate available through certified routes.

**Epistemic class.** [proved] Lemma 1 and DA fail-closed argument. [numerical] Witness W7/counts/exhaustive DA obstruction. [imported] Lemma C2, Lemma B(3), cert6 Lemmas H,I. [judgement] Gap: ITL not applicable without fixed interior hits; does not claim impossibility of other certificates.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.

**Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert7.py` (`OK`, `--mutate` fails); cited notes.

**Failed approaches.** ITL certificate route (cert6 Lemma I): requires fixed interior blocks covering `a_2` and `a_3`, not available in this subcase. General 3-block certificate: not ruled out but not certified by certified routes.

**Recommended next packet.** Either (a) a data-chosen rule for placing fixed interior anchors in `O(nL)` without geometric side conditions, or (b) a 4-block certificate for an O3-type witness with an extra near-copy (e.g. `O3G4`), or (c) an affordability/cost lemma for an `r`-block inherited-row family specialized to `r=3` in this subcase.

**Branch/commit.** `cert7-followup` (this commit).