# End-hit O3-type subfamily: an explicit affordable doubly-anchored 3-block certificate (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-s51-o3-three-block-cert2-20261231`). It builds on the merged/accepted notes [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2), [three-block-next-506.md](three-block-next-506.md) (Definition of `DA_{k,b1,b2,b3}`, Lemma 4, Lemma 5), and [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A, Lemma B, Corollary C). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Pick a concrete O3-type subfamily/gap not yet certified after the fixed-two-anchor obstruction note: give a small exact 3-block certificate with explicit witness/constants or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1) (three-block-o3-506): a 3-block sub-pattern containing `(a_1,F[a_1]),(a_2,F[a_2]),(a_3,F[a_3])` certifies `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3`. Lemma A (obstruction note): a fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, failure `<=2^-12` for `<=6HL` fixed patterns). Lemma B (obstruction note): if the two fixed blocks cover at most one variant column, every DA member has count `>=2`.

## 1. End-hit O3 subfamily

**Definition (end-hit O3-type window for a DA split).** [definition] Let `F` be an O3-type window with variant columns `a_1 < a_2 < a_3` and gap parameter `beta >= k = b1+b2+b3` (`b_i>=1`). The window is *end-hit for split* `(b1,b2,b3)` when
`a_1 < b1` and `a_3 >= lambda - b3`.
Equivalently the fixed left DA block `[0,b1)` covers `a_1` and the fixed right DA block `[lambda-b3,lambda)` covers `a_3`.

This is the complement of the Lemma B obstruction hypothesis on the two extreme columns: Lemma B obstructs DA when the two fixed blocks cover at most one variant column; the end-hit condition puts two variant columns into the two fixed blocks. (It is a geometric condition on the window/split, not a data-selection rule.)

## 2. Certificate

**Lemma C (end-hit DA certificate).** [proved] Let `F` be end-hit for split `(b1,b2,b3)`, `k=b1+b2+b3 <= beta`.

1. The fixed end blocks cover `a_1` and `a_3`, and no fixed end block covers `a_2`.
2. There is an admissible middle position `d` with `b1+b2 <= d <= lambda-b3` such that `A2(d)=[d-b2,d)` covers `a_2`; explicitly `d := a_2 + (b2 - floor(b2/2))` is admissible.
3. The member `P* = F|_{[0,b1) U A2(d) U [lambda-b3,lambda)} in DA_{k,b1,b2,b3}(F)` contains all three variant columns. Therefore `c(P*) >= c(F)=1`, and `P*` is a certificate of `F` iff no other `lambda`-window anchor agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1), imported).
4. The family `DA_{k,b1,b2,b3}(F)` has size `N+1=lambda-k+1 <= L` and is `O(nL)`-affordable by Lemma A / Lemma 4 (imported). On the uniform fixed-family event, selecting a count-1/certifying member is sound by Lemma C2.

*Proof.* (1) is the end-hit definition; `a_2` cannot lie in `[0,b1)` because `a_2 >= a_1+beta >= beta >= k >= b1`, and cannot lie in `[lambda-b3,lambda)` because `a_2 <= a_3-beta <= lambda-1-beta <= lambda-1-k < lambda-b3`. (2) Let `d=a_2+(b2-floor(b2/2))`. Then `A2(d)` contains `a_2`. Admissibility: `d >= a_2+1 >= a_1+beta+1 >= beta+1 >= k+1 >= b1+b2+1`, and `d <= a_2 + b2 <= a_3-beta+b2 <= lambda-1-k+b2 = lambda-1-b1-b3 <= lambda-b3-1`. (3) By (1)-(2) all three variant columns are covered, so Lemma 2(1) applies. (4) is imported from Lemma 4 / Lemma A.  ∎

## 3. Concrete witness

**Witness E1 (end-hit, numerical).** [numerical] Let `L=1000`, `lambda=999`, `h=7000`, and let `S` be the Random(50661) length-7000 word over `ACGT` whose prefix window `Z=S[0,999)` is copied to positions `2000,3500,5000` with the letter at offsets `10,450,990` respectively advanced cyclically in `A,C,G,T` (the O3 construction of [three-block-o3-506.md](three-block-o3-506.md), with variant columns moved to `10,450,990`). Then:

- `S` is primitive, `c(F)=1` for `F=S[0,999)`, and `F` is O3-type with `(a_1,a_2,a_3)=(10,450,990)`, `beta=350`, `k_S=39` [numerical; C_506 membership not rechecked in this verifier].
- For split `(b1,b2,b3)=(20,6,13)`, `k=39<=beta`, the end-hit condition holds: `a_1=10 < 20`, `a_3=990 >= 986=lambda-b3`.
- The two fixed end blocks `[0,20)` and `[986,999)` cover `a_1,a_3` and miss only `a_2=450`.
- The admissible middle block `[447,453)` (`d=453`) covers `a_2`, and the resulting 3-block pattern
  `P* = F[0,20) U F[447,453) U F[986,999)` has `c(P*)=1` [numerical].
- Control: the leftmost admissible middle block `[20,26)` misses `a_2` and gives count `2 >= 2` [numerical].

This certifies the end-hit subfamily witness but does not by itself certify any non-end-hit O3-type window.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding end-hit splits or variant columns in `O(nL)`;
- that every O3-type truth in `C_506(L)` is end-hit for some affordable split;
- any closure of the band, any lower bound, or milestone-2 completion;
- C_506 membership of Witness E1 beyond the imported construction pattern (the checked properties are primitivity, `c(F)=1`, O3-type columns, and certificate count);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is only the positive side of Lemma B: when the two fixed end anchors happen to cover the two extreme variant columns, the affordable DA family does contain a certificate (witnessed explicitly); when they cover at most one, Lemma B obstructs (previous note).

## 5. Verifier

[verify_506_o3_three_block_cert2.py](verify_506_o3_three_block_cert2.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim per block and exits 1.

Blocks:
- **[A]** Witness E1: primitivity, `c(F)=1`, O3-type differences/spacing, `k_S=39`.
- **[B]** End-hit condition, covering middle block, `c(P*)=1`.
- **[B2]** Control: leftmost middle block misses `a_2` and has count `>=2`.
- **[C]** Lemma A accounting arithmetic (`6HL` patterns, union failure `<=2^-12`, `3L+3M <= 6L`).
- **[D]** Fixed-end cover count = 2, missed fixed-end column = `[a_2]` (the positive-gap condition).
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give a concrete O3-type subfamily/gap not yet certified after the fixed-two-anchor obstruction note, with an exact 3-block certificate or fail-closed obstruction.
- **Result.** Positive certificate on an explicit subfamily. For an O3-type window end-hit for split `(b1,b2,b3)` (`a_1<b1`, `a_3>=lambda-b3`, `k<=beta`), the affordable DA family contains an explicit member covering all three variant columns (Lemma C, proved), hence a certificate iff no other window matches those three columns (Lemma 2(1), imported). Witness E1 (`L=1000,h=7000`, cols `10,450,990`, split `20,6,13`) is end-hit and the explicit DA member `F[0,20) U F[447,453) U F[986,999)` has count 1; the leftmost middle control misses `a_2` and has count 2.
- **Epistemic class.** [proved] Lemma C. [numerical] Witness E1/counts. [imported] Lemma C2, Lemma 2(1), Lemma A/Lemma 4, Lemma B context.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case $O(nL)$); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert2.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** No new failed algorithm. The leftmost-middle control confirms the nontriviality: a middle position that does not cover `a_2` fails (count 2) even though both end anchors hit extreme variant columns.
- **Recommended next packet.** Either (a) a data-chosen rule that detects/uses the end-hit geometric condition from reads in `O(nL)` (or obstructs it), or (b) a different concrete O3 subfamily where only one extreme variant column is end-hit and the remaining two require a non-DA affordable family (certificate or obstruction).
- **Branch/commit.** `research/506-s51-o3-three-block-cert2-20261231` (this commit).
