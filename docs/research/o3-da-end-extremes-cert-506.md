# DA end-accessible-extremes characterization for O3-type 3-block certificates (#506, exactly `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy`. It sharpens the merged obstruction [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) using the one-per-column normal form of [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md) and the O3 witness of [three-block-o3-506.md](three-block-o3-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [judgement]. Links are relative to `docs/research/`.

## Question

Give one small exact note+verifier: an explicit non-all-covering O3-type 3-block certified subclass/family, or a sharper obstruction (handover priority 3, three-block certificates for O3-type truths).

## 0. Imports

As in [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) [imported, audited where stated there]. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type window is an `(r,beta)`-spread near-copy window with `r=2`, `c(F)=1`, variant columns `a_1<a_2<a_3`, `a_{i+1}-a_i>=beta` ([three-block-o3-506.md](three-block-o3-506.md), Definition). For a fixed split `k=b1+b2+b3<=beta`, the doubly-anchored (DA) family is
`DA_{k,b1,b2,b3}(F) := { F|_{A1 U A2(d) U A3} : b1+b2 <= d <= lambda-b3 }`,
`A1=[0,b1)`, `A2(d)=[d-b2,d)`, `A3=[lambda-b3,lambda)` (affordable, `O(L)` candidates per head; Lemma A of the affordable-obstruction note).

## 1. Sharp DA characterization

**Lemma 1 (DA end-accessible-extremes characterization).** [proved] Let `F` be an O3-type window with variant columns `a_1<a_2<a_3` and gap `beta`, and let `k=b1+b2+b3 <= beta`.

1. *One-per-column iff end-accessible extremes.* `DA_{k,b1,b2,b3}(F)` contains a one-per-column placement (equivalently, a placement covering all three variant columns) iff
   `a_1 in A1=[0,b1)` and `a_3 in A3=[lambda-b3,lambda)`.
   In that case the one-per-column members are exactly those with `d` such that `a_2 in A2(d)=[d-b2,d)`, i.e. `d in [a_2+1, a_2+b2]` intersected with the admissible range `[b1+b2, lambda-b3]`; this set is nonempty whenever `a_2` lies in the admissible middle range, and has size at most `b2`.
2. *Non-end-accessible obstruction.* If `a_1 notin A1` or `a_3 notin A3`, then for every `P in DA_{k,b1,b2,b3}(F)` some variant column lies outside the support of `P`, hence `c(P) >= 2 > c(F)` by the variant-column necessity (Lemma 1(1) of [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md) / Lemma B(1) of [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md)). In particular no DA member is a certificate.
3. *End-accessible candidate/certificate split.* If `a_1 in A1` and `a_3 in A3`, then every one-per-column DA member excludes the three named near-copies (Lemma 1(2) of the variant-column-coverage note). Such a member is a certificate iff no other `lambda`-window anchor of `S` agrees with it; this is an extra window property, not automatic from the O3-type definition.

*Proof.* (1) A one-per-column 3-block placement in left-to-right order must satisfy `a_1 in A1`, `a_2 in A2(d)`, `a_3 in A3` by the O3 normal form (Lemma 1(3) of [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md), using `k<=beta`). Conversely, if `a_1 in A1` and `a_3 in A3`, then choosing `d` with `a_2 in A2(d)` gives a one-per-column placement. The interval formula is `a_2 in [d-b2,d) <=> d in [a_2+1,a_2+b2]`.
(2) If a fixed anchor misses its required extreme variant column, then by (1) no one-per-column placement exists; equivalently at least one variant column is uncovered by the whole pattern (the fixed miss is decisive because the other fixed anchor can cover at most its own extreme and the middle block has length `b2<=beta < a_{i+1}-a_i`). The count consequence is Lemma B(1)/(2) of the affordable-obstruction note.
(3) is Lemma 1(2) of the variant-column-coverage note. No other claim is made. ∎

## 2. Explicit non-all-covering subclass / witness

**Corollary 2 (end-accessible-extremes DA subclass, non-all-covering).** [proved + numerical] Define the *DA-end-accessible-extremes* subclass (for a fixed split `b1,b2,b3`, `k<=beta`) as the class of O3-type windows with `a_1 < b1` and `a_3 >= lambda-b3`.

- [proved] This is exactly the O3-type subclass on which `DA_{k,b1,b2,b3}` has one-per-column candidates (Lemma 1(1)); outside it DA has no certificate (Lemma 1(2)).
- [proved] The subclass is non-all-covering: it does not contain O3-type windows whose extremes lie away from both ends.
- [numerical] Negative witness (O3, imported): for `S=O3` (`L=1000,h=7000,k_S=39`, `F=S[0,999)`, `c(F)=1`, `(a_1,a_2,a_3)=(100,450,800)`, `beta=350`), no split of `k_S=39` makes the extremes end-accessible (`a_1=100 >= b1` for all `b1<=37`, `a_3=800 < 999-b3` for all `b3<=37`), and no DA placement covers all three variant columns.
- [numerical] Positive explicit certified witness: `S_W = O3(L=1000,h=7000,cols=(2,450,997), copy_starts=(2000,3500,5000), seed=20261227)`, `F_W=S_W[0,999)`, is primitive with `c(F_W)=1` and O3-type variant columns `(2,450,997)` (gap `448`). For split `(3,3,3)`, `A1=[0,3)` covers `2` and `A3=[996,999)` covers `997` (end-accessible extremes), the one-per-column DA candidates are exactly the `b2=3` positions with `a_2=450 in A2(d)` (`d in {451,452,453}` in the verifier's convention), and one of these is an actual DA certificate (`d=451`, `c=1`). Every non-one-per-column DA member of this family has count `>=2`.

The positive witness certifies only this explicit end-accessible-extremes instance/subclass witness; it is not a complete O3-type family and not a band/milestone-2 closure claim.

## 3. Scope and non-claims

[proved] No claim is made that the end-accessible-extremes subclass covers all O3-type truths, that every end-accessible-extremes window has a DA certificate (only one-per-column candidates are forced), that any data-chosen anchor rule is available, or that milestone 2 is complete. No other noise rate is considered.

[judgement] Lemma 1 is a sharper obstruction than fixed-two-anchor-misses-at-most-one: for DA families on O3-type windows, the only possibly-certifying case is exactly the end-accessible-extremes case `a_1 in A1, a_3 in A3`; equivalently the obstruction is two-sided (left and right extremes) rather than merely "cover at most one column".

## 4. Verifier

[verify_506_o3_da_end_extremes_cert.py](verify_506_o3_da_end_extremes_cert.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim and exits 1.

Blocks:
- **[A]** O3 negative witness: `c(F)=1`, `k_S=39`, primitive, no split makes extremes end-accessible, and no DA placement covers all three variant columns.
- **[B]** Positive explicit end-accessible-extremes witness: primitive O3-type window, `c(F_W)=1`, exact one-column named near-copy differences, `b2` one-per-column DA candidates, an actual DA certificate which is one-per-column, and every non-one-per-column DA member has count `>=2`.
- **[C]** Sharp iff characterization on several splits: one-per-column placement exists iff `a_1 in A1` and `a_3 in A3`; non-end-accessible cases have no DA certificate (all counts `>=2`).
- **[D]** Random structural sanity over end-accessible/non-end-accessible O3-type instances (finite).
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give one small exact note+verifier: an explicit non-all-covering O3-type 3-block certified subclass/family, or a sharper obstruction.
- **Result.** Sharper obstruction + explicit non-all-covering certified subclass witness. Lemma 1: for a DA 3-block family on an O3-type window (`k<=beta`), one-per-column candidates exist iff `a_1 in A1` and `a_3 in A3`; otherwise every DA member misses a variant column and has count `>=2` (no certificate). Corollary 2: this gives the non-all-covering end-accessible-extremes DA subclass. O3 is outside it (all splits). An explicit end-accessible-extremes O3-type witness (`L=1000,h=7000,cols=(2,450,997)`, split `(3,3,3)`) has a concrete DA certificate (`d=451`, count 1), while all its non-one-per-column DA members have count `>=2`.
- **Epistemic class.** [proved] Lemma 1 and the subclass characterization. [numerical] O3 negative witness and explicit positive certified witness. [imported] Lemma C2, O3-type definition/witness facts, Lemma A/B and variant-column-coverage normal form.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h` nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case $O(nL)$); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_da_end_extremes_cert.py` (`OK`, `--mutate` fails); cited merged notes; `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** No claim that DA certifies general O3-type windows (O3 is a counterexample) and no data-chosen anchor rule.
- **Recommended next packet.** A data-dependent rule that places two fixed anchors on the two extreme variant columns (or an obstruction to locating them) with an `O(L)` candidate bound and fixed-family/sample-union event; or a band-specific end-accessibility test for O3-type candidate heads.
- **Branch/commit.** `research/506-s51-bl-balanced-o3-family3-20261231` (this commit).
