# O3G4 three-extra-near-copy case: 5-block 1-slider obstruction and conditional 6-block reduction (cert16 followup) (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert17-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B accounting shape), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy obstruction, witness O3G4), [o3-three-block-cert12-506.md](o3-three-block-cert12-506.md) (explicit 4-block certificate `P*` for O3G4), [o3-three-block-cert13-506.md](o3-three-block-cert13-506.md) (affordable 3-fixed-1-sliding family for O3G4), [o3-three-block-cert14-506.md](o3-three-block-cert14-506.md) (G-slot exclusion equivalence), [o3-three-block-cert15-506.md](o3-three-block-cert15-506.md) (two-extra-near-copy 1-slider distance obstruction) and [o3-three-block-cert16-506.md](o3-three-block-cert16-506.md) (two-extra-near-copy conditional 5-block 4-fixed-1-sliding certified subclass). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert16 (recommended next packet (b)) asked for the three-extra-near-copy / two-remaining-columns obstruction showing where the 4-fixed-1-sliding reduction itself breaks down. Give one concrete small certified subclass or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a sub-pattern containing all variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those columns. Lemma A (affordable-obstruction note): fixed contiguous blocks plus one contiguous sliding block over `M<=L` positions has the `O(nL)` prefix-sum/Bernstein-union accounting shape. Cert4: an extra one-column near-copy `G` differing from `F` only at column `g` matches every sub-pattern of `F` whose support does not contain `g`. Cert14 Lemma G: for a 3-fixed-1-sliding 4-block family whose fixed blocks miss `g`, `G` matches `P(d)` iff `g notin A3(d)`. Cert15 Lemma GH: with two extra near-copies `G,H2`, one contiguous slider excludes both iff it covers both `g,hcol`; if `|g-hcol|>=b3` this is geometrically impossible. Cert16 Lemma GH5: fixing a g-covering block `Ag` reduces the two-extra case to one remaining slider for `hcol` (conditional 5-block 4-fixed-1-sliding family).

## 1. Three-extra-near-copy breakdown of the 4-fixed-1-sliding reduction

**Definition (three-extra 5-block 4-fixed-1-sliding family).** [definition] Let `F` be an O3-type window in a primitive circular word `S` of length `h>L`, `c(F)=1`, with variant columns `a1<a2<a3` and gap parameter `beta`. Suppose there exist three distinct `lambda`-window anchors `G != F`, `H2 != F`, `J3 != F` with `G` differing from `F` only at column `g`, `H2` only at `hcol`, and `J3` only at `jcol`, where `g,hcol,jcol` are distinct and not in `{a1,a2,a3}`. Fix disjoint contiguous blocks `A1,A2,Ag,A4 subset [0,lambda)` such that `a_i in A_i` for `i=1,2`, `a3 in A4`, `g in Ag`, and `hcol,jcol notin A1 U A2 U Ag U A4`. Fix a block length `b5>=1` and let
`D5 := { d in Z : A5(d):=[d,d+b5) subset [0,lambda) and A5(d) is disjoint from A1 U A2 U Ag U A4 }`
be admissible slider positions (assumed non-empty). Define
`P5(d) := F|_{A1 U A2 U Ag U A4 U A5(d)}`, for `d in D5`.

**Lemma GHJ1 (5-block 1-slider obstruction / breakdown of the cert16 reduction).** [proved] Under the definition above:

1. *Affordable shape.* `|D5| <= lambda+1 <= L`. The family is fixed before sampling and has the 5-block Lemma-A accounting shape: `5L + 5|D5| <= 10L` word operations per read per head and `<= 6H*L` candidate patterns over `<=6H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)` [imported shape].
2. *G exclusion (fixed).* Since `g in Ag` and `G` differs from `F` only at `g`, `G` does not match `P5(d)` for any `d in D5`.
3. *H2/J3 exclusion equivalence.* For every `d in D5`, `H2` matches `P5(d)` iff `hcol notin A5(d)`, and `J3` matches `P5(d)` iff `jcol notin A5(d)`. Consequently `P5(d)` excludes both `H2` and `J3` iff `hcol in A5(d)` and `jcol in A5(d)`.
4. *Necessary condition / fail-closed obstruction.* If `hcol notin A5(d)` or `jcol notin A5(d)`, then `c(P5(d)) >= c(F)+1 >= 2` (a second anchor is `H2` or `J3`). Therefore any certificate in this 1-slider family must cover both `hcol` and `jcol`.
5. *Distance obstruction (breakdown of cert16 reduction).* If `|hcol-jcol| >= b5`, then no contiguous block `A5(d)=[d,d+b5)` covers both `hcol` and `jcol`; hence every member `P5(d)`, `d in D5`, is matched by `H2` or by `J3`, and the whole 5-block 4-fixed-1-sliding family is fail-closed. This is the cert16-recommended breakdown point: after fixing `Ag` to cover `g` (the cert16 reduction step), two remaining extra columns still require one slider to cover both, which is geometrically impossible when they are farther apart than the slider length.
6. *Local sufficient condition (not automatic).* If `hcol,jcol in A5(d)` and no other `lambda`-window anchor besides `F` agrees with `F` on all columns of `P5(d)`, then `c(P5(d))=c(F)=1` and `P5(d)` is a certificate by Lemma C2 / Lemma 2(1) [imported].

*Proof.* (1) As in cert16 Lemma GH5(1) [imported]. (2) As in cert16 Lemma GH5(2): `G` agrees with `F` everywhere except `g`, and `g in Ag subset supp(P5(d))`. (3) The fixed blocks miss `hcol` and `jcol` by hypothesis; `H2` (resp. `J3`) differs from `F` only at `hcol` (resp. `jcol`), so it agrees with `F` on `P5(d)` iff it agrees on `A5(d)`, iff `hcol notin A5(d)` (resp. `jcol notin A5(d)`). (4) Immediate from (3) and Lemma C2. (5) A contiguous interval of length `b5` has diameter `b5-1`, so it cannot contain two integers at distance `>=b5`. Combine with (4). (6) By hypothesis only `F` matches; Lemma C2 gives `c(P5(d))>=c(F)` and uniqueness gives equality. QED.

## 2. Conditional 6-block 5-fixed-1-sliding certified subclass

**Definition (6-block 5-fixed-1-sliding family).** [definition] Under the same setup, fix disjoint contiguous blocks `A1,A2,Ag,Ah,A4 subset [0,lambda)` such that `a_i in A_i` for `i=1,2`, `a3 in A4`, `g in Ag`, `hcol in Ah`, and `jcol notin A1 U A2 U Ag U Ah U A4`. Fix block length `b6>=1` and let
`D6 := { d in Z : A6(d):=[d,d+b6) subset [0,lambda) and A6(d) is disjoint from A1 U A2 U Ag U Ah U A4 }`
be admissible slider positions (assumed non-empty). Define
`P6(d) := F|_{A1 U A2 U Ag U Ah U A4 U A6(d)}`, for `d in D6`.

**Lemma GHJ2 (conditional 6-block reduction).** [proved] Under this definition:

1. *Affordable shape.* `|D6| <= L`. The family is fixed before sampling and has the 6-block Lemma-A accounting shape: `6L + 6|D6| <= 12L` word operations per read per head and `<= 6H*L` candidate patterns over `<=6H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)` [imported shape].
2. *G,H2 exclusion (fixed).* `G` does not match `P6(d)` for any `d in D6` because `g in Ag`; `H2` does not match `P6(d)` for any `d in D6` because `hcol in Ah`.
3. *J3 exclusion equivalence.* For every `d in D6`, `J3` matches `P6(d)` iff `jcol notin A6(d)`.
4. *Necessary condition / fail-closed obstruction (within this family).* If `jcol notin A6(d)`, then `c(P6(d)) >= c(F)+1 >= 2` (a second anchor is `J3`). If `hcol notin Ah` (bad fixed block), then `H2` matches every `P6(d)` and the whole family is fail-closed regardless of the slider.
5. *Local sufficient condition (not automatic).* If `jcol in A6(d)` and no other `lambda`-window anchor besides `F` agrees with `F` on all columns of `P6(d)`, then `c(P6(d))=c(F)=1` and `P6(d)` is a certificate by Lemma C2 / Lemma 2(1) [imported].

*Proof.* (1) As in Lemma GH5(1) with 6 contiguous blocks [imported shape]. (2) `G`/`H2` disagree with `F` at `g`/`hcol` respectively, and those columns lie in fixed support blocks. (3) The fixed blocks miss `jcol`; `J3` differs from `F` only at `jcol`. (4) By (3) a missing `jcol` gives anchor `J3`; if `hcol notin Ah` then the fixed blocks also miss `hcol` and `H2` differs from `F` only at `hcol`, so `H2` is an anchor of every `P6(d)`. (5) By hypothesis only `F` matches; Lemma C2 gives equality. QED.

## 3. Concrete instances (explicit constants)

All instances use `L=1000, lambda=999, h=7000, k_S=39, beta=350`, the cert13/cert14 O3 base columns `a1=100,a2=450,a3=800`, fixed `A1=[99,101), A2=[449,451), A4=[799,801)`, block length `2`. The three extra near-copies are `G` at anchor position `1000` with a single differing column `g`, `H2` at anchor position `2000` with a single differing column `hcol`, and `J3` at anchor position `3000` with a single differing column `jcol` (deterministic construction in verifier; `F1/F2/F3` are at positions `4000/5000/6000`).

**Instance O3GHJ1 (5-block 1-slider distance obstruction; breakdown of cert16 reduction).** [numerical] Base witness: `seed=50702, g=500, hcol=700, jcol=600`. `S` is primitive, `c(F)=1`, and `G/H2/J3/F1/F2/F3` differ from `F` only at `500/700/600/100/450/800`. Fix `Ag=[499,501)` (covers `g=500`; disjoint from `A1,A2,A4`; misses `hcol,jcol`). Slide `A5(d2)=[d2,d2+2)` over `D5={501,...,797}` (`M5=297<=L`). `G` is excluded for all `d2 in D5` by `Ag`. `H2` is coverable at `d2 in {699,700}` (`cover_h=2`); `J3` is coverable at `d2 in {599,600}` (`cover_j=2`). But `|hcol-jcol|=100 >= b5=2`, so no slider position covers both (`cover_both_hj=0`). Every member is matched by `H2` or by `J3` (`297/297`, no certificate). This is the explicit 1-slider distance obstruction in the three-extra-near-copy case and shows the cert16 4-fixed-1-sliding reduction breaking down: one remaining slider cannot exclude two remaining far-apart extra columns.

**Instance O3GHJ1R (6-block 5-fixed-1-sliding certified resolution).** [numerical] Same witness (`g=500,hcol=700,jcol=600`). Fix `Ag=[499,501)` (covers `g`) and `Ah=[699,701)` (covers `hcol=700`). Slide `A6(d3)=[d3,d3+2)` over `D6={501,...,697}` (`M6=197<=L`, disjoint from fixed blocks). `G` and `H2` are excluded for all `d3 in D6` by the fixed blocks. `J3` is covered at `d3 in {599,600}` (`cover_j=2`); exactly those 2/197 positions are unique (`c(P6(d3))=1`), and the remaining 195 are matched by `J3`.

**Control O3GHJ1B (bad second fixed block, fail-closed).** [numerical] Same witness and same `Ag=[499,501)` but fix `Ah_bad=[620,622)` (misses `hcol=700`, misses `jcol=600`). Slide `A6(d3)` over `D6={501,...,617}` (`M6=117<=L`). `G` is excluded for all members, `jcol` is covered at `d3 in {599,600}` (`2` positions), but `H2` matches every member (`117/117`) because `Ah_bad` does not cover `hcol`; no certificate exists in this bad family.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for choosing `Ag`, `Ah` (or any covering fixed blocks) from reads in `O(nL)`;
- that every three-extra-near-copy witness admits covering fixed contiguous blocks disjoint from the needed remaining columns;
- that a 2D Cartesian two-slider family is O(nL)-affordable (the 1D Lemma-A shape requires one slider);
- closure of the three-extra-near-copy case in general, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of the constructed witness beyond the checked properties (primitivity, `c(F)=1`, exact one-column differences);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is cert16 recommended packet (b): the cert16 4-fixed-1-sliding reduction breaks down in the three-extra-near-copy case because, after fixing a `g`-covering block, one remaining contiguous slider cannot exclude two remaining extra columns that are farther apart than the slider length (O3GHJ1). The conditional 6-block 5-fixed-1-sliding family restores 1D affordability and reduces the problem to the cert14 one-column case once both `g` and `hcol` are fixed-covered (O3GHJ1R); the open part is data selection of those covering fixed blocks.

## 5. Verifier

[verify_506_o3_three_block_cert17.py](verify_506_o3_three_block_cert17.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A/B/E/F]** for O3GHJ1 (`g=500,hcol=700,jcol=600`, 5-block 1-slider obstruction): witness structure, family geometry, exhaustive enumeration (G always excluded by Ag, `cover_h=2`, `cover_j=2`, `cover_both_hj=0`, 297/297 matched by H2 or J3, no certificate), Lemma-A-shape accounting.
- **[A/B/E/F]** for O3GHJ1R (6-block resolution): `Ag` covers `g`, `Ah` covers `hcol`, 2 j-covering positions, both unique, 195 J3-matched when j missing, G/H2 always excluded.
- **[A/B/E/F]** for O3GHJ1B (bad second fixed block): `Ah_bad` misses `hcol`, 117/117 matched by H2, 0 certificates.
- **[G]** symbolic grid check of the equivalence `H2/J3 both excluded iff slider covers both hcol and jcol`, plus the distance obstruction `|hcol-jcol|>=b5 => no single slider covers both`.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give one concrete remaining O3-type gap after cert16: a three-extra-near-copy / two-remaining-columns obstruction showing where the 4-fixed-1-sliding reduction itself breaks down, or a certified subclass.
- **Result.** Three-extra-near-copy 5-block 1-slider obstruction plus conditional 6-block certified subclass (exact small step). For three extra one-column near-copies `G,H2,J3` at `g,hcol,jcol`, the cert16 5-block 4-fixed-1-sliding family (with `Ag` fixed covering `g`) excludes `G` always but excludes both `H2` and `J3` iff the single slider covers both `hcol` and `jcol`; if `|hcol-jcol|>=b5` this is geometrically impossible, so the whole family is fail-closed (297/297 matched by H2 or J3 on O3GHJ1, `g=500,hcol=700,jcol=600,b5=2`). The conditional 6-block 5-fixed-1-sliding family fixes `Ag` covering `g` and `Ah` covering `hcol` and slides `A6` over `D6` (`|D6|<=L`, 6-block Lemma-A shape), excluding `G,H2` always and `J3` iff `jcol` is covered: O3GHJ1R has 2 j-covering positions, both unique (`c=1`), 195/197 J3-matched when j missing. Bad control O3GHJ1B (`Ah` misses `hcol`) is 117/117 H2-matched. Data selection of covering fixed blocks remains open.
- **Epistemic class.** [proved] Lemma GHJ1 (affordable 5-block shape, fixed G exclusion, H2/J3 exclusion equivalence, necessary fail-closed condition, distance obstruction / cert16-reduction breakdown, local sufficient condition) and Lemma GHJ2 (6-block affordable shape, fixed G/H2 exclusion, J3 equivalence, fail-closed/bad-fixed-block condition, local sufficient condition). [numerical] O3GHJ1/O3GHJ1R/O3GHJ1B witness facts and exhaustive enumerations. [imported] Lemma C2, Lemma 2(1), Lemma A accounting shape, cert4/cert12/cert13/cert14/cert15/cert16 context.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert17.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** The cert16 5-block 4-fixed-1-sliding reduction (fix `g`, slide for `hcol`) fails on the three-extra-near-copy case when the two remaining extra columns are farther apart than the slider length (O3GHJ1: `cover_both_hj=0`, 297/297 H2|J3-matched). A 6-block family whose second fixed block misses `hcol` is fail-closed by `H2` (O3GHJ1B, 117/117).
- **Recommended next packet.** Either (a) a data-chosen rule for selecting covering fixed blocks `Ag,Ah` (or certifying absence) from reads in `O(nL)`, reducing the three-extra-near-copy case to the cert14 one-column case via the 6-block 1-slider family, or (b) a four-extra-near-copy / three-remaining-columns obstruction showing the same 5-fixed-1-sliding breakdown pattern at the next level.
- **Branch/commit.** `research/506-o3-three-block-cert17-20270102` (this commit).
