# O3G4 four-extra-near-copy case: 6-block 1-slider obstruction and conditional 7-block reduction (cert17 followup) (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert18-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B accounting shape), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy obstruction, witness O3G4), [o3-three-block-cert12-506.md](o3-three-block-cert12-506.md) (explicit 4-block certificate `P*` for O3G4), [o3-three-block-cert13-506.md](o3-three-block-cert13-506.md) (affordable 3-fixed-1-sliding family for O3G4), [o3-three-block-cert14-506.md](o3-three-block-cert14-506.md) (G-slot exclusion equivalence), [o3-three-block-cert15-506.md](o3-three-block-cert15-506.md) (two-extra-near-copy 1-slider distance obstruction), [o3-three-block-cert16-506.md](o3-three-block-cert16-506.md) (two-extra-near-copy conditional 5-block 4-fixed-1-sliding certified subclass) and [o3-three-block-cert17-506.md](o3-three-block-cert17-506.md) (three-extra-near-copy 5-block 1-slider obstruction and conditional 6-block reduction). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert17 (recommended next packet (b)) asked for the four-extra-near-copy / three-remaining-columns obstruction showing the same 5-fixed-1-sliding breakdown pattern at the next level. Give one concrete small certified subclass or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a sub-pattern containing all variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those columns. Lemma A (affordable-obstruction note): fixed contiguous blocks plus one contiguous sliding block over `M<=L` positions has the `O(nL)` prefix-sum/Bernstein-union accounting shape. Cert4: an extra one-column near-copy `G` differing from `F` only at column `g` matches every sub-pattern of `F` whose support does not contain `g`. Cert14 Lemma G: for a 3-fixed-1-sliding 4-block family whose fixed blocks miss `g`, `G` matches `P(d)` iff `g notin A3(d)`. Cert15 Lemma GH: with two extra near-copies `G,H2`, one contiguous slider excludes both iff it covers both `g,hcol`; if `|g-hcol|>=b3` this is geometrically impossible. Cert16 Lemma GH5: fixing a g-covering block `Ag` reduces the two-extra case to one remaining slider for `hcol` (conditional 5-block 4-fixed-1-sliding family). Cert17 Lemma GHJ1: after fixing a g-covering block, two remaining extra columns still require one slider to cover both, giving a 5-block 1-slider distance obstruction; Lemma GHJ2 gives the conditional 6-block 5-fixed-1-sliding resolution.

## 1. Four-extra-near-copy breakdown of the 5-fixed-1-sliding reduction

**Definition (four-extra 6-block 5-fixed-1-sliding family).** [definition] Let `F` be an O3-type window in a primitive circular word `S` of length `h>L`, `c(F)=1`, with variant columns `a1<a2<a3` and gap parameter `beta`. Suppose there exist four distinct `lambda`-window anchors `G != F`, `H2 != F`, `J3 != F`, `K4 != F` with `G` differing from `F` only at column `g`, `H2` only at `hcol`, `J3` only at `jcol`, and `K4` only at `kcol`, where `g,hcol,jcol,kcol` are distinct and not in `{a1,a2,a3}`. Fix disjoint contiguous blocks `A1,A2,Ag,Ah,A4 subset [0,lambda)` such that `a_i in A_i` for `i=1,2`, `a3 in A4`, `g in Ag`, `hcol in Ah`, and `jcol,kcol notin A1 U A2 U Ag U Ah U A4`. Fix a block length `b6>=1` and let
`D6 := { d in Z : A6(d):=[d,d+b6) subset [0,lambda) and A6(d) is disjoint from A1 U A2 U Ag U Ah U A4 }`
be admissible slider positions (assumed non-empty). Define
`P6(d) := F|_{A1 U A2 U Ag U Ah U A4 U A6(d)}`, for `d in D6`.

**Lemma GHJK1 (6-block 1-slider obstruction / breakdown of the cert17 reduction).** [proved] Under the definition above:

1. *Affordable shape.* `|D6| <= lambda+1 <= L`. The family is fixed before sampling and has the 6-block Lemma-A accounting shape: `6L + 6|D6| <= 12L` word operations per read per head and `<= 6H*L` candidate patterns over `<=6H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)` [imported shape].
2. *G,H2 exclusion (fixed).* Since `g in Ag` and `H2` differs from `F` only at `g`/`hcol` respectively and those columns lie in fixed support blocks, `G` does not match `P6(d)` for any `d in D6`, and `H2` does not match `P6(d)` for any `d in D6`.
3. *J3/K4 exclusion equivalence.* For every `d in D6`, `J3` matches `P6(d)` iff `jcol notin A6(d)`, and `K4` matches `P6(d)` iff `kcol notin A6(d)`. Consequently `P6(d)` excludes both `J3` and `K4` iff `jcol in A6(d)` and `kcol in A6(d)`.
4. *Necessary condition / fail-closed obstruction.* If `jcol notin A6(d)` or `kcol notin A6(d)`, then `c(P6(d)) >= c(F)+1 >= 2` (a second anchor is `J3` or `K4`). Therefore any certificate in this 1-slider family must cover both `jcol` and `kcol`.
5. *Distance obstruction (breakdown of cert17 reduction).* If `|jcol-kcol| >= b6`, then no contiguous block `A6(d)=[d,d+b6)` covers both `jcol` and `kcol`; hence every member `P6(d)`, `d in D6`, is matched by `J3` or by `K4`, and the whole 6-block 5-fixed-1-sliding family is fail-closed. This is the cert17-recommended next-level breakdown: after fixing `Ag,Ah` to cover `g,hcol` (the cert17 reduction step), two remaining extra columns still require one slider to cover both, which is geometrically impossible when they are farther apart than the slider length.
6. *Local sufficient condition (not automatic).* If `jcol,kcol in A6(d)` and no other `lambda`-window anchor besides `F` agrees with `F` on all columns of `P6(d)`, then `c(P6(d))=c(F)=1` and `P6(d)` is a certificate by Lemma C2 / Lemma 2(1) [imported].

*Proof.* (1) As in cert17 Lemma GHJ2(1) [imported shape]. (2) `G`/`H2` disagree with `F` at `g`/`hcol` respectively, and those columns lie in fixed support blocks `Ag`/`Ah`. (3) The fixed blocks miss `jcol` and `kcol` by hypothesis; `J3` (resp. `K4`) differs from `F` only at `jcol` (resp. `kcol`), so it agrees with `F` on `P6(d)` iff it agrees on `A6(d)`, iff `jcol notin A6(d)` (resp. `kcol notin A6(d)`). (4) Immediate from (3) and Lemma C2. (5) A contiguous interval of length `b6` has diameter `b6-1`, so it cannot contain two integers at distance `>=b6`. Combine with (4). (6) By hypothesis only `F` matches; Lemma C2 gives `c(P6(d))>=c(F)` and uniqueness gives equality. QED.

## 2. Conditional 7-block 6-fixed-1-sliding certified subclass

**Definition (7-block 6-fixed-1-sliding family).** [definition] Under the same setup, fix disjoint contiguous blocks `A1,A2,Ag,Ah,Aj,A4 subset [0,lambda)` such that `a_i in A_i` for `i=1,2`, `a3 in A4`, `g in Ag`, `hcol in Ah`, `jcol in Aj`, and `kcol notin A1 U A2 U Ag U Ah U Aj U A4`. Fix a block length `b7>=1` and let
`D7 := { d in Z : A7(d):=[d,d+b7) subset [0,lambda) and A7(d) is disjoint from A1 U A2 U Ag U Ah U Aj U A4 }`
be admissible slider positions (assumed non-empty). Define
`P7(d) := F|_{A1 U A2 U Ag U Ah U Aj U A4 U A7(d)}`, for `d in D7`.

**Lemma GHJK2 (conditional 7-block reduction).** [proved] Under this definition:

1. *Affordable shape.* `|D7| <= lambda+1 <= L`. The family is fixed before sampling and has the 7-block Lemma-A accounting shape: `7L + 7|D7| <= 14L` word operations per read per head and `<= 7H*L` candidate patterns over `<=7H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)` [imported shape].
2. *G,H2,J3 exclusion (fixed).* `G` does not match `P7(d)` for any `d in D7` because `g in Ag`; `H2` does not match `P7(d)` for any `d in D7` because `hcol in Ah`; `J3` does not match `P7(d)` for any `d in D7` because `jcol in Aj`.
3. *K4 exclusion equivalence.* For every `d in D7`, `K4` matches `P7(d)` iff `kcol notin A7(d)`.
4. *Necessary condition / fail-closed obstruction (within this family).* If `kcol notin A7(d)`, then `c(P7(d)) >= c(F)+1 >= 2` (a second anchor is `K4`). If `jcol notin Aj` (bad fixed block), then `J3` matches every `P7(d)` and the whole family is fail-closed regardless of the slider.
5. *Local sufficient condition (not automatic).* If `kcol in A7(d)` and no other `lambda`-window anchor besides `F` agrees with `F` on all columns of `P7(d)`, then `c(P7(d))=c(F)=1` and `P7(d)` is a certificate by Lemma C2 / Lemma 2(1) [imported].

*Proof.* (1) As in Lemma GHJK1(1) with 7 contiguous blocks [imported shape]. (2) `G`/`H2`/`J3` disagree with `F` at `g`/`hcol`/`jcol` respectively, and those columns lie in fixed support blocks. (3) The fixed blocks miss `kcol`; `K4` differs from `F` only at `kcol`. (4) By (3) a missing `kcol` gives anchor `K4`; if `jcol notin Aj` then the fixed blocks also miss `jcol` and `J3` differs from `F` only at `jcol`, so `J3` is an anchor of every `P7(d)`. (5) By hypothesis only `F` matches; Lemma C2 gives equality. QED.

## 3. Concrete instances (explicit constants)

All instances use `L=1000, lambda=999, h=8000, k_S=40, beta=350`, the cert13/cert14 O3 base columns `a1=100,a2=450,a3=800`, fixed `A1=[99,101), A2=[449,451), A4=[799,801)`, block length `2`. The four extra near-copies are `G` at anchor position `1000` with a single differing column `g`, `H2` at anchor position `2000` with a single differing column `hcol`, `J3` at anchor position `3000` with a single differing column `jcol`, and `K4` at anchor position `4000` with a single differing column `kcol` (deterministic construction in verifier; `F1/F2/F3` are at positions `5000/6000/7000`).

**Instance O3GHJK1 (6-block 1-slider distance obstruction; breakdown of cert17 reduction).** [numerical] Base witness: `seed=50702, g=500, hcol=700, jcol=550, kcol=650`. `S` is primitive, `c(F)=1`, and `G/H2/J3/K4/F1/F2/F3` differ from `F` only at `500/700/550/650/100/450/800`. Fix `Ag=[499,501)` (covers `g=500`) and `Ah=[699,701)` (covers `hcol=700`); both are disjoint from `A1,A2,A4` and miss `jcol,kcol`. Slide `A6(d2)=[d2,d2+2)` over `D6={501,...,697}` (`M6=197<=L`). `G` and `H2` are excluded for all `d2 in D6` by the fixed blocks. `J3` is coverable at `d2 in {549,550}` (`cover_j=2`); `K4` is coverable at `d2 in {649,650}` (`cover_k=2`). But `|jcol-kcol|=100 >= b6=2`, so no slider position covers both (`cover_both_jk=0`). Every member is matched by `J3` or by `K4` (`197/197`, no certificate). This is the explicit 1-slider distance obstruction in the four-extra-near-copy case and shows the cert17 5-fixed-1-sliding reduction breaking down: after fixing `Ag,Ah`, one remaining slider cannot exclude two remaining far-apart extra columns.

**Instance O3GHJK1R (7-block 6-fixed-1-sliding certified resolution).** [numerical] Same witness (`g=500,hcol=700,jcol=550,kcol=650`). Fix `Ag=[499,501)` (covers `g`), `Ah=[699,701)` (covers `hcol`), and `Aj=[549,551)` (covers `jcol=550`). Slide `A7(d3)=[d3,d3+2)` over `D7={551,...,697}` (`M7=147<=L`, disjoint from fixed blocks). `G`, `H2`, and `J3` are excluded for all `d3 in D7` by the fixed blocks. `K4` is covered at `d3 in {649,650}` (`cover_k=2`); exactly those 2/147 positions are unique (`c(P7(d3))=1`), and the remaining 145 are matched by `K4`.

**Control O3GHJK1B (bad third fixed block, fail-closed).** [numerical] Same witness and same `Ag=[499,501)`, `Ah=[699,701)` but fix `Aj_bad=[620,622)` (misses `jcol=550`, misses `kcol=650`). Slide `A7(d3)` over `D7={622,...,697}` (`M7=76<=L`, contiguous range disjoint from fixed blocks). `G` and `H2` are excluded for all members, `kcol` is covered at `d3 in {649,650}` (`2` positions), but `J3` matches every member (`76/76`) because `Aj_bad` does not cover `jcol`; no certificate exists in this bad family.

## 4. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for choosing `Ag`, `Ah`, `Aj` (or any covering fixed blocks) from reads in `O(nL)`;
- that every four-extra-near-copy witness admits covering fixed contiguous blocks disjoint from the needed remaining columns;
- that a 2D Cartesian two-slider family is O(nL)-affordable (the 1D Lemma-A shape requires one slider);
- closure of the four-extra-near-copy case in general, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of the constructed witness beyond the checked properties (primitivity, `c(F)=1`, exact one-column differences);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is cert17 recommended packet (b), interpreted at the next reduction level: the cert17 6-block 5-fixed-1-sliding reduction breaks down in the four-extra-near-copy case because, after fixing `Ag,Ah` covering `g,hcol`, one remaining contiguous slider cannot exclude two remaining extra columns that are farther apart than the slider length (O3GHJK1). The conditional 7-block 6-fixed-1-sliding family restores 1D affordability and reduces the problem to the cert14 one-column case once `g,hcol,jcol` are fixed-covered (O3GHJK1R); the open part is data selection of those covering fixed blocks.

## 5. Verifier

[verify_506_o3_three_block_cert18.py](verify_506_o3_three_block_cert18.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A/B/E/F]** for O3GHJK1 (`g=500,hcol=700,jcol=550,kcol=650`, 6-block 1-slider obstruction): witness structure, family geometry, exhaustive enumeration (G,H2 always excluded by fixed blocks, `cover_j=2`, `cover_k=2`, `cover_both_jk=0`, 197/197 matched by J3 or K4, no certificate), Lemma-A-shape accounting.
- **[A/B/E/F]** for O3GHJK1R (7-block resolution): `Ag` covers `g`, `Ah` covers `hcol`, `Aj` covers `jcol`, 2 k-covering positions, both unique, 145 K4-matched when k missing, G/H2/J3 always excluded.
- **[A/B/E/F]** for O3GHJK1B (bad third fixed block): `Aj_bad` misses `jcol`, 76/76 matched by J3, 0 certificates.
- **[G]** symbolic grid check of the equivalence `J3/K4 both excluded iff slider covers both jcol and kcol`, plus the distance obstruction `|jcol-kcol|>=b6 => no single slider covers both`.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give one concrete remaining O3-type gap after cert17: a four-extra-near-copy / three-remaining-columns obstruction showing the same 5-fixed-1-sliding breakdown pattern at the next level, or a certified subclass.
- **Result.** Four-extra-near-copy 6-block 1-slider obstruction plus conditional 7-block certified subclass (exact small step). For four extra one-column near-copies `G,H2,J3,K4` at `g,hcol,jcol,kcol`, the 6-block 5-fixed-1-sliding family (with `Ag,Ah` fixed covering `g,hcol`) excludes `G,H2` always but excludes both `J3` and `K4` iff the single slider covers both `jcol` and `kcol`; if `|jcol-kcol|>=b6` this is geometrically impossible, so the whole family is fail-closed (197/197 matched by J3 or K4 on O3GHJK1, `g=500,hcol=700,jcol=550,kcol=650,b6=2`). The conditional 7-block 6-fixed-1-sliding family fixes `Ag,Ah,Aj` covering `g,hcol,jcol` and slides `A7` over `D7` (`|D7|<=L`, 7-block Lemma-A shape), excluding `G,H2,J3` always and `K4` iff `kcol` is covered: O3GHJK1R has 2 k-covering positions, both unique (`c=1`), 145/147 K4-matched when k missing. Bad control O3GHJK1B (`Aj` misses `jcol`) is 76/76 J3-matched. Data selection of covering fixed blocks remains open.
- **Epistemic class.** [proved] Lemma GHJK1 (affordable 6-block shape, fixed G,H2 exclusion, J3/K4 exclusion equivalence, necessary fail-closed condition, distance obstruction / cert17-reduction breakdown, local sufficient condition) and Lemma GHJK2 (7-block affordable shape, fixed G,H2,J3 exclusion, K4 equivalence, fail-closed/bad-fixed-block condition, local sufficient condition). [numerical] O3GHJK1/O3GHJK1R/O3GHJK1B witness facts and exhaustive enumerations. [imported] Lemma C2, Lemma 2(1), Lemma A accounting shape, cert4/cert12/cert13/cert14/cert15/cert16/cert17 context.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=8000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert18.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** The cert17 6-block 5-fixed-1-sliding reduction (fix `g,hcol`, slide for `jcol`) fails on the four-extra-near-copy case when the two remaining extra columns are farther apart than the slider length (O3GHJK1: `cover_both_jk=0`, 197/197 J3|K4-matched). A 7-block family whose third fixed block misses `jcol` is fail-closed by `J3` (O3GHJK1B, 76/76).
- **Recommended next packet.** Either (a) a data-chosen rule for selecting covering fixed blocks `Ag,Ah,Aj,...` (or certifying absence) from reads in `O(nL)`, reducing the r-extra-near-copy case to the cert14 one-column case via the (r+3)-block (r+2)-fixed-1-sliding family, or (b) a five-extra-near-copy obstruction showing the same 6-fixed-1-sliding breakdown pattern at the next level.
- **Branch/commit.** `research/506-o3-three-block-cert18-20270102` (this commit).
