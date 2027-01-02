# O3G21 twenty-one-extra-near-copy case: 24-block 23-fixed-1-sliding obstruction and conditional 24-block reduction (cert34 followup) (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy`. No merged note is edited, no leaf label is changed, and
milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert34 (recommended next packet (b)) asked for a twenty-one-extra-near-copy obstruction showing
the same 22-fixed-1-sliding breakdown pattern at the next level. Give one concrete small
certified subclass or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular
word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives
`c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type
(`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only
at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition,
[three-block-o3-506.md](three-block-o3-506.md)). Lemma 2(1): a sub-pattern containing all
variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those
columns. Lemma A (affordable-obstruction note): fixed contiguous blocks plus one contiguous
sliding block over `M<=L` positions has the `O(nL)` prefix-sum/Bernstein-union accounting
shape. Cert4: an extra one-column near-copy `G` differing from `F` only at column `g`
matches every sub-pattern of `F` whose support does not contain `g`. Cert14 Lemma G: for a
3-fixed-1-sliding 4-block family whose fixed blocks miss `g`, `G` matches `P(d)` iff
`g notin A3(d)`. Cert15-34 give the corresponding (r+3)-block (r+2)-fixed-1-sliding
reduction for `r=2,...,18` extra near-copies.

## 1. Twenty-extra-near-copy breakdown of the 23-block 22-fixed-1-sliding reduction

**Definition (nineteen-extra 22-block 21-fixed-1-sliding family).** [definition] Let `F` be an
O3-type window in a primitive circular word `S` of length `h>L`, `c(F)=1`, with variant
columns `a1<a2<a3` and gap parameter `beta`. Suppose there exist twenty distinct
`lambda`-window anchors `G != F`, `H2 != F`, `J3 != F`, `K4 != F`, `M5 != F`, `N6 != F`,
`P7 != F`, `Q8 != F`, `R9 != F`, `T10 != F`, `U11 != F`, `V12 != F`, `W13 != F`,
`X14 != F`, `Y15 != F`, `Z16 != F`, `I17 != F`, and `O18 != F` with `G` differing from
`F` only at column `g`, ..., `I17` only at `icol`, and `O18` only at `ocol`, where
`g,hcol,jcol,kcol,mcol,ncol,pcol,qcol,rcol,tcol,ucol,vcol,wcol,xcol,ycol,zcol,icol,ocol,newcol`
are distinct and not in `{a1,a2,a3}`. Fix disjoint contiguous blocks
`A1,A2,Ag,Ah,Aj,Ak,Am,An,Ap,Aq,Ar,At,Au,Av,Aw,Ax,Ay,Az,A4 subset [0,lambda)` such that
`a_i in A_i` for `i=1,2`, `a3 in A4`, `g in Ag`, ..., `zcol in Az`, and
`icol,ocol notin A1 U A2 U Ag U ... U Az U A4`. Fix a block length `b19>=1` and let
`D19 := { d in Z : A19(d):=[d,d+b19) subset [0,lambda) and A19(d) is disjoint from
A1 U A2 U Ag U ... U Az U A4 }`
be admissible slider positions (assumed non-empty). Define
`P19(d) := F|_{A1 U A2 U Ag U ... U Az U A4 U A19(d)}`, for `d in D19`.

**Lemma (19-block 1-slider obstruction / breakdown of the cert32 reduction).** [proved] Under
the definition above:

1. *Affordable shape.* `|D19| <= lambda+1 <= L`. The family is fixed before sampling and has
   the 21-block Lemma-A accounting shape: `21L + 21|D19| <= 42L` word operations per read per
   head and `<= 20H*L` candidate patterns over `<=19H` heads.
2. *G..Z16 exclusion (fixed).* Since `g in Ag`, ..., `zcol in Az`, none of these anchors
   matches `P19(d)` for any `d in D19`.
3. *I17/O18 exclusion equivalence.* For every `d in D19`, `I17` matches `P19(d)` iff
   `icol notin A19(d)`, and `O18` matches `P19(d)` iff `ocol notin A19(d)`. Consequently
   `P19(d)` excludes both `I17` and `O18` iff `icol in A19(d)` and `ocol in A19(d)`.
4. *Necessary condition / fail-closed obstruction.* If `icol notin A19(d)` or
   `ocol notin A19(d)`, then `c(P19(d)) >= c(F)+1 >= 2`. Therefore any certificate in this
   1-slider family must cover both `icol` and `ocol`.
5. *Distance obstruction (breakdown of cert31 reduction).* If `|icol-ocol| >= b19`, then no
   contiguous block `A19(d)=[d,d+b19)` covers both `icol` and `ocol`; hence every member
   `P19(d)`, `d in D19`, is matched by `I17` or by `O18`, and the whole 20-block
   19-fixed-1-sliding family is fail-closed.
6. *Local sufficient condition (not automatic).* If `icol,ocol in A19(d)` and no other
   `lambda`-window anchor besides `F` agrees with `F` on all columns of `P19(d)`, then
   `c(P19(d))=c(F)=1` and `P19(d)` is a certificate.

## 2. Conditional 22-block 21-fixed-1-sliding certified subclass

**Definition (22-block 21-fixed-1-sliding family).** [definition] Under the same setup, fix
disjoint contiguous blocks `A1,A2,Ag,...,Az,Anew,Ai,A4 subset [0,lambda)` such that
`a_i in A_i` for `i=1,2`, `a3 in A4`, `g in Ag`, ..., `zcol in Az`, `newcol in Anew`, `icol in Ai`, and
`ocol notin A1 U A2 U Ag U ... U Az U Anew U Ai U A4`. Fix a block length `b20>=1` and let
`D20 := { d in Z : A20(d):=[d,d+b20) subset [0,lambda) and A20(d) is disjoint from
A1 U A2 U Ag U ... U Az U Ai U A4 }`
be admissible slider positions (assumed non-empty). Define
`P20(d) := F|_{A1 U A2 U Ag U ... U Az U Ai U A4 U A20(d)}`, for `d in D20`.

**Lemma (conditional 20-block reduction).** [proved] Under this definition:

1. *Affordable shape.* `|D20| <= lambda+1 <= L`. The family has the 21-block Lemma-A
   accounting shape: `21L + 21|D20| <= 42L`.
2. *G..I17 exclusion (fixed).* `G` does not match `P20(d)` for any `d in D20` because
   `g in Ag`; likewise `H2,...,I17` do not match because their columns lie in fixed blocks.
3. *O18 exclusion equivalence.* For every `d in D20`, `O18` matches `P20(d)` iff
   `ocol notin A20(d)`.
4. *Necessary condition / fail-closed obstruction (within this family).* If
   `ocol notin A20(d)`, then `c(P20(d)) >= c(F)+1 >= 2`. If any of `g,...,icol` is not
   covered by its fixed block and not covered by any `A20(d)`, then the corresponding extra
   near-copy matches every `P20(d)` and the whole family is fail-closed regardless of the
   slider.
5. *Local sufficient condition (not automatic).* If `ocol in A20(d)` and no other
   `lambda`-window anchor besides `F` agrees with `F` on all columns of `P20(d)`, then
   `c(P20(d))=c(F)=1` and `P20(d)` is a certificate.

## 3. Concrete instances (explicit constants)

All instances use `L=1000, lambda=999, h=25000, k_S=45, beta=350`, the base columns
`a1=100,a2=450,a3=800`, fixed `A1=[99,101), A2=[449,451), A4=[799,801)`, block
length `2`. The twenty-one extra near-copies are at anchor positions
`1000,2000,3000,4000,5000,9000,10000,11000,12000,13000,14000,15000,16000,17000,18000,
19000,20000,21000,22000,23000,24000` with single differing columns
`500,560,620,680,700,740,760,762,790,792,794,796,798,801,803,805,807,809,811,530,540`
(deterministic construction in verifier; `F1/F2/F3` are at positions `6000/7000/8000`).
The witness uses `h=25000` to accommodate the additional extra anchor position while keeping
`k_S=min(klog(h),L/2)=45`.

**Instance O3GHJKMNPQRTUVWXYZIO1 (22-block 21-fixed-1-sliding distance obstruction).**
[numerical] Base witness: `seed=50707, g=500, hcol=560, jcol=620, kcol=680, mcol=700,
ncol=740, pcol=760, qcol=762, rcol=790, tcol=792, ucol=794, vcol=796, wcol=798,
xcol=801, ycol=803, zcol=805, icol=807, ocol=809`. `S` is primitive, `c(F)=1`, and the
nineteen extra near-copies differ from `F` only at their named columns. Fix
`Ag=[499,501)` (covers `g=500`), `Ah=[559,561)`, `Aj=[619,621)`, `Ak=[679,681)`,
`Am=[699,701)`, `An=[739,741)`, `Ap=[759,761)`, `Aq=[761,763)`, `Ar=[789,791)`,
`At=[791,793)`, `Au=[793,795)`, `Av=[795,797)`, `Aw=[797,799)`, `Ax=[801,803)`,
`Ay=[803,805)`, `Az=[805,807)`, `As=[529,531)`, `Ab=[539,541)`, `Anew=[811,813)`; all are disjoint from `A1,A2,A4` and miss `icol,ocol`.
Slide `A19(d)=[d,d+2)` over the admissible set `D18` (`|D18|=941<=L`, disjoint from fixed
blocks). `G,H2,J3,K4,M5,N6,P7,Q8,R9,T10,U11,V12,W13,X14,Y15,Z16,E19,S20,B21` are excluded for all
`d in D18` by the fixed blocks. `I17` is coverable at `1` position and `O18` at `2`
positions, but `|icol-ocol|=2 >= b19=2`, so no slider position covers both
(`cover_both=0`). Every member is matched by `I17` or by `O18` (`941/941`, no certificate).

**Instance O3...R (22-block 21-fixed-1-sliding certified resolution).** [numerical] Same
witness. Fix `Ag,...,Az,Anew` as above and `Ai=[807,809)` (covers `icol=807`). Slide
`A20(d)=[d,d+2)` over the admissible set `D19` (`|D19|=939<=L`, disjoint from fixed
blocks). `G,...,Z16,E19,S20,B21,I17` are excluded for all `d in D19` by the fixed blocks. `O18` is
covered at `1` position; exactly that `1/939` position is unique (`c(P20(d))=1`).

**Control (bad fixed block, fail-closed).** [numerical] The verifier also retains the cert31
bad control (`Aw_bad` misses `wcol_b`, `wcol_b` in a one-position gap no admissible slider
covers): `954/954` W13-matched, `0` certificates.

## 4. Scope / non-claims

[proved/judgement] This note does not claim:
- a data-selection rule for choosing covering fixed blocks from reads in `O(nL)`;
- that every twenty-one-extra-near-copy witness admits covering fixed contiguous blocks;
- that a 2D Cartesian two-slider family is O(nL)-affordable;
- closure of the nineteen-extra case in general, closure of the O3/band gap, any lower bound,
  or milestone-2 completion;
- `C_506` membership of the constructed witness beyond the checked properties;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton
  own-length `L`-spectrum fibre class.

The gap narrowed here is cert31 recommended packet (b): the cert31 22-block 21-fixed-1-sliding
reduction breaks down in the nineteen-extra-near-copy case because, after fixing
`Ag,...,Az` covering `g,...,zcol`, one remaining contiguous slider cannot exclude two
remaining extra columns that are farther apart than the slider length
(O3GHJKMNPQRTUVWXYZIO1). The conditional 22-block 21-fixed-1-sliding family restores 1D
affordability and reduces the problem to the cert14 one-column case once
`g,...,zcol,icol` are fixed-covered (O3...R); the open part is data selection of those
covering fixed blocks.

## 5. Verifier

[finite-checked] `docs/research/verify_506_o3_three_block_cert35.py` (stdlib only,
deterministic, `python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail
(exit 1).

Blocks:
- **[A/B/E/F]** for O3GHJKMNPQRTUVWXYZIO1 (22-block 21-fixed-1-sliding obstruction):
  witness structure, family geometry, exhaustive enumeration (G..Z16 always excluded by fixed
  blocks, `cover_i=1`, `cover_o=2`, `cover_both=0`, `947/947` matched by I17 or O18, no
  certificate), Lemma-A-shape accounting.
- **[A/B/E/F]** for O3...R (21-block resolution): `Ai` covers `icol`, 1 o-covering position,
  unique, G..I17 always excluded.
- **[A/B/E/F]** for bad fixed block control: `Aw_bad` misses `wcol_b`, `954/954` W13-matched,
  0 certificates.
- **[G]** symbolic grid check of the equivalence and distance obstruction.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

**Question.** After cert34, is there a twenty-one-extra-near-copy obstruction showing the same
22-fixed-1-sliding breakdown pattern at the next level, or a certified subclass?

**Result.** Explicit 24-block 23-fixed-1-sliding obstruction plus conditional 24-block
certified subclass. For twenty-one extra one-column near-copies `G,H2,J3,K4,M5,N6,P7,Q8,R9,
T10,U11,V12,W13,X14,Y15,Z16,I17,O18,E19,S20,B21` at `g,hcol,jcol,kcol,mcol,ncol,pcol,qcol,rcol,tcol,
ucol,vcol,wcol,xcol,ycol,zcol,icol,ocol,newcol,scol,bcol`, the 24-block 23-fixed-1-sliding family (with
`Ag,...,Az,As,Ab,Anew` fixed covering `g,...,zcol,scol,bcol,newcol`) excludes `G,...,Z16,E19,S20,B21` always but excludes both
`I17` and `O18` iff the single slider covers both `icol` and `ocol`; if
`|icol-ocol|>=b19` this is geometrically impossible, so the whole family is fail-closed
(`941/941` matched by I17 or O18,
`g=500,...,icol=807,ocol=809,b19=2`). The conditional 24-block 23-fixed-1-sliding family
fixes `Ag,...,Az,As,Ab,Anew,Ai` covering `g,...,zcol,scol,bcol,newcol,icol` and slides `A20` over an admissible set
(`|D19|=939<=L`, 24-block Lemma-A shape), excluding `G,...,Z16,E19,S20,B21,I17` always and `O18` iff
`ocol` is covered: O3...R has 1 o-covering position, unique (`c=1`). Bad control
(`Aw_bad` misses `wcol_b`) is `954/954` W13-matched. Data selection of covering fixed
blocks remains open.

**Epistemic class.** [proved] Lemma (affordable 21-block shape, fixed G..Z16/E19 exclusion,
I17/O18 exclusion equivalence, necessary fail-closed condition, distance obstruction /
cert32-reduction breakdown, local sufficient condition) and conditional Lemma (22-block
affordable shape, fixed G..I17/E19 exclusion, O18 equivalence, fail-closed/bad-fixed-block
condition, local sufficient condition). [numerical] O3GHJKMNPQRTUVWXYZIO1/O3...R/bad
witness facts and exhaustive enumerations. [imported] Lemma C2, Lemma 2(1), Lemma A
accounting shape, cert4/cert12-34 context.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented
reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`,
worst-case `O(nL)`); witness parameters `L=1000,h=25000`.

**Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert35.py` (`OK`,
`--mutate` fails); cited notes.

**Failed approaches.** The cert32 21-block 20-fixed-1-sliding reduction (fix
`g,...,zcol,newcol`, slide for `icol`) fails on the nineteen-extra-near-copy case when the two
remaining extra columns are farther apart than the slider length (O3GHJKMNPQRTUVWXYZIO1:
`cover_both=0`, `947/947` I17|O18-matched). A 22-block family whose fixed block misses
`wcol_b` is fail-closed by `W13` when `wcol_b` lies in a one-position gap no admissible
slider covers (bad control, `954/954`).

**Recommended next packet.** Either (a) a data-chosen rule for selecting covering fixed
blocks `Ag,...,Ai,...` (or certifying absence) from reads in `O(nL)`, reducing the
r-extra-near-copy case to the cert14 one-column case via the (r+3)-block
(r+2)-fixed-1-sliding family, or (b) a twenty-two-extra-near-copy obstruction showing the
same 23-fixed-1-sliding breakdown pattern at the next level.

**Branch/commit.** `research/506-o3-three-block-cert35-20270102` / see git log on this branch.
