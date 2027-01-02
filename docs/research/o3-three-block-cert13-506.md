# O3G4 4-block affordable 3-fixed-1-sliding certificate family (cert12 followup) (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert13-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B accounting shape), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy obstruction, witness O3G4) and [o3-three-block-cert12-506.md](o3-three-block-cert12-506.md) (explicit 4-block certificate `P*` for O3G4, non-affordable as a single pattern). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert12 gave an explicit 4-contiguous-block certificate `P*` for the cert4 witness O3G4 (total length 8, `c(P*)=1`) but noted it is a single pattern, not a Lemma-A affordable family, and gave no data-selection rule. Give one concrete remaining O3-type gap not yet certified after cert12: an affordable (Lemma-A accounting shape) 4-block family containing a certificate for O3G4, or a fail-closed obstruction, with exact witness/constants.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a sub-pattern containing all variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those columns. Lemma A (affordable-obstruction note): a fixed-two-anchor 3-block family with `M <= L` sliding positions is `O(nL)`-affordable by prefix sums / Bernstein union (`m_2=B(k,e_2,8192HL^2)`, union failure `<=2^-12` for `<=6HL` fixed patterns). The same accounting shape applies to any constant number of contiguous blocks with all but one fixed before sampling and one contiguous sliding block over `M<=L` positions: `r` prefix-sum passes over `L` positions plus `r*M` lookups per read per head, and the same fixed-family Bernstein/union event over `<=6HL` candidate patterns. Cert4: O3G4 has an extra one-column near-copy `G4` at `g4=600` and no 1/2/3-contiguous-block certificate of total length `<= k_S` exists. Cert12: the 4-point pattern is not unique but the 4-block `P*=F[99,101) U F[449,451) U F[599,601) U F[799,801)` is a certificate (`c(P*)=1`).

## 1. Witness O3G4 (imported)

[definition + numerical] `L=1000`, `lambda=999`, `h=7000`, `k_S=39`, `beta=350`. `S=O3G4` is the Random(50661) length-7000 word over `ACGT` with `Z=S[0,1000)` copied to positions `1500,3000,4500,5800` and the letter at offsets `600,100,450,800` respectively advanced cyclically in `A,C,G,T` (cert4). `F=S[0,999)`.

Verified [numerical, verifier [A]]: `S` is primitive, `c(F)=1`; `F1=S[3000,3999)` differs from `F` only at `a1=100`; `F2=S[4500,5499)` only at `a2=450`; `F3=S[5800,6799)` only at `a3=800`; `G4=S[1500,2499)` differs from `F` only at `g4=600`.

## 2. 3-fixed-1-sliding 4-block family

**Definition (G4-slot family).** [definition] Fix the three contiguous blocks
`A1=[99,101)`, `A2=[449,451)`, `A4=[799,801)` (covering `a1=100,a2=450,a3=800` respectively), and let the middle block slide:
`A3(d)=[d,d+2)`, for integer `d` with `451 <= d <= 797` (equivalently `A2` ends at or before `A3(d)` starts and `A3(d)` ends at or before `A4` starts). Define
`G4F(F) := { F|_{A1 U A2 U A3(d) U A4} : d=451,...,797 }`.

This is the 4-block analogue of the Lemma-A affordable shape: three fixed contiguous blocks, one contiguous sliding block, fixed before sampling.

**Lemma Q (affordable 4-block family for O3G4).** [proved + numerical] For witness O3G4 and `G4F`:

1. *Geometry / affordability shape.* `A1,A2,A4` cover `a1,a2,a3`. The family has `M = 347` admissible positions (`451 <= d <= 797`), `M <= L`. The family is fixed before sampling (positions depend on `A1,A2,A4,lambda`, not on reads) and has the Lemma-A accounting shape with 4 blocks: `4L + 4M <= 8L` word operations per read per head and `<= 6HL` candidate patterns over `<=6H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)`.
2. *Certificate member.* The member `d=599`, i.e.
   `P* = F[99,101) U F[449,451) U F[599,601) U F[799,801)`,
   covers `g4=600` and has `c(P*)=1`; it is a certificate of `F` by Lemma C2 / Lemma 2(1) [imported] since it covers `a1,a2,g4,a3` and is unique.
3. *Fail-closed obstruction within the family (G4 column).* A member `F|_{A1 U A2 U A3(d) U A4}` covers `g4` iff `d in {599,600}`. For every member that does not cover `g4` (`345` of `347` positions), `G4` is a matching anchor (it differs from `F` only at `g4` and the fixed blocks do not contain `g4`), hence `c(P(d)) >= 2 > c(F)`.
4. *Exhaustive family outcome.* Over all `347` admissible `d`: exactly `2` positions cover `g4` (`d=599,600`), both have `c(P(d))=1`; the remaining `345` positions all miss `g4` and are matched by `G4`.

*Proof.* (1) The endpoint arithmetic is direct: `d_lo=A2[1]=451`, `d_hi=A4[0]-b3=797`, `M=347<=1000=L`. The cost/union accounting is the Lemma-A shape [imported] with 4 contiguous blocks instead of 3. (2) `d=599` gives `[599,601)` containing `600`; direct/bit-mask count is 1 (cert12). (3) `A3(d)=[d,d+2)` covers `600` iff `d<=600<d+2`, i.e. `d in {599,600}`. `G4` agrees with `F` everywhere except column `600`; the fixed blocks `A1,A2,A4` lie in `[99,101) U [449,451) U [799,801)` and therefore do not contain `600`, so `G4` matches a member iff that member does not contain `600`. (4) Finite exhaustive enumeration over `d=451..797` (verifier [E]). QED (numerical/exhaustive parts are [numerical]).

## 3. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for finding the four columns or the three fixed anchors from reads in `O(nL)` (the data-chosen rule remains open; this note only gives the affordable family given those anchors);
- that every O3G4-style extra-near-copy witness admits such a 3-fixed-1-sliding 4-block certificate, or any characterization of that case;
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of O3G4 beyond the imported/checked properties (primitivity, `c(F)=1`, exact one-column differences);
- that 4-block families are needed or sufficient in general for the O3 gap;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is the cert12 affordability gap for O3G4: the cert12 certificate is not merely an isolated pattern but lies in an explicit 3-fixed-1-sliding 4-block family with `M=347<=L` (Lemma-A accounting shape). Within that family, covering the extra near-copy column `g4` is necessary and sufficient for uniqueness on this witness (the 345 non-covering members are all matched by `G4`).

## 4. Verifier

[verify_506_o3_three_block_cert13.py](verify_506_o3_three_block_cert13.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A]** O3G4 witness: primitivity, `c(F)=1`, `k_S=39`, exact one-column diffs for F1/F2/F3/G4.
- **[B]** 3-fixed-1-sliding family geometry: fixed blocks cover `a1,a2,a3`; `d` range `451..797`, `M=347<=L`.
- **[C]** Explicit certifying member `d=599`: covers `g4`, direct/bit-mask count 1.
- **[D]** Control member `d=451`: misses `g4`, `c>=2`, G4 matches (fail-closed member).
- **[E]** Exhaustive slide over `d=451..797`: 347 positions, 2 cover `g4`, both unique, 345 miss `g4` and all matched by G4.
- **[F]** Lemma-A-shape accounting: `M<=L`, `4L+4M<=8L`, `<=6HL` patterns.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give an affordable (Lemma-A accounting shape) 4-block family containing a certificate for O3G4, or a fail-closed obstruction.
- **Result.** Affordable family for O3G4 (exact small step). Fix `A1=[99,101), A2=[449,451), A4=[799,801)` covering `a1,a2,a3` and slide `A3(d)=[d,d+2)`, `d=451..797` (`M=347<=L`). This 3-fixed-1-sliding 4-block family has Lemma-A accounting shape. Member `d=599` is the cert12 certificate (`c=1`). In this family, covering `g4=600` is necessary and sufficient for uniqueness on O3G4: exactly `d=599,600` cover `g4` and are unique; the other 345 members miss `g4` and are all matched by `G4` (fail-closed within the family).
- **Epistemic class.** [proved] family geometry, G4-matching obstruction for non-covering members, Lemma-A-shape accounting. [numerical] O3G4 witness facts, direct/bit-mask counts, exhaustive 347-position enumeration. [imported] Lemma C2, Lemma 2(1), Lemma A accounting shape, cert4/cert12 witness facts.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert13.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** Any member of this family that does not cover `g4` is matched by the extra near-copy `G4` (345/347 positions). The 4-point pattern (no blocks) is not unique (cert12 control, count 34).
- **Recommended next packet.** Either (a) a data-chosen rule for selecting the three fixed anchors / the g4-slot from reads in `O(nL)` for O3G4-style windows (or a fail-closed obstruction), or (b) a general 4th-near-copy subclass: when an extra one-column near-copy defeats all 3-block budget certificates, give an affordable 4-block family selected by a provable rule.
- **Branch/commit.** `research/506-o3-three-block-cert13-20270102` (this commit).
