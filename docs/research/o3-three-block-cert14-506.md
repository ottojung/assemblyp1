# O3G4 general G-slot 4-block family: extra-near-copy exclusion equivalence (cert13 followup) (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert14-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B accounting shape), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy obstruction, witness O3G4), [o3-three-block-cert12-506.md](o3-three-block-cert12-506.md) (explicit 4-block certificate `P*` for O3G4) and [o3-three-block-cert13-506.md](o3-three-block-cert13-506.md) (affordable 3-fixed-1-sliding family for O3G4). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert13 gave an affordable 3-fixed-1-sliding 4-block family containing a certificate for the specific witness O3G4 and showed that covering `g4=600` is necessary and sufficient for uniqueness within that family. The remaining gap named by cert13 is (b) a general 4th-near-copy subclass: when an extra one-column near-copy defeats all 3-block budget certificates, give an affordable 4-block family with an explicit exclusion condition. Give one concrete small certified subclass (or a fail-closed obstruction) with explicit witness/constants.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a sub-pattern containing all variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those columns. Lemma A (affordable-obstruction note): fixed contiguous blocks plus one contiguous sliding block over `M<=L` positions has the `O(nL)` prefix-sum/Bernstein-union accounting shape. Cert4: an extra one-column near-copy `G` differing from `F` only at column `g` matches every sub-pattern of `F` whose support does not contain `g`.

## 1. General G-slot subclass

**Definition (G-slot 3-fixed-1-sliding 4-block family).** [definition] Let `F` be an O3-type window in a primitive circular word `S` of length `h>L`, `c(F)=1`, with variant columns `a1<a2<a3` and gap parameter `beta`. Suppose there exists a `lambda`-window anchor `G != F` with `G` differing from `F` only at column `g`, where `g notin {a1,a2,a3}`. Fix disjoint contiguous blocks `A1,A2,A4 subset [0,lambda)` with `A1 < A2 < A4` (interval order), `a_i in A_i` for `i=1,2` and `a3 in A4`, and `g notin A1 U A2 U A4`. Fix a block length `b3>=1` and let
`D := { d in Z : A2.end <= d  and  d+b3 <= A4.start }`
be the admissible slider positions (assumed non-empty). Define `A3(d) := [d,d+b3)` and
`P(d) := F|_{A1 U A2 U A3(d) U A4}`, for `d in D`.

**Lemma G (affordable G-exclusion equivalence).** [proved] Under the definition above:

1. *Affordable shape.* `|D| <= lambda+1 <= L`. The family is fixed before sampling (it depends on `A1,A2,A4,b3,lambda`, not on reads). It has the 4-block Lemma-A accounting shape: `4L + 4|D| <= 8L` word operations per read per head and `<= 6H*L` candidate patterns over `<=6H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)` [imported shape].
2. *G-exclusion equivalence.* For every `d in D`, `G` is an anchor of `P(d)` iff `g notin A3(d)`. Equivalently, `G` is excluded by `P(d)` iff `g in A3(d)` iff `d <= g < d+b3`.
3. *Necessary condition / fail-closed obstruction.* If `g notin A3(d)`, then `c(P(d)) >= c(F)+1 >= 2`; in particular `P(d)` is not a certificate of `F`. Therefore any certificate in this family must cover `g`.
4. *Sufficient local condition (not automatic).* If `g in A3(d)` and no other `lambda`-window anchor besides `F` agrees with `F` on all columns of `P(d)`, then `c(P(d))=c(F)=1` and `P(d)` is a certificate by Lemma C2 / Lemma 2(1) [imported].

*Proof.* (1) `D subset [0, lambda-b3+1]` has size `<=L`. The accounting is Lemma A with 4 contiguous blocks [imported]. (2) `G` differs from `F` only at column `g`. The fixed blocks do not contain `g` by hypothesis, so `G` agrees with `F` on `A1 U A2 U A4`. Thus `G` agrees with `F` on `P(d)` iff `G` agrees with `F` on `A3(d)`, which holds iff `g notin A3(d)`. (3) If `g notin A3(d)` then `G` is an anchor of `P(d)` different from `F` by (2), and Lemma C2 gives `c(P(d))>=c(F)` while `G` supplies a second anchor. (4) By hypothesis only `F` matches; Lemma C2 gives `c(P(d))>=c(F)` and uniqueness gives equality. QED.

## 2. Concrete instances (explicit constants)

All instances use `L=1000, lambda=999, h=7000, k_S=39, beta=350`, the cert13/cert4 O3 base columns `a1=100,a2=450,a3=800`, fixed blocks `A1=[99,101), A2=[449,451), A4=[799,801)`, slider `A3(d)=[d,d+2)`, `D={451,...,797}`, `M=347<=L`. The extra near-copy is `G` at anchor position `1500` with a single differing column `g`.

**Instance O3G4 (certified member exists).** [numerical] `seed=50661, g=600` (the cert4/cert12/cert13 witness). `S` is primitive, `c(F)=1`, `F1/F2/F3/G` differ from `F` only at `100/450/800/600`. In family `D`: exactly `2` positions cover `g` (`d=599,600`), both have `c(P(d))=1` (certificates); the remaining `345` positions miss `g` and are all matched by `G` (fail-closed by Lemma G(3)).

**Instance O3G5 (fail-closed for this family).** [numerical] `seed=50662, g=250`. `S` is primitive, `c(F)=1`, `F1/F2/F3/G` differ from `F` only at `100/450/800/250`. The fixed blocks miss `g=250` and the slider range is `[451,797]`, so no admissible `d` covers `g` (`cover_g=0`). Consequently every `P(d)`, `d in D`, is matched by `G` (`347/347`) and no member of this family is a certificate. This is an explicit fail-closed obstruction for this fixed-anchor/slider choice: the affordable family is well-formed but its slider cannot reach the extra near-copy column.

**Instance O3G6 (certified member exists, different g).** [numerical] `seed=50663, g=700`. `S` is primitive, `c(F)=1`, diffs at `100/450/800/700`. Exactly `2` positions cover `g` (`d=699,700`), both unique (`c=1`); the remaining `345` miss `g` and are all matched by `G`.

All three instances also satisfy the covering=>G-excluded side directly (a covering member contains `g`, where `G` disagrees with `F`).

## 3. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for choosing `A1,A2,A4`, `b3`, or `d` from reads in `O(nL)`;
- that for every O3G4-style extra-near-copy witness there exists a choice of fixed blocks/slider range for which some covering member is a certificate;
- that covering `g` is sufficient for uniqueness in general (Lemma G(4) requires no other anchor besides `F`; O3G5 shows covering may be impossible for a bad slider range, and non-covering is the only obstruction proved here);
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of O3G4/O3G5/O3G6 beyond the checked properties (primitivity, `c(F)=1`, exact one-column differences);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is the cert13 generalization gap: the G-exclusion condition is structural (Lemma G) for the whole G-slot subclass, not only O3G4. The fail-closed O3G5 instance shows that an affordable fixed-anchor family may miss the extra near-copy column entirely; selecting anchors/slider range from data remains open.

## 4. Verifier

[verify_506_o3_three_block_cert14.py](verify_506_o3_three_block_cert14.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A/B/E/F]** for O3G4 (`g=600`): witness structure, family geometry, exhaustive 347-position slide (2 cover, 2 unique, 345 G-matched when missing), Lemma-A-shape accounting.
- **[A/B/E/F]** for O3G5 (`g=250`, fail-closed): same structure; 0 cover, 0 unique, 347/347 G-matched.
- **[A/B/E/F]** for O3G6 (`g=700`): 2 cover, 2 unique, 345/347 G-matched.
- **[G]** symbolic grid check of the equivalence `G matches P(d) iff g notin A3(d)`.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give one concrete remaining O3-type gap after cert13: a general 4th-near-copy affordable subclass with an explicit exclusion condition, or a fail-closed obstruction.
- **Result.** General G-slot subclass (exact small step). For an O3-type window with one extra one-column near-copy `G` at column `g`, any 3 fixed disjoint contiguous blocks covering `a1,a2,a3` but not `g`, plus a contiguous slider `A3(d)=[d,d+b3)` over admissible `D` (`|D|<=L`), form a 4-block Lemma-A-affordable family with the equivalence: `G` matches `P(d)` iff `g notin A3(d)`. Hence non-covering members are fail-closed (`c(P(d))>=2`), and covering `g` is necessary for any certificate in the family. Instances: O3G4 (`g=600`) has 2 covering / 2 unique / 345 G-matched non-covering; O3G5 (`g=250`, outside slider range) is fail-closed for the whole family (0 covering, 347/347 G-matched); O3G6 (`g=700`) has 2 covering / 2 unique.
- **Epistemic class.** [proved] Lemma G (affordable shape, G-exclusion equivalence, necessary fail-closed condition, local sufficient condition). [numerical] O3G4/O3G5/O3G6 witness facts and exhaustive 347-position enumerations. [imported] Lemma C2, Lemma 2(1), Lemma A accounting shape, cert4/cert12/cert13 context.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert14.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** A fixed-anchor family whose slider range does not reach `g` is fail-closed on that witness (O3G5: 347/347 G-matched). Covering `g` is necessary but not claimed sufficient in general.
- **Recommended next packet.** Either (a) a data-chosen rule for selecting fixed anchors/slider range so that the G-slot family covers the extra-near-copy column for O3G4-style windows (or a fail-closed obstruction), or (b) a second extra-near-copy case (two outside columns) showing the corresponding 5-block / two-slider obstruction.
- **Branch/commit.** `research/506-o3-three-block-cert14-20270102` (this commit).
