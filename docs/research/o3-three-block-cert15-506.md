# O3G4 two-extra-near-copy case: 1-slider fail-closed obstruction (cert14 followup) (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert15-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B accounting shape), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy obstruction, witness O3G4), [o3-three-block-cert12-506.md](o3-three-block-cert12-506.md) (explicit 4-block certificate `P*` for O3G4), [o3-three-block-cert13-506.md](o3-three-block-cert13-506.md) (affordable 3-fixed-1-sliding family for O3G4) and [o3-three-block-cert14-506.md](o3-three-block-cert14-506.md) (general G-slot exclusion equivalence). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert14 (recommended next packet (b)) asked for the two-extra-near-copy case: when two outside one-column near-copies defeat 3-block budget certificates, give the corresponding 5-block / two-slider obstruction (or an affordable certified subclass) with explicit witness/constants. Give one concrete small certified subclass or a fail-closed obstruction.

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a sub-pattern containing all variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those columns. Lemma A (affordable-obstruction note): fixed contiguous blocks plus one contiguous sliding block over `M<=L` positions has the `O(nL)` prefix-sum/Bernstein-union accounting shape. Cert4: an extra one-column near-copy `G` differing from `F` only at column `g` matches every sub-pattern of `F` whose support does not contain `g`. Cert14 Lemma G: for a 3-fixed-1-sliding 4-block family whose fixed blocks miss `g`, `G` matches `P(d)` iff `g notin A3(d)`.

## 1. Two-extra-near-copy 1-slider subclass

**Definition (two-extra G,H G-slot family).** [definition] Let `F` be an O3-type window in a primitive circular word `S` of length `h>L`, `c(F)=1`, with variant columns `a1<a2<a3` and gap parameter `beta`. Suppose there exist two distinct `lambda`-window anchors `G != F`, `H2 != F` with `G` differing from `F` only at column `g` and `H2` differing from `F` only at column `hcol`, where `g != hcol` and `g,hcol notin {a1,a2,a3}`. Fix disjoint contiguous blocks `A1,A2,A4 subset [0,lambda)` with `A1 < A2 < A4` (interval order), `a_i in A_i` for `i=1,2` and `a3 in A4`, and `g,hcol notin A1 U A2 U A4`. Fix a block length `b3>=1` and let
`D := { d in Z : A2.end <= d  and  d+b3 <= A4.start }`
be the admissible slider positions (assumed non-empty). Define `A3(d) := [d,d+b3)` and
`P(d) := F|_{A1 U A2 U A3(d) U A4}`, for `d in D`.

**Lemma GH (two-column exclusion equivalence and 1-slider distance obstruction).** [proved] Under the definition above:

1. *Affordable shape.* `|D| <= lambda+1 <= L`. The family is fixed before sampling and has the 4-block Lemma-A accounting shape: `4L + 4|D| <= 8L` word operations per read per head and `<= 6H*L` candidate patterns over `<=6H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)` [imported shape].
2. *Two-column exclusion equivalence.* For every `d in D`, `G` matches `P(d)` iff `g notin A3(d)`, and `H2` matches `P(d)` iff `hcol notin A3(d)`. Consequently `P(d)` excludes both `G` and `H2` iff `g in A3(d)` and `hcol in A3(d)`.
3. *Necessary condition / fail-closed obstruction.* If `g notin A3(d)` or `hcol notin A3(d)`, then `c(P(d)) >= c(F)+1 >= 2` (a second anchor is `G` or `H2` respectively). Therefore any certificate in this 1-slider family must cover both `g` and `hcol`.
4. *Distance obstruction (1-slider). * If `|g-hcol| >= b3`, then no contiguous block `A3(d)=[d,d+b3)` covers both `g` and `hcol`; hence every member `P(d)`, `d in D`, is matched by `G` or by `H2`, and the whole 1-slider family is fail-closed. This is the explicit 1-slider obstruction corresponding to cert14's recommended two-extra-near-copy / two-slider case: one contiguous slider is geometrically insufficient when the two extra columns are farther apart than the slider length.
5. *Sufficient local condition (not automatic).* If `g,hcol in A3(d)` and no other `lambda`-window anchor besides `F` agrees with `F` on all columns of `P(d)`, then `c(P(d))=c(F)=1` and `P(d)` is a certificate by Lemma C2 / Lemma 2(1) [imported].

*Proof.* (1) As in cert14 Lemma G(1) [imported]. (2) Apply cert14 Lemma G(2) to `G` and to `H2` separately: fixed blocks miss both columns by hypothesis, so `G` (resp. `H2`) agrees with `F` on `P(d)` iff it agrees on `A3(d)`, iff `g notin A3(d)` (resp. `hcol notin A3(d)`). (3) Immediate from (2) and Lemma C2. (4) A contiguous interval of length `b3` has diameter `b3-1`, so it cannot contain two integers at distance `>=b3`. Combine with (3). (5) By hypothesis only `F` matches; Lemma C2 gives `c(P(d))>=c(F)` and uniqueness gives equality. QED.

## 2. Concrete instances (explicit constants)

All instances use `L=1000, lambda=999, h=7000, k_S=39, beta=350`, the cert13/cert14 O3 base columns `a1=100,a2=450,a3=800`, fixed blocks `A1=[99,101), A2=[449,451), A4=[799,801)`, slider `A3(d)=[d,d+2)`, `D={451,...,797}`, `M=347<=L`. The two extra near-copies are `G` at anchor position `1100` with a single differing column `g`, and `H2` at anchor position `2200` with a single differing column `hcol`.

**Instance O3GH1 (fail-closed; one outside range).** [numerical] `seed=50701, g=250, hcol=700`. `S` is primitive, `c(F)=1`, `F1/F2/F3/G/H2` differ from `F` only at `100/450/800/250/700`. The fixed blocks miss `g,hcol`; `g=250` is outside the slider range `[451,797]` (`cover_g=0`), while `hcol=700` is coverable (`cover_h=2`, positions `d=699,700`). No position covers both (`cover_both=0`); every `P(d)` is matched by `G` or `H2` (`347/347`, in fact `G` matches all `347` because `g` is never covered). This is fail-closed for the whole 1-slider family.

**Instance O3GH2 (fail-closed; both inside range but far apart, 1-slider distance obstruction).** [numerical] `seed=50702, g=500, hcol=700`. `S` is primitive, `c(F)=1`, diffs at `100/450/800/500/700`. Both `g` and `hcol` lie inside the slider range (`cover_g=2` at `d=499,500`; `cover_h=2` at `d=699,700`), but `|g-hcol|=200 >= b3=2`, so no single slider position covers both (`cover_both=0`). Every `P(d)` is matched by `G` or by `H2` (`347/347`); no member is a certificate. This is the explicit 1-slider distance obstruction of Lemma GH(4).

**Instance O3GH3 (necessary condition satisfiable; adjacent columns).** [numerical] `seed=50703, g=599, hcol=600`. `S` is primitive, `c(F)=1`, diffs at `100/450/800/599/600`. `cover_g=2` (`d=598,599`), `cover_h=2` (`d=599,600`), `cover_both=1` (`d=599` only, since `A3(599)=[599,601)` covers both `599` and `600`). The both-covering member is unique (`c(P(599))=1`), while the remaining `346` members are matched by `G` or `H2`. This is a positive control: the Lemma GH(3) necessary condition is satisfiable when `|g-hcol| < b3`, and the unique member is the both-covering one (sufficiency is not claimed in general).

## 3. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for choosing `A1,A2,A4`, `b3`, or `d` from reads in `O(nL)`;
- that for every two-extra-near-copy witness there exists a 1-slider family covering both `g` and `hcol` (Lemma GH(4) gives the opposite obstruction when `|g-hcol|>=b3`);
- construction or verification of a 5-block / two-slider affordable family (named by cert14 as the natural next shape); this note only records the 1-slider obstruction;
- that covering both `g` and `hcol` is sufficient for uniqueness in general (Lemma GH(5) requires no other anchor besides `F`);
- closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of O3GH1/O3GH2/O3GH3 beyond the checked properties (primitivity, `c(F)=1`, exact one-column differences);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is cert14 recommended packet (b): the two-extra-near-copy case has an explicit structural 1-slider obstruction. Excluding both extra near-copies with one contiguous slider requires covering both columns simultaneously, which is geometrically impossible when their distance is at least the slider length (O3GH2). A natural next affordable shape is a 5-block / two-slider family (two independent contiguous sliders, still constant-block Lemma-A accounting shape), but selecting/guaranteeing such a family from data remains open.

## 4. Verifier

[verify_506_o3_three_block_cert15.py](verify_506_o3_three_block_cert15.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A/B/E/F]** for O3GH1 (`g=250,hcol=700`, one outside range): witness structure, family geometry, exhaustive 347-position slide (cover_g=0, cover_h=2, cover_both=0, 347/347 G|H-matched when not both), Lemma-A-shape accounting.
- **[A/B/E/F]** for O3GH2 (`g=500,hcol=700`, far apart): cover_g=2, cover_h=2, cover_both=0, 347/347 G|H-matched when not both.
- **[A/B/E/F]** for O3GH3 (`g=599,hcol=600`, adjacent): cover_g=2, cover_h=2, cover_both=1, unique_cover_both=1, 346/347 G|H-matched when not both.
- **[G]** symbolic grid check of the equivalence `G matches iff g notin A3(d)`, `H2 matches iff hcol notin A3(d)`, and the distance obstruction `|g-hcol|>=b3 => no single slider covers both`.
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give one concrete remaining O3-type gap after cert14: the two-extra-near-copy case, as an explicit 5-block/two-slider obstruction or a certified subclass.
- **Result.** Two-extra-near-copy 1-slider obstruction (exact small step). For an O3-type window with two extra one-column near-copies `G,H2` at columns `g,hcol`, the 3-fixed-1-sliding 4-block family (Lemma-A shape) excludes both iff the slider covers both `g` and `hcol`. Covering both is necessary for any certificate in this family. If `|g-hcol|>=b3`, no contiguous slider of length `b3` covers both, so the whole 1-slider family is fail-closed. Instances: O3GH1 (`g=250` outside range, `hcol=700` inside) has cover_both=0 and 347/347 G|H-matched; O3GH2 (`g=500,hcol=700`, both in range, distance 200) has cover_both=0 and 347/347 G|H-matched (explicit distance obstruction); O3GH3 (`g=599,hcol=600`, adjacent) has cover_both=1 and that member is unique (`c=1`).
- **Epistemic class.** [proved] Lemma GH (affordable shape, two-column exclusion equivalence, necessary fail-closed condition, 1-slider distance obstruction, local sufficient condition). [numerical] O3GH1/O3GH2/O3GH3 witness facts and exhaustive 347-position enumerations. [imported] Lemma C2, Lemma 2(1), Lemma A accounting shape, cert4/cert12/cert13/cert14 context.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert15.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** A single contiguous slider cannot exclude two extra near-copies whose columns are farther apart than the slider length (O3GH2: 347/347 G|H-matched). A slider range that misses one extra column is also fail-closed (O3GH1).
- **Recommended next packet.** Either (a) a 5-block / two-slider affordable family (two independent contiguous sliders over admissible ranges, constant-block Lemma-A accounting shape) for the two-extra-near-copy case, with an explicit certified instance or a fail-closed obstruction, or (b) a data-chosen rule for selecting slider ranges/anchors so that a two-slider family covers both extra columns (or a fail-closed obstruction).
- **Branch/commit.** `research/506-o3-three-block-cert15-20270102` (this commit).
