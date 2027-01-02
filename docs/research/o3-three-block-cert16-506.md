# O3G4 two-extra-near-copy case: 5-block 4-fixed-1-sliding certified subclass (cert15 followup) (#506 M2, `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` in a detached worktree (packet branch `research/506-o3-three-block-cert16-20270102`). It builds on [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2(1)), [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B accounting shape), [o3-three-block-cert4-506.md](o3-three-block-cert4-506.md) (4th-near-copy obstruction, witness O3G4), [o3-three-block-cert12-506.md](o3-three-block-cert12-506.md) (explicit 4-block certificate `P*` for O3G4), [o3-three-block-cert13-506.md](o3-three-block-cert13-506.md) (affordable 3-fixed-1-sliding family for O3G4), [o3-three-block-cert14-506.md](o3-three-block-cert14-506.md) (G-slot exclusion equivalence) and [o3-three-block-cert15-506.md](o3-three-block-cert15-506.md) (two-extra-near-copy 1-slider distance obstruction). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [imported], [judgement].

## Question

Cert15 (recommended next packet (a)) asked for a 5-block / two-slider affordable family for the two-extra-near-copy case, with an explicit certified instance or a fail-closed obstruction and explicit witness/constants. Give one concrete small certified subclass (or a fail-closed obstruction).

## 0. Imports

[imported] As in the cited notes. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window has `c(F)=1` and three named near-copies differing only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506). Lemma 2(1): a sub-pattern containing all variant columns certifies `F` iff no other `lambda`-window anchor agrees with `F` at those columns. Lemma A (affordable-obstruction note): fixed contiguous blocks plus one contiguous sliding block over `M<=L` positions has the `O(nL)` prefix-sum/Bernstein-union accounting shape. Cert4: an extra one-column near-copy `G` differing from `F` only at column `g` matches every sub-pattern of `F` whose support does not contain `g`. Cert14 Lemma G: for a 3-fixed-1-sliding 4-block family whose fixed blocks miss `g`, `G` matches `P(d)` iff `g notin A3(d)`. Cert15 Lemma GH: with two extra near-copies `G,H2` at `g,hcol`, a 1-slider family excludes both iff the single slider covers both `g` and `hcol`; if `|g-hcol|>=b3` this is geometrically impossible (O3GH2).

## 1. 5-block 4-fixed-1-sliding subclass (conditional on a g-covering fixed block)

**Definition (g-fixed, h-sliding 5-block family).** [definition] Let `F` be an O3-type window in a primitive circular word `S` of length `h>L`, `c(F)=1`, with variant columns `a1<a2<a3` and gap parameter `beta`. Suppose there exist two distinct `lambda`-window anchors `G != F`, `H2 != F` with `G` differing from `F` only at column `g` and `H2` differing from `F` only at column `hcol`, where `g != hcol` and `g,hcol notin {a1,a2,a3}`. Fix disjoint contiguous blocks `A1,A2,Ag,A4 subset [0,lambda)` such that `a_i in A_i` for `i=1,2`, `a3 in A4`, `g in Ag`, and `hcol notin A1 U A2 U Ag U A4` (the four fixed blocks cover `a1,a2,g,a3` and miss `hcol`). Fix a block length `b5>=1` and let
`D5 := { d in Z : A5(d):=[d,d+b5) subset [0,lambda) and A5(d) is disjoint from A1 U A2 U Ag U A4 }`
be admissible slider positions (assumed non-empty). Define
`P5(d) := F|_{A1 U A2 U Ag U A4 U A5(d)}`, for `d in D5`.

**Lemma GH5 (conditional affordable 5-block exclusion).** [proved] Under the definition above:

1. *Affordable shape.* `|D5| <= lambda+1 <= L`. The family is fixed before sampling (it depends on `A1,A2,Ag,A4,b5,lambda`, not on reads). It has the 5-block Lemma-A accounting shape: `5L + 5|D5| <= 10L` word operations per read per head and `<= 6H*L` candidate patterns over `<=6H` heads; the same Bernstein-union event gives failure `<=2^-12` at `m_2=B(k,e_2,8192HL^2)` [imported shape, 5 contiguous blocks].
2. *G exclusion (fixed). * Since `g in Ag` and `G` differs from `F` only at `g`, `G` disagrees with `F` on `Ag` and therefore does not match `P5(d)` for any `d in D5`.
3. *H2 exclusion equivalence.* For every `d in D5`, `H2` matches `P5(d)` iff `hcol notin A5(d)`. Equivalently, `H2` is excluded iff `hcol in A5(d)`.
4. *Necessary condition / fail-closed obstruction (within this family).* If `hcol notin A5(d)`, then `c(P5(d)) >= c(F)+1 >= 2` (a second anchor is `H2`). Therefore any certificate in this family must cover `hcol`.
5. *Local sufficient condition (not automatic).* If `hcol in A5(d)` and no other `lambda`-window anchor besides `F` agrees with `F` on all columns of `P5(d)`, then `c(P5(d))=c(F)=1` and `P5(d)` is a certificate by Lemma C2 / Lemma 2(1) [imported].
6. *Accounting contrast (2D Cartesian family).* The Cartesian 2-slider family that leaves both `g` and `hcol` to independent sliders has `|D1||D2|` members (quadratic in `L` in the worst case) and is not 1D-Lemma-A affordable by the same per-read/union accounting; the present family restores 1D affordability by committing one slider to a g-covering fixed block. Selecting such a `Ag` from data is open [judgement].

*Proof.* (1) `D5` is a subset of `[0,lambda-b5+1]`, so `|D5|<=L`. The 5-block accounting is Lemma A with 5 contiguous blocks [imported shape]. (2) `G` agrees with `F` at every column except `g`; since `g in Ag subset supp(P5(d))`, `G` disagrees with `F` at `g` and cannot be an anchor of `P5(d)`. (3) `H2` differs from `F` only at `hcol`; the four fixed blocks miss `hcol` by hypothesis, and `A5(d)` misses `hcol` iff `hcol notin A5(d)`. (4) If `hcol notin A5(d)` then `H2` is an anchor of `P5(d)` different from `F` by (3), and Lemma C2 gives `c(P5(d))>=c(F)` while `H2` supplies a second anchor. (5) By hypothesis only `F` matches; Lemma C2 gives `c(P5(d))>=c(F)` and uniqueness gives equality. (6) A Cartesian product of two ranges of size `Theta(L)` has size `Theta(L^2)`; the 1D prefix-sum/union shape used in (1) requires one slider. QED.

## 2. Concrete instances (explicit constants)

All instances use `L=1000, lambda=999, h=7000, k_S=39, beta=350`, the cert13/cert14 O3 base columns `a1=100,a2=450,a3=800`, fixed `A1=[99,101), A2=[449,451), A4=[799,801)`, slider block length `b5=2`. The two extra near-copies are `G` at anchor position `1100` with a single differing column `g`, and `H2` at anchor position `2200` with a single differing column `hcol`.

**Instance O3GH2R (certified 5-block resolution of the cert15 distance obstruction).** [numerical] Base witness O3GH2: `seed=50702, g=500, hcol=700` (cert15: 1-slider fail-closed because `|g-hcol|=200 >= b3`). Fix `Ag=[499,501)` (covers `g=500`, disjoint from `A1,A2,A4`, misses `hcol`). Slide `A5(d2)=[d2,d2+2)` over `D5={501,...,797}` (`M5=297<=L`, disjoint from fixed blocks). Then `G` is excluded for all `d2 in D5` (Ag covers g). `H2` is excluded iff `hcol in A5(d2)`, i.e. `d2 in {699,700}`. Exactly 2 of 297 positions cover `hcol` and both are unique (`c(P5(d2))=1`); the remaining 295 miss `hcol` and are all matched by `H2` (`c>=2`). This resolves the cert15 O3GH2 1-slider distance obstruction at the 5-block 1D-affordable level, conditional on the g-covering fixed block `Ag`.

**Instance O3GH1R (certified 5-block resolution when g is outside the cert15 slider range).** [numerical] Base witness O3GH1: `seed=50701, g=250, hcol=700` (cert15: 1-slider fail-closed because `g` is outside `[451,797]`). Fix `Ag=[249,251)` (covers `g=250`; this lies between `A1` and `A2`, so the fixed order is `A1,Ag,A2,A4`). Slide `A5(d2)=[d2,d2+2)` over `D5={451,...,797}` (`M5=347<=L`). `G` is excluded for all `d2 in D5`; `hcol` is covered at `d2 in {699,700}`; exactly those 2/347 positions are unique (`c=1`), and the remaining 345 are matched by `H2`.

**Control O3GH2B (bad g-fixed block, fail-closed).** [numerical] Same O3GH2 witness but fix `Ag_bad=[400,402)` (does not cover `g=500`, misses `hcol`; disjoint from the slider range). Sliding `A5(d2)` over `D5={501,...,797}` (`M5=297`) gives `cover_g_fixed=false`, `cover_h` in `{0,1}` as before, but every member is matched by `G` (`297/297`) because the fixed blocks do not cover `g`; no certificate exists in this bad family. This is the cert14/15 obstruction in the 5-block setting: a non-g-covering fixed block is fail-closed by `G`.

## 3. Scope / non-claims

[proved/judgement] This note does **not** claim:
- a data-selection rule for choosing `Ag` (or any g-covering fixed block) from reads in `O(nL)`;
- that every two-extra-near-copy witness admits a g-covering fixed contiguous block disjoint from `A1,A2,A4` and from `hcol` in the needed position;
- that the 2D Cartesian 2-slider family is O(nL)-affordable (Lemma GH5(6) records the opposite accounting obstruction);
- closure of the two-extra-near-copy case in general, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- C_506 membership of O3GH1/O3GH2 beyond the checked properties (primitivity, `c(F)=1`, exact one-column differences);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton own-length `L`-spectrum fibre class.

The gap narrowed here is cert15 recommended packet (a), in a 1D-affordable conditional form: once a fixed block covers the first extra near-copy column `g`, the remaining problem reduces to the cert14 one-extra-near-copy case and is solved by one Lemma-A-shaped slider (5-block 4-fixed-1-sliding family). This resolves O3GH2/O3GH1 explicitly at the family level. The open part is data selection of the g-covering block (and, more generally, coupled selection when both extra columns must be located from data).

## 4. Verifier

[verify_506_o3_three_block_cert16.py](verify_506_o3_three_block_cert16.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` makes every block fail (exit 1).

Blocks:
- **[A/B/E/F]** for O3GH2R (`g=500,hcol=700`, `Ag=[499,501)`, slider `A5` over 297 positions): witness structure, family geometry, exhaustive enumeration (G always excluded by Ag, 2 h-covering positions, both unique, 295 H2-matched when h missing), Lemma-A-shape accounting.
- **[A/B/E/F]** for O3GH1R (`g=250,hcol=700`, `Ag=[249,251)`, slider `A5` over 347 positions): 2 h-covering positions, both unique, 345 H2-matched when h missing.
- **[A/B/E/F]** for O3GH2B bad control (`Ag_bad=[520,522)` does not cover g): 297/297 matched by G, 0 certificates.
- **[G]** symbolic grid check of the equivalence `G excluded iff g in Ag` (fixed) and `H2 excluded iff hcol in A5(d2)`, plus the 2D Cartesian accounting obstruction (`|D1||D2|` can be quadratic).
- **[L]** Relative links resolve from `docs/research/`.

## Ledger

- **Question.** Give one concrete remaining O3-type gap after cert15: a 5-block / two-slider affordable family for the two-extra-near-copy case, or a fail-closed obstruction.
- **Result.** Conditional 5-block 4-fixed-1-sliding certified subclass (exact small step). For two extra one-column near-copies `G,H2` at `g,hcol`, fix four disjoint contiguous blocks covering `a1,a2,g,a3` (and missing `hcol`) and slide a fifth contiguous block `A5(d2)` over admissible `D5` (`|D5|<=L`). This 1D family has 5-block Lemma-A accounting shape. `G` is always excluded by the g-covering fixed block; `H2` matches iff `hcol notin A5(d2)`. Hence non-h-covering members are fail-closed by `H2`, and covering `hcol` is necessary. Instances: O3GH2R (`g=500,hcol=700`, cert15 distance-obstruction witness) with `Ag=[499,501)` has 2 h-covering positions (`d2=699,700`), both unique (`c=1`), 295/297 H2-matched when h missing; O3GH1R (`g=250,hcol=700`) with `Ag=[249,251)` has 2/347 unique h-covering positions, 345 H2-matched. Bad control O3GH2B (`Ag` misses g) is 297/297 G-matched (fail-closed). The Cartesian 2-slider family is quadratic, so not 1D-Lemma-A affordable; data selection of `Ag` remains open.
- **Epistemic class.** [proved] Lemma GH5 (affordable 5-block shape, fixed G exclusion, H2 exclusion equivalence, necessary fail-closed condition, local sufficient condition, Cartesian-accounting obstruction). [numerical] O3GH2R/O3GH1R/O3GH2B witness facts and exhaustive enumerations. [imported] Lemma C2, Lemma 2(1), Lemma A accounting shape, cert4/cert12/cert13/cert14/cert15 context.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, worst-case `O(nL)`); witness parameters `L=1000,h=7000`.
- **Evidence.** `python3 -I docs/research/verify_506_o3_three_block_cert16.py` (`OK`, `--mutate` fails); cited notes.
- **Failed approaches.** A 1-slider 4-block family cannot cover two far-apart extra columns (cert15 O3GH2). A 5-block family whose g-fixed block misses `g` is fail-closed by `G` (O3GH2B, 297/297). The 2D Cartesian two-slider family is quadratic in range size, so not 1D-Lemma-A affordable.
- **Recommended next packet.** Either (a) a data-chosen rule for selecting a g-covering fixed block `Ag` (or certifying its absence) from reads in `O(nL)`, reducing the two-extra-near-copy case to the cert14 one-column case, or (b) a three-extra-near-copy / two-remaining-columns obstruction showing where the 4-fixed-1-sliding reduction itself breaks down.
- **Branch/commit.** `research/506-o3-three-block-cert16-20270102` (this commit).
