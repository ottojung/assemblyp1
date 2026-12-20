# Independent audit of `x10-o7-spec-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7SA-1--R-O7SA-4

Status: **independent audit review; PASS with repairs; O7 stays OPEN and E27
keeps its label; no milestone completion.** Session 50, 2026-12-20, branch
`research/506-s50-o7specaudit-20261220`, based on
`origin/research/506-s50-o7spec-20261220` at `1c64af31` with
`origin/optimal-noisy` merged in. I wrote none of the audited material and
reused none of its code: my independent exact verifier is
[verify_506_x10_o7_spec_audit.py](verify_506_x10_o7_spec_audit.py) (standard
library and `fractions.Fraction` only, no randomness, no floating point in
any decision, no code shared with any other 506 verifier). Exactly
`epsilon = 1/20`; no Lean.

Scope lock and benchmark:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and issue
#506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate is considered.
This audit proves no general lower bound, closes no leaf and does not claim
milestone 2.

Labels: **PASS**, **PASS with repair**, **FAIL**; the repairs are
R-O7SA-1--R-O7SA-4, applied inline to the audited note (and R-O7SA-1/R-O7SA-2
to the O7 gap-map paragraph).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem Spec-1 and Theorem Spec-3: statements and proofs | **FAIL as written, repaired** (Theorem Spec-1; R-O7SA-1) / **PASS** (Theorem Spec-3) |
| 2 | Theorem Spec-2: `M_L = Y` proved here, `q_S != q_g` imported audited | **PASS** |
| 3 | Proposition Spec-4: blindness is not implied by profile equality | **PASS with repair** R-O7SA-1 (only the `M_1` citation) |
| 4 | The Section 4 consequences | **PASS** |
| 5 | The headline: the FO-R aggregated spectrum stays OPEN, no blindness or separation beyond what is proved | **PASS with repair** R-O7SA-2 (the open range is `1 <= r <= L-1`, not only `2 <= r <= L-1`) |
| 6 | Imported audited items used only at their audited scope | **PASS** |
| 7 | Failed approaches recorded, not used | **PASS with repair** R-O7SA-4 (census wording; the `r = 1` hope was used before R-O7SA-1) |
| 8 | Scope: O7 OPEN, E27 label, no upgrade, milestone 2 not complete, exactly `epsilon = 1/20`, no axiom/sorry/admit, no removed claim reintroduced | **PASS** |
| 9 | The verifier: rerun, non-vacuity, exact parsing, further mutations | **PASS with repair** R-O7SA-3 (the note's description of the verifier) |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O7SA-1/R-O7SA-2 (text) and an AUDIT-STATUS added |

AUDIT-STATUS: <<Independent audit `o7specaudit-20261220` (2026-12-20), [x10-o7-spec-506-review.md](x10-o7-spec-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_spec_audit.py](verify_506_x10_o7_spec_audit.py), `OK (2884 exact checks)`, no shared code): overall **PASS with repairs** (R-O7SA-1--R-O7SA-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **FAIL as written, repaired** (Theorem Spec-1 was false: `GAAC`/`GACA` at `h = 4`, `L = 2`, both in `C_506(2)`, equal order-1 profiles, `M_1` TV `98/225`; R-O7SA-1 narrows it to order-`L` equality; Theorem Spec-3 PASS); item 2 **PASS** (`M_L = Y`; `q_S != q_g` imported audited at the FO-R scope); item 3 **PASS** (the `L = 4` order-2 pair counterexample and the conclusion); item 4 **PASS** (the Section 4 consequences); item 5 **PASS with repairs** (the FO-R aggregate is OPEN for `1 <= r <= L-1`, not only `2 <= r <= L-1`, R-O7SA-2); item 6 **PASS** (Lemma Joint, Lemma Simple and the order-2 pair at their audited scopes); item 7 **PASS with repairs** (the failed approaches are recorded and not used; the census wording is narrowed, R-O7SA-4); item 8 **PASS** (scope); item 9 **PASS with repairs** (the target verifier reruns `OK (2795 exact checks)` in about 12 s at 128 MB; the note's `[G]`, `L = 2..4` and `h = 19`-in-`[B]` descriptions are corrected, R-O7SA-3; statement-level mutations survive); item 10 **PASS with repairs** (the entry text is repaired and this audit status is added; no label upgraded).>>

## 1. What was audited, and how

The target is [x10-o7-spec-506.md](x10-o7-spec-506.md) (470 lines at
`1c64af31`), its verifier [verify_506_x10_o7_spec.py](verify_506_x10_o7_spec.py)
and the corresponding O7 paragraph of [m2-gap-map-506.md](m2-gap-map-506.md).
The target branch is `research/506-s50-o7spec-20261220` at `1c64af31`; the
signed packet commits are `5701da6e`, `7fee2e9f` and `1c64af31` (with the
`origin/optimal-noisy` merge `207d2c1b`).

Read first on `origin/optimal-noisy`, at their stated scopes: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O7 and
E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md); rank 1 of
[m2-route-review2-506.md](m2-route-review2-506.md) §3.2 with its audit;
[x10-o7-blind-506.md](x10-o7-blind-506.md) §0-§6 with
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) (R-O7BL-1--R-O7BL-3
in force); [lemmaw-select-506.md](lemmaw-select-506.md) §2 with
[lemmaw-select-506-review.md](lemmaw-select-506-review.md);
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 with
[b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md) and
[b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md);
[lemmaw4-506.md](lemmaw4-506.md) §3; the O7 chain
[x10-o7-w-506.md](x10-o7-w-506.md),
[x10-o7-quant-506.md](x10-o7-quant-506.md),
[x10-o7-mw-506.md](x10-o7-mw-506.md),
[x10-o7-qpair-506.md](x10-o7-qpair-506.md),
[x10-o7-tq-506.md](x10-o7-tq-506.md),
[x10-o7-m0-506.md](x10-o7-m0-506.md),
[x10-o7-be-506.md](x10-o7-be-506.md),
[x10-o7-sep-506.md](x10-o7-sep-506.md) and
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) with the reviews that exist;
[lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md) and
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews; and the
[x10-o7-anti-506.md](x10-o7-anti-506.md) chain
([anti2](x10-o7-anti2-506.md), [anti3](x10-o7-anti3-506.md),
[anti4](x10-o7-anti4-506.md) - no review exists for anti4 -,
[anti5](x10-o7-anti5-506.md), [anti6](x10-o7-anti6-506.md),
[anti7](x10-o7-anti7-506.md)) with the reviews that exist. Several of those
notes have audits with repairs (for example `w`, `qpair`, `tq`, `m0` and
`sparse`); the target imports none of their conclusions into a proof, so
only the repaired forms are relevant as context here.

My own verifier is independent: it re-implements the channel by Gauss-Jordan
inversion, the read law as a direct per-start mixture over all `4^L` reads
with integer weights over `60^L`, the aggregate laws by string slicing, the
fibre test by grouping words by cyclic spectra, and the note/gap-map parsers
by its own regexes. It prints `OK (2884 exact checks)` in about 12 s at
about 230 MB peak RSS (under the 1.5 GB limit). It also checks the repaired text and the gap-map
entry, and it contains mutation self-tests of its own decisions.

## 2. Item 1 - Theorem Spec-1 and Theorem Spec-3

### 2.1 Theorem Spec-1: FALSE as stated

**Statement (before repair).** Let `S, g` be circular words of the same
length `h >= L` with equal order-1 profiles `P^{{0}}_S = P^{{0}}_g`. Then
`law_S(M_1) = law_g(M_1)`. In particular this would hold for the FO-R pair at
every `R >= 1`.

**The proof step.** Given the clean window `u`, `M_1` is a sum of `L`
independent categorical vectors with parameters `K(.|u_t)`, so its law is
determined by the multiset of letters of `u`. The proof then averages over
the uniform start and concludes from "the composition of `u` ranges over the
cyclic 1-mer counts of `x`, which are `h P^{{0}}_x`". This replaces the
mixture of laws by its mean. A mixture is not determined by its mean.

**Counterexample (verified exact, block `[B]`).** At `h = 4`, `L = 2`,
`S = GAAC`, `g = GACA`: both have composition `2A2C`, both are in
`C_506(2)` (exhaustive fibre test over all `4^4` DNA words), and
`TV(law_S(M_1), law_g(M_1)) = 98/225`. The literal statement without the
class restriction is already refuted by `ACAC`/`AACC` at `L = 2`
(`TV = 98/225` as well); `ACAC` is not primitive, so the in-class pair is the
stronger counterexample.

**Further audit evidence (block `[B]`, not a note claim).** At `L = 4`,
`h = 12` the binary in-class pair `AAAAACCCACCC`/`AAACAAACCCCC` has equal
order-2 profiles at every shape and `M_1` total variation `13034/30375`.
The pair is binary; for a binary word the DNA words with the same 4-spectrum
are binary too (every 4-window in the spectrum is binary and 4 consecutive
positions cover the circle), so the binary fibre test certifies the DNA
class membership. Thus even `R = 2` does not imply `M_1` blindness in
general. This does not decide the FO-R pair at `R = floor(L/8) >= 4`; that
case stays open.

**Verdict: FAIL as written.** R-O7SA-1 narrows the theorem to equal order-`L`
profiles (equivalently, equal cyclic `L`-mer multisets; more generally equal
multisets of window letter-compositions), for which the mixture argument
goes through. R-O7SA-2 withdraws the `r = 1` claim at the FO-R pair.

### 2.2 Theorem Spec-3: PASS

**Statement.** If `P^J_S = P^J_g` for every shape `|J| <= R`, then for every
`r >= 1`, `k >= 1` with `k r <= R` and every `v_1..v_k in A^r`,
`E_S[prod_i M_r(v_i)] = E_g[prod_i M_r(v_i)]`.

**Line by line.**
- The expansion `prod_i M_r(v_i) = sum_{t_1..t_k} prod_i 1[Y_{t_i..t_i+r-1} = v_i]`
  is the definition of `M_r`; correct.
- Each term depends on `Y` only at `U = U(t_1..t_k) = union_i [t_i,t_i+r-1]`,
  and `|U| <= k r <= R`; correct.
- Lemma Joint (imported audited, `x10-o7-blind` §3.1, review item 2) says the
  joint law of the counts at a coordinate set is determined by `P^{U}`; for
  the indicator of an event depending on `Y|_U`, its probability is a linear
  function of that joint law, hence determined by `P^U`; correct.
- `P^U_S = P^U_g` by hypothesis. The shapes in the hypothesis are normalised
  to contain 0; `U` need not contain 0, but `P^J` is shift-invariant
  (`P^{J+t}` is the same profile after relabelling the pattern), so the
  equality applies after a shift. This is an implicit normalisation, not a
  gap; the audit verifier checks the finite instances with all shifted
  shapes.
- The sum over the finitely many `(t_1..t_k)` preserves equality; correct.

**Consequences (Section 4).** (i) `k = 1`: the mean agrees for `r <= R`.
(ii) `k = 2`: the second moment matrix, hence the covariance, agrees for
`2r <= R` (the means needed for the covariance are covered since
`r <= 2r <= R`). (iii) The order-`k` moments agree for `k <= floor(R/r)`.
At `R = floor(L/8)` and `r = 2`, `floor(floor(L/8)/2) = floor(L/16)`, so the
displayed `L/16` is exact. The statement does not claim that moments
determine the law, and the `(L+1)^{4^r}` support remark is correct.

**Verdict: PASS.**

## 3. Item 2 - Theorem Spec-2

`M_L(Y)` has exactly one window, the whole read, so it is the one-hot
encoding of `Y`; `law_x(M_L) = q_x` is immediate.

The import `q_S != q_g` is the last step of Theorem FO-R in
[x10-o7-blind-506.md](x10-o7-blind-506.md) §2, audited PASS (item 1 of
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md)). At its scope:
`L >= 32`, `R` satisfying `2^{L-1} >= L + (L-1) N_tot(R,L)`, `S, g` in
`C_506(L)` in distinct rotation classes, hence singleton fibres. If
`q_S = q_g`, applying `(K^{-1})^{tensor L}` gives `D_L(S) = D_L(g)`, so the
singleton fibres make them rotations, a contradiction. `K` is invertible
(`(K M) = I` rechecked exactly here, block `[A]`). The note uses this only at
the FO-R pair and explicitly says it is not a quantitative separation; that
is correct: no `(P-sound)` bound at `C N*` is proved.

**Verdict: PASS.**

## 4. Item 3 - Proposition Spec-4

The instance is the audited order-2 pair `S = AACACC`, `g = AACCAC` at
`L = 4`, `h = 6`. Reproduced exactly (block `[E]`):
- exhaustive over all `4^6` DNA words, grouped by cyclic 4-spectrum, every
  fibre is a single rotation class of primitive words; both words are in
  `C_506(4)`;
- all order-`<= 2` profiles agree (all 10 shapes, including shifted ones);
- `M_1` composition laws agree (checked directly);
- `TV(M_2) = 43904/151875` and `TV(M_3) = 13034/30375`, and the read-law
  `TV = 85064/151875` (the last is the audited value);
- the dimer mean agrees and the dimer second moment matrix differs.

The conclusion - order-2 profile equality does not imply blindness of `M_2`,
so no general implication from order-`r` profile equality to `M_r` blindness
holds at `r = 2`, and the moment statement cannot be extended to the law - is
correct. The only defect is the parenthetical "`M_1` is blind (Theorem
Spec-1)": after R-O7SA-1 that theorem is not available under the order-1
hypothesis. The instance itself is true, so R-O7SA-1 replaces the citation
by the direct verification in `[D]`.

**Verdict: PASS with repair** (citation only).

## 5. Item 4 - The Section 4 consequences

(i), (ii) and (iii) are restated and checked in §2.2 above. The `L/16`
arithmetic is exact. The "what this does not give" paragraph correctly
refuses to infer law equality from finitely many moments; the support count
`(L+1)^{4^r}` is an upper bound on the number of aggregate vectors (each of
the `4^r` entries is between 0 and `L`), so the remark is correct.

**Verdict: PASS.**

## 6. Item 5 - The headline

After R-O7SA-1 the exact status is: at the FO-R pair `M_1` is **OPEN**
(R-O7SA-2; the order-1 hypothesis of the withdrawn theorem is all the pair
supplies for `r = 1`), `M_r` for `2 <= r <= L-1` is **OPEN**, and `M_L` is
separated exactly (Theorem Spec-2). The note now says this, and no blindness
or separation is claimed beyond the proved statements. The pair is
nonconstructive; the note does not claim that its aggregate law is
impossible to evaluate, only that it is not exhibited, which is accurate.
The explicit `h = 19` pair is a different, constructive instance; its `M_1`
blindness and `M_r` separation are pair-specific data, not a general theorem,
and the note labels them so.

The original headline (`r = 1` blind at every order-`R` blind pair, hence at
the FO-R pair) was too strong; R-O7SA-2 corrects it. The packet's requested
headline `2 <= r <= L-1` stays OPEN is contained in the corrected
`1 <= r <= L-1`.

**Verdict: PASS with repair R-O7SA-2.**

## 7. Item 6 - Imported audited items at scope

| Import | Audited scope | Use in the target | Verdict |
|---|---|---|---|
| Lemma Joint | every truth, finite coordinate set, adaptive checks (`x10-o7-blind` §3.1, review item 2) | Theorem Spec-3 proof with `|U| <= k r <= R`; §6 span-4 pair with union inside 4 offsets | within scope |
| Lemma Simple | `h >= L >= 2`, DNA, pairwise distinct cyclic `(L-1)`-windows (`lemmaw-select` §2, review item 1) | `h = 19, L = 8` with 19 distinct 7-windows; `h = 20, L = 9` with 20 distinct 8-windows | within scope |
| Order-2 pair `AACACC`/`AACCAC` | listed instance `L = 4` (and `L = 5`) (`b-gt-l-lemmaw2` §0, audited) | Proposition Spec-4 at `L = 4` | within scope |
| Theorem FO-R / `q_S != q_g` | `L >= 32`, `R` with the counting inequality (`x10-o7-blind` §2, review item 1) | Theorem Spec-2 | within scope |

No imported result is used outside its audited scope, and no unrepaired form
is used.

**Verdict: PASS.**

## 8. Item 7 - Failed approaches

The five recorded approaches are (block `[G]`):
1. order-`r` profile equality implying `M_r` blindness - false at `r = 2`
   (Proposition Spec-4);
2. `P^r` determining the law of `M_r` - the same counterexample;
3. BEST's formula directly certifying singleton fibres - the convention
   counts edge-distinguishable circuits and needs the parallel-edge
   division; the note uses Lemma Simple instead;
4. equal `r`-mer multisets giving aggregated blindness at lower orders -
   false on the `h = 19` pair (equal 4-mer multisets, `M_2` total variation
   `69922648817/779118750000`);
5. a full order-4 explicit pair from a 4-mer multiset - impossible by this
   construction (only shapes inside 4 consecutive offsets), and the binary
   census at `h <= 18`, `L = 5..12` has no both-in-class order-4-blind pair.

The note does not use 1-5 in any proof. BEST occurs only in the Section 6
construction (as a non-used counting remark) and in the failed-approach
record. Item 5's census sentence was too broad ("no order-4 collision"): the
census has abundant moment-vector collisions, but never two `C_506` members.
R-O7SA-4 narrows it. Note also that the original Theorem Spec-1 was exactly
approach 1 at `r = 1`; R-O7SA-1 removes that use.

**Verdict: PASS with repair R-O7SA-4.**

## 9. Item 8 - Scope

- O7 stays **OPEN**; E27 keeps its label; no leaf is upgraded; no tree or
  ENTRY label is changed. The gap-map paragraph contains no `CLOSED` or
  `PROVED-AUDITED` upgrade.
- Milestone 2 is not claimed complete; the note says so in the ledger and in
  Section 7.
- Exactly `epsilon = 1/20`: every `epsilon = ...` occurrence in the note is `1/20`; no other
  noise rate is considered.
- No new axiom, `sorry` or `admit`: the note contains none (it is not Lean).
- No claim removed by an earlier audit is reintroduced. The `5 <= L <= 31`
  range is kept separate and open; the `(MW)`/`(M0)` scope of the O7 chain is
  not touched; no Lemma SEP claim is made. The one internal tension - the
  note recorded a failed approach while using its `r = 1` analogue - is
  repaired by R-O7SA-1, not by restoring a removed claim.
- No general word-RAM lower bound and no `O(nL)` algorithm are claimed.

**Verdict: PASS.**

## 10. Item 9 - The verifier

**Rerun (under `ulimit -v 1500000`, 1.5 GB).** `OK (2795 exact checks)`,
about 12.4 s wall, 127.9 MB peak RSS, no failure. The count and the success
are reproduced; the note's "about 6 s" is machine-dependent (about 10-12 s
on billy-dev). The verifier is non-vacuous overall: it computes the
aggregate laws, the exact fractions, the fibre table and the profile
equalities, and its mutation companions in `[B]`, `[C]`, `[D]` and `[F]`
flip.

**Description vs shipped code (R-O7SA-3).** The note's Section 8 listed
`[A]`-`[G]`; the shipped verifier has `[A]`-`[F]` only. `[A]` runs
`L = 2, 3` (not `L = 2..4`). The `h = 19` pair is checked in `[C]`, not in
`[B]`. The claimed `[G]` "each decision ... must flip" is not implemented as
a block. These are text repairs to the note, applied.

**Further mutations (16 tried; 6 killed, 10 survived).** Killed:
`[C]` 8-spectra `!=` changed to 7-spectra `!=`; `[C]` order-5 8-windows to
7-windows; `[C]` read-law TV denominator `+1`; `[C]` 4-mer total `h` to
`h+1`; `[C]` `r = 1` blind check to `a != b`; `[E]` second moment `!=` to
`==`. Survived (statement-level weaknesses): `[C]` 4-mer multiset equality
changed to 3-mer multiset equality; `[C]` distinct 7-windows changed to
distinct 8-windows (they happen to be distinct too - 8 distinct does not
imply 7 distinct, so this can certify a non-simple word); `[D]` primitive
check replaced by `True` (all members of these fibres are primitive at
`h = 6, L = 4`); `[E]` mean `M_2` changed to mean `M_1`; `[E]` `h = 19`
mean `M_4` changed to `M_3` and to `M_5`; `[D]` order-2 shapes changed to
order-1 shapes (prints OK with 2792 checks); `[A]` `h` range shortened
(prints OK with 747 checks); `[F]` token regex widened; `[D]` profile
mutation `all` to `any`. The verifier has no minimum check count, so
deleting checks is not detected. None of these survives as a false
mathematical claim of the note: they are limits of the verifier's pinning
strength, and the independent verifier re-derives the corresponding facts.

**Verdict: PASS with repair R-O7SA-3.**

## 11. Item 10 - The gap-map update

The O7 paragraph is accurate after R-O7SA-1/R-O7SA-2: it says unaudited,
keeps O7 at **OPEN** and E27 at its label, and upgrades nothing. Its original
`M_1` blindness claim and `2 <= r <= L-1` range were the two inaccuracies;
both are repaired inline, and an AUDIT-STATUS quote is appended. The
mechanical gap-map verifier still prints `OK: 1325 gap-map checks passed`.

**Verdict: PASS with repair.**

## 12. Repairs made

- **R-O7SA-1 (2026-12-20).** Theorem Spec-1 was false. It is narrowed to
  equal order-`L` profiles (or equal multisets of `L`-window letter
  compositions); the counterexample `GAAC`/`GACA` at `L = 2` is recorded;
  the FO-R "in particular" is withdrawn. The `M_1` citation in Proposition
  Spec-4 is replaced by the direct verification.
- **R-O7SA-2 (2026-12-20).** The open range at the FO-R pair is
  `1 <= r <= L-1` (the `r = 1` case is not implied by order-`R` profiles for
  `R < L`), not `2 <= r <= L-1`. Title, Section 0, Section 5, Section 7,
  ledger and the gap-map paragraph are aligned.
- **R-O7SA-3 (2026-12-20).** The note's description of its verifier is
  narrowed to the shipped blocks: `[A]`-`[F]`, `[A]` at `L = 2, 3`, the
  `h = 19` checks in `[C]`, and no separate `[G]`; the surviving
  statement-level mutations are recorded.
- **R-O7SA-4 (2026-12-20).** "Identical order-`<= r` cyclic marginals" from
  an equal `r`-mer multiset is narrowed to profiles at shapes contained in
  `r` consecutive offsets; the order-4 census wording is narrowed to "no
  both-in-class order-4-blind pair" (collisions do occur).

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7SA-1--R-O7SA-4)**
