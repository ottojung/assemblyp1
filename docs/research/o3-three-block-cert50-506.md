# O3 three-block cert50-506: O3c* stranger-anchor instance (lambda-copy O3c, seed 50663) C_506(1000) membership and length-39 one-per-column 3-block census (1 centred failure) (#506 M2, exactly `epsilon = 1/20`)

Status: small exact packet note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy`. No merged note is edited, no leaf label is changed, and
milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one
of the labels [proved], [finite-checked], [imported] or [judgement].

## 0. Scope lock and imports

[imported] Scope is exactly #506 milestone 2: `epsilon = 1/20`, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n>=1`. No other noise rates.

[imported, audited where stated in source notes] Conventions as in
[three-block-o3-506.md](three-block-o3-506.md),
[two-block-certificates-506.md](two-block-certificates-506.md),
[o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md),
[o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md),
[o3-three-block-cert40-506.md](o3-three-block-cert40-506.md),
[o3-three-block-cert42-506.md](o3-three-block-cert42-506.md),
[o3-three-block-cert44-506.md](o3-three-block-cert44-506.md) and
[o3-three-block-cert49-506.md](o3-three-block-cert49-506.md). Read length `L>=2`,
`lambda=L-1`. `S` is a primitive circular word of length `h>L` over `{A,C,G,T}`.
`c_S(Q)` is the number of cyclic anchors `y in Z_h` at which a sub-pattern `Q` of `F`
occurs. `C_506(L)` is the singleton own-length `L`-spectrum fibre class of the audited
notes.

## 1. Concrete gap

[imported] Cert40 certified `C_506(1000)` membership for the follow-up explicit instances
`O3a` and `O3a*` (seed `50661`, lambda-copy construction) and cert44 certified
membership plus the exhaustive length-39 one-per-column 3-block census for the
analogous stranger-anchor instance `O3b*` (seed `50662` lambda-copy base, `1` failure,
the centred placement). Cert49 certified `C_506(1000)` membership and the exhaustive
length-39 one-per-column 3-block census for the unedited lambda-copy `O3c` base (seed
`50663`, `0` failures). The follow-up note
[o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md) certified the
exhaustive census for `O3a*` but did not treat the analogous stranger-anchor
modification of `O3c`. The concrete remaining gap addressed here is the analogous
instance: certify or fail-closed-obstruct `C_506(1000)` membership and the exhaustive
one-per-column total-length-`k_S` 3-block census for `O3c*` (same stranger-edit shape as
`O3a*`/`O3b*`, applied to the lambda-copy `O3c` base, seed `50663`). This is an
instance-level certificate/census gap, not a family claim.

## 2. Concrete instance O3c* (lambda-copy O3c base + stranger edit)

[finite-checked, constructed] Parameters (follow-up/cert40/cert41/cert49 lambda-copy
construction): `L=1000`, `lambda=999`, `h=7000`,
`k_S=min(klog(h), floor(L/2))=39` (since `5^39 <= 4^39*7000 < 5^40`), variant columns
`a1,a2,a3=100,450,800` (gaps `350 >= k_S`), named near-copy anchors
`p1,p2,p3=2000,3500,5000`, seed `50663`, stranger start `905`.

`O3c` base is constructed by `rng=random.Random(50663)`,
`S = [rng.choice("ACGT") for _ in range(7000)]`, `Z=S[0:999]` copied to positions
`2000,3500,5000` with the letter at offsets `100,450,800` respectively advanced
cyclically in `A,C,G,T` (the `lambda=L-1=999`-length copy used by the follow-up/cert40
/cert41/cert49 verifier style).

`O3c*` is `O3c` modified by the same 39-position edit window as `O3a*`/`O3b*`: for
`st in {94,444,794}` and `i in {0..12}`, set `O3c*[905+st+i] := F[st+i]` where
`F=O3c[0:999)`. This is 39 assignments; `29` positions actually differ between `O3c` and
`O3c*` and all differences lie inside that declared window [finite-checked]. The edit
window (`999..1811`) does not overlap the named near-copy anchor regions
(`2000..2998`, `3500..4498`, `5000..5998`).

Finite witness facts (this note's verifier): `O3c*` is primitive; `h=7000`;
`c_{O3c*}(F*)=1` where `F*=O3c*[0:999)`; the three named near-copy `lambda`-windows at
`2000,3500,5000` differ from `F*` only at columns `100,450,800` respectively and each has
count `1` with the expected cyclically advanced letter; variant gaps are `350 >= k_S`;
every contiguous `k_S`-mer of `F*` has count `>= 3`.

## 3. C_506(1000) membership (certified)

[proved from the cited audited Corollary B1; hypotheses finite-checked] As in
cert40/cert42/cert44/cert49, for `O3c*` the verifier checks: all `h=7000` cyclic
length-`lambda=999` windows are distinct; therefore every vertex of the order-`lambda` de
Bruijn multigraph `G_{O3c*}` has exactly one outgoing and one incoming edge of
multiplicity `1`, so the branch-vertex set is empty; the explicit successor walk of length
`7000` starting from `O3c*[0:999)` visits all `7000` distinct length-999 windows and
returns to its start; and `in_C506_best(O3c*,1000)` returns `True` with
`branch_vertices = 0`. By Corollary B1 of
[long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) [imported,
audited], `O3c* in C_506(1000)`. This is a certified singleton subclass statement for
this explicit instance only.

## 4. Centred obstruction and exhaustive length-39 one-per-column 3-block census for O3c*

[finite-checked obstruction + census; criterion imported/proved] Consider the family of
all three-contiguous-block sub-patterns of `F*=O3c*[0,999)` with total length exactly
`k_S=39`, positive block lengths `b1+b2+b3=39`, block starts `s1<s2<s3` disjoint and
ordered inside `[0,lambda)`, and one variant column covered per block:
`a_i in [s_i, s_i+b_i)` for `i=1,2,3`. By the same one-per-column normal-form context
used in the follow-up/cert39/cert41/cert42/cert44 notes [imported], the cardinality is
`C(k_S+2,5)=C(41,5)=749398`.

For `O3c*` the verifier exhaustively enumerates all `749398` placements using exact
cyclic bit-mask counts and obtains:
- certificates (`c(P)=1`): `749397`;
- failures (`c(P)>=2`): `1`;
- the only failure is the centred placement `(s1,b1,b2,b3) = (94,13,13,13)`, i.e.
  `P_centred39 = F*[94,107) U F*[444,457) U F*[794,807)` (offsets `0,350,700` relative
  to block start `94`), with `c(P_centred39)=2` and anchor set `{94, 999}` in pattern
  coordinates (equivalently window starts `0` and `905`);
- every other placement has count `1` with anchor mask exactly `{s1}` (equivalently the
  unique window anchor is `0`).

Hence the centred placement is a concrete fail-closed obstruction for this fixed
placement on `O3c*` [finite-checked], while the remaining `749397` placements are valid
3-block certificates of `F*` on `O3c*` [finite-checked]. This is a certified
subclass/census fact for this explicit instance only.

An explicit certified member is the variant-column-start placement
`P_vars39 = F*[100,113) U F*[450,463) U F*[800,813)` (split `13/13/13`, offsets
`0,350,700` relative to block start `100`) with `c(P_vars39)=1` and unique anchor `100`
(`s1`), equivalent to window start `0`. It covers all three variant columns, so the three
named near-copies are excluded by the one-per-column coverage argument [imported, proved
in the three-block/coverage notes].

## 5. Contrast (imported, finite-checked in source notes)

[imported, finite-checked in source notes] On `O3a*` (same stranger-edit shape, seed
`50661` lambda-copy base) the exhaustive census gives `748936` certificates and `462`
failures, all count `2`, all matched by stranger window start `905`, and the centred
placement is among those failures
([o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md); membership
certified in [o3-three-block-cert40-506.md](o3-three-block-cert40-506.md)). On `O3b*`
(same stranger-edit shape, seed `50662` lambda-copy base) cert44 gives `1` failure (only
the centred placement), `749397` certificates. On the unedited `O3c` base (same
seed/construction as `O3c*` without the stranger edit) cert49 gives `0` failures over the
same `749398`-placement family. The present note adds the `O3c*` instance: `1` failure
(only the centred placement), `749397` certificates. This is an instance-by-instance
finite contrast, not a general O3/O3*-family law.

## 6. What this does not claim

[proved/judgement boundary] This note does not claim:
- `C_506(1000)` membership for any other O3/O3*-type seed/construction beyond the
  certified `O3c*` instance, or a general O3*-type membership theorem;
- that the `1`-failure census extends to `O3a*`, to every stranger-anchor modification,
  or to any larger family;
- a general O3-family 3-block certificate, an affordable data-chosen anchor-selection
  rule, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton
  own-length `L`-spectrum fibre class.

## 7. Verifier

[finite-checked] `docs/research/verify_506_o3_three_block_cert50.py` (stdlib only,
deterministic, `python3 -I`) prints `OK` and exits `0`. `--mutate` makes every block
fail (exit `1`).

Blocks:
- **[W]** reconstructs `O3c*` (lambda-copy O3c seed `50663` + stranger edit at `905`);
  checks primitivity, `c(F*)=1`, `29` actual differing positions from `O3c`, named
  near-copy one-column differences/counts/advanced letters, variant spread, minimum
  `k_S`-mer count `>=3`, centred-pattern obstruction (`count 2`, anchors `{94,999}`), and
  explicit variant-column-start certificate (`count 1`, anchor `{100}`).
- **[C]** exhaustively enumerates all `749398` one-per-column total-length-39 3-block
  placements, checking `749397` certificates, `1` failure, `0` bad anchors, and that the
  only failure is the centred placement `(94,13,13,13)` with anchors `{94,999}`.
- **[M]** checks all `7000` cyclic length-999 windows are distinct, the de Bruijn graph
  has no branch vertices, the `7000`-step successor walk closes and covers all windows,
  and the compacted-BEST predicate returns `True`; concludes `O3c* in C_506(1000)` via
  imported Corollary B1.
- **[L]** checks relative links resolve from `docs/research/`.

## Ledger

**Question.** One concrete remaining O3-type gap after cert49 on `optimal-noisy`: the
stranger-anchor modification census/membership was certified for `O3a*` (seed `50661`
lambda-copy base) and `O3b*` (seed `50662` lambda-copy base, cert44), and the unedited
lambda-copy seed-`50663` base `O3c` was certified (cert49), but the analogous `O3c*`
(seed `50663` lambda-copy base + stranger edit) was not certified. Give an exact
certified subclass/census or a fail-closed obstruction with explicit witness/constants.

**Result.** Exact certified census/obstruction for the explicit instance `O3c*`
(`L=1000`, `lambda=999`, `h=7000`, `k_S=39`, variant columns `100,450,800`, anchors
`2000,3500,5000`, stranger start `905`, lambda-copy `O3c` seed `50663` base + 39-position
stranger edit, `29` actual differing positions): `O3c*` is primitive with `c(F*)=1`,
three one-column named near-copies, and min `k_S`-mer count `>=3`. The exhaustive
one-per-column total-length-39 3-block family has `749398 = C(41,5)` placements and gives
`749397` certificates, `1` failure, `0` bad anchors. The only failure is the centred
placement `P_centred39 = F*[94,107) U F*[444,457) U F*[794,807)` (split `13/13/13`,
`s1=94`) with `c(P_centred39)=2` and anchor set `{94,999}` (window starts `0,905`).
An explicit certified member is the variant-column-start placement
`P_vars39 = F*[100,113) U F*[450,463) U F*[800,813)` with `c(P_vars39)=1` and unique
anchor `100`. `C_506(1000)` membership is certified by the empty-branch
compacted-BEST/Corollary B1 argument. The `749397` non-centred one-per-column 3-block
placements form a certified subclass for this instance.

**Epistemic class.** [finite-checked] construction, primitivity, unique 999-windows,
successor walk, compacted-BEST empty-branch predicate, explicit pattern counts, and
exhaustive `749398` placement census for the single instance `O3c*`; [proved] inference
to `C_506(1000)` via cited audited Corollary B1 and certificate criterion; [imported,
audited] Lemma C2, one-per-column normal-form context, Corollary B1, and
followup/cert40/cert42/cert44/cert49 context.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown `h>=L>=2`, branching permitted, common
`L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000, h=7000`; census and membership are checked only for `O3c*` (lambda-copy O3c
seed `50663` base + 39-position stranger edit at `905`, `29` actual differing positions)
under this verifier's construction.

**Evidence.** `docs/research/o3-three-block-cert50-506.md`;
`python3 -I docs/research/verify_506_o3_three_block_cert50.py` (OK);
`python3 -I docs/research/verify_506_o3_three_block_cert50.py --mutate` (all blocks
fail, exit 1).

**Failed approaches.** The centred placement `(94,13,13,13)` fails on `O3c*` with count
`2` (anchors `{94,999}`), as on `O3b*` and `O3a*`; it is not a valid certificate for this
fixed placement.

**Recommended next packet.** Either certify another concrete missing O3-type
stranger-edit instance on optimal-noisy (for example an L-copy seed-`50663` stranger
edit `O3-50663*`, which would complete the 3x2 seed/copy-style grid for this
stranger-edit shape), or move to a small exact structural statement explaining why the
centred placement is the only one-per-column 3-block failure for the lambda-copy
`O3b*`/`O3c*` stranger edits but not for `O3a*` (without claiming a general O3*-family
theorem).

**Branch/commit.** `o3-three-block-cert50-506` / (see git log on this branch).
