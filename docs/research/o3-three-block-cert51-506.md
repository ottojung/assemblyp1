# O3 three-block cert51-506: O3-50663* stranger-anchor instance (L-copy O3-50663, seed 50663) C_506(1000) membership and length-39 one-per-column 3-block census (56 centred/stranger failures) (#506 M2, exactly `epsilon = 1/20`)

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
[o3-three-block-cert39-506.md](o3-three-block-cert39-506.md),
[o3-three-block-cert40-506.md](o3-three-block-cert40-506.md),
[o3-three-block-cert43-506.md](o3-three-block-cert43-506.md),
[o3-three-block-cert44-506.md](o3-three-block-cert44-506.md),
[o3-three-block-cert46-506.md](o3-three-block-cert46-506.md),
[o3-three-block-cert48-506.md](o3-three-block-cert48-506.md) and
[o3-three-block-cert50-506.md](o3-three-block-cert50-506.md). Read length `L>=2`,
`lambda=L-1`. `S` is a primitive circular word of length `h>L` over `{A,C,G,T}`.
`c_S(Q)` is the number of cyclic anchors `y in Z_h` at which a sub-pattern `Q` of `F`
occurs. `C_506(L)` is the singleton own-length `L`-spectrum fibre class of the audited
notes.

## 1. Concrete gap

[imported] Cert48 certified `C_506(1000)` membership and the exhaustive length-39
one-per-column 3-block census for the unedited L-copy `O3-50663` instance (cert37/cert39
`L=1000`-copy construction, seed `50663`, `0` failures). Cert50 certified the analogous
lambda-copy stranger-anchor instance `O3c*` (lambda-copy seed `50663` base + stranger
edit, `749397` certificates, `1` centred failure). Cert46 certified the L-copy
seed-`50662` stranger-anchor instance `O3-50662*` (`749377` certificates, `21` failures,
all stranger-anchor matched) and cert45/cert47 record the L-copy seed-`50661`
stranger-anchor instance `O3-50661*` on the merged branch line (`126` failures, all
stranger-anchor matched). The concrete remaining gap addressed here, named by cert50 as
the next L-copy seed-`50663` stranger-edit candidate, is the L-copy analogue of the
seed-`50663` stranger-anchor instance: certify or fail-closed-obstruct `C_506(1000)`
membership and the exhaustive one-per-column total-length-`k_S` 3-block census for
`O3-50663*` (cert37/cert39 `L=1000`-copy `O3-50663` base, seed `50663`, plus the same
39-position stranger edit at start `905`). This is an instance-level
certificate/census gap, not a family claim.

## 2. Concrete instance O3-50663* (L-copy O3-50663 base + stranger edit)

[finite-checked, constructed] Parameters (cert37/cert39/cert48 L-copy construction):
`L=1000`, `lambda=999`, `h=7000`,
`k_S=min(klog(h), floor(L/2))=39` (since `5^39 <= 4^39*7000 < 5^40`), variant columns
`a1,a2,a3=100,450,800` (gaps `350 >= k_S`), named near-copy anchors
`p1,p2,p3=2000,3500,5000`, seed `50663`, stranger start `905`.

`O3-50663` base is constructed by `random.seed(50663)`,
`S = list(random.choices("ACGT", k=7000))`, `Z=S[0:1000]` copied to positions
`2000,3500,5000` with the letter at offsets `100,450,800` respectively advanced
cyclically in `A,C,G,T` (the `L=1000`-length copy used by the cert37/cert39 verifier
style).

`O3-50663*` is `O3-50663` modified by the same 39-position edit window as the
`O3a*`/`O3b*`/`O3c*`/`O3-50661*`/`O3-50662*` notes: for `st in {94,444,794}` and
`i in {0..12}`, set `O3-50663*[905+st+i] := F[st+i]` where `F=O3-50663[0:999)`. This is
39 assignments; `31` positions actually differ between `O3-50663` and `O3-50663*` and all
differences lie inside that declared window [finite-checked]. The edit window
(`999..1811`) does not overlap the named near-copy anchor regions
(`2000..2999`, `3500..4499`, `5000..5999`).

Finite witness facts (this note's verifier): `O3-50663*` is primitive; `h=7000`;
`c_{O3-50663*}(F*)=1` where `F*=O3-50663*[0:999)`; the three named near-copy
`lambda`-windows at `2000,3500,5000` differ from `F*` only at columns `100,450,800`
respectively and each has count `1` with the expected cyclically advanced letter; variant
gaps are `350 >= k_S`; every contiguous `k_S`-mer of `F*` has count `>= 3`.

## 3. C_506(1000) membership (certified)

[proved from the cited audited Corollary B1; hypotheses finite-checked] As in
cert39/cert43/cert44/cert46/cert48/cert50, for `O3-50663*` the verifier checks: all
`h=7000` cyclic length-`lambda=999` windows are distinct; therefore every vertex of the
order-`lambda` de Bruijn multigraph `G_{O3-50663*}` has exactly one outgoing and one
incoming edge of multiplicity `1`, so the branch-vertex set is empty; the explicit
successor walk of length `7000` starting from `O3-50663*[0:999)` visits all `7000`
distinct length-999 windows and returns to its start; and `in_C506_best(O3-50663*,1000)`
returns `True` with `branch_vertices = 0`. By Corollary B1 of
[long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) [imported,
audited], `O3-50663* in C_506(1000)`. This is a certified singleton subclass statement
for this explicit instance only.

## 4. Centred obstruction and exhaustive length-39 one-per-column 3-block census for O3-50663*

[finite-checked obstruction + census; criterion imported/proved] Consider the family of
all three-contiguous-block sub-patterns of `F*=O3-50663*[0,999)` with total length
exactly `k_S=39`, positive block lengths `b1+b2+b3=39`, block starts `s1<s2<s3` disjoint
and ordered inside `[0,lambda)`, and one variant column covered per block:
`a_i in [s_i, s_i+b_i)` for `i=1,2,3`. By the same one-per-column normal-form context
used in the follow-up/cert39/cert41/cert42/cert43/cert44/cert46/cert48 notes [imported],
the cardinality is `C(k_S+2,5)=C(41,5)=749398`.

For `O3-50663*` the verifier exhaustively enumerates all `749398` placements using exact
cyclic bit-mask counts and obtains:
- certificates (`c(P)=1`): `749342`;
- failures (`c(P)>=2`): `56`;
- bad anchors (`c(P)!=1` or anchor mask not exactly `{s1}`): `0`;
- every failure has count exactly `2`;
- every failing placement has anchor set `{s1, 905+s1}` in pattern coordinates
  (equivalently the true window start `0` and stranger window start `905`);
- the centred placement `(s1,b1,b2,b3) = (94,13,13,13)`, i.e.
  `P_centred39 = F*[94,107) U F*[444,457) U F*[794,807)` (offsets `0,350,700` relative
  to block start `94`), is among the failures, with `c(P_centred39)=2` and anchors
  `{94, 999}`;
- every other placement has count `1` with anchor mask exactly `{s1}` (equivalently the
  unique window anchor is `0`).

Hence the centred placement is a concrete fail-closed obstruction for this fixed
placement on `O3-50663*` [finite-checked], while the remaining `749342` placements are
valid 3-block certificates of `F*` on `O3-50663*` [finite-checked]. This is a certified
subclass/census fact for this explicit instance only.

An explicit certified member is the variant-column-start placement
`P_vars39 = F*[100,113) U F*[450,463) U F*[800,813)` (split `13/13/13`, offsets
`0,350,700` relative to block start `100`) with `c(P_vars39)=1` and unique anchor `100`
(`s1`), equivalent to window start `0`. It covers all three variant columns, so the three
named near-copies are excluded by the one-per-column coverage argument [imported, proved
in the three-block/coverage notes].

## 5. Contrast (imported, finite-checked in source notes)

[imported, finite-checked in source notes] On the unedited `O3-50663` base (same
cert37/cert39 L=`1000`-copy construction, seed `50663`, no stranger edit) cert48 gives
`0` failures over the same `749398`-placement family. On `O3c*` (lambda-copy seed `50663`
base + same stranger-edit shape) cert50 gives `749397` certificates and `1` failure
(only the centred placement). On `O3-50662*` (L-copy seed `50662` base + same
stranger-edit shape) cert46 gives `749377` certificates and `21` failures, all count `2`,
all stranger-anchor matched. On `O3-50661*` (L-copy seed `50661` base + same
stranger-edit shape; cert45/cert47 on the merged line) the analogous census gives
`749272` certificates and `126` failures, all count `2`, all matched by stranger window
start `905`. The present note adds the L-copy seed-`50663` stranger-anchor instance
`O3-50663*`: `749342` certificates and `56` failures, all count `2`, all stranger-anchor
matched (`{s1,905+s1}`). This is an instance-by-instance finite contrast, not a general
O3/O3*-family law.

## 6. What this does not claim

[proved/judgement boundary] This note does not claim:
- `C_506(1000)` membership for any other O3/O3*-type seed/construction beyond the
  certified `O3-50663*` instance, or a general O3*-type membership theorem;
- that the `56`-failure census extends to `O3c*`, to `O3-50661*`, to `O3-50662*`, to
  every stranger-anchor modification, or to any larger family;
- a general O3-family 3-block certificate, an affordable data-chosen anchor-selection
  rule, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton
  own-length `L`-spectrum fibre class.

## 7. Verifier

[finite-checked] `docs/research/verify_506_o3_three_block_cert51.py` (stdlib only,
deterministic, `python3 -I`) prints `OK` and exits `0`. `--mutate` makes every block
fail (exit `1`).

Blocks:
- **[W]** reconstructs `O3-50663*` (cert37/cert39 L=`1000`-copy `O3-50663` seed `50663`
  base + stranger edit at `905`); checks primitivity, `c(F*)=1`, `31` actual differing
  positions from `O3-50663`, named near-copy one-column differences/counts/advanced
  letters, variant spread, minimum `k_S`-mer count `>=3`, centred-pattern obstruction
  (`count 2`, anchors `{94,999}`), and explicit variant-column-start certificate
  (`count 1`, anchor `{100}`).
- **[C]** exhaustively enumerates all `749398` one-per-column total-length-39 3-block
  placements, checking `749342` certificates, `56` failures, `0` bad anchors, every
  failure has count `2` and anchor set `{s1,905+s1}`, and the centred placement
  `(94,13,13,13)` is among the failures with anchors `{94,999}`.
- **[M]** checks all `7000` cyclic length-999 windows are distinct, the de Bruijn graph
  has no branch vertices, the `7000`-step successor walk closes and covers all windows,
  and the compacted-BEST predicate returns `True`; concludes `O3-50663* in C_506(1000)`
  via imported Corollary B1.
- **[L]** checks relative links resolve from `docs/research/`.

## Ledger

**Question.** One concrete remaining O3-type gap after cert50 on `optimal-noisy`: the
stranger-anchor modification census/membership was certified for `O3a*` (lambda-copy seed
`50661`), `O3b*` (lambda-copy seed `50662`, cert44), `O3c*` (lambda-copy seed `50663`,
cert50), `O3-50661*` (L-copy seed `50661`, cert45/cert47 on merged line) and `O3-50662*`
(L-copy seed `50662`, cert46), but not for the analogous L-copy seed-`50663`
stranger-anchor instance `O3-50663*` (named by cert50 as the next candidate). Give an
exact certified subclass/census or a fail-closed obstruction with explicit
witness/constants.

**Result.** Exact certified census/obstruction for the explicit instance `O3-50663*`
(`L=1000`, `lambda=999`, `h=7000`, `k_S=39`, variant columns `100,450,800`, anchors
`2000,3500,5000`, stranger start `905`, cert37/cert39 L=`1000`-copy `O3-50663` seed
`50663` base + 39-position stranger edit, `31` actual differing positions): `O3-50663*`
is primitive with `c(F*)=1`, three one-column named near-copies, and min `k_S`-mer count
`>=3`. The exhaustive one-per-column total-length-39 3-block family has
`749398 = C(41,5)` placements and gives `749342` certificates, `56` failures, `0` bad
anchors; every failure has count `2` and anchor set `{s1,905+s1}` (window start `0` and
stranger window start `905`). The centred placement
`P_centred39 = F*[94,107) U F*[444,457) U F*[794,807)` (split `13/13/13`, `s1=94`) is
among the failures with `c(P_centred39)=2` and anchors `{94,999}`. Every other placement,
including the variant-column-start placement
`P_vars39 = F*[100,113) U F*[450,463) U F*[800,813)`, certifies `O3-50663*` (count `1`,
anchor `s1` / window start `0`). `C_506(1000)` membership is certified by the
empty-branch compacted-BEST/Corollary B1 argument. The centred and the other `55`
stranger-anchor-colliding placements are explicit fail-closed obstructions for those
fixed placements on this instance; the remaining `749342`-placement family is a certified
subclass.

**Epistemic class.** [finite-checked] construction, primitivity, unique 999-windows,
successor walk, compacted-BEST empty-branch predicate, explicit pattern counts, and
exhaustive `749398` placement census for the single instance `O3-50663*`; [proved]
inference to `C_506(1000)` via cited audited Corollary B1 and certificate/obstruction
criterion; [imported, audited] Lemma C2, one-per-column normal-form context, Corollary
B1, cert39/cert40/cert43/cert44/cert46/cert48/cert50/followup context and
O3a*/O3b*/O3c*/O3-50661*/O3-50662*/O3-50663 contrasts.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown `h>=L>=2`, branching permitted, common
`L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000, h=7000`; census and membership are checked only for `O3-50663*` (cert37/cert39
L=`1000`-copy `O3-50663` seed `50663` base + stranger edit at `905`) under this
verifier's construction.

**Evidence.** `docs/research/o3-three-block-cert51-506.md`;
`python3 -I docs/research/verify_506_o3_three_block_cert51.py` (OK);
`python3 -I docs/research/verify_506_o3_three_block_cert51.py --mutate` (all blocks
fail, exit 1).

**Failed approaches.** The centred placement `(94,13,13,13)` fails on `O3-50663*` with
count `2` (anchors `{94,999}`), as on the other stranger-anchor instances; it is not a
valid certificate for this fixed placement. The census also exposes `55` further
stranger-anchor-colliding one-per-column placements for this instance.

**Recommended next packet.** Either certify another concrete missing O3-type
stranger-edit instance not yet on `optimal-noisy` (if any remains in the active
instance grid), or move to a small exact structural statement characterizing which
one-per-column 3-block placements collide with the fixed stranger window start `905`
for this L-copy stranger-edit shape (without claiming a general O3*-family theorem or
M2 closure).

**Branch/commit.** `o3-three-block-cert51-506` / (see git log on this branch).
