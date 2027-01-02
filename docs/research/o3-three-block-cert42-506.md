# O3 three-block cert42-506: witness-note O3b (lambda-copy, seed 50662) C_506(1000) membership and length-39 one-per-column 3-block census (0 failures) (#506 M2, exactly `epsilon = 1/20`)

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
[bl-balanced-o3-witness-cert-506.md](bl-balanced-o3-witness-cert-506.md),
[o3-three-block-cert39-506.md](o3-three-block-cert39-506.md),
[o3-three-block-cert40-506.md](o3-three-block-cert40-506.md) and
[o3-three-block-cert41-506.md](o3-three-block-cert41-506.md). Read length `L>=2`,
`lambda=L-1`. `S` is a primitive circular word of length `h>L` over `{A,C,G,T}`.
`c_S(Q)` is the number of cyclic anchors `y in Z_h` at which a sub-pattern `Q` of `F`
occurs. `C_506(L)` is the singleton own-length `L`-spectrum fibre class of the audited
notes.

## 1. Concrete gap

[imported] The witness-note
[bl-balanced-o3-witness-cert-506.md](bl-balanced-o3-witness-cert-506.md) names two
explicit O3-type instances `O3a := S_50661` and `O3b := S_50662` (same lambda-copy
construction: copy `Z=S[0,lambda)` to named anchors and advance one variant column).
Cert40/cert41 certified `C_506(1000)` membership and the exhaustive length-39
one-per-column 3-block census for the lambda-copy `O3a` (seed `50661`, 0 failures).
Cert39 certified membership and the analogous census for `O3-50662` (seed `50662`) but
that object uses a different copy construction (`Z=S[0,L]`, length `L=1000` copy, per the
cert37/cert39 verifier) and is therefore a different explicit string from the
witness-note's `O3b`. The concrete remaining gap addressed here is the analogous
membership + exhaustive one-per-column total-length-`k_S` 3-block census for the
witness-note lambda-copy `O3b` (seed `50662`, `L=1000`, `lambda=999` copy). This is an
instance-level certificate/census gap, not a family claim.

## 2. Concrete instance O3b (witness-note lambda-copy)

[finite-checked, constructed] Parameters (witness-note/cert40-style lambda-copy
construction): `L=1000`, `lambda=999`, `h=7000`,
`k_S=min(klog(h), floor(L/2))=39` (since `5^39 <= 4^39*7000 < 5^40`), variant columns
`a1,a2,a3=100,450,800` (gaps `350 >= k_S`), named near-copy anchors
`p1,p2,p3=2000,3500,5000`, seed `50662`.

`O3b` is constructed by `rng=random.Random(50662)`,
`S = [rng.choice("ACGT") for _ in range(7000)]`, `Z=S[0:999]` copied to positions
`2000,3500,5000` with the letter at offsets `100,450,800` respectively advanced
cyclically in `A,C,G,T` (the `lambda=L-1=999`-length copy used by the witness-note and
cert40 verifier style). This differs from cert39's `O3-50662` only in the copied block
length (`999` here versus `1000` in cert37/cert39), making it a distinct explicit
instance.

Finite witness facts (this note's verifier): `O3b` is primitive; `h=7000`;
`c_{O3b}(F)=1` where `F=O3b[0:999)`; the three named near-copy `lambda`-windows at
`2000,3500,5000` differ from `F` only at columns `100,450,800` respectively and each has
count `1` with the expected cyclically advanced letter; variant gaps are `350 >= k_S`;
every contiguous `k_S`-mer of `F` has count `>= 3`.

## 3. C_506(1000) membership (certified)

[proved from the cited audited Corollary B1; hypotheses finite-checked] As in
cert40/cert41, for `O3b` the verifier checks: all `h=7000` cyclic length-`lambda=999`
windows are distinct; therefore every vertex of the order-`lambda` de Bruijn multigraph
`G_{O3b}` has exactly one outgoing and one incoming edge of multiplicity `1`, so the
branch-vertex set is empty; the explicit successor walk of length `7000` starting from
`O3b[0:999)` visits all `7000` distinct length-999 windows and returns to its start; and
`in_C506_best(O3b,1000)` returns `True` with `branch_vertices = 0`. By Corollary B1 of
[long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) [imported,
audited], `O3b in C_506(1000)`. This is a certified singleton subclass statement for this
explicit instance only.

## 4. Exact length-39 one-per-column 3-block census for O3b

[finite-checked census; criterion imported/proved] Consider the family of all
three-contiguous-block sub-patterns of `F=O3b[0,999)` with total length exactly
`k_S=39`, positive block lengths `b1+b2+b3=39`, block starts `s1<s2<s3` disjoint and
ordered inside `[0,lambda)`, and one variant column covered per block:
`a_i in [s_i, s_i+b_i)` for `i=1,2,3`. By the same one-per-column normal-form context
used in the follow-up/cert39/cert41 notes [imported], the cardinality is
`C(k_S+2,5)=C(41,5)=749398`.

For `O3b` the verifier exhaustively enumerates all `749398` placements using exact cyclic
bit-mask counts and obtains:
- certificates (`c(P)=1`): `749398`;
- failures (`c(P)>=2`): `0`;
- for every placement the anchor mask is exactly the singleton `{s1}` (equivalently the
  unique window anchor is `0`).

Hence every member of this `749398`-placement family is a valid 3-block certificate of
`F` on `O3b` [finite-checked]. This is a certified subclass/census fact for this explicit
instance only.

Two explicit members with split `13/13/13` and total length exactly `39`:
- centred placement `P_centred39 = F[94,107) U F[444,457) U F[794,807)` placed at offsets
  `0,350,700` relative to block start `94`, with `c(P_centred39)=1` and unique anchor
  `94` (`s1`), equivalent to window start `0`;
- variant-column-start placement `P_vars39 = F[100,113) U F[450,463) U F[800,813)`
  placed at offsets `0,350,700` relative to block start `100`, with `c(P_vars39)=1` and
  unique anchor `100` (`s1`), equivalent to window start `0`.

Both cover all three variant columns, so the three named near-copies are excluded by the
one-per-column coverage argument [imported, proved in the three-block/coverage notes].

## 5. Contrast (imported, finite-checked in source notes)

[imported, finite-checked in source notes] On witness-note `O3a` (seed `50661`,
lambda-copy) the analogous census also gives `0` failures (cert41). On `O3-50662`
(seed `50662`, L=1000-copy, a different object) the analogous census gives `0` failures
(cert39). On `O3a*` (same O3a base, 26-position stranger edit at start `905`) the same
centred placement has `c_{O3a*}(P_centred39)=2` and the exhaustive census gives `462`
failures out of `749398`, all count `2`, all matched by stranger window start `905`
([o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md)). The present
note adds the witness-note lambda-copy `O3b` census: `0` failures. This is an
instance-by-instance finite contrast, not a general O3-family law.

## 6. What this does not claim

[proved/judgement boundary] This note does not claim:
- `C_506(1000)` membership for any other O3 seed/construction beyond the certified `O3b`
  instance, or a general O3-type membership theorem;
- that the `0`-failure census extends to `O3a*`, to every O3-type window, or to any
  larger family;
- a general O3-family 3-block certificate, an affordable data-chosen anchor-selection
  rule, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton
  own-length `L`-spectrum fibre class.

## 7. Verifier

[finite-checked] `docs/research/verify_506_o3_three_block_cert42.py` (stdlib only,
deterministic, `python3 -I`) prints `OK` and exits `0`. `--mutate` makes every block
fail (exit `1`).

Blocks:
- **[W]** reconstructs witness-note `O3b` (seed `50662`, lambda-copy construction);
  checks primitivity, `c(F)=1`, named near-copy one-column differences/counts/advanced
  letters, variant spread, and minimum `k_S`-mer count `>=3`.
- **[C]** checks explicit centred and variant-column-start 13/13/13 length-39 patterns
  certify `O3b` (count `1`, unique anchor `s1`) by implication of the census, and
  exhaustively enumerates all `749398` one-per-column total-length-39 3-block placements,
  checking every count is `1` with anchor mask exactly `{s1}` (`0` failures).
- **[M]** checks all `7000` cyclic length-999 windows are distinct, the de Bruijn graph
  has no branch vertices, the `7000`-step successor walk closes and covers all windows,
  and the compacted-BEST predicate returns `True`; concludes `O3b in C_506(1000)` via
  imported Corollary B1.
- **[L]** checks relative links resolve from `docs/research/`.

## Ledger

**Question.** One concrete remaining O3-type gap after cert41: the witness-note names
`O3b` (seed `50662`, lambda=999 copy construction) as an explicit O3-type instance, but
its lambda-copy `C_506(1000)` membership and exhaustive one-per-column total-length-`k_S`
3-block census were not certified on optimal-noisy (cert39 covered a different L=1000-copy
object with the same seed). Give an exact certified subclass/census or a fail-closed
obstruction with explicit witness/constants.

**Result.** Exact certified census for the explicit witness-note instance `O3b`
(seed `50662`, `L=1000`, `lambda=999`, `h=7000`, `k_S=39`, variant columns `100,450,800`,
anchors `2000,3500,5000`, lambda-copy construction): `O3b` is primitive with `c(F)=1`,
three one-column named near-copies, and min `k_S`-mer count `>=3`. The exhaustive
one-per-column total-length-39 3-block family has `749398 = C(41,5)` placements and gives
`749398` certificates, `0` failures; every placement has unique anchor `s1` (window start
`0`). In particular the centred `13/13/13` placement
`F[94,107) U F[444,457) U F[794,807)` and variant-column-start placement
`F[100,113) U F[450,463) U F[800,813)` both certify `O3b` (count `1`). `C_506(1000)`
membership is certified by the empty-branch compacted-BEST/Corollary B1 argument. No
fail-closed obstruction occurs for `O3b` in this family; the imported contrast is that
`O3a*` has `462` stranger-anchor failures.

**Epistemic class.** [finite-checked] construction, primitivity, unique 999-windows,
successor walk, compacted-BEST empty-branch predicate, explicit pattern counts, and
exhaustive `749398` placement census for the single instance `O3b`; [proved] inference
to `C_506(1000)` via cited audited Corollary B1 and certificate criterion; [imported,
audited] Lemma C2, one-per-column normal-form context, Corollary B1,
witness-note/cert39/cert40/cert41/followup context and O3a* contrast.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown `h>=L>=2`, branching permitted, common
`L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000, h=7000`; census and membership are checked only for witness-note lambda-copy
`O3b` (seed `50662`) under this verifier's construction.

**Evidence.** `docs/research/o3-three-block-cert42-506.md`;
`python3 -I docs/research/verify_506_o3_three_block_cert42.py` (OK);
`python3 -I docs/research/verify_506_o3_three_block_cert42.py --mutate` (all blocks
caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Did not attempt a general O3-type no-stranger-anchor theorem; did
not claim the `0`-failure census extends beyond `O3b`; did not attempt an affordable
data-selection rule from reads.

**Recommended next packet.** Either (a) a data-chosen anchor-selection rule for 3-block
certificates from reads in `O(nL)` reducing the O3/band gap to the cert14 one-column
case, or (b) a new concrete stranger-anchor O3-type instance in the band `L < h < 2L`
with an explicit fail-closed 3-block placement obstruction or certified subclass, or (c)
another explicit O3 seed/shape named as non-checked in merged notes with C_506
membership + 3-block census (only if such a concrete gap remains).

**Branch/commit.** `research/506-o3-three-block-cert42-20270102` / see git log on this
branch.
