# O3 three-block cert39-506: C_506(1000) membership of O3-50662 and exact length-39 three-block certificate census (#506 M2, exactly `epsilon = 1/20`)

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
[o3-three-block-cert37-506.md](o3-three-block-cert37-506.md) and
[o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md). Read length
`L>=2`, `lambda=L-1`. `S` is a primitive circular word of length `h>L` over `{A,C,G,T}`.
`c_S(Q)` is the number of cyclic anchors `y in Z_h` at which a sub-pattern `Q` of `F`
occurs. A sub-pattern `P` of `F` is a certificate of `F` when `c_S(P)=c_S(F)`; Lemma C2
gives `c_S(P) >= c_S(F)`. `C_506(L)` is the singleton own-length `L`-spectrum fibre class
of the audited notes.

## 1. Concrete instance O3-50662

[finite-checked, constructed] We use the deterministic `O3-50662` construction of
`verify_506_o3_three_block_cert37.py`: parameters `L=1000`, `lambda=999`, `h=7000`,
`k_S=min(klog(h), floor(L/2))=39`, `b=13`, variant columns `a1,a2,a3=100,450,800` (gaps
`350 >= k_S`), named near-copy anchors `p1,p2,p3=2000,3500,5000`, seed `50662`.
Explicitly, `random.seed(50662)`, the base word is `random.choices("ACGT", k=7000)`, and
`Z=S[0:1000]` is copied to positions `2000,3500,5000` with the letter at offsets
`100,450,800` respectively advanced cyclically in `A,C,G,T`. (Following the cert37
verifier, the copied block has length `L=1000`; the `lambda`-window at each anchor still
differs from `F=S[0:999)` only at its variant column.)

Finite checks in this note's verifier: `S` is primitive; `h=7000`; `c_S(F)=1`; the three
named near-copy `lambda`-windows differ from `F` only at columns `100,450,800`
respectively and each has count `1`; every contiguous `k_S`-mer of `F` has count `>= 3`;
the variant gaps are at least `k_S`. The cert37 note itself did not recheck
`C_506(1000)` membership of `O3-50662`; that is the gap filled in Section 2.

## 2. Membership of O3-50662 in C_506(1000)

[proved from the cited audited Corollary B1; hypotheses finite-checked] Let `G_S` be the
order-`lambda` de Bruijn multigraph of `S` whose edges are the `h` cyclic length-`L`
windows and whose vertices are their length-`lambda` prefixes and suffixes. Its compacted
graph `G^_S` is formed by maximal unitigs between branch vertices (vertices with more or
fewer than one distinct in-arrow or out-arrow); ingestion is the compacted BEST test of
`verify_506_two_block_certificates.py` (`in_C506_best`).

Finite facts for `O3-50662` checked by this note's verifier:
- all `h=7000` cyclic length-`lambda=999` windows of `S` are distinct (this is condition
  (W1) on the `lambda`-windows);
- consequently every vertex of `G_S` has exactly one outgoing edge and one incoming edge,
  both of multiplicity `1`, so the branch-vertex set is empty and `G^_S` is empty;
- the explicit successor walk of length `h=7000` starting from `S[0:999)` visits all
  `7000` distinct length-999 windows and returns to its start;
- the compacted-BEST predicate returns `True` with `branch_vertices = 0`;
- `S` is primitive (already in Section 1).

By Corollary B1 of [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md)
[imported, audited] (the compacted BEST criterion; when `G^_S` is empty, `G_S` is one
cycle and primitivity gives a singleton circular fibre), `S in C_506(1000)`. This is a
certified singleton subclass of the #506 M2 truth class, not a statement about other
seeds or general O3-type constructions.

## 3. Exact length-39 one-per-column 3-block certificates for O3-50662

[finite-checked census; criterion imported/proved] Let `F=S[0,999)`. Consider the family
of all three-contiguous-block sub-patterns of `F` with total length exactly `k_S=39`,
positive block lengths `b1+b2+b3=39`, block starts `s1<s2<s3` disjoint and ordered inside
`[0,lambda)`, and one variant column covered per block: `a_i in [s_i,s_i+b_i)` for
`i=1,2,3`. This is the same one-per-column total-length-`k_S` family enumerated for
`O3a*` in the follow-up note; its cardinality is `C(k_S+2,5)=C(41,5)=749398`.

For `O3-50662` the verifier exhaustively enumerates all `749398` placements using exact
cyclic bit-mask counts and obtains:
- certificates (`c(P)=1`): `749398`;
- failures (`c(P)>=2`): `0`;
- for every placement the anchor mask is exactly the singleton `{s1}` (equivalently the
  unique window anchor is `0`), so no stranger window agrees with `F` on any such support.

Hence every member of this `749398`-placement family is a valid 3-block certificate of
`F`.

Two explicit members with split `13/13/13` and total length exactly `39`:
- centred placement `P_centred39 = F[94,107) U F[444,457) U F[794,807)` placed at offsets
  `0,350,700` (relative to block start `94`), with `c(P_centred39)=1` and unique anchor
  `94` (`s1`), equivalent to window start `0`;
- variant-column-start placement
  `P_vars39 = F[100,113) U F[450,463) U F[800,813)` placed at offsets `0,350,700`
  (relative to block start `100`), with `c(P_vars39)=1` and unique anchor `100` (`s1`),
  equivalent to window start `0`.

Both cover all three variant columns, so the three named near-copies are excluded
[proved from Lemma 2(1) of the three-block note, imported]. Note that the cert37 note's
displayed `P_{37}` block range `[794,806]` has length `12` in the third block while its
formula `b=13` gives `[794,807)`; the two length-39 patterns above use exact half-open
13-letter blocks and are checked here. On `O3a*` the analogous centred length-39 pattern
has count `2` (imported from the follow-up note), while on `O3-50662` it has count `1`;
this is an instance-specific finite fact, not a general family claim.

## 4. What this does not claim

[proved/judgement boundary] This note does not claim:
- `C_506(1000)` membership for any `O3-50662`-construction at another seed, or a general
  membership theorem for O3-type windows;
- a general O3-family 3-block certificate, an affordable data-chosen anchor-selection
  rule, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- the exact statements or corrections of the merged cert37 note beyond the finite
  length-39 facts proved/checked here;
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton
  own-length `L`-spectrum fibre class.

## 5. Verifier

[finite-checked] `docs/research/verify_506_o3_three_block_cert39.py` (stdlib only,
deterministic, `python3 -I`) prints `OK` and exits `0`. `--mutate` makes every block fail
(exit `1`).

Blocks:
- **[W]** reconstructs `O3-50662` using the cert37 verifier construction; checks
  primitivity, `c(F)=1`, named near-copy one-column differences/counts, variant spread,
  and minimum `k_S`-mer count `>=3`.
- **[M]** checks all `7000` cyclic length-999 windows are distinct, the de Bruijn graph
  has no branch vertices, the `7000`-step successor walk closes and covers all windows,
  and the compacted-BEST predicate returns `True`; concludes `C_506(1000)` membership via
  imported Corollary B1.
- **[C]** checks the two explicit length-39 `13/13/13` patterns `P_centred39` and
  `P_vars39`: total length `39`, block offsets `0,350,700`, count `1`, unique anchor
  `s1`, and near-copy exclusion.
- **[E]** exhaustively enumerates all `749398` one-per-column total-length-39 3-block
  placements for `O3-50662`, checks every count is `1` with anchor mask exactly `{s1}`,
  and confirms both explicit placements occur in the census.
- **[L]** checks relative links resolve from `docs/research/`.

## Ledger

**Question.** One concrete remaining O3-type gap from cert37: is `O3-50662` in
`C_506(1000)`, and does it admit an exact total-length-39 3-block certificate in the
one-per-column family (and how does the whole length-39 family behave)? Give an exact
certified subclass or a fail-closed obstruction with explicit constants.

**Result.** Exact certified singleton subclass: `O3-50662` (seed `50662`, `L=1000`,
`lambda=999`, `h=7000`, `k_S=39`, variant columns `100,450,800`) is primitive, has all
`7000` cyclic length-999 windows distinct, empty compacted branch graph, and passes the
compacted-BEST predicate, so `O3-50662 in C_506(1000)`. For this instance, all
`749398 = C(41,5)` one-per-column total-length-39 contiguous 3-block placements have
count `1` with unique anchor `s1` (`0` failures), including explicit length-39
`13/13/13` patterns `P_centred39` (starts `94,444,794`) and `P_vars39` (starts
`100,450,800`). No fail-closed obstruction is claimed or needed for this instance.

**Epistemic class.** [finite-checked] construction, primitivity, unique 999-windows,
compacted-BEST empty-branch predicate, explicit pattern counts, and exhaustive `749398`
placement census for the single instance `O3-50662`; [proved] inference to
`C_506(1000)` via cited audited Corollary B1 and native certificate criterion; [imported,
audited] Lemma C2, Lemma 2(1), Corollary B1, cert37/followup context. No general lower
bound and no general O3-family theorem.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown `h>=L>=2`, branching permitted, common
`L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000, h=7000`; `C_506(1000)` membership is checked only for `O3-50662` under the
cert37 verifier construction.

**Evidence.** `docs/research/o3-three-block-cert39-506.md`;
`python3 -I docs/research/verify_506_o3_three_block_cert39.py` (OK);
`python3 -I docs/research/verify_506_o3_three_block_cert39.py --mutate` (all blocks
caught);
`python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Did not attempt to promote the centred pattern to a general
O3-family certificate (fails on `O3a*`); did not claim `C_506` membership for other seeds
or all O3-type windows; did not attempt an affordable data-selection rule from reads.

**Recommended next packet.** Either (a) a data-chosen anchor-selection rule for 3-block
certificates from reads in `O(nL)` reducing the O3/band gap to the cert14 one-column
case, or (b) a new concrete stranger-anchor O3-type instance in the band `L < h < 2L`
with an explicit fail-closed 3-block placement obstruction or certified subclass, or (c)
extend the compacted-BEST membership check to a second explicit O3 witness such as
`O3a*` while keeping the non-claims.

**Branch/commit.** `research/506-o3-three-block-cert39-20270102` / see git log on this
branch.
