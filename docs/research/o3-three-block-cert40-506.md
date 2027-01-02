# O3 three-block cert40-506: C_506(1000) membership of O3a/O3a* (#506 M2, exactly `epsilon = 1/20`)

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
[o3-three-block-cert37-506.md](o3-three-block-cert37-506.md),
[o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md) and
[o3-three-block-cert39-506.md](o3-three-block-cert39-506.md). Read length `L>=2`,
`lambda=L-1`. `S` is a primitive circular word of length `h>L` over `{A,C,G,T}`.
`c_S(Q)` is the number of cyclic anchors `y in Z_h` at which a sub-pattern `Q` of `F`
occurs. `C_506(L)` is the singleton own-length `L`-spectrum fibre class of the audited
notes.

## 1. Concrete gap

[imported] The follow-up note
[o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md) gives an
explicit 3-block certificate for `O3a*` but states "`C_506(1000)` membership of `O3a*`
is not rechecked here" and recommends checking/proving-disproving it. Cert37 names the
same non-check. Cert39 certified `C_506(1000)` membership for a different explicit
instance (`O3-50662`, seed `50662`, cert37 L-length copy construction) but did not certify
`O3a`/`O3a*`. The concrete remaining gap addressed here is therefore: certify or
fail-closed-obstruct `C_506(1000)` membership for the follow-up's explicit `O3a`/`O3a*`
instances.

## 2. Concrete instances O3a and O3a* (follow-up construction)

[finite-checked, constructed] Parameters (follow-up verifier): `L=1000`, `lambda=999`,
`h=7000`, `k_S=min(klog(h), floor(L/2))=39` (since `5^39 <= 4^39*7000 < 5^40`),
variant columns `a1,a2,a3=100,450,800` (gaps `350 >= k_S`), named near-copy anchors
`p1,p2,p3=2000,3500,5000`, seed `50661`.

`O3a` is constructed by `rng=random.Random(50661)`, `S = [rng.choice("ACGT") for _ in range(7000)]`,
`Z=S[0:999]` copied to positions `2000,3500,5000` with the letter at offsets
`100,450,800` respectively advanced cyclically in `A,C,G,T` (this is the LAM=`999`-length
copy used by the follow-up verifier, not the cert37 L=`1000`-length copy).

`O3a*` is `O3a` modified by a 39-position edit window at stranger start `905`: for
`st in {94,444,794}` and `i in {0..12}`, set `O3a*[905+st+i] := F[st+i]` where
`F=O3a[0:999)`. This is 39 assignments; `26` positions actually differ between `O3a` and
`O3a*` and all differences lie inside that declared window [finite-checked].

Finite witness facts (both `O3a` and `O3a*`, this note's verifier): primitive; `h=7000`;
`c_S(F)=1` where `F=S[0:999)`; the three named near-copy `lambda`-windows at
`2000,3500,5000` differ from `F` only at columns `100,450,800` respectively and each has
count `1` with the expected cyclically advanced letter; variant gaps are `350 >= k_S`;
every contiguous `k_S`-mer of `F` has count `>= 3`.

## 3. Membership of O3a and O3a* in C_506(1000)

[proved from the cited audited Corollary B1; hypotheses finite-checked] Let `G_S` be the
order-`lambda` de Bruijn multigraph of `S` whose edges are the `h` cyclic length-`L`
windows and whose vertices are their length-`lambda` prefixes/suffixes. `G^_S` is its
compacted graph (maximal unitigs between branch vertices). The compacted-BEST predicate
is `in_C506_best` of `verify_506_two_block_certificates.py` [imported].

For each of `S in {O3a, O3a*}` the verifier checks:
- all `h=7000` cyclic length-`lambda=999` windows are distinct (condition W1 on
  `lambda`-windows);
- therefore every vertex of `G_S` has exactly one outgoing and one incoming edge, each of
  multiplicity `1`, so the branch-vertex set is empty and `G^_S` is empty;
- the explicit successor walk of length `7000` starting from `S[0:999)` visits all `7000`
  distinct length-999 windows and returns to its start;
- the compacted-BEST predicate returns `True` with `branch_vertices = 0`;
- `S` is primitive (Section 2).

By Corollary B1 of [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md)
[imported, audited] (compacted BEST criterion; when `G^_S` is empty, `G_S` is one cycle
and primitivity gives a singleton circular fibre), `O3a in C_506(1000)` and
`O3a* in C_506(1000)`. This is a certified singleton subclass statement for these two
explicit instances only, not a general O3/O3a* family membership theorem.

## 4. What this does not claim

[proved/judgement boundary] This note does not claim:
- `C_506(1000)` membership for any other O3/O3a/O3a* seed or construction, or any general
  O3-type membership theorem;
- a general O3-family 3-block certificate, an affordable data-chosen anchor-selection
  rule, closure of the O3/band gap, any lower bound, or milestone-2 completion;
- that the centred/failing or certifying 3-block patterns of the follow-up note are
  re-proved here (they are imported where mentioned);
- any result outside `epsilon=1/20` or outside the stated primitive circular singleton
  own-length `L`-spectrum fibre class.

## 5. Verifier

[finite-checked] `docs/research/verify_506_o3_three_block_cert40.py` (stdlib only,
deterministic, `python3 -I`) prints `OK` and exits `0`. `--mutate` makes every block fail
(exit `1`).

Blocks:
- **[W]** reconstructs `O3a` and `O3a*` using the follow-up verifier construction; checks
  primitivity, `c(F)=1`, named near-copy one-column differences/counts/advanced letters,
  variant spread, minimum `k_S`-mer count `>=3`, and that `O3a`/`O3a*` differ only inside
  the declared 39-position edit window (26 actual differences).
- **[M]** for each of `O3a` and `O3a*`: checks all `7000` cyclic length-999 windows are
  distinct, the de Bruijn graph has no branch vertices and one-in/one-out edges, the
  `7000`-step successor walk closes and covers all windows, and the compacted-BEST
  predicate returns `True`; concludes `C_506(1000)` membership via imported Corollary B1.
- **[L]** checks relative links resolve from `docs/research/`.

## Ledger

**Question.** One concrete remaining O3-type gap from followup/cert37: is `O3a*` (the
explicit stranger-anchor instance with centred-pattern failure) in `C_506(1000)`? Give an
exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** Exact certified singleton subclass for two explicit instances (follow-up
construction, seed `50661`, `L=1000`, `lambda=999`, `h=7000`, `k_S=39`, variant columns
`100,450,800`, anchors `2000,3500,5000`): `O3a` and its 39-position stranger-anchor edit
`O3a*` (stranger start `905`, `26` actual changed positions) are both primitive, each has
`c(F)=1` with three one-column named near-copies and min `k_S`-mer count `>=3`, each has
all `7000` cyclic length-999 windows distinct, empty compacted branch graph, a closing
`7000`-step successor walk covering all windows, and `in_C506_best=True`. Therefore
`O3a in C_506(1000)` and `O3a* in C_506(1000)` by imported Corollary B1. No fail-closed
obstruction is claimed or needed for these instances.

**Epistemic class.** [finite-checked] construction, primitivity, unique 999-windows,
successor walk, compacted-BEST empty-branch predicate, near-copy/min-kmer facts, and
O3a/O3a* edit-window difference count for the two explicit instances; [proved] inference
to `C_506(1000)` via cited audited Corollary B1; [imported, audited] Lemma C2/cert
context, Corollary B1, followup O3a* construction. No general lower bound and no general
O3-family theorem.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown `h>=L>=2`, branching permitted, common
`L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000, h=7000`; `C_506(1000)` membership is checked only for `O3a` and `O3a*` under the
follow-up verifier construction.

**Evidence.** `docs/research/o3-three-block-cert40-506.md`;
`python3 -I docs/research/verify_506_o3_three_block_cert40.py` (OK);
`python3 -I docs/research/verify_506_o3_three_block_cert40.py --mutate` (all blocks
caught);
`python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Did not attempt a general O3-type membership theorem; did not
re-prove the follow-up's centred-failure/certificate census; did not attempt an
affordable data-selection rule from reads.

**Recommended next packet.** Either (a) a data-chosen anchor-selection rule for 3-block
certificates from reads in `O(nL)` reducing the O3/band gap to the cert14 one-column
case, or (b) a new concrete stranger-anchor O3-type instance in the band `L < h < 2L`
with an explicit fail-closed 3-block placement obstruction or certified subclass, or (c)
a compacted-BEST membership/census certificate for another explicit O3 witness still
named as non-checked in merged notes (only if such a gap remains).

**Branch/commit.** `research/506-o3-three-block-cert40-20270102` / see git log on this
branch.
