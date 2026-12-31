# O3a* follow-up: explicit 3-block certificate despite centred-pattern failure (#506 M2, exactly `epsilon = 1/20`)

Status: small research note; not audited; not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy`. No leaf label is changed, no merged note is
edited, and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim
carries one of the labels [proved], [finite-checked], [imported] or [judgement].

Question (HANDOVER priority 3 follow-up, #506 M2). The centred-column three-block
witness pattern fails on the explicit O3-type stranger-anchor instance `O3a*`
([bl-balanced-o3-family-obstruction-506.md](bl-balanced-o3-family-obstruction-506.md)):
`c_{O3a*}(P_centred)=2 > 1 = c_{O3a*}(F)`. Give one concrete follow-up for this
gap: either an explicit 3-block certificate for `O3a*` or a fail-closed
obstruction. No M2 closure / no general lower bound.

## 0. Scope lock and imports

[imported] Scope is exactly #506 milestone 2: `epsilon = 1/20`, primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common
length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n>=1`. No other noise rates.

[imported, audited where stated in source notes] Conventions as in
[three-block-o3-506.md](three-block-o3-506.md),
[two-block-certificates-506.md](two-block-certificates-506.md),
[o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md).
Read length `L>=2`, `lambda=L-1`. `S` is a primitive circular word of length
`h>L` over `{A,C,G,T}`. `c_S(Q)` is the number of cyclic anchors `y in Z_h` with
`S[y+t]=Q_t` at every point of `Q`. A sub-pattern `P` of `F` is a certificate of
`F` when `c_S(P)=c_S(F)`. Lemma C2 gives `c_S(P) >= c_S(F)`. Lemma 1(3) of the
variant-column coverage note gives the necessary one-per-column normal form for
any 3-contiguous-block certificate of an O3-type window when total block length
`k <= beta`.

## 1. Concrete gap instance O3a*

[finite-checked, imported construction] Reuse the deterministic construction of
[bl-balanced-o3-family-obstruction-506.md](bl-balanced-o3-family-obstruction-506.md).
Parameters: `L=1000`, `lambda=999`, `h=7000`,
`k_S = min(klog(h), floor(L/2)) = 39` (since `5^39 <= 4^39*7000 < 5^40`),
`b=13`, variant columns `a1,a2,a3 = 100,450,800` (gaps `350 >= k_S`), named
near-copy anchors `p1,p2,p3 = 2000,3500,5000`, base seed `50661`.

`O3a*` is `O3a` (seed 50661, Random(50661) base, `Z=S[0,999)` copied to
positions 2000/3500/5000 with the letter at offsets 100/450/800 advanced
cyclically in `A,C,G,T`) modified by 26 deterministic edits: for
`st in {94,444,794}` and `i in {0..12}`, set
`O3a*[905 + st + i] := F[st+i]` where `F=O3a[0,999)` (only those 26 positions
change; the other 13 of these 39 already equal `F`).

Finite checks (this note's verifier): `O3a*` is primitive, `h=7000`,
`F* := O3a*[0,999) = F` has `c_{O3a*}(F*) = 1`; the three named near-copy
windows at 2000/3500/5000 differ from `F*` only at 100/450/800 respectively and
each has count 1; every contiguous `k_S`-mer of `F*` has count >= 3. This is the
same O3-type (`(r,beta)=(2,350)`) witness shape as in the source note
[finite-checked]. `C_506(1000)` membership of `O3a*` is not rechecked here
(the source obstruction note records the same non-check).

## 2. Centred pattern failure (imported gap)

[imported, finite-checked in source note and rechecked here] The centred
one-per-column pattern
`P_centred = {(0, F*[94,107)), (350, F*[444,457)), (700, F*[794,807))}`
(offsets relative to block start 94; absolute columns 94..106, 444..456, 794..806)
has `c_{O3a*}(P_centred)=2` with anchors `94` and `999` in pattern coordinates
(equivalently window starts `0` and `905`). It therefore fails to certify `F*`.

## 3. Explicit alternative 3-block certificate for O3a*

[finite-checked certificate; criterion imported/proved] Define the explicit
variant-column-start pattern (total length 39, split 13/13/13)
`P_cert = {(0, F*[100,113)), (350, F*[450,463)), (700, F*[800,813))}`
(offsets relative to block start 100; absolute columns 100..112, 450..462, 800..812).
This is one-per-column: block 1 covers `a1=100`, block 2 covers `a2=450`,
block 3 covers `a3=800`.

Finite witness result:
- `c_{O3a*}(P_cert)=1 = c_{O3a*}(F*)`, hence `P_cert` is a 3-block certificate
  of `F*` [finite-checked; Lemma C2 gives the certificate property, imported].
- The three named near-copies do not match `P_cert` [finite-checked; also
  implied by Lemma 1(2) of the variant-column coverage note since all variant
  columns are covered, imported/proved].

This closes the O3a* instance gap by an explicit certificate. It does not
promote any fixed placement rule to an O3-type family certificate.

## 4. Exhaustive one-per-column census (finite, total length k_S)

[finite-checked] By Lemma 1(3) of
[o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md)
[imported, proved], any 3-contiguous-block certificate of an O3-type window with
total length `k <= beta` must cover `a1,a2,a3` in order (one per block).
For `O3a*`, `k_S=39 <= 350 = beta`. Exhaustive enumeration over all positive
splits `b1+b2+b3=39` and all one-per-column placements
(`s_i <= a_i <= s_i+b_i-1`, disjoint and in order; boundary condition holds)
gives:

- total one-per-column placements checked: `749398 = C(k_S+2,5) = C(41,5)`;
- certificates (`count == 1`): `748936`;
- failures (`count >= 2`): `462`;
- all failures have count exactly `2`;
- every failing placement has anchor set `{s1, 905+s1}` in pattern coordinates
  (equivalently the true window start 0 and stranger window start 905);
- the centred placement `(b1,b2,b3,s1,s2,s3) = (13,13,13,94,444,794)` is among
  the failures.

Interpretation [judgement]: the centred-column failure is not a 3-block
non-existence obstruction for `O3a*`; it is a placement-specific collision with
the constructed stranger window. Most one-per-column 3-block placements still
certify `O3a*`.

## 5. What this does not claim

[proved/judgement boundary] This note does not claim: a complete O3 family, a
length-blind affine proposer, a data-chosen affordable anchor-selection rule, a
full M2 algorithm, `C_506(1000)` membership of `O3a*`, existence/nonexistence of
a 3-block certificate for every O3-type truth in `C_506`, any other noise rate,
any general lower bound, or milestone-2 completion. The exhaustive census is
only over contiguous 3-block one-per-column placements of total length exactly
`k_S=39` for this one instance.

## 6. Verifier

[finite-checked] `docs/research/verify_506_o3_three_block_cert_followup.py`
(stdlib only, deterministic, `python3 -I`) prints `OK: ...` and exits 0.
`--mutate` makes each block fail (exits 1).

Blocks:
- `[W]` reconstructs `O3a*`, checks primitivity, `c(F*)=1`, named near-copy
  one-column differences and counts, min `k_S`-mer count >= 3, and centred
  failure `c(P_centred)=2` with anchors `{94,999}`.
- `[C]` checks the explicit certificate `P_cert` has count 1 and excludes named
  near-copies.
- `[E]` exhaustively enumerates all one-per-column total-length-`k_S` 3-block
  placements and checks the census counts / failure-anchor characterization.
- `[L]` checks relative links resolve from `docs/research/`.

## Ledger

**Question.** After the centred-column pattern fails on `O3a*`, is there an
explicit 3-block certificate for `O3a*` (or a fail-closed obstruction)?

**Result.** Explicit certificate found. For `O3a*` (`L=1000,h=7000,k_S=39`,
variant columns `100,450,800`, stranger-anchor construction from the
family-obstruction note) the centred pattern fails (`count 2`, anchors 94/999),
but the explicit one-per-column 3-block pattern
`P_cert = F*[100,113) U F*[450,463) U F*[800,813)` has `c(P_cert)=c(F*)=1`.
An exhaustive census over all 749398 one-per-column total-length-39 contiguous
3-block placements gives 748936 certificates and 462 failures (all count 2, all
matched by the stranger window start 905; centred included).

**Epistemic class.** [finite-checked] construction, counts, certificate,
exhaustive census. [imported, proved/audited] Lemma C2, one-per-column
necessity, O3a*/centred-failure source construction.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular
singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`,
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000,h=7000`; `C_506(1000)` membership of `O3a*` not rechecked.

**Evidence.** `docs/research/o3-three-block-cert-followup-506.md`;
`python3 -I docs/research/verify_506_o3_three_block_cert_followup.py` (OK);
`python3 -I docs/research/verify_506_o3_three_block_cert_followup.py --mutate`
(all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Did not promote a fixed placement to an O3-type family
certificate; did not attempt C_506 membership proof for O3a*; did not attempt an
affordable complete proposer.

**Recommended next packet.** Either (a) check/prove-disprove `O3a* in C_506(1000)`
under the compacted BEST/witness conditions (the gap named by the
family-obstruction note), or (b) find a syntactic O3-type subfamily stronger
than raw O3 that rules out stranger anchors for some 3-block choice and
certify/obstruct it on an explicit instance.

**Branch/commit.** `research/506-s51-o3-three-block-cert-followup-20261231` / see
git log on this branch.
