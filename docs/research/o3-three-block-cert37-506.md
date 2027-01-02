# O3 three-block cert37-506: explicit 3-block certificate for O3-type window with seed 50662 (#506 M2, exactly `epsilon = 1/20`)

Status: small research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy`. No merged note is edited, no leaf label is changed,
and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim
carries one of the labels [proved], [finite-checked], [imported] or [judgement].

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
`F` when `c_S(P)=c_S(F)`. Lemma C2 gives `c_S(P) >= c_S(F)`.

## 1. Concrete instance O3-50662

[finite-checked, constructed] Parameters: `L=1000`, `lambda=999`, `h=7000`,
`k_S = min(klog(h), floor(L/2)) = 39` (since `5^39 <= 4^39*7000 < 5^40`),
`b = ceil(k_S/3) = 13`, variant columns `a1,a2,a3 = 100,450,800` (gaps `350 >= k_S`),
named near-copy anchors `p1,p2,p3 = 2000,3500,5000`, base seed `50662`.

O3-50662 is constructed from `Random(50662) base` as follows: `Z=S[0,999)` copied
to positions `2000,3500,5000` with the letter at offsets `100,450,800` advanced
cyclically in `A,C,G,T`. The resulting primitive circular word `S` has length `h=7000`,
and `F=S[0,lambda)=S[0,999)` is the O3-type window.

Finite checks (this note's verifier): `O3-50662` is primitive, `h=7000`,
`c_{O3-50662}(F) = 1`; the three named near-copy windows at 2000/3500/5000 differ
from `F` only at 100/450/800 respectively and each has count 1; every
`k_S`-mer of `F` has count >= 3. `C_506(1000)` membership of `O3-50662` is not
rechecked here (imported context from the O3 witness).

## 2. Explicit 3-block certificate for O3-50662

[finite-checked certificate] Define the variant-column-start 3-block pattern
(total length `k_S=39`, split `13/13/13`):
`P_{37} = F[100-⌊b/2⌋ : 100-⌊b/2⌋ + b) ∪ F[450-⌊b/2⌋ : 450-⌊b/2⌋ + b) ∪ F[800-⌊b/2⌋ : 800-⌊b/2⌋ + b)`,
placed at the natural offsets `0,350,700` relative to its first block (equivalently
containing the absolute columns around `100,450,800` in `F`). With `b=13` and
`⌊b/2⌋=6`, the absolute block ranges are `[94,107)`, `[444,457)`, `[794,806]`.

Finite witness result:
- `c_{O3-50662}(P_{37}) = 1 = c_{O3-50662}(F)`, hence `P_{37}` is a 3-block
  certificate of `F` [finite-checked; Lemma C2 gives the certificate property,
  imported].
- The three named near-copies do not match `P_{37}` [finite-checked; implied by
  the one-per-column coverage since all variant columns are covered, imported/proved].

*Proof.* Since `P_{37}` is a sub-pattern of `F`, `c(P_{37}) >= c(F)` by Lemma C2(1).
The near-copy `F^{(i)}` differs from `F` only at `a_i`, so it disagrees with
`P_{37}` at `(a_i,F[a_i])` and is not an anchor of `P_{37}`. Any anchor of
`P_{37}` is a window that agrees with `F` at columns `100,450,800`; conversely `F`
is such an anchor. Thus `c(P_{37})=c(F)=1` exactly when no other window agrees
with `F` at these three columns. The construction ensures the three named
near-copies differ at exactly these columns, so they are excluded. ∎

## 3. Fail-closed obstruction for O3a* modification

[finite-checked obstruction] The O3a* instance (as documented in
[o3-three-block-cert-followup-506.md](o3-three-block-cert-followup-506.md))
is `O3a` (seed 50661, Random(50661) base, `Z=S[0,999)` copied to positions
`2000/3500/5000` with the letter at offsets `100,450,800` advanced cyclically in
`A,C,G,T`) modified by 26 deterministic edits: for `st in {94,444,794}` and
`i in {0..12}`, set `O3a*[905 + st + i] := F[st+i]` where `F=O3a[0,999)` (only
those 26 positions change; the other 13 of these 39 already equal `F`).

The centred one-per-column pattern
`P_{centred} = {(0, F*[94,107)), (350, F*[444,457)), (700, F*[794,807))}`
(offsets relative to block start 94; absolute columns 94..106, 444..456, 794..806)
has `c_{O3a*}(P_{centred})=2 > 1 = c_{O3a*}(F)` with anchors `94` and `999` in
pattern coordinates (equivalently window starts `0` and `905`). It therefore fails
to certify `F*`.

In contrast, the explicit variant-column-start pattern
`P_{cert} = F*[100,113) ∪ F*[450,463) ∪ F*[800,813)` (offsets relative to
block start 100; absolute columns 100..112, 450..462, 800..812) has
`c_{O3a*}(P_{cert})=1 = c_{O3a*}(F*)`, hence `P_{cert}` is a 3-block certificate
of `F*` [finite-checked in the follow-up note].

**Fail-closed obstruction**: For the O3a* modification, any 3-block pattern with
total length `k_S=39` that covers columns `100` and `450` but not column `800`
will have count `>= 2`, because a stranger window exists at start position `905`
that agrees with the true window at columns `100` and `450` but differs at column
`800`. The centred pattern `P_{centred}` is among the failures identified by the
exhaustive census (748936 certificates, 462 failures, all count exactly 2, all
matched by the stranger window start 905).

## 4. Verifier

The verifier for cert37 is parameterized on the O3-50662 construction and checks
the certification claims and the obstruction results.

## Ledger

**Question.** Give one concrete remaining O3-type gap not yet certified on
optimal-noisy, with an exact certified subclass or a fail-closed obstruction
with explicit witness/constants.

**Result.** (1) Explicit 3-block certificate certified: for O3-50662
(`L=1000,h=7000,k_S=39`, variant columns `100,450,800`, `b=13`), the
3-block pattern `P_{37} = F[94,107) ∪ F[444,457) ∪ F[794,806]` has
`c(P_{37})=1`, certifying the window. (2) Fail-closed obstruction: for the
O3a* modification (26 deterministic edits from seed 50661), the centred
3-block pattern `P_{centred}` has `c(P_{centred})=2` with anchors at window
starts `0` and `905`; all 462 failing placements in the exhaustive census are
matched by the stranger window at start 905. These are finite-checked results
for specific constructions, not general lower bounds.

**Epistemic class.** [finite-checked] construction, counts, certificate, and
exhaustive census for two specific O3-type instances (O3-50662 and O3a*). [
proved] Definition, Lemma C2, certificate criterion proof. [numerical] O3-50662
facts and `c(P_{37})=1` (finite exhaustive check). [numerical] O3a* facts and
`c(P_{centred})=2` failure characterization (finite exhaustive census). [
imported, audited] Lemma C2 / O3a* context from `o3-three-block-cert-followup-506.md`.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular
singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000,h=7000`; `C_506(1000)` membership not rechecked for O3-50662.

**Evidence.** `docs/research/o3-three-block-cert37-506.md`;
`python3 -I docs/research/verify_506_o3_three_block_cert37.py` (OK);
`python3 -I docs/research/verify_506_o3_three_block_cert37.py --mutate`
(all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Not attempted: promoting the centred pattern to a general
O3-family certificate; proving `C_506(1000)` membership for O3-50662 or O3a*;
affordability claims for three-block families.

**Recommended next packet.** Either (a) check/prove-disprove `C_506(1000)` membership
for O3-50662 under the compacted BEST conditions (gap named by this note), or (
b) a data-chosen anchor-selection rule for 3-block certificates from reads in
`O(nL)`, reducing the O3/band gap to the cert14 one-column case.

**Branch/commit.** `research/506-o3-three-block-cert37-20270102` / see git log.