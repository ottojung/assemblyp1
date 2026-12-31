# All variant-covering (13,13,13) three-block patterns fail as unconditional O3-type certificates (#506 M2, exactly `epsilon = 1/20`)

Status: small research note; not audited; not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy`. No leaf label is changed, no merged note is
edited, and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim
carries one of the labels [proved], [finite-checked] or [judgement].

Question (HANDOVER priority 3, #506 M2). Beyond the centred-pattern obstruction
(`bl-balanced-o3-family-obstruction-506.md`, merged context),
give a sharper exact obstruction or an explicit certified O3-type family/subclass.
This note gives the sharp obstruction: for the O3a witness parameters, **no**
variant-covering (13,13,13) three-block subpattern is an unconditional O3-type
family certificate. No M2 closure / no general lower bound.

## 0. Conventions and imported context

[imported, audited] Conventions are as in
[three-block-certificates-506.md](three-block-certificates-506.md) and
`bl-balanced-o3-witness-cert-506.md` (merged context).
`S` is a primitive circular word of length `h > L` over `{A,C,G,T}`,
`L=1000`, `lambda=L-1=999`, `h=7000`, `k_S=39`, block lengths `(b1,b2,b3)=(13,13,13)`.
For a sub-pattern `P` of a window `F`, `c_S(P)` is the number of cyclic anchors
of `P` in `S`; `P` certifies `F` when `c_S(P)=c_S(F)` (Lemma C2 / T3-CERT,
imported). An O3-type window has `c(F)=1` and three named near-copy windows
`F^(1),F^(2),F^(3)` differing from `F` only at variant columns `a1<a2<a3`, with
separations `>= beta` [imported from three-block-o3-506.md].

The O3a witness (`S_50661`) has `a1,a2,a3 = 100,450,800`, named near-copy
anchors `p1,p2,p3 = 2000,3500,5000`, and centred certificate
`P_cent = F[94,107) union F[444,457) union F[794,807)` with `c(P_cent)=c(F)=1`
[finite-checked, witness note]. The centred-pattern obstruction gives `O3a*`
where the same `P_cent` has `c(P_cent)=2` [finite-checked, obstruction note].

Scope lock: exactly `epsilon=1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates.

## 1. Variant-covering (13,13,13) patterns

[proved] Fix `F=O3a[0,999)` and `B=13`. A `(13,13,13)` three-block subpattern
of `F` is `P(s1,s2,s3) := F[s1,s1+13) union F[s2,s2+13) union F[s3,s3+13)` with
`0 <= s1`, `s1+13 <= s2`, `s2+13 <= s3`, `s3+13 <= 999`. It **covers the variant
columns** if `a_j in [s_j, s_j+13)` for `j=1,2,3`.

Because `a_{j+1}-a_j = 350 > 13 = B`, a single length-13 block cannot cover two
variant columns; hence covering all three means one per block in order, and the
covering patterns are exactly the `13*13*13 = 2197` choices
`s_j in {a_j-B+1, ..., a_j}` (`j=1,2,3`), i.e. `s1 in 88..100`, `s2 in 438..450`,
`s3 in 788..800`. The centred pattern is `(94,444,794)`. [finite-checked count]

## 2. Non-covering patterns are excluded by named near-copies

[proved/imported] If a (13,13,13) pattern `P` does not cover `a_j`, then the
named near-copy anchor `p_j` matches `P`: `F^(j)` differs from `F` only at `a_j`,
so `S[p_j+t]=F[t]=P_t` for every `t != a_j` in the domain of `P`. Since
`c_{O3a}(F)=1` but `p_j` is a P-anchor, `c_{O3a}(P) >= 2` and `P` is not a
certificate of `F` in `O3a`. (The verifier checks the explicit non-covering
example `s=(0,444,794)`, which misses `a1` and is matched by `p1=2000` while
`p2=3500` is excluded by the covered column `a2`.) [finite-checked example]

## 3. Parametric stranger-anchor obstruction for every covering pattern

[proved construction + finite-checked exhaustively] Let `P=P(s1,s2,s3)` be any
variant-covering (13,13,13) pattern. Define `O3a*_P` from `O3a` (`S_50661`) by
setting, for each `s in {s1,s2,s3}` and `i in {0,...,12}`,
`S*_P[Q+s+i] := F[s+i]`, `Q=1001`. The edited positions lie in `[Q+88, Q+812] = [1089,1813]`, disjoint from
`F=[0,999)` and from the named near-copy windows `[2000,2999)`, `[3500,4499)`,
`[5000,5999)` (the stranger window is `[1001,2000)`).

For every such `P` the verifier confirms [finite-checked, all 2197]:
- `O3a*_P` is primitive and `c_{O3a*_P}(F)=1` (the source window is unchanged
  and no new F-anchor is created);
- the three named near-copy windows still differ from `F` only at `100,450,800`
  respectively and have count 1 in `O3a*_P`;
- the named near-copies are not P-anchors (variant columns covered);
- the stranger window start `Q=1001` is a P-anchor, hence
  `c_{O3a*_P}(P) >= 2 > 1 = c_{O3a*_P}(F)`.

Additionally `min_{0 <= s <= lambda-k_S} c_{O3a*_P}(F[s:s+k_S]) >= 3` is
finite-checked for O3a baseline and for three representative `O3a*_P`
instances (min-offset, centred, max-offset) [finite-checked sample].

*Proof of the anchor claim.* The construction sets `S*_P[Q+t]=F[t]` for every
`t` in the domain of `P`, so the window starting at `Q` matches `P` at every
block. The window at `0` still matches `P` because `F` is unchanged. ∎

## 4. Consequence (sharp obstruction)

[proved from 1-3] For the O3a/O3a-parameter O3-type witness, no (13,13,13)
three-block subpattern of `F` is an unconditional O3-type family certificate:
- if it fails to cover some variant column, it fails already on `O3a` because a
  named near-copy matches it (Section 2);
- if it covers all three variant columns, it fails on the explicit O3-type
  instance `O3a*_P` because a stranger anchor matches it (Section 3).

This is strictly sharper than the centred-pattern obstruction, which gave this
failure only for the centred choice `(94,444,794)`. It does **not** show that
`O3a*` or `O3a*_P` has no three-block certificate at all (a different pattern
might certify a particular modified instance); it shows no single
variant-covering (13,13,13) pattern is uniform over the O3-type family.

## 5. Verifier

[finite-checked] [verify_506_bl_balanced_o3_all_covering_3block_obstruction.py](verify_506_bl_balanced_o3_all_covering_3block_obstruction.py)
(stdlib only, deterministic, `python3 -I`) prints `OK: ...` and exits 0.
`--mutate` makes each block fail (exits 1).

Blocks:
- `[S]` structural count: 2197 covering patterns, one-per-block forced by spacing,
  centred pattern present.
- `[E]` exhaustive obstruction: for every covering pattern, `O3a*_P` is
  primitive, `c(F)=1`, named near-copies singleton and excluded, and stranger
  anchor `Q=1001` matches `P`; min `k_S`-mer count >= 3 is checked for O3a and
  three representative `O3a*_P` instances.
- `[N]` non-covering example: missing `a1` lets named near-copy `p1` match.
- `[L]` relative links resolve from `docs/research/`.

Not checked: `S in C_506(1000)` for `O3a*_P` by compacted BEST (O3a membership
imported), existence/nonexistence of other 3-block certificates for particular
`O3a*_P`, any complete O3 family, any proposer, and any claim outside
`epsilon=1/20`.

## 6. Scope / non-claims

[proved/judgement boundary] This note does not claim: a complete O3 family, a
length-blind affine proposer, a full M2 algorithm, that no other three-block
pattern certifies any particular `O3a*_P`, any other noise rate, any lower
bound, or milestone-2 completion. It gives only the exact all-covering-pattern
obstruction above.

## Ledger

**Question.** Is there any variant-covering (13,13,13) three-block subpattern
that is an unconditional O3-type family certificate (beyond the centred case)?

**Result.** No for this O3a-parameter family. The 2197 variant-covering
(13,13,13) patterns are exactly the one-per-block choices around `a1,a2,a3`
(spacing 350>13). Non-covering patterns are matched by a named near-copy.
Every covering pattern `P` is defeated by an explicit O3-type stranger-anchor
modification `O3a*_P` (`Q=1001`, 39 edited positions): `c_{O3a*_P}(F)=1` but
`c_{O3a*_P}(P) >= 2`, while named near-copies remain singleton and excluded.

**Epistemic class.** [proved] one-per-block structure, non-covering exclusion,
stranger-anchor construction. [finite-checked] exhaustive 2197-pattern
obstruction and all O3-type invariants. [judgement] interpretation as a sharp
obstruction beyond the centred case.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular
singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`,
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000,h=7000`.

**Evidence.** `docs/research/bl-balanced-o3-all-covering-3block-obstruction-506.md`;
`python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_obstruction.py` (OK);
`python3 -I docs/research/verify_506_bl_balanced_o3_all_covering_3block_obstruction.py --mutate`
(all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Did not promote any fixed covering pattern to an
unconditional O3-type family certificate; the parametric stranger-anchor
construction defeats every covering (13,13,13) choice.

**Recommended next packet.** Either (a) a different 3-block shape/size not
constrained to (13,13,13) but still covering variant columns (test whether a
non-uniform block budget evades the same stranger-anchor copy), or (b) a
syntactic O3-type subclass stronger than raw O3 (e.g. ruling out stranger
windows by a local-diversity condition) that admits a uniform 3-block
certificate.

**Branch/commit.** `research/506-s51-bl-balanced-o3-family2-20261231` / see
git log on this branch.
