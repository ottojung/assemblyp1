# O3 centred-column three-block pattern: an exact non-generalization obstruction (#506 M2, exactly `epsilon = 1/20`)

Status: small research note; not audited; not Lean-checked. 2026-12-30, written
against `origin/optimal-noisy`. No leaf label is changed, no merged note is
edited, and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim
carries one of the labels [proved], [finite-checked] or [judgement].

Question (HANDOVER priority 3, #506 M2). Build on the merged O3 witness
certificate note (`bl-balanced-o3-witness-cert-506.md`, finite witness for
`O3a/O3b`) and [three-block-certificates-506.md](three-block-certificates-506.md):
attempt an explicit O3-type family certificate (a named family, not just the two
witnesses) OR give an exact obstruction showing why the witness pattern does not
generalize. No M2 closure / no general lower bound.

## 0. Conventions and imported context

[imported, audited] Conventions are as in
[three-block-o3-506.md](three-block-o3-506.md) and
[three-block-certificates-506.md](three-block-certificates-506.md). Read length
`L >= 2`, `lambda = L - 1`. `S` is a primitive circular word of length `h > L`
over `{A,C,G,T}`. For a string/sub-pattern `P`, `c_S(P)` is the number of cyclic
anchors `y in Z_h` with `S[y+t] = P_t` at every point of `P`. A sub-pattern `P`
of `F` is a certificate of `F` when `c_S(P)=c_S(F)`. Lemma C2
([two-block-certificates-506.md](two-block-certificates-506.md), imported)
gives `c_S(P) >= c_S(F)` and the certificate property. An O3-type window is a
`(r,beta)=(2,beta)` spread near-copy window in the sense of
[three-block-o3-506.md](three-block-o3-506.md): `c(F)=1` and there are three
other `lambda`-windows `F^(1),F^(2),F^(3)` with `F^(i)` differing from `F` only
at column `a_i`, `a_1 < a_2 < a_3`, `a_{i+1}-a_i >= beta`.

Scope lock: exactly `epsilon=1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates.

## 1. The witness pattern

[finite-checked, imported context] For the two explicit O3-type instances
`O3a := S_50661`, `O3b := S_50662` (`L=1000, h=7000, k_S=39, b=13`,
variant columns `a1,a2,a3 = 100,450,800`, near-copy anchors `2000,3500,5000`,
deterministic construction as in `bl-balanced-o3-witness-cert-506.md`), the
centred three-block pattern
`P_i = F_i[94,107) union F_i[444,457) union F_i[794,807)`
(`F_i = O3i[0,999)`, blocks centred at `a_j-floor(b/2)`) is a certificate:
`c_{O3i}(P_i)=c_{O3i}(F_i)=1` [finite-checked]. Lemma T3-CERT(3) of
[three-block-certificates-506.md](three-block-certificates-506.md) proves the
exclusion clause: because `P_i` contains the variant columns `a1,a2,a3`, the
named near-copy anchors are not anchors of `P_i` [proved/imported].

This note asks whether that centred-column choice is an O3-type *family*
certificate.

## 2. Exact obstruction: named-near-copy exclusion is not certification

**Lemma O3-FAM-OBS (centred-column pattern is not a family certificate).**
[proved criterion + finite-checked counterexample]

Let `F` be an O3-type window with variant columns `a1<a2<a3` and let `P` be any
sub-pattern of `F` containing `(a_j,F[a_j])` for `j=1,2,3`.
1. [proved, imported from T3-CERT(3)] The three named near-copies `F^(1),F^(2),F^(3)`
   are not anchors of `P`.
2. [proved] `P` certifies `F` (`c_S(P)=c_S(F)`) if and only if no other
   `lambda`-window anchor of `S` agrees with `F` at every point of `P`. In
   particular, agreement of a stranger window with `F` at the three variant
   columns/blocks is not ruled out by the O3-type definition alone.
3. [finite-checked obstruction] There is an explicit O3-type instance `O3a*`
   (same parameters as `O3a`) for which the centred witness pattern `P` has
   `c_{O3a*}(P)=2 > 1 = c_{O3a*}(F)`, even though `F` is still O3-type with the
   same three named near-copies. Therefore the centred-column witness pattern
   does not generalize to an O3-type family certificate.

*Proof of (2).* By Lemma C2, `c_S(P) >= c_S(F)`. Equality means the anchor set
of `P` is exactly the anchor set of `F`. Part (1) removes only the named
near-copies; any other window anchor whose restriction to `cols(P)` equals
`P` remains. The O3-type definition constrains only `F` and the three named
near-copies, not other windows. ∎

*Witness for (3) [finite-checked].* Let `S := O3a` be seed `50661` with the
O3a construction (`L=1000,h=7000,k_S=39,b=13`, variant columns `100,450,800`,
near-copy anchors `2000,3500,5000`, `F=S[0,999)`). Define `S*` by changing
`S` at the 26 positions
`[1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1350,1351,1352,1353,1354,1356,1358,1360,1361,1699,1700,1702,1703,1704,1708,1711]`:
for each `st in {94,444,794}` and `i in {0,..,12}`, set
`S*[905+st+i] := F[st+i]` (this changes only those 26 positions; the other 13
of these 39 positions already equal `F`).

The verifier confirms [finite-checked]:
- `S*` is primitive, `h=7000`;
- `F* := S*[0,999) = F` and `c_{S*}(F*) = 1`;
- the three named near-copy windows at `2000,3500,5000` still differ from `F*`
  only at columns `100,450,800` respectively and each has count 1;
- `min_{0 <= s <= lambda-k_S} c_{S*}(F*[s:s+k_S]) = 3`;
- the centred pattern `P = F*[94,107) union F*[444,457) union F*[794,807)` has
  `c_{S*}(P) = 2`, with anchors `94` and `999` in the pattern coordinate
  (equivalently window starts `0` and `905`);
- the stranger window `W = S*[905,1904)` matches `P`, differs from `F*` at 708
  columns, and agrees with `F*` at the variant columns `100,450,800`;
- the named near-copies do not match `P` (they differ at a variant column).

Thus `P` excludes the named near-copies but is not a certificate of `F*` in
`S*`. The O3a witness is unchanged (`c_{O3a}(P)=1`) [finite-checked], so the
failure is not caused by the pattern definition but by an additional stranger
window allowed by the O3-type condition. ∎

## 3. Consequence / named family boundary

[proved/judgement] The centred-column pattern gives a named **conditional**
family, not an unconditional O3-type family certificate:
`Centred3(O3) := {S : S has an O3-type window F with variant columns a1<a2<a3
and no non-F, non-named-near-copy lambda-window anchor agrees with F on the
three centred b-blocks around a1,a2,a3}`.
For `S in Centred3(O3)`, the centred pattern certifies `F` by Lemma O3-FAM-OBS(2)
[proved]. `O3a,O3b in Centred3(O3)` [finite-checked]. `O3a*` is O3-type but not
in `Centred3(O3)` [finite-checked]. This named family is an exact criterion, not
a closure of the O3 branch: membership is a semantic uniqueness condition, not a
syntactic O3-type condition, and no M2 proposer/closure is claimed.

## 4. Cost sanity (fixed-span, unchanged)

[finite-checked arithmetic] For the same parameters
(`L=1000, lambda=999, k_S=39, b1=b2=b3=13, a1,a2,a3=100,450,800`), the adapted
fixed spans are `d1=a2-a1+b2=363`, `d2=a3-a1+b3=713`, giving
`lambda-d2+1 = 287 <= L` offsets. The full three-block family has
`C(lambda-k+3,3)=C(963,3)=148,379,361` total placements and
`C(lambda-k+2,2)=462,241` new placements per end column. The fixed-span
adapted test remains `O(L)` per read / `O(nL)` for `n` reads by the same
prefix-sum accounting as [three-block-certificates-506.md](three-block-certificates-506.md)
[proved arithmetic / judgement on implementation form]. This note adds no new
affordable proposer.

## 5. Verifier

[finite-checked] [verify_506_bl_balanced_o3_family_obstruction.py](verify_506_bl_balanced_o3_family_obstruction.py)
(stdlib only, deterministic, `python3 -I`) prints `OK: ...` and exits 0.
`--mutate` makes each block fail (exits 1).

Blocks:
- `[W]` constructs `O3a` and the explicit stranger-modified `O3a*`; checks
  primitivity, `c(F)=1`, one-column named near-copies with count 1, min
  `k_S`-mer count >= 3, `c(P)=1` on `O3a`, and `c(P)=2` on `O3a*` with the
  expected anchors.
- `[O]` checks the obstruction condition: variant columns are covered, named
  near-copies do not match `P`, the stranger window at 905 matches `P`, agrees
  at variant columns, and differs elsewhere.
- `[C]` checks exact parameters/counts/fixed-span arithmetic.
- `[L]` checks relative links resolve from `docs/research/`.

Not checked: `S in C_506(1000)` for `O3a*` by the compacted BEST certificate
(O3a's membership is imported from the existing witness/certificate notes), any
affordable complete proposer, any general O3-family closure, and any claim
outside `epsilon=1/20`.

## 6. Scope / non-claims

[proved/judgement boundary] This note does not claim: a complete O3 family, a
length-blind affine proposer, a full M2 algorithm, that no other three-block
pattern certifies `O3a*`, any other noise rate, any lower bound, or
milestone-2 completion. It gives only the exact obstruction/counterexample above
for the centred-column witness pattern and the named conditional family
`Centred3(O3)`.

## Ledger

**Question.** Can the centred-on-variant-columns three-block witness pattern be
promoted to an explicit O3-type family certificate (#506 M2)?

**Result.** No, not as an unconditional O3-type family certificate. Lemma
O3-FAM-OBS proves the criterion: covering the named variant columns excludes the
named near-copies but certifies `F` only when no stranger window matches the
same three blocks. The explicit O3-type instance `O3a*` (O3a with 26
deterministic edits) keeps `c(F)=1` and the same three named near-copies, but
has a stranger window at start 905 that matches the centred pattern, so
`c(P)=2` while `c(F)=1`. The positive named conditional family is
`Centred3(O3)` (semantic uniqueness on those three blocks), containing
`O3a,O3b` and excluding `O3a*`.

**Epistemic class.** [proved] exclusion/certification criterion (O3-FAM-OBS
(1)-(2)). [finite-checked] O3a/O3a* construction, counts, stranger anchor,
and all verifier blocks. [judgement] family-boundary interpretation.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular
singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`,
`N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). Witness uses
`L=1000,h=7000`.

**Evidence.** `docs/research/bl-balanced-o3-family-obstruction-506.md`;
`python3 -I docs/research/verify_506_bl_balanced_o3_family_obstruction.py` (OK);
`python3 -I docs/research/verify_506_bl_balanced_o3_family_obstruction.py --mutate`
(all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** Did not promote the centred-column pattern to an
unconditional O3-type family certificate; the explicit stranger-window
counterexample `O3a*` blocks that promotion.

**Recommended next packet.** Either (a) prove/disprove that `O3a*` (or a similar
stranger-anchor construction) can be realized inside `C_506(1000)` while
preserving singleton-fibre/$(W1)$ constraints, or (b) find a syntactic O3-type
subfamily (stronger than the raw O3 definition) that rules out stranger anchors
for some three-block choice.

**Branch/commit.** `research/506-s51-bl-balanced-o3-family-20261230` / see
git log on this branch.
