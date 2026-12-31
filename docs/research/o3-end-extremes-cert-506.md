# O3 end-extremes / left-captured-right-interior: an end-sweep three-block certificate and obstruction (#506 M2, exactly `epsilon = 1/20`)

Status: research note; not independently audited; not Lean-checked.
2026-12-31, written against `origin/optimal-noisy` context in this worktree.
It extends the audited three-block O3 note
[three-block-o3-506.md](three-block-o3-506.md) (Lemma 1/2, O3 witness;
review [three-block-o3-506-review.md](three-block-o3-506-review.md)) and
uses [two-block-certificates-506.md](two-block-certificates-506.md)
(conventions, Lemma C2) and
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) for O3
context. No leaf label is changed, no merged note is edited, and
milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels:
[proved] proved here or composed from cited audited results at stated
scope; [numerical] exact finite computation. Links are relative to
`docs/research/`.

## Plain-words summary

The three-block note shows that an O3-type window (three spread variant
columns, so two blocks fail) is certified by a three-block pattern placed
over those three variant columns. This packet names the next O3 subclass
split by where the extreme variant columns sit. If the leftmost and
rightmost variant columns lie in the left/right end blocks, an
end-anchored three-block family that sweeps one middle block is enough to
cover all three columns (extension, O(L) candidate placements per window).
If the leftmost is end-captured but the rightmost is interior and far
from the middle variant column, the same end-sweep family is obstructed:
no member covers all three variant columns, so every member is matched by
some near-copy (obstruction). Both cases are witnessed concretely.

## 0. Conventions

As in [three-block-o3-506.md](three-block-o3-506.md) §0 [imported,
audited]. `L >= 400`, `lambda = L - 1`. `S` is a primitive circular word
of length `h > L` over `{A,C,G,T}`. For a string `F` of length `lambda`,
`c(Q)` is the number of cyclic anchors `y in Z_h` at which sub-pattern
`Q` of `F` occurs. A sub-pattern `P` of `F` is a certificate when
`c(P)=c(F)`. `k_S = k_S(h) = min(klog(h), floor(L/2))`,
`b_3 = ceil(k_S/3)`.

## 1. Named subclasses

**Definition (O3-end-extremes).** [proved definition] An O3-type window
`F` with variant columns `a_1 < a_2 < a_3` and block length `b >= 1` is
*O3-end-extremes at block length `b`* if `a_1 < b` and `a_3 >= lambda-b`.

**Definition (O3-left-captured-right-interior).** [proved definition]
An O3-type window `F` is *O3-left-captured-right-interior at block length
`b`* if `a_1 < b` and `b <= a_3 < lambda-b`.

The end-extremes subclass captures the case where both extreme variant
columns are already visible to the two end blocks; the middle variant
column remains the only interior one. The left-captured-right-interior
subclass captures the case where only the left extreme is end-visible.

## 2. End-sweep three-block family

**Definition (end-sweep 3-block pattern).** [proved definition]
For a `lambda`-window `F`, block length `b >= 1`, and middle offset
`m` with `0 <= m <= lambda-b`, define
`E3(F;m,b)` as the union of `F[0,b)`, `F[m,m+b)`, and
`F[lambda-b,lambda)` (overlaps merged). The end-sweep family is
`E3_b(F) = {E3(F;m,b) : 0 <= m <= lambda-b}`; it has `lambda-b+1 = O(L)`
members per window and is data-independent (the offsets do not depend on
`S` except through `lambda,b`).

## 3. Extension and obstruction

**Lemma 1 (end-extremes cover / certificate criterion).** [proved]
Let `F` be an O3-end-extremes window at block length `b`, with variant
columns `a_1 < a_2 < a_3`.

1. *Cover.* There exists `m` (e.g. `m = clamp(a_2-floor(b/2), 0, lambda-b)`)
   such that `E3(F;m,b)` contains the three points
   `(a_1,F[a_1]), (a_2,F[a_2]), (a_3,F[a_3])`.
2. *Certificate criterion.* For that member, the named near-copies
   `F^(1),F^(2),F^(3)` are not anchors, and `c(E3(F;m,b)) = c(F)=1` iff no
   other `lambda`-window anchor of `S` agrees with `F` at `a_1,a_2,a_3`.
   This is the three-block criterion of
   [three-block-o3-506.md](three-block-o3-506.md) Lemma 2(1) [imported,
   audited], applied to the end-sweep member.

*Proof.* (1) `a_1 < b` gives `a_1` in `[0,b)`. `a_3 >= lambda-b` gives
`a_3` in `[lambda-b,lambda)`. The clamped middle block of length `b`
centered at `a_2` contains `a_2`. (2) Immediate from Lemma 2(1) of the
three-block note: a sub-pattern containing all three variant columns
excludes the three named near-copies and certifies exactly under the
no-other-matching-window condition.  ∎

**Lemma 2 (left-captured-right-interior end-sweep obstruction).** [proved]
Let `F` be an O3-left-captured-right-interior window at block length `b`
with `a_3-a_2 >= b`. Then no member of `E3_b(F)` is a certificate of `F`.

*Proof.* Fix any `m`. The right end block is `[lambda-b,lambda)` and does
not contain `a_3` because `a_3 < lambda-b`. The left end block does not
contain `a_3` because `a_3 >= b > a_1` is possible but irrelevant; the
decisive point is that no single contiguous block of length `b` can cover
both `a_2` and `a_3` since `a_3-a_2 >= b`. Therefore the middle block
`[m,m+b)` covers at most one of `a_2,a_3`, and the right end block covers
neither of them. Hence every end-sweep member misses `a_2` or misses
`a_3`. If `a_i` is missed, the near-copy `F^(i)` differs from `F` only at
`a_i` and therefore agrees with the whole pattern, so `F^(i)` is an anchor
of that member and its count is at least 2, while `c(F)=1`. A certificate
would need count 1 (Lemma C2). ∎

## 4. Concrete witnesses

**Proposition 3 (end-extremes witness, numerical).** [numerical]
Let `S` be the deterministic word of length `h=7000` over `{A,C,G,T}`
(Random(50661) base; `Z=S[0,999)` copied to positions 2000,3500,5000 with
the letter at offsets 5,450,993 advanced cyclically in `A,C,G,T`), and let
`L=1000`, `lambda=999`, `F=S[0,lambda)`, `k_S=39`, `b=b_3=13`. Then `S`
is primitive, `c(F)=1`, `F` is O3-type with variant columns
`(a_1,a_2,a_3)=(5,450,993)` and gap parameter `350>=b`, and it is
O3-end-extremes at block length `b` (`5 < 13`, `993 >= 986`). The
two-block end pattern `F[0,20) union F[980,999)` has count 2 (not a
certificate). The end-sweep family `E3_13(F)` contains members covering
all three variant columns and at least one such member has count 1; the
data-anchored 3-block pattern centered at 5,450,993 also has count 1.

**Proposition 4 (left-captured-right-interior witness, numerical).**
[numerical] With the same construction but variant columns
`(5,300,700)` (seed 50662, other parameters the same), `S` is primitive,
`c(F)=1`, `F` is O3-type and O3-left-captured-right-interior at `b=13`
(`5 < 13`, `13 <= 700 < 986`), and `a_3-a_2=400 >= 13`. No end-sweep
member of `E3_13(F)` covers `{5,300,700}` and no end-sweep member is a
certificate. The data-anchored 3-block pattern centered at 5,300,700 has
count 1.

## 5. Cost / scope note

[proved counting; judgement for affordability] The end-sweep family has
`O(L)` members per window. This is end-regime-affordable in the same
per-window counting sense as the two-block end pattern is one member per
window; however this note does not give a row-inheritance or O(nL)
per-vertex accounting proof for the whole end-sweep family, and does not
claim such an accounting. It also does not claim that any end-sweep member
certifies every O3-end-extremes truth (Lemma 1 requires the
no-other-matching-window condition, which holds for the concrete witness
but is not automatic). No M2 closure claim is made.

## 6. Verifier

[verify_506_o3_end_extremes_cert.py](verify_506_o3_end_extremes_cert.py)
(stdlib only, `python3 -I`) prints `OK` and exits 0. `--mutate` replaces
one claim in each block by a false variant and exits 1.

* **[A]** Lemma 2 obstruction core: random O3-left-captured-right-interior
  column configurations with `a_3-a_2 >= b` have no end-sweep cover.
* **[B]** Proposition 3 witness: O3-end-extremes concrete witness,
  2-block end pattern fails, end-sweep has a covering/certifying member,
  data-anchored 3-block certifies.
* **[C]** Proposition 4 witness: left-captured-right-interior concrete
  witness, no end-sweep cover/certificate, data-anchored 3-block certifies.
* **[L]** Relative links in this note resolve.

## Ledger

**Question.** Extend or obstruct a named next O3 subclass by a small
three-block certificate statement (#506 M2).

**Result.** Named subclasses O3-end-extremes and
O3-left-captured-right-interior (by end-block capture of extreme variant
columns). Lemma 1 (proved): end-extremes gives an end-sweep 3-block cover
and the Lemma 2(1) certificate criterion applies. Lemma 2 (proved):
left-captured-right-interior with `a_3-a_2 >= b` obstructs every
end-sweep 3-block member by a missed variant column / near-copy anchor.
Propositions 3-4 (numerical): concrete witnesses confirm both sides.

**Epistemic class.** [proved] definitions, Lemma 1, Lemma 2. [numerical]
witness counts/certificates. [imported, audited] Lemma C2 / Lemma 2(1) of
three-block note.

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular
singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n`
iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N^*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`).
Witness uses `L=1000`, `h=7000`.

**Evidence.** `docs/research/o3-end-extremes-cert-506.md`;
`python3 -I docs/research/verify_506_o3_end_extremes_cert.py` (OK);
`python3 -I docs/research/verify_506_o3_end_extremes_cert.py --mutate`
(all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** No affordable row-inheritance/O(nL) accounting for
the whole end-sweep family; no claim that end-sweep certifies all
O3-end-extremes truths without the no-other-matching-window condition.

**Recommended next packet.** Either an O(nL) per-vertex accounting proof
or obstruction for the end-sweep 3-block family, or a data-anchored
affordable middle-block selection rule for O3-end-extremes in the band.

**Branch/commit.** `research/506-s51-o3-family7-20261231` / (this commit).
