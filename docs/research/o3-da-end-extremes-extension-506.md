# DA end-extremes extension for O3-type windows: both-end-captured certificate form and one-end-captured obstruction (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy` in worktree `research/506-s51-o3-family4-20261231`. It builds on the merged/audited [three-block-o3-506.md](three-block-o3-506.md) (Definition, Lemma 1, Lemma 2), [three-block-next-506.md](three-block-next-506.md) (Lemma 5, doubly-anchored family) and [o3-three-block-affordable-obstruction-506.md](o3-three-block-affordable-obstruction-506.md) (Lemma A/B, Corollary C). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [judgement]. Links are relative to `docs/research/`.

## Question

The DA (doubly-anchored, two fixed end blocks plus one sliding middle block) family is affordable (`O(L)` candidates per window/head, Lemma A of the obstruction note) but fails on the O3 witness because the two extreme variant columns avoid both fixed end blocks (Lemma 5 / Corollary C). This note gives the next exact dichotomy: extend DA to the named both-end-captured O3 subclass (a certificate form) and give a sharp obstruction for the named one-end-captured O3 subclass. It is not an M2 closure and not a complete O3-type family.

## 0. Imports and notation

As in the imported notes [imported, audited where stated there]. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type (`(2,beta)`-spread near-copy) window `F` has `c(F)=1` and three near-copies differing from `F` only at variant columns `a_1 < a_2 < a_3` with `a_{i+1}-a_i >= beta` (Definition, three-block-o3-506.md).

Fix a DA split `k=b1+b2+b3`, `b_i>=1`, `k <= beta`, and let
`P_d(F) := F|_{[0,b1) U [d-b2,d) U [lambda-b3,lambda)}` for admissible
`d` (`b1+b2 <= d <= lambda-b3`), the doubly-anchored 3-block family
`DA_{k,b1,b2,b3}(F)` (three-block-next-506.md, Definition / Lemma 4).

## 1. End-extremes capture classes

**Definition (end-extremes capture).** [definition] For an O3-type window `F` with variant columns `a_1<a_2<a_3` and a DA split `(b1,b2,b3)` on a `lambda`-window:
- `a_1` is *left-captured* if `a_1 < b1` (it lies in the fixed left end block `[0,b1)`).
- `a_3` is *right-captured* if `a_3 >= lambda-b3` (it lies in the fixed right end block `[lambda-b3,lambda)`).
- `F` is *end-avoiding* if `a_1 >= b1` and `a_3 < lambda-b3`.
- `F` is *both-end-captured* if `a_1 < b1` and `a_3 >= lambda-b3`.
- `F` is *one-end-captured* if exactly one of the two holds.

These classes partition O3-type windows for the fixed split.

## 2. Dichotomy

**Lemma D (DA end-extremes extension / obstruction).** [proved for (a)-(c); numerical for witnesses] Let `F` be an O3-type window with variant columns `a_1<a_2<a_3`, gap parameter `beta`, and let `k=b1+b2+b3 <= beta`.

(a) *End-avoiding obstruction (imported).* If `F` is end-avoiding, then no member of `DA_{k,b1,b2,b3}(F)` is a certificate: every `P_d(F)` has `c(P_d(F)) >= 2 > c(F)`. [imported from three-block-next-506.md Lemma 5 / o3-three-block-affordable-obstruction-506.md Lemma B(3).]

(b) *Both-end-captured DA certificate form.* If `F` is both-end-captured, then:
- the fixed left block covers `a_1` and the fixed right block covers `a_3`;
- the middle block `[d-b2,d)` covers `a_2` for some admissible `d` (in particular `d=a_2+1` is admissible under the stated inequalities);
- for such `d`, `P_d(F)` contains all three variant columns, so `c(P_d(F)) = c(F) = 1` iff no other `lambda`-window anchor of `S` agrees with `F` at `a_1,a_2,a_3` (Lemma 2(1) of three-block-o3-506.md).

Thus the DA family is an affordable `O(L)` candidate family that contains a 3-variant-column certificate for every both-end-captured O3-type window satisfying the same no-other-window-matches-three-columns criterion that already appears in Lemma 2(1).

(c) *One-end-captured sharp obstruction.* If `F` is one-end-captured, then every member of `DA_{k,b1,b2,b3}(F)` has count `>= 2`; in particular DA contains no certificate for this subclass.

*Proof.* (a) is Lemma 5: the two end blocks miss `a_1` and `a_3` by end-avoidance and ordering, and the middle block has length `b2 <= k <= beta <= a_{i+1}-a_i` so it covers at most one of the three variant columns; hence at least one variant column is uncovered and the corresponding near-copy matches `P_d(F)`.

(b) Left/right coverage is the definition. From right capture and spacing, `a_2 <= a_3-beta <= lambda-1-beta <= lambda-b3-1`; moreover `a_2 >= lambda-b3` is impossible because it would force `a_3 >= a_2+beta >= lambda-b3+beta > lambda-1`. From left capture and spacing, `a_2 >= a_1+beta >= beta >= k >= b1+b2`. Hence `a_2 in [b1+b2, lambda-b3-1]`. Set `d := min(lambda-b3, a_2+b2)` (admissible since `d <= lambda-b3` and `d >= min(a_2+1,b1+b2+1) >= b1+b2`). Then `a_2 < d` because both `lambda-b3 >= a_2+1` and `a_2+b2 >= a_2+1`, and `a_2 >= d-b2` because `d-b2 = min(lambda-b3-b2,a_2) <= a_2`. Therefore `a_2 in [d-b2,d)`. The certificate equivalence is exactly Lemma 2(1): `P_d(F)` contains `(a_i,F[a_i])` for `i=1,2,3`, hence near-copies `F^(1),F^(2),F^(3)` do not match it and `c(P_d(F))=c(F)=1` iff no other anchor matches `F` at those three columns.

(c) Assume left-captured and right-end-avoiding: `a_1 < b1` but `a_3 < lambda-b3` (the opposite case is symmetric). The left end block covers `a_1`. The right end block does not cover `a_3`, and by ordering `a_2 < a_3 < lambda-b3` so it covers neither `a_2` nor `a_3`. The left end block does not cover `a_2` because `a_2 >= a_1+beta >= beta >= k >= b1`. Thus the two fixed end blocks together cover exactly `{a_1}` and miss `{a_2,a_3}`. The middle block has length `b2 <= beta <= a_3-a_2`, so it can cover at most one of `a_2,a_3`. Consequently at least one of `a_2,a_3` is uncovered by the whole pattern, and the corresponding near-copy matches `P_d(F)`, giving `c(P_d(F)) >= 2 > c(F)=1`. ∎

**Corollary E (named boundary).** [proved] For a fixed DA split with `k<=beta`, the DA family is a count-1 certificate candidate on an O3-type window exactly in the both-end-captured case, and only under the Lemma 2(1) no-other-window-matches-three-columns condition; it is obstructed (count >=2 for every member) on the end-avoiding and one-end-captured classes. The original O3 witness (`a_1,a_2,a_3=100,450,800`, `lambda=999`, `k_S=39`) is end-avoiding for the standard splits, while a constructed both-end-captured O3-type witness (`5,450,990`) admits a DA certificate member. [numerical witness part]

## 3. Numerical witnesses

[verify_506_o3_da_end_extremes_extension.py](verify_506_o3_da_end_extremes_extension.py) (`python3 -I`) checks:
- the combinatorial dichotomy (a)-(c) exhaustively over admissible middle positions for several splits/column configurations, including the boundary case `left-captured/right-avoiding`;
- a constructed both-end-captured O3-type witness `S` (Random(50661) base, length 7000, `L=1000`, `lambda=999`, `k_S=39`) with variant columns `(5,450,990)`: `S` primitive, `c(F)=1`, the three near-copies differ from `F` only at `5,450,990`, the DA split `(13,13,13)` is both-end-captured, and a DA member whose middle block covers `450` has count 1;
- a constructed one-end-captured variant `(5,450,800)` with the same construction: left-captured/right-avoiding, and every DA member has count >=2 for the split `(13,13,13)`;
- original O3 `(100,450,800)` is end-avoiding for standard splits and has no DA count-1 member but does have the centered 3-block certificate of count 1.

## 4. Scope and non-claims

[proved/judgement] This note does **not** claim M2 closure, does not construct an affordable complete family for all O3-type windows, does not treat the no-other-window-matches-three-columns condition beyond Lemma 2(1), does not handle `L < h < 2L` specially, and does not address non-O3-type `C_506` truths. It only sharpens the DA boundary by end-extremes capture.

## 5. Verifier

`python3 -I docs/research/verify_506_o3_da_end_extremes_extension.py` prints `OK` and exits 0. `--mutate` flips one checked claim per block and exits 1.

Blocks: **[A]** combinatorial dichotomy; **[B]** both-end-captured/one-end-captured constructed witnesses and DA counts; **[C]** original O3 end-avoiding sanity; **[L]** links resolve.

## Ledger

- **Question.** Extend DA/end-extremes or give a sharp obstruction for a named next O3 subclass (after the merged DA/fixed-two-anchor obstruction notes), #506 M2, exactly `epsilon=1/20`.
- **Result.** Lemma D gives the end-extremes capture dichotomy for DA families on O3-type windows (`k<=beta`): (a) end-avoiding => every DA member has count >=2 (imported); (b) both-end-captured => the affordable DA family contains a member covering all three variant columns, and that member is a certificate iff no other window matches those three columns (Lemma 2(1) criterion); (c) one-end-captured => every DA member has count >=2 (sharp obstruction). Corollary E names the boundary. Numerical witnesses confirm the both-end-captured certificate case and the one-end-captured obstruction.
- **Epistemic class.** [proved] Definition, Lemma D(a)-(c), Corollary E logical boundary. [numerical] constructed witnesses and DA count checks. [imported] Lemma C2, Lemma 2(1), Lemma 5 / Lemma B(3), O3 witness context.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, $0<\delta<=1/8$, worst-case $O(nL)$). Witness uses $L=1000$, $h=7000$.
- **Evidence.** `docs/research/o3-da-end-extremes-extension-506.md`; `python3 -I docs/research/verify_506_o3_da_end_extremes_extension.py` (`OK`); `python3 -I docs/research/verify_506_o3_da_end_extremes_extension.py --mutate` (fails); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** DA is not rescued by one-end capture: the non-captured extreme plus one middle block still leave one variant column uncovered. No attempt is made to choose anchors data-dependently.
- **Recommended next packet.** A data-chosen or one-end-slid 3-block rule for the one-end-captured / end-avoiding O3 subclasses: either an affordable $O(L)$ candidate rule with a fixed-family/sample-union proof, or a sharp obstruction showing why fixing one end and sliding two blocks still misses a named O3 subclass.
- **Branch/commit.** `research/506-s51-o3-family4-20261231` (this commit).
