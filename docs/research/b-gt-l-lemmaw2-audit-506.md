# Independent audit of the reflection-identity / order-4 census packet: Theorem R passes, Corollary R1 needs a reversal-invariance hypothesis, the census reproduces exactly, with three text repairs (#506, milestone 2)

Status: **independent audit, PASS with repairs R1-R3; not a new result.**
Session 50, 2026-12-15, branch `research/506-s50-bgtlw4audit-20261215`, based
on `origin/research/506-s50-bgtlw4-20261215` at `1b7cf26c`. The audited packet
is [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md), its finite verifier
[verify_506_b_gt_l_lemmaw2.py](verify_506_b_gt_l_lemmaw2.py) and the O7
progress entry of [m2-gap-map-506.md](m2-gap-map-506.md). I wrote none of it
and did not reuse its code: my independent verifier is
[verify_506_b_gt_l_lemmaw2_audit.py](verify_506_b_gt_l_lemmaw2_audit.py)
(241,765 exact checks, standard library and `fractions.Fraction` only, no
randomness, no floating point in any decision, no shared code).

Scope lock and benchmark: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
and issue #506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)`. No other noise rate is considered. This audit does not
close Lemma W or O7 and proves no general lower bound; nothing here is Lean.

Labels: **PASS**, **PASS with repair**, **FAIL**; repairs are R1-R3.

## 0. Verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem R: `E_w[J,u] = E_{rev w}[J',rev u]` and `counts_J(rev w)[p] = counts_{J'}(w)[rev p]` | **PASS** |
| 2 | Corollary R1: "every reflection-closed shape family is blind on `(w, rev w)` at every order" | **PASS with repair R1** (needs invariance under pattern reversal; counterexample given) |
| 3 | Both accepted order-2/order-3 obstruction pairs are reversal pairs | **PASS** |
| 4 | "so they are not evidence that the order must grow" | **PASS with repair R2** (the full marginal equality is an extra self-symmetry; the inference is a heuristic) |
| 5 | Census: order-`<=4` moment vector injective over simple de Bruijn binary necklaces `h <= 14`, `L <= 8`; 877 words at `(14,8)`; `(8,4)` collision | **PASS** (recomputed over the full range) |
| 6 | Verifier docstring and note §3.1 labels | **PASS with repair R3** (distinct windows is sufficient, not necessary; `[D]` instance is `L = 7`, not `L = 8`) |
| 7 | Definitions match the merged Lemma W setting (circular words, shapes, channel only coordinatewise) | **PASS** |
| 8 | Does a reversal pair threaten the estimator? Is `rev S` a wrong candidate? | **PASS** (yes: reversal is not a symmetry of the problem; see §7) |
| 9 | The note and the gap-map entry claim nothing beyond this | **PASS with R1-R3** |
| 10 | Order-4 profile obstruction in the repeated-window regime (beyond the note's census) | **PASS** (no in-class truth found for `h <= 14`, `L <= 8`; my block `[G]`) |

## 1. What was audited, and how

The packet continues the span-`L` attack on Lemma W of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§8 at exactly
`epsilon = 1/20`, `B > L`, on the fixed-order route: an adaptive-order
statistic of order `>= 4`, or a proof that every fixed order `r` fails (at
least `r = 4`) with explicit blind pairs. It claims four things:

1. Theorem R (the reflection identity, in moment and profile form) and
   Corollary R1 (reflection-closed families are blind on `(w, rev w)` at
   every order).
2. Both previously accepted order-2 and order-3 obstruction pairs of
   [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5.2 are reversal pairs,
   so they are not evidence that the order must grow.
3. Verified finite: the order-`<=4` moment vector is injective over simple
   de Bruijn binary necklaces for `h <= 14`, `L <= 8`, and is non-injective
   without the distinct-window restriction already at `h = 8`, `L = 4`.
4. Nothing beyond that: no proof that order 4 suffices or fails in
   general, no lower bound; the gap-map entry says so.

I re-derived every claim from the definitions with my own code
([verify_506_b_gt_l_lemmaw2_audit.py](verify_506_b_gt_l_lemmaw2_audit.py),
blocks `[A]`-`[G]`), checked the analytical steps by hand, and read the
merged notes at their statements. I ran the branch's verifier only to
confirm its reported count: it prints `ALL CHECKS PASSED: 544211` in about
six seconds, as the note says.

## 2. Item 1 - Theorem R: PASS

Notation: for a circular word `w` of length `h`, a shape `J` (a set of
offsets) and a character `u = (u_x)_{x in J}` over `Z_2^k` (letters are
elements of `Z_2^k`, `q = 2^k`),

```
E_w[J,u] = sum_t prod_{x in J} chi_{u_x}(w_{t+x}),
chi_u(a) = (-1)^{popcount(u AND a)},
counts_J(w)[p] = #{t : (w_{t+x})_{x in J} = p},   J' = {max J - j : j in J}.
```

**The moment identity holds.** `rev(w)_i = w_{h-1-i}`, so, substituting
`s = h-1-t` and then `x' = max J - x`, `s' = s - max J`,

```
E_{rev w}[J,u] = sum_t prod_x chi_{u_x}(w_{h-1-t-x})
               = sum_s prod_x chi_{u_x}(w_{s-x})
               = sum_{s'} prod_{x'} chi_{u_{max J - x'}}(w_{s'+x'}).
```

As `x'` runs through `J'` in increasing order, `max J - x'` runs through `J`
in decreasing order, so the character attached to `J'` is exactly
`rev(u)`; this is `E_w[J', rev u]`. The proof uses only that `chi_u` is a
function of the letter, so it holds for every `q` and every character
system.

**The profile identity holds.** Counting the same substitution pattern by
pattern, a window of `rev w` at offsets `J` is the reverse (in the `x'`
order) of a window of `w` at offsets `J'`:

```
counts_J(rev w)[p] = #{s' : (w_{s'+x'})_{x' in J'} = rev(p)} = counts_{J'}(w)[rev p].
```

The empty shape is the identity on both sides (`J = J' = ()`).

**Independent verification** (`[A]`): for every word of length `h <= 9` over
`{A,C}` with every `L <= 4` and `h <= 4` over `{A,C,G,T}` with every
`L <= 3`, every shape `J subset [0,L-1]` (all sizes, including shapes not
containing `0`) and every character `u` (`q-1` choices per coordinate), both
forms are checked for both the 2-letter and the 4-letter alphabet. The
identity is not vacuous: at `w = AACACC`, `J = (0,1,3)`, `u = (1,1,1)`,
`E_w[J,u] = 4` while `E_w[J',rev u] = -4`; the identity relates these two
different quantities. I found no error in Theorem R.

## 3. Item 2 - Corollary R1: PASS with repair R1

As stated, "if a check uses only moments (or profiles) at a family `F`
closed under `J -> J'`, then its acceptance event ... is the same under `w`
and under `rev(w)`", the corollary is **false**, because it quantifies over
arbitrary checks. Theorem R relates the profile at `J` under `rev w` to the
profile at `J'` under `w` **with every pattern reversed**; a check that is
not invariant under pattern reversal sees the difference.

**Counterexample (verified finite, block `[F]`).** Take `w = AACACC`,
`L = 4`, `F = {[0,3]}` - a single symmetric shape, `J = J'`, so `F` is
reflection-closed. The check "accept `g` iff the clean `[0,3]`-profile equals
the candidate's predicted `[0,3]`-profile" uses only the profile at `F`. Its
acceptance event as a function of the read marginal is
`{marginal = D_4(w)}` for candidate `w` and `{marginal = D_4(rev w)}` for
candidate `rev w`; and `D_4(AACACC) != D_4(CCACAA)` (the two multisets
differ), so the events differ. Under truth `w` this check is complete for
candidate `w` and rejects `rev w`: it is not blind on the pair. The same example is why
the note's own §2.1 says "any statistic that aggregates patterns through a
reversal-invariant function": the qualifier is needed and §0 dropped it.

**Repaired statement (proved; the repair is in the note and the gap map).**
*If `F` is closed under `J -> J'` and the check's statistic is invariant
under the induced map `(J,u) -> (J', rev u)` (resp. `(J,p) -> (J', rev p)`)
- e.g. any symmetric aggregate over the family - then the acceptance event
is the same under `w` and `rev w`, at every order and sample size.* Proof:
by Theorem R the family of marginals of `rev w` at `F` is the image of that
of `w` under the map (for `F` closed), so an invariant statistic has the
same value on every read tuple; and `K` is applied coordinatewise, so equal
clean marginals give equal noisy marginals (for the involution version, `K`
is symmetric, so reversal commutes with `K^{tensor |J|}`; `[E]` verifies
`K(a,b) = K(b,a)` and `M K = I`). This is exactly the shape of Lemma Rev of
[psound-lag-506.md](psound-lag-506.md) §5.1, already accepted: lag-`k` pair
marginals of `rev W` are the transpose of those of `W`, so they agree iff
the matrices are symmetric. Corollary R1 without the invariance is a
strictly stronger and false claim.

The last sentence of the corollary, "for every `r` there is a pair
`(w, rev(w))` matching at all reflected shape pairs up to order `r`", is
true (Theorem R, for every `w`), but it is weaker than what the fixed-order
conjecture needs: matching at *all* shapes. The note's §2.1 consequence 1
already states only the symmetric-`J` reversal-invariant case, so the repair
is consistent with the note's intent.

## 4. Item 3 - the accepted pairs are reversal pairs: PASS (R2)

Block `[B]` recomputes, for both pairs of
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) §5.2:

* `g in rot(rev S)` (for `S = AACACC`, `g = AACCAC`; for
  `S = AAACAACCCACC`, `g = AAACCACCCAAC`), and `S` is chiral
  (`S not in rot(rev S)`) - so `rev S` is a *different* rotation class;
* both words primitive, and the own-length `L` fibre of `S` at each quoted
  `L` is exactly its rotations (exhaustive Parikh enumeration, `[B]`);
* all order-`<=r` profiles agree at `L = 4,5` (`r = 2`) and `L = 6,7`
  (`r = 3`), and the first difference is at order `r+1` at
  `J = (0,1,3)` resp. `J = (0,1,2,4)`, matching the note.

The merged note states `g` is a rotation of `reverse(S)` explicitly only for
the `r = 2` pair; for the `r = 3` pair this is verified here and is
consistent with its displayed data (`J = (0,1,2,4)`, `(C,C,A,C)` cell
`1/12` vs `1/6`).

**R2 (the inference is a heuristic).** The full marginal agreement of these
pairs is equivalent to the self-symmetry
`counts_J(S)[p] = counts_{J'}(S)[rev p]` for all `J` of size `<= r`
(equivalently, symmetric lag matrices - Lemma Rev). Theorem R explains the
involution in that condition but not the self-symmetry; the note's
"structural reason" and "not evidence that the order must grow" are
therefore only half explained. The pairs remain genuine obstructions at
orders 2 and 3 (`[B]`), and they neither support nor refute the
order-must-grow conjecture; the repaired text says exactly that.

## 5. Item 4 - the census: PASS

My own moment-vector implementation (block `[C]`), over the **full** range
`h = 4..14`, `L = 4..min(h,8)` (not only `h <= 12` plus samples):

* for every `(h,L)`: over all primitive binary necklaces with pairwise
  distinct `(L-1)`-windows, every order-`<=4` moment class is a single
  necklace - no collision;
* the largest distinct-window instance is `(h,L) = (14,8)`: 1161 primitive
  necklaces, 877 with distinct windows, all in distinct moment classes -
  matching the note's count;
* the first collision without the restriction is at `(h,L) = (8,4)`, with
  the two quoted pairs `AAACAACC/AAACCAAC` and `AACCACCC/AACCCACC`: all four
  are primitive necklace representatives with repeated 3-windows, and each
  pair has equal moment vector - matching the note.

The scope is exactly as the note states: binary words, `L <= 8`, and only
the simple de Bruijn regime (distinct `(L-1)`-windows is a *sufficient*
condition for a singleton fibre, so the census is a subset of `C_506(L)`).
Moments are a necessary condition for profile blindness, so injectivity does
rule out order-4-blind pairs there - the note's wording is correct.

**Beyond the census (my block `[G]`).** Over *all* primitive binary
necklaces (repeated windows allowed), `h = 6..14`, `L = 5..min(h,8)`, I
grouped by the full order-`<=4` profile signature: 544 collision groups
exist (e.g. two at `h = 14, L = 8`), but none contains a word with a
singleton own-length fibre: every group's members share one `L`-spectrum, so
their fibre has at least two classes. Hence no order-4-blind pair with an
in-class truth exists in this range either - the note's "no order-4 blind
pair is found at these sizes" survives outside its census, at the same
scope. At `L = 4` there can be none by definition: order 4 includes the full
window, so order-4 blindness forces the same fibre, and two classes in it
are both outside `C_506`. This is still a finite computation, not a proof
for all `h, L`.

## 6. Item 5 - definitions against the merged Lemma W setting: PASS

* **Circular words and shapes.** The note's `w` is circular of length `h`,
  `counts_J` sums over all `t in Z_h`, and `J` is a set of offsets in
  `[0,L-1]` - exactly the coordinate sets of a length-`L` read in Lemma W.
  Translation invariance of both `E_w` and the profile makes the
  normalisation `0 in J` (used in the census) complete: profiles at `J` and
  at `J - min J` agree as multisets after the same pattern shift.
* **Characters.** For `q = 2` the only nonzero character is `u = 1`, so
  `u = (1,...,1)` is the complete character system - correct for the binary
  census. For `q = 4` the note checks all `u`, and Theorem R holds for all.
* **Channel.** The read law is
  `q_W(y) = (1/h) sum_r prod_i K(W_{r+i}, y_i)` with `K` applied coordinatewise
  (`K(a,a) = 19/20`, `K(a,b) = 1/60`). Equal clean marginals at `J` give
  equal noisy marginals (`K^{tensor |J|}` is one function), and `K` is
  symmetric, so reversal commutes with the noisy marginal - the note's "the
  read law is used only through coordinatewise monotonicity" is accurate,
  with symmetry added for the involution form (verified in `[E]`).
* **Read law vs. spectrum.** `q_W` determines the own-length `L` spectrum:
  `q_W` is `(1/h) sum_r tensor_i K(window_{r,i}, .)`, and `{tensor_i K(a_i, .)}`
  is a basis since `K` is invertible (`M K = I`). Block `[E]` recovers
  `D_4(AACACC)/h` exactly from `q` by applying the inverse channel to all
  `4^4` reads, confirming this in an instance.
* **`C_506`.** Singleton own-length `L`-spectrum fibre truths; the census
  covers the simple de Bruijn subset only, as the note says.

Minor observation (no repair needed): the note's `q = 2` is a sub-alphabet of
the actual 4-letter DNA model. Equality of clean marginals is independent of
the alphabet, so the blindness statements are unaffected; the read-law
statements are checked at `q = 4` in `[E]`.

## 7. Item 8 - what Corollary R1 means for Lemma W at `B > L`

The packet asks whether `rev S` is distinguishable from `S` by the read law
at all, or whether reversal is a true symmetry of the problem (in which case
the pairs would not be wrong candidates). **Reversal is not a symmetry of
the problem**, and the pairs are genuine wrong candidates:

* The truth is a rotation class `[S]`, not a reversal class. For chiral `S`,
  `rev S` is a different class (verified for both pairs, `[B]`), and `rev`
  preserves `C_506` membership (`rev` maps the `L`-fibre of `W`
  bijectively onto that of `rev W` - Lemma Rev's companion statement in
  psound-lag §5.1, also verified here as singleton fibres).
* The read laws differ. Exactly, `q_{rev W}(y) = q_W(rev y)` (since `K` is
  symmetric; verified for all `4^4` reads at `L = 4` for `AACACC`, `[E]`).
  For the accepted pairs `S` and `rev S` lie in distinct singleton fibres,
  so `D_L(S) != D_L(rev S)` and hence `q_S != q_{rev S}`: at `L = 4` the two
  laws differ on 40 of the 256 reads. (For an achiral word such as `AACC`
  the laws agree - `rev` is then a rotation - but the accepted pairs are
  chiral.)
* So a reversal pair **does** threaten the estimator: a check whose
  statistic is invariant under the pattern-reversal involution (the repaired
  Corollary R1; read reversal induces it) cannot reject `rev S` while
  accepting `S`, at any `n`. It does not threaten every check: block `[F]`
  exhibits a full-window profile check that separates the pair.
* At `B > L` in Lemma W: `m = h`, both words in `C_506` when `S` is, and
  both headers pass at the promise (`h <= B <= U`). The pair is therefore
  admissible for Lemma W, and the reversal mechanism is a real restriction
  on the family of checks that can prove it - not an artefact of comparing
  the same candidate with itself.

## 8. Item 9 - overclaim check of the note and the gap-map entry

Every claim of the note was read against my recomputation. Correct as
stated: Theorem R; the `(8,4)` and `(14,8)` census figures; the `544,211`
verifier count; the `[D]` fibre instance in §3.3 (`CAACAAACAAAA`, `L = 7`,
two classes); "no order-4 blind pair found at these sizes"; the evidence
labels for the NumPy runs and the quaternary screen; "Lemma W and O7 stay
OPEN". Overclaims found and repaired: Corollary R1 (R1), the "not evidence"
inference (R2), and two verifier docstring labels plus one §3.1 phrase
(R3). The gap-map entry repeats the same two statements and receives R1/R2.
No claim of a general lower bound, of order-4 sufficiency or failure, or of
milestone completion was found - the note's Status, §4 and ledger keep the
fixed-order-4 question explicitly open.

## 9. Repairs applied

* **R1** (§0 Corollary R1; gap-map O7 entry): the invariance hypothesis
  under `(J,u) -> (J',rev u)` / `(J,p) -> (J',rev p)` is added, with the
  full-window counterexample and the remark that reflected-shape matching is
  weaker than all-shape matching.
* **R2** (§0; gap-map O7 entry): the "not evidence that the order must grow"
  inference is restated: the pairs are reversal pairs whose full marginal
  agreement is an extra self-symmetry; whether it recurs is a heuristic, and
  the pairs neither support nor refute the order-must-grow conjecture.
* **R3** (§3.1; verifier docstring): "necessary condition for a singleton
  fibre" becomes "sufficient ... not necessary, e.g. `AAC` at `L = 2`"; the
  `[D]` docstring instance becomes `h = 12, L = 7` for `CAACAAACAAAA` (the
  code's instance; it said `L = 8` and a different word); "assert every group
  is a single necklace" is qualified to distinct-window groups.

No repair changes a mathematical verdict, and none touches the census data.

## 10. What remains

Lemma W and O7 stay **OPEN**, as the note says. The audited content adds:
the reflection identity and its correct (invariance-qualified) blindness
corollary; the fact that the known order-2/3 blind pairs are reversal-type
and why that is a limitation of reversal-invariant checks rather than a
symmetry of the problem; and an exact order-4 census with no collision on
the simple de Bruijn regime, plus (this audit) no in-class truth among
repeated-window order-4 profile collisions for `h <= 14`, `L <= 8`. The
fixed-order-`r = 4` question stays open in both directions.

## 11. Ledger

**Question.** Independently audit the #506 milestone-2 partial result in
[b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) - Theorem R (reflection
identity), Corollary R1 (reflection-closed families with reversal-invariant
statistics are blind), the
reversal-pair reading of the accepted order-2/3 obstruction pairs, and the
exact order-`<=4` moment census (`h <= 14`, `L <= 8`, `877` words at
`(14,8)`, `(8,4)` collision) - before merging it into `optimal-noisy`, and
decide whether a reversal pair is a genuine wrong-candidate pair.

**Result.** PASS with repairs R1-R3. Theorem R is correct (reproved; both
forms checked over all words for `q = 2, h <= 9, L <= 4` and
`q = 4, h <= 4, L <= 3`). Corollary R1 as stated is false for checks without
reversal invariance (full-window counterexample `AACACC`, `L = 4`); repaired
to the invariant form (which is psound-lag's Lemma Rev shape). Both accepted
pairs are reversal pairs (`g in rot(rev S)`), chiral, in singleton fibres,
blind to order `r = 2` resp. `3` and first differing at order `r+1` at the
stated `J`; their full agreement is an extra self-symmetry, so the "not
evidence" inference is labelled heuristic. The census reproduces exactly
over the full range with my own implementation: no collision over simple de
Bruijn words, 1161/877 at `(14,8)`, first unfiltered collision `(8,4)` with
the quoted pairs. Reversal is not a symmetry: `q_{rev W}(y) = q_W(rev y)`,
`q` determines `D_L`, and the pair's spectra differ, so `rev S` is a genuine
wrong candidate and threatens reversal-invariant checks only. Lemma W and
O7 remain OPEN; order 4 is neither proved nor refuted.

**Epistemic class.** Independent audit of a research note: exact finite
computation (my verifier) plus hand-checked analytical steps; no new
theorem beyond the repaired corollary's correct form, no Lean, no general
lower bound, no milestone completion. The audited note's claims remain
`not independently audited` in the gap map until this audit is merged and
accepted.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start reads; `C_506`, `N*`
and Definition P/V of composition3; the merged notes at their statements
(b-gt-l-lemmaw, psound-lag Lemma Rev).

**Evidence.** [verify_506_b_gt_l_lemmaw2_audit.py](verify_506_b_gt_l_lemmaw2_audit.py)
(241,765 exact checks, blocks `[A]`-`[G]`, no shared code with the branch
verifier); the branch verifier run once to confirm its reported `544,211`;
the audited note, its verifier and the O7 gap-map entry read in full.

**Failed approaches.** My first attempts to break Corollary R1 with small
symmetric shapes failed because those profiles happened to be
reversal-invariant (`AACACC` at `J = (0,1)`, `(0,2)`); the full window is the
first separating symmetric shape. A search for an in-class truth among
order-4 profile collisions in the repeated-window regime (`h <= 14`,
`L <= 8`) found none - which is consistent with, not a proof of, order-4
determination.

**Recommended next packet.** As in the audited note: attack Lemma W outside
the obstructed families - an adaptive-order `O(nL)` statistic at order
`>= 4` with uniform `C N*` noncentrality, an exact `O(nL)` word-RAM algorithm
for a global LLR-type statistic, or a span-`L` functional with per-read
variance `o(V^L)`. Separately, extend the repeated-window order-4 search
beyond `h <= 14`, `L <= 8` (where it becomes a real search for an in-class
order-4 obstruction), or prove order-4 determination on a regime.

**Branch and commit.** `research/506-s50-bgtlw4audit-20261215`, based on
`origin/research/506-s50-bgtlw4-20261215` at `1b7cf26c`; this note, the
checker and repairs R1-R3 are committed on it (signed; see branch history).
Not merged into `optimal-noisy` or `main` by this packet.
