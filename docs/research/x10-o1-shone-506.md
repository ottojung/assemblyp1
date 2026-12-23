# Shared-one long-petal regime: the count-one repetition obstruction and certified witness boundary (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **research note; small new obstruction/provenance reduction proved here modulo the audited imports named below; exact finite checks; no Lean; no manuscript change; not independently audited.** Session 51, 2026-12-23, branch `research/506-s50-o1shone-20261223`, based on `origin/optimal-noisy` at `0facd596`. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate. Milestone 2 is **not** claimed, no general lower bound is proved, and leaf O1 stays **OPEN** on `Res400`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Inputs consulted on `origin/optimal-noisy`: the O1 and E10 entries of
[m2-gap-map-506.md](m2-gap-map-506.md) (including sharelen audit status);
[x10-o1-sharelen-506.md](x10-o1-sharelen-506.md) with
[x10-o1-sharelen-506-review.md](x10-o1-sharelen-506-review.md) (R-O1SLN-1);
[x10-o1-share-506.md](x10-o1-share-506.md) with
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1..8);
[x10-o1-lens-506.md](x10-o1-lens-506.md) with
[x10-o1-lens-506-review.md](x10-o1-lens-506-review.md) (R-O1L-1..7);
[x10-o1-rig-506.md](x10-o1-rig-506.md) with
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1..6);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3);
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) with
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (R-F1..2);
[x10-o1-r04-506.md](x10-o1-r04-506.md) with
[x10-o1-r04-506-review.md](x10-o1-r04-506-review.md) (R-O1R4-1..4);
[x10-o1-l5-506.md](x10-o1-l5-506.md) with
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1..4);
[x7-o1-r0-506.md](x7-o1-r0-506.md) with
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (R-r0-1..6); and
[x7-o1-tb-506.md](x7-o1-tb-506.md) with
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1..7).
Only repaired forms are used. In particular `r0 <= L-1` is not used as a
general theorem (R-O1P-1) and `TB = PB1 \ A3*` is kept.

Companion finite check:
[`verify_506_x10_o1_shone.py`](verify_506_x10_o1_shone.py) (standard
library only; exact integers/tuples only; no floating point in any
decision; pinned check total asserted at the end; every failing block is
fatal; block `[D]` runs semantic mutations). It checks the small arithmetic
and obstruction examples of this note and the cited complete small-universe
boundary numbers that it can reproduce exactly; it does not check the
analytical imports or the larger cited searches.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **computed exact** (exact bounded computation,
complete only where stated), **open**, **conjecture** (labelled).

## 0. Verdicts

*Repair note (2026-12-23, audit R-O1SHO-1..3):* row 1 was narrowed to
match the R-O1SLN-1 benchmark-membership caveat (the sharelen reduction
characterizes the named subpart; (1)-(5) do not by themselves assert full
`C_506/PB1/R3` membership). The Sec. 2.1 `d=gcd(p,q)>1` remark was clarified
(for simple cycles, equal degree-1 marginals already force non-constant and
hence `d>1`). Lemma 2.3 prose was clarified (no mathematical change). The
companion verifier's pinned total/comment was corrected (actual count 590
including the final self-check) and its D6-D8 block was made non-silent
(R-O1SHO-3).

| # | Item | Verdict |
|---|---|---|
| 1 | Target object is the shared-one equal-`(2,3)` simple pair with `p,q>=L`, `min(m,m2)=1`, edge-disjoint, singleton fibre, characterizing the edge-disjoint singleton-fibre two-petal TB/PB1 subpart in the sense of sharelen Thm. 2.3 (R-O1SLN-1; benchmark-membership conditions remain separate) | **IMPORTED AUDITED** (sharelen Thm. 2.3, R-O1SLN-1) |
| 2 | Count-one transfer obstruction: for an equal-`(2,3)` pair, a degree-2/3 pattern count `1` on the `C` side forces `p|q`; on the `Y` side forces `q|p` | **IMPORTED AUDITED / RE-STATED HERE** (lens Lemma 3.3, R-O1L-3) |
| 3 | Repeated-triple obstruction in the non-divisible case: if `p` does not divide `q` and `q` does not divide `p`, then every positive degree-2/3 pattern count is `>=2` on both sides; in particular every degree-3 pattern realized at the shared vertex position is realized at some other position in each cycle | **PROVED HERE** as an explicit specialization of (2) (Corollary 2.2) |
| 4 | Divisible unequal-length branch is still constrained: `p|q`, `p!=q` implies every `Y`-count is a multiple of `q/p>=2` in integer units but `C` may have non-divisible counts; no exclusion proved | **PROVED HERE** as a case split (Lemma 2.3) |
| 5 | Shared-one exclusion at `p,q>=L` for the target configuration | **OPEN** (no proof, no in-class witness) |
| 6 | Explicit in-class witness/counterexample | **NOT FOUND** in audited/recorded ranges (Sec. 3); no new witness |
| 7 | `O1` / Milestone 2 / Lean / manuscript | **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** |

The honest summary: I did not prove shared-one exclusion at `p,q>=L` and I
did not find an in-class witness. The smallest decisive step I can certify is
the explicit repetition/divisibility obstruction for the target long-petal
configuration: any counterexample must place the shared vertex's local
degree-3 patterns in a way that is globally repeated on both cycles (when
lengths are non-divisible) or globally scaled (when one length divides the
other), and this is incompatible with every audited complete search to date.
This sharpens the witness boundary but does not close O1.

## 1. Setting and imports

### 1.1 Target object

Fix `epsilon = 1/20` and the scope-lock benchmark (Sec. 0). Let `C,Y` be
distinct simple cycles of the de Bruijn/spectrum graph at window length `L`,
with lengths `p=|C|`, `q=|Y|`. The target configuration (the one isolated by
sharelen Thm. 2.3 for the edge-disjoint singleton-fibre two-petal TB/PB1
subpart) is:

* (T1) `C,Y` are edge-disjoint and share exactly one vertex `v` (an
  `(L-1)`-mer);
* (T2) `p>=L`, `q>=L`;
* (T3) equal normalized degree-2 and degree-3 marginals:
  `T_A(Y) = (q/p) T_A(C)` for every offset set `A` with `|A| in {2,3}`;
* (T4) `min(m,m2)=1` in the two-petal form `c = m 1_C + m2 1_Y`, and
  `F(c)=1` (singleton fibre) for the relevant truth.

Conditions (T1),(T3),(T4) and `gcd(p,q)>1` are the share-note/lens-note
shared-one equal-`(2,3)` configuration; (T2) is forced in the PB1 two-petal
setting by sharelen Lemma 2.2. The shared-one exclusion question is whether
any pair satisfying (T1)-(T3) (and the ambient simple-cycle/primitivity
conditions) exists.

### 1.2 Imports (audited scope)

| Import | Statement used | Source |
|---|---|---|
| Forced long petals / exact reduction | edge-disjoint singleton-fibre two-petal TB part is exactly (T1)-(T4) with the remaining benchmark-membership caveat | [x10-o1-sharelen-506.md](x10-o1-sharelen-506.md) Thm. 2.3, Cor. 2.4 (R-O1SLN-1) |
| Count-one transfer | `p'|T_A(C)(phi)`, `q'|T_A(Y)(phi)` for `d=gcd(p,q)`, `p=d p'`, `q=d q'`; count 1 forces divisibility of lengths | [x10-o1-lens-506.md](x10-o1-lens-506.md) Lemma 3.3 (R-O1L-3) |
| No positive count 1 in non-divisible case | if `p` not dividing `q` and `q` not dividing `p`, every positive degree-2/3 count is >=2 | [x10-o1-lens-506.md](x10-o1-lens-506.md) Cor. 3.4 (R-O1L-3) |
| Fine-Wilf shared-one constraint | shared-one simple pair has `p+q-gcd(p,q) >= L` | [x10-o1-lens-506.md](x10-o1-lens-506.md) Lemma 3.1 (R-O1L-1..2) |
| Support containment / balance algebra | `T_A(Y)=(q/p)T_A(C)`; positive on Y implies positive on C at balanced degrees | [x10-o1-share-506.md](x10-o1-share-506.md) Cor. 3.2 (R-S1..8); [x7-o1-r0-506.md](x7-o1-r0-506.md) Lemma 3.1 (R-r0-1..6) |
| Necklace/fibre bound | edge-disjoint sharing one vertex => `F(m 1_C+m2 1_Y) >= N(m,m2)`; singleton fibre forces `min(m,m2)=1` | [x10-o1-share-506.md](x10-o1-share-506.md) Lemma 4.1 (R-S1) |
| Equal-length prime+window exclusion | prime `p`, equal degree-2,3 marginals, same length, `L>=2p/3+1` => rotation | [x10-o1-r04-506.md](x10-o1-r04-506.md) Thm. 2.1, Cor. 2.2-2.3 (R-O1R4-1..4) |
| Complete small-universe boundaries | `B(2,5)` (`L=6`): 29384 equal-(2,3) pairs, 0 shared-one; `B(2,6)` (`L=7`, lengths <=38): 1,535,363 equal-(2,3) pairs, 0 shared-one, 0 mixed-length groups | [x10-o1-share-506-review.md](x10-o1-share-506-review.md) Sec. 4; [x10-o1-rig2-506.md](x10-o1-rig2-506.md) Sec. 2.5/3.4 (R-O1R2-1..3) |

## 2. The repetition/divisibility obstruction

### 2.1 Setup

Assume (T1)-(T3). Write `d=gcd(p,q)`, `p=d p'`, `q=d q'`, `gcd(p',q')=1`.
Since `C,Y` are simple cycles on an alphabet of size >=2 and lengths >=2,
`p,q>=2`. If `d=gcd(p,q)=1`, equal normalized degree-1 marginals would force
`p | T_0(C)(a)` for every letter `a` and hence a constant word, which is
impossible for a simple cycle of length `>=2`; thus `d>1` is automatic for
this simple-cycle setting (also recorded in sharelen Cor. 2.4 and
share Conj. 5.1). The obstruction below is stated without assuming `d>1`
except where named.

Let `v` be the unique shared vertex. Fix an index in each cycle at which the
`(L-1)`-mer is `v`: `C_0...C_{L-2}=v`, `Y_0...Y_{L-2}=v` (positions mod
`p,q`).

### 2.2 Count-one repetition (proved here as a specialization)

**Lemma 2.1 (count-one transfer, imported).** For every offset set `A` with
`|A| in {2,3}` and every pattern `phi`, `p' | T_A(C)(phi)` and
`q' | T_A(Y)(phi)`. Consequently `T_A(C)(phi)=1` implies `p'=1` (`p|q`), and
`T_A(Y)(phi)=1` implies `q'=1` (`q|p`).

*Proof.* Imported from lens Lemma 3.3 (R-O1L-3): `p' T_A(Y)(phi)=q' T_A(C)(phi)`
and `gcd(p',q')=1`. `[]`

**Corollary 2.2 (repeated-triple obstruction; proved here).** Assume (T1)-(T3).
For every offset triple `A={a,b,c}` with `0<=a<b<c<=L-1` let
`phi_v(A) := (v_a,v_b,v_c)` be the pattern of the shared vertex at `A`.
Then:

1. `T_A(C)(phi_v(A)) >= 1` and `T_A(Y)(phi_v(A)) >= 1`.
2. If `p` does not divide `q`, then `T_A(C)(phi_v(A)) >= 2`.
3. If `q` does not divide `p`, then `T_A(Y)(phi_v(A)) >= 2`.
4. Therefore, in the non-divisible case (`p'!=1` and `q'!=1`) the shared
   vertex's degree-3 pattern at every triple is realized at some position of
   `C` other than the shared-vertex position, and likewise for `Y`.

*Proof.* (1) is witnessed by the shared-vertex position `x=0` in each cycle.
(2): by Lemma 2.1, `p' | T_A(C)(phi_v(A))`; if `p` does not divide `q` then
`p'>=2`, and the positive count is a positive multiple of `p'`, hence >=2.
(3) is symmetric. (4) combines (1)-(3): count >=2 means at least one
occurrence other than `x=0`. `[]`

This is not a contradiction; it is a necessary condition. It says a
non-divisible shared-one counterexample cannot "hide" the shared vertex at
any degree-3 triple: every triple seen at the shared vertex must recur
elsewhere in each cycle.

### 2.3 Divisible unequal-length branch

**Lemma 2.3 (divisible case split; proved here).** Assume (T1)-(T3) and
`p!=q`.

1. If `q = k p` with integer `k>=2` (`p|q`, `p'=1`), then
   `T_A(Y)=k T_A(C)` for every `|A| in {2,3}`. Here `q'=k>=2`, so
   Lemma 2.1 gives `q' | T_A(Y)(phi)` for every positive `Y` count; in
   particular $T_A(Y)(\phi_v(A))>=2$ for all triples. The `C` side has
   $p'=1$, so count 1 on $C$ is not excluded by Lemma 2.1.
2. Symmetrically if `p = k q`, $k>=2$, then $T_A(C)=k T_A(Y)$ and
   $T_A(C)(phi_v(A))>=2$ for all triples.
3. If neither divides the other ($p'>=2,q'>=2$), Corollary 2.2(4) gives
   repetition on both sides.

In every unequal-length case, at least one side has the repeated-triple
property for every shared-vertex triple; in the non-divisible case both
sides do.

*Proof.* (1) is the $p'=1$ specialization: $q'=k>=2$, so Lemma 2.1 gives
$q'|T_A(Y)(phi)$, hence count >=2 for every positive $Y$ count, including
$\phi_v(A)$. (2) symmetric. (3) is Corollary 2.2. `[]`

### 2.4 Why this does not close the exclusion

The obstruction is necessary, not sufficient. It does not force a
contradiction because a simple cycle can repeat a given triple pattern at a
different position while keeping all $(L-1)$-mers distinct. The degree-3
equality is a global marginal condition; the shared-one condition is a local
vertex condition. The missing step is a global argument connecting
"every shared-vertex triple recurs elsewhere" with "the whole normalized
degree-2/3 marginals are equal and the cycles share no other vertex" --
which is exactly the open shared-one exclusion.

The equal-length case $p=q$ is not handled by the count-one obstruction
(both $p'=q'=1$). It is separately open in general and excluded in the
prime+window subcase by r04 (imported audited), as recorded in sharelen
Prop. 2.5.

## 3. Witness boundary (computed / recorded exact)

No in-class witness was found. I did not run a new large search; I record
the audited boundaries and reproduce the small complete universes that are
cheap to certify.

| Range | Status | equal-(2,3) pairs | shared-one | source |
|---|---|---:|---:|---|
| $L=3,4$, all simple pairs | proved empty | -- | 0 | l5 Thm. 2.1 (R-L5-1..4) |
| complete $B(2,4)$, $L=5$ | complete exact | 12 | 0 | rig Prop. 2.6 (R-O1R-4); reproduced by verifier block [A] |
| complete $B(2,5)$, $L=6$ | complete exact | 29384 | 0 | share review Sec. 4 (R-S1..8) |
| primitive binary necklaces, $L=5$, lengths <=16 | computed exact | 4032 | 0 | lens Sec. 3.5 (R-O1L-6) |
| $B(2,6)$, $L=7$, lengths <=38 | computed exact | 1,535,363 | 0 | rig2 Sec. 2.5/3.4 (R-O1R2-1..3) |

The verifier also checks the lens degree-2-only shared-one example
(`0001011`/`0001101`, $L=6$): one shared vertex, equal degree-2 marginals,
unequal degree-3 marginals. This certifies that the obstruction is genuinely
degree-3 (degree 2 alone does not exclude shared-one), matching the note's
target.

## 4. Consequence for O1

This note does **not** close O1 and does **not** add a selector branch.
It gives the sharpest obstruction I can certify for the requested long-petal
shared-one target:

- a counterexample in the non-divisible unequal-length case would have to
  realize every shared-vertex degree-3 pattern at least twice on both cycles
  (Cor. 2.2/Lemma 2.3);
- a counterexample in the divisible unequal-length case would have to realize
  every shared-vertex degree-3 pattern at least twice on the multiple-length
  side and satisfy global $k$-scaled degree-2/3 marginals;
- the equal-length case is the separate prime+window/composite boundary of
  sharelen Prop. 2.5;
- no witness exists in any audited complete/recorded range.

The recommended next decisive step remains a genuine degree-3 shared-one
exclusion argument (or an explicit witness), but now with this explicit
necessary condition: rule out a shared-one equal-(2,3) simple pair in which
the unique common $(L-1)$-mer is degree-3-repeated on both cycles. Any proof
must use simplicity/edge-disjointness together with the degree-3 equalities,
not degree 2 alone.

## 5. Ledger

| Field | Value |
|---|---|
| Question | Prove shared-one exclusion at $p,q>=L$ for the relevant edge-disjoint singleton-fibre two-petal TB configuration (shared-one equal-(2,3) simple pair, $p,q>=L$, $\min(m,m2)=1$), or give an explicit in-class witness/counterexample, or give the sharpest certified obstruction. |
| Result | No proof and no witness. Proved the explicit repeated-triple/divisibility obstruction for the target: in every unequal-length case at least one side has $T_A(C/Y)(\phi_v(A))>=2$ for every shared-vertex triple, and in the non-divisible case both sides do; equal-length case remains the separate r04/sharelen boundary. Certified the obstruction against the reproduced complete $B(2,4)$ boundary and recorded audited ranges; no shared-one equal-(2,3) witness found. |
| Epistemic class | Proved-here obstruction/reduction modulo audited imports; computed-exact small boundary checks; cited audited search records; no exclusion proof; no witness. |
| Assumptions | Scope lock #506 milestone 2, $\epsilon=1/20$ only; imported audited results at their stated scopes (R-O1SLN-1, R-S1..8, R-O1L-1..7, R-O1R-1..6, R-O1R2-1..3, R-F1..2, R-O1R4-1..4, R-L5-1..4, R-r0-1..6, R-TB1..7); no $r0<=L-1$ as a general theorem. |
| Evidence | `docs/research/x10-o1-shone-506.md`; `python3 docs/research/verify_506_x10_o1_shone.py` (pinned checks; block [D] semantic mutations); cited audited complete/census records in Sec. 3. |
| Failed approaches / non-results | Did not obtain a degree-3 shared-one exclusion proof. Did not find an in-class witness. Did not attempt to claim O1 closed or upgrade any gap-map label. |
| Recommended next packet | A genuine degree-3 shared-one exclusion argument using simplicity/edge-disjointness and the repeated-triple necessary condition (or an explicit in-class witness). Keep $p,q>=L$, $\epsilon=1/20$, no $r0<=L-1$. |
| Branch / commit | `research/506-s50-o1shone-20261223` / (see git log on this branch). |
