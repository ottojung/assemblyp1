# Independent audit of the length-rigidity + shared-one census packet (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-O1R2-1-R-O1R2-3, applied on
this branch to [x10-o1-rig2-506.md](x10-o1-rig2-506.md) and
[verify_506_x10_o1_rig2.py](verify_506_x10_o1_rig2.py); no Lean; no manuscript
change.** Session 50, 2026-12-21, branch `research/506-s50-o1rig2audit-20261220`,
based on `origin/optimal-noisy` at `f28e88e5` with
`origin/research/506-s50-o1rig2-20261220` (`3b81d018`) merged. Audited object:
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[verify_506_x10_o1_rig2.py](verify_506_x10_o1_rig2.py) and
[verify_506_x10_o1_rig2_search.go](verify_506_x10_o1_rig2_search.go), against
leaf O1 / E10 of [m2-gap-map-506.md](m2-gap-map-506.md) and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown `h >= L >= 2`, branching
allowed; `n` iid uniform-start oriented reads of length `L`; the estimator
gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`,
including preprocessing and output).

Audited imports: the note's Sec. 1.2 list (length rigidity at short lengths
and at `L = 3, 4`; divisibility structure; count-one transfer; Fine-Wilf;
shared-one exclusion at `L = 3, 4`; complete `B(2,4)` and `B(2,5)`;
committed `B(2,6)` partial run; two-petal reduction; balance algebra;
support equality), each used only at its stated audited scope. This audit
independently reruns the `B(2,4)` and `B(2,5)` universes and every census
row the note quotes; the other imports are read through the reviews the
note names, and no import is used outside its audited scope.

The audit verifier is
[verify_506_x10_o1_rig2_audit.py](verify_506_x10_o1_rig2_audit.py) (221 exact
checks with a pinned total, `OK`, about 83 s, 196 MiB peak RSS). It was
written from the definitions for this audit, with no code imported from the
packet verifier and none of its routines reused: primitive necklaces by
canonical rotation minima plus a minimal-period test (not a seen-set walk),
simple de Bruijn cycles by an explicit iterative stack (not recursion),
normalized marginals as exact reduced integer entries keyed by the offset set
itself (not distance-indexed tables), and the agreement-profile identity
checked as a double-counting identity on every simple cycle of `B(2,3)` and
`B(2,4)`. The packet verifier was rerun as well: `OK 117 checks passed`
(after R-O1R2-3), about 45 s wall / 31 s CPU, 453 MiB peak RSS.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | Lemma 2.1 (functional continuation) and Corollary 2.2 | **PASS** (proof re-derived; checked on the census) |
| 2 | The `p \| q` bound `q/p <= 2^{L-4}` (2.2) | **PASS** (proof re-derived; arithmetic checked at `L = 7`) |
| 3 | The primitive-necklace censuses of Sec. 2.4 (all four rows) | **PASS with repair** R-O1R2-3 (the `(7,16)` row was not pinned by the packet verifier; the row itself reproduces) |
| 4 | The extended `B(2,6)` pair search and its tables (Sec. 2.5) | **PASS with repair** R-O1R2-1 (the length-range sentences are wrong; every number reproduces) |
| 5 | Lemma 3.1, the inequality (3.1) and (3.2) | **PASS with repair** R-O1R2-2 (the displayed inequality is false; the corrected bound yields no (3.2) content) |
| 6 | The complete-census resource obstruction (`2^26` de Bruijn cycles) | **PASS** (a resource obstruction, correctly not a mathematical one) |
| 7 | Labels: `O1` OPEN, milestone 2 not claimed, no Lean, no manuscript | **PASS** (no label upgraded) |
| 8 | The packet verifier: rerun, exactness, non-vacuity, further mutations | **PASS with repair** R-O1R2-3; see Sec. 7 |
| 9 | Scope: exactly `epsilon = 1/20`, imports, no new axiom/`sorry`/`admit` | **PASS** |
| 10 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS** (this audit appends the `AUDIT-STATUS` and leaves the label `OPEN`) |

The honest summary: the two new proofs (Lemma 2.1 with Corollary 2.2, and the
`p | q` bound (2.2)) are correct, the double-counting identity of Lemma 3.1
is correct, and every finite number of the note reproduces exactly on
independent code, including the whole extended `B(2,6)` table (rerun) and
the four census rows. The repairs are one wrong length-range pair, one false
displayed inequality with its dependent corollary, and one unpinned census
row. No label is upgraded; `O1` stays **OPEN**.

## 1. Lemma 2.1 and Corollary 2.2

**Lemma 2.1.** The proof is correct. By (2.1) the supports of the normalized
marginals agree on both sides, so the hypothesis for `C` transfers to `Y`
(positive counts correspond pattern by pattern). If two positions `x != x'`
mod `q` of `Y` carry the same bigram, forward induction on the unique
continuation gives `Y_{x+s} = Y_{x'+s}` for every `s >= 0`: `Y` has period
`t = (x'-x) mod q` with `0 < t < q`, hence is a proper power
(`gcd(q,t) > 1` repetitions), contradicting primitivity of a simple cycle.
So the `q` bigrams of `Y` are pairwise distinct and `q = |supp T_{0,1}(Y)|`;
the same argument gives `p = |supp T_{0,1}(C)|`; the supports agree, so
`p = q`.

**Corollary 2.2.** It is the contrapositive of Lemma 2.1: if `p != q`, some
supported bigram has at least two continuations.

My verifier checks the lemma's use on the census: at `L = 5, 6` to length
16, every signature group whose common 3-marginal is functional has a single
member, its bigrams are pairwise distinct, and the hypothesis occurs
(non-vacuously); the `(6,12)` pair `000001` / `000000100001` is exhibited as
a non-functional group with equal signature and unequal lengths.

## 2. The `p \| q` bound (2.2)

Correct. If `p | q`, then `p' = 1`, `q' = k = q/p`, and by (2.1)
`T_{0,1,2}(Y)(u) = k T_{0,1,2}(C)(u) >= k` for every supported 3-prefix `u`.
The `(L-1)`-windows with that prefix are distinct vertices (`Y` is simple),
and a window of length `m = L-1` with fixed 3-prefix has at most
`2^{m-3} = 2^{L-4}` possible continuations. Hence `k <= 2^{L-4}`; at
`L = 7` this is `k <= 8`. The bound does not exclude `k >= 2`, as the note
says.

## 3. The primitive-necklace censuses

An independent implementation (rotation-minimum representatives, minimal
period, exact reduced marginals keyed by the offset set) reproduces all four
rows of the note's table, including the `(7,16)` row
`8800 / 202 / 208 / (8,16):4 / 0 shared-one` that the packet verifier did
not pin. The `L = 5` row reproduces the audited lens numbers verbatim
(8800 words, 4032 pairs, 38 unequal pairs with histogram
`(6,12):2, (7,14):12, (8,16):24`, 0 shared-one). The word column is also
checked against the exact primitive-necklace formula
`(1/n) sum_{d|n} mu(d) 2^{n/d}` for `n <= 16`: 8800 words to length 16 and
2538 to length 14, matching the table.

Consistency with the rest: at `L = 6` the complete `B(2,5)` universe already
excludes unequal simple pairs (independently rerun, Sec. 6 below), and the
census adds that in the range no unequal pair had even one simple member. At
`L = 7` the four unequal pairs at `(8,16)` are non-simple on both sides. This
is finite evidence only, as the note says.

## 4. The extended `B(2,6)` pair search

Every number reproduces. I rebuilt the searcher and reran it:

| cap | cycles | groups | max group | pairs | mixed | shared-one | time |
|---|---|---|---|---|---|---|---|
| 15 | 3921 | 6 | 2 | 6 | 0 | 0 | 0.14 s |
| 23 | 163225 | 376 | 4 | 386 | 0 | 0 | 4.9 s |
| 32 | 5054722 | 87638 | 6 | 95017 | 0 | 0 | 2m12s |
| 37 | 22696729 | 1162695 | 16 | 1535363 | 0 | 0 | 11m25s |

The cap-37 run reproduces the entire pinned per-length table (lengths 1-38,
sum 22,696,729, prefix to 33 equal to 5,054,722), the group/max-group/pair
counts, and 0 mixed-length groups, 0 shared-one pairs. The committed
searcher [verify_506_x10_o1_fibre_search.go](verify_506_x10_o1_fibre_search.go)
at cap 23 gives the same row (`163225 / 376 / 4 / 386 / 0`), confirming the
note's claim that the cap-23 row reproduces it. My own Python enumeration of
`B(2,6)` to length 16 gives the same per-length counts and the same cap-15
grouping (6 groups, max 2, 6 pairs, 0 mixed, 0 shared-one).

The hash scheme is sound as a filter: equal normalized fractions always give
equal hashes (no false negative), and a collision can only create a false
positive, which the note says would be rechecked exactly (none was printed).
The bookkeeping arithmetic is exact: `24 * 2^26 = 1,610,612,736` bytes,
`22,696,729 * 24 = 544,721,496` bytes at cap 37.

**Repair R-O1R2-1.** The two range sentences are wrong. (i) Sec. 1.1 claims
`L <= p` for a simple cycle; the self-loop `0^{L-1}` is simple with `p = 1`,
and the census itself lists words of length `1..4` at `L = 5`. The correct
bound is `1 <= p <= 2^{L-1}`. (ii) Sec. 2.5 then says `[7, 64]` and, in the
`p | q` case, `p in [20, 32]`, `q in [40, 64]`. With `q in [39, 64]` and
`k in [2, 8]`, the possible `p` is `[5, 32]` (e.g. `(19, 57)` at `k = 3` and
`(5, 40)` at `k = 8`); `[20, 32]` is only the `k = 2` slice. Both sentences
are repaired in the note.

## 5. The shared-one gapped triples

**What is correct.** The equality
`sum_w C(a_w,3) = sum_{A'} T_{A'}(X)(v|_{A'})` is exact double counting, and
I checked it on every simple cycle of `B(2,3)` and `B(2,4)`, at every vertex
and every offset triple. The data `a_v = m`, `a_w <= m-1` (`w != v`), the
upper bound `sum_w C(a_w,3) <= C(m,3) + (N-1) C(m-1,3)`, and the facts
`t_Y = (q/p) t_C` and `q/p >= q'` are correct.

**Repair R-O1R2-2.** The displayed inequality (3.1),
`sum_w C(a_w,3) >= t_X C(m,3)`, is false. The proof's own argument gives
only `t_X + (C(m,3) - 1)`: the fixed triple `A` contributes `t_X` and each
other triple at least 1. Exact counterexample: `L = 5`, cycle `00001111`,
`v = 0000`, `A = (0,1,2)`: `t_X = 2` but the sum is
`C(4,3) + C(3,3) + 0 + 0 + 0 + 0 + 0 + C(3,3) = 6 < 2 C(4,3) = 8`. On all of
`B(2,4)` the largest violation is `t_X = 2`, sum `7`. Consequently (3.2),
`q' <= 1 + (q-1)(m-3)/m`, is not derived; with the true bound it becomes
`q' <= 1 + (q-1) C(m-1,3)`, which is immediate (`C(m-1,3) >= 1` for
`m >= 4`) and still gives no exclusion. The note's verdict ("no
contradiction", `OPEN`) is unchanged; the claimed (3.2) route is withdrawn
and the note now records the counterexample. The numeric reductions quoted
for (3.2) (`d = 2, m = 6` to `q' <= q' + 1/2`; `m = 5` to `q' <= 3`) belonged
to the withdrawn inequality.

## 6. The obstruction and the labels

The complete-census obstruction is correctly labelled a **resource**
obstruction: binary de Bruijn sequences of order 6 are `2^{2^5-6} = 2^26`
Hamiltonian cycles of `B(2,6)` at length 64 (I verified the formula at
orders 2-4 by exact enumeration; order 6 is a source fact), and
`24 * 2^26` bytes is exactly 1.5 GiB of records at that length alone,
before any other length, i.e. the whole per-process budget. No mathematical
impossibility is claimed.

Labels: `O1` stays **OPEN**; length rigidity and the shared-one exclusion stay
**OPEN** at `L >= 5`; no leaf is upgraded; milestone 2 is not claimed; the
merged packet touches only `docs/research/` (no Lean, no manuscript).

## 7. The packet verifier

Rerun after R-O1R2-3: `OK 117 checks passed`, about 45 s wall (31 s CPU),
453 MiB peak RSS. Every decision is an exact equality on integers, tuples or
dictionaries; there is no substring test and no floating point.

* **Non-vacuous.** Not only the rerun: my independent verifier reproduces
  every checked claim with its own code (the `B(2,4)` and `B(2,5)`
  universes, the four census rows, the `B(2,6)` prefix and cap-15 grouping,
  Lemma 2.1 on the census, and the agreement-profile identity).
* **Further mutations.** My verifier's block `[M]` runs 16 semantic
  mutations, each rejected by the same assertion that accepts the true
  datum: per-length counts at lengths 38, 12 and 33; a mixed-length count;
  a shared-one count; the committed group count; a cap prefix count; the
  `(5,16)` pair count; the `(7,16)` unequal count; the `B(2,4)` equal-pair
  count; the `B(2,5)` pair count and shared minimum; and statement-level
  mutations of the `p` projection (`[20,32]`), of the continuation exponent
  (`L-3`), of the de Bruijn formula exponent, and of the claimed inequality
  (the exact `(t,s) = (2,6)` counterexample).
* **Repair R-O1R2-3.** The note's table has four census rows but the packet
  verifier pinned only three (`(5,16)`, `(6,16)`, `(7,14)`); the `(7,16)`
  row is now pinned too (109 -> 117 checks, the note's count updated). This
  is a completeness repair: the row itself was already correct.

## 8. Scope

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate appears
in the note or the code. The imports are used at their audited scopes (Sec.
0 above). No new axiom, `sorry` or `admit`: there is no Lean change at all,
and the packet commit touches only the note, its two verifiers and the O1
gap-map paragraph. The scope-lock quantities (`h >= L >= 2`, unknown `h` and
`B`, `B >= L`, `0 < delta <= 1/8`, `O(nL)` word-RAM) are not altered by the
packet.

## 9. The gap-map update

The packet's O1 paragraph is accurate: the search extension, the cycle /
group / pair counts, the per-length table, the census rows and the
`L = 5` lens reproduction all match the note and my rerun, and it correctly
says the remaining unequal pairs at `L = 7` have longer length in `[39,64]`
(it does not repeat the `[7,64]` / `[20,32]` slips). It was labelled "not
independently audited" and upgraded no label: `O1` stays **OPEN**, and no
branch, selector or constant changes. This audit appends an `AUDIT-STATUS`
paragraph and leaves the label `OPEN`.

## Repairs applied (2026-12-21)

* **R-O1R2-1 (Sec. 1.1 and Sec. 2.5 length ranges).** `L <= p` is not a
  theorem (the self-loop `0^{L-1}` is simple with `p = 1`; the census lists
  lengths `1..4` at `L = 5`); replaced by `1 <= p <= 2^{L-1}`. In Sec. 2.5,
  `[7, 64]` replaced by `[1, 64]`, and `p in [20, 32]` by `p in [5, 32]`
  with the `k = 2` slice `[20, 32]` (examples `(19,57)`, `(5,40)`).
* **R-O1R2-2 (Lemma 3.1, (3.1), (3.2)).** `>= t_X C(m,3)` replaced by the
  proved `>= C(m,3) - 1 + t_X`; the false stronger bound is recorded with
  its exact counterexample (`L = 5`, `00001111`, `v = 0000`, `A = (0,1,2)`:
  `t_X = 2`, sum `6 < 8`; maximum on `B(2,4)`: `(2, 7)`). (3.2) replaced by
  the immediate `q' <= 1 + (q-1) C(m-1,3)`; no exclusion is claimed from
  gapped triples.
* **R-O1R2-3 (packet verifier).** The `(7,16)` census row added to
  `CENSUS` in [verify_506_x10_o1_rig2.py](verify_506_x10_o1_rig2.py)
  (109 -> 117 checks; the note's count updated).

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R2-1-R-O1R2-3 (applied on this audit branch to [x10-o1-rig2-506.md](x10-o1-rig2-506.md) and [verify_506_x10_o1_rig2.py](verify_506_x10_o1_rig2.py); every packet item passes after the repairs, and O1 stays **OPEN**)
