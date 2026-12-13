# Enlarging the order-15 inversion class by global Eulerian uniqueness: the order-15 branch with an adjacent-swap uniqueness test decodes `E_15`, and `E_15 ∩ RES \ H_R1 ∩ {k* ≥ 16}` is nonempty at `L = 428` (#506 milestone 2, exactly `eps = 1/20`, Goal B)

Status: **research note; Theorem W proved here modulo the labelled audited
imports of Section 1 and the recorded `REFL` reading; Theorem U (primitive
form) and Theorem E are proved here modulo the recorded imports of
Section 1 and the recorded `REFL` reading: connectivity of the labelled
swap graph (the path form of `(H_conn)`) is proved in
[x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C, independently
audited in [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md)
(termination of the specific Lemma Move iteration is neither proved nor
needed); not Lean-checked.** Session 50,
2026-12-13, repair branch `research/506-s50-eulerfix-20261213`, based on
`origin/research/506-s50-euleraudit-20261213` at `71c67dbb` with
`origin/optimal-noisy` merged (fetched; signed merges). This packet follows
the independent audit [x10-euler-audit-506.md](x10-euler-audit-506.md)
(PASS with repairs R1--R6, R8; R2 load-bearing). It enlarges the level-15
home class `H_inv` of [x10-k14-506.md](x10-k14-506.md) (audited PASS with
repairs, repairs applied) by replacing the forced-successor/single-cycle
test of that note by global uniqueness of the Eulerian circuit of
`G_15(D_15(S))`. The note
`docs/research/x10-k16-506.md` on the merged `optimal-noisy` (audited PASS
with repairs R-1..R-11, repairs applied) suggested this route; it is cited
below only as context and is **not** used as a premise of any proof.

**No milestone is completed, no decoder on all of `T_16` is proved, and no
general lower bound is claimed.** Exactly `eps = 1/20` symmetric substitution;
no other noise rate is considered. No Lean, no manuscript change.

Companion finite verifier:
[`verify_506_x10_euler.py`](verify_506_x10_euler.py) (standard library and
`fractions.Fraction` only; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision or printed value). Recorded
output is in Section 8.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit PASS,
at that scope), **external standard** (a classical theorem cited by name:
BEST, Bertrand, linear sieve), **verified finite** (exact bounded
computation; evidence only), **context** (named, not used in a proof),
**open**, **conjecture** (labelled).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `alpha = 59/56`,
`L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P and
Definition V are as in [composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). `[S]` is the rotation class of the
circular word `S`. A word is read cyclically; `A^k` means the literal word
of `k` copies of the letter `A` (concatenation, never a set or a type);
every window name below is likewise literal.

For `L >= 15` and a count vector `D` over `15`-mers, `G_15(D)` is the
directed Eulerian multigraph with vertices the `14`-mers in the support and
one labelled copy of each `15`-mer `c` taken `D_c` times, from the length-`14`
prefix of `c` to its length-`14` suffix. An *Eulerian circuit* of `G_15(D)`
is a cyclic sequence of edge types using each type `c` exactly `D_c` times
and consecutive edges sharing a vertex; it spells a circular word of length
`sum D`. Put

```
E_15 := { S in H_10 : L = |S| >= 15 and G_15(D_15(S)) has exactly one
          Eulerian circuit up to rotation }.
```

With `k*(S) = min{k >= 9 : the L cyclic k-windows of S are pairwise
distinct}` and, for `L >= 400`, `RES`, `H_R1`, `A_dag` as in Section 1.1,
`T_16 := {S in RES \ H_R1 : k*(S) >= 16}`.

**Theorem E (Eulerian enlargement; proved here modulo
(I-P),(I-YARD),(I-FE15),(I-K14),(I-SPEC) and the
recorded `REFL` reading for the `RES` membership in Section 6).** Let

```
T_eu(u,L) := T_inv(u+1,L) = max( 9000 L (u+23),  10^11 / L )   (L >= 15).
```

There are a randomized branch `out_eu` (randomness only in the choice of
`r` hash bases in `F_p^*`, Section 3) and a fixed deterministic verifier
`check_eu` (deterministic given the certificate, which records the bases),
both knowing neither `h` nor `B`, both worst-case `O(nL)` word-RAM, such that
`out_eu` is exactly the order-`15` inversion branch `out_inv` of
[x10-k14-506.md](x10-k14-506.md) run at exponent `u+1`, except that step 4
("forced successor + single cycle") is replaced by: build `G_15(Dhat)`,
find one Eulerian circuit by Hierholzer's algorithm, and pass the
adjacent-swap uniqueness test of Theorem U (Section 2) evaluated by the
hashing procedure of Section 3. Then, with `C_eu = 5 * 10^18`,

* **(P-complete) on `E_15`:** for every `S in E_15`, every `B >= |S|`, every
  `u >= 3` and every `n >= T_eu(u,L)`, the branch returns a
  `VERIFY_u`-accepted certificate for a rotation of `S` with probability at
  least `1 - 2^-u`, and `T_eu(u,L) <= 5 * 10^18 * N*(B,L,2^-u)` uniformly in
  `B >= L`;
* **(P-sound) on the slice `B = L`:** for every `L >= 15`, every `u >= 3`,
  every `S in C_506` with `|S| = L` and every `n >= 5 * 10^18 * N*(L,L,2^-u)`,
  `Pr[out_eu returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

`H_inv` (the level-15 home class `H_10 cap {k* <= 15}`) is strictly contained
in `E_15`: inclusion is Lemma 4.2 of the k14 note (a forced single cycle is
a unique Eulerian circuit), and strictness is the witness of Section 6,
which lies in `E_15 \ H_inv` (its `15`-windows are not pairwise distinct).

**Theorem W (nonemptiness in the target; proved here modulo the recorded
`REFL` reading, finite parts verified exactly).**
`E_15 ∩ RES \ H_R1 ∩ {k* ≥ 16}` is **nonempty at `L = 428`**. The explicit
literal witness `S` of Section 6 (length `428`, letter counts
`A:28, C:195, G:205, T:0`, `k*(S) = 214`, `R1mult` failing, no unique
`9`-mer with anchor weight `≤ 1/20`) lies in this intersection modulo the
recorded `REFL` reading of Section 1.1 (an assumption, not a checked fact).

**Coverage of `T_16` (proved here, modulo the
same reading).** The branch of Theorem E decodes `E_15 ∩ T_16`, which is
nonempty by Theorem W (unconditional modulo `REFL`) and strict
in `T_16`: the four-marker family `S_m, T_m = rev S_m` (`m ≥ 182`) of the
audited k14 note lies in `T_16` (modulo the same `REFL` reading) but outside
`E_15` (Section 7). The part `T_16 \ E_15` remains open; no decoder there is
proved here. Full `(P-sound)` for `B > L` is not claimed (slice scope only,
as in Theorem I of the k14 note).

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This packet works in the `X10'` slice `h = L` for soundness, exactly as the
audited predecessors; `(P-complete)` is at truths of length `L` for every
bound `B >= L` in the sense of Definition P.

### 1.1 Imports used in proofs

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P, Definition V (deterministic verifier), `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-YARD) | `N*` monotone in `B`; `10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`; exponent shift `N*(B,L,2^{-(u+1)}) <= 5 N*(B,L,2^-u)` | composition3 `X5`, `X2'(c)` via [x10-decoder-506.md](x10-decoder-506.md) Section 1.1 | imported audited |
| (I-FE15) | order-`15` inversion lemma (expectation, bound, variance, Bernstein pattern) with `V_15 = 225 alpha^30`, `C_B = 8 V_15 + (8/3) alpha^15` | k14 note Lemma 4.1 + Theorem I proof (audited, repairs applied) | imported audited |
| (I-K14) | `out_inv`/`check_inv` steps 1–3 and 5, Theorem V work pattern, `H_inv = H_10 cap {k* <= 15}` (Lemma 4.2), gate scale `T_inv(u,L) <= 10^18 N*(B,L,2^-u)` | [x10-k14-506.md](x10-k14-506.md) (audited PASS with repairs at `1b2a1d6d`) | imported audited |
| (I-DEF) | `H_R1`, `R1mult` (multiplicity reading), `G9(D)`, `COVER_anchor = (H_V ∪ H_ACAG^bal) ∪ NP1-home`, `SUPERLIN = SING ∪ C2odd ∪ C3neq ∪ REFL`, `RES`, `A_dag` (with weight `W`), `H_V`, `H_ACAG^bal` (`L >= 1600`), `NP1-home` (`L >= 2000`) | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + reaudit PASS; [x10-decoder-506.md](x10-decoder-506.md) Section 2 | imported audited definitions |
| (I-SPEC) | at `h = L` the own-length fibre is automatic; `C_506(L) = H_10(L)` = primitive length-`L` words | composition3 Section 1.1; x10-wholeread Lemma 2.1 | imported audited |
| (I-ENV) | shared certificate envelope (saturated headers first, caps before payload, `n >= L`, field caps) | [shared-verify-composition-506.md](shared-verify-composition-506.md) Theorem 2.2 + audit | imported audited |
| (I-LN) | `69/100 < ln 2 < 7/10`, `e^2 < 8` (hence `ln L >= 2` for `L >= 8`) | recomputed exactly in verifier [A] here (same series method as the audited k14 verifier [A]) | verified finite here |
| (I-K14F) | four-marker family `S_m` (`C` at `{0,m,4m,10m}`, `A` elsewhere, `L = 11m`, `m >= 182`) lies in `{k* >= 14} ∩ RES \ H_R1` modulo the `REFL` reading, `k*(S_m) >= 16`, `[S_m] != [rev S_m]` | k14 note Lemma 5.4 (audited) | imported audited at its scope |

External standard theorems (cited by name, not repository imports):
the BEST theorem (Section 2.3, used only for the count interpretation);
Bertrand's postulate (a prime in `(x, 2x]` for `x >= 1`);
the linear sieve (marks each composite exactly once, `O(N)` operations).

Context only, **not** used as a premise: the merged
`docs/research/x10-k16-506.md` (audited PASS with repairs R-1..R-11,
repairs applied; repair R5 of the euler audit). Its
suggestion to replace forcedness by global Eulerian uniqueness is the
question of this packet. Its Theorem B (bounded-order spectrum blindness)
is not used here: this note's branch also decides from `D_15`, but on the
home class `E_15` where `D_15` determines the truth, so there is no
conflict. Its twelve-marker family is not used. References below to the
strong-guard route of [x10-decoder-506.md](x10-decoder-506.md) Theorem F12
are conditional on Theorem SG, now **OPEN** (its Lemma CV is refuted,
kernel-checked; repair R5). The recorded `REFL`
reading (k14 note Section 5.3, repair F11 of [x10-res-506.md](x10-res-506.md)):
the reflection-mate family members have a three-marker letter; every word
below proved to avoid `REFL` has all letter counts outside `{1,2,3}`, so
the reading excludes it. **No definition of `REFL` is proved in the
repository**; this is an assumption wherever `RES` membership is asserted,
exactly as in the audited k14 note.

## 2. The adjacent-swap uniqueness test

Let `G` be a directed Eulerian multigraph (indeg = outdeg at every vertex,
weakly connected on its support), edges labelled by types (parallel copies
share a type; copies are labelled `1..E` for the pairing argument but types
are what circuits spell). Fix an Eulerian circuit `C` (cyclic sequence of
copies `e_0,...,e_{L-1}`, `L = E`). For a vertex `v`, the *occurrences* of
`v` in `C` are the positions `i` with tail(`e_i`) = `v`; the *excursions* at
`v` are the blocks of `C` between consecutive occurrences of `v` (cyclically).
An *adjacent excursion swap* swaps two consecutive excursions at some `v`.
For distinct vertices `v,w` with occurrences `i1<i2` of `v` and `j1<j2` of
`w` that are consecutive occurrences for their vertices and interleaved
cyclically (`v,w,v,w` around the circle), the *adjacent pair swap* recombines
the four arcs `S0,S1,S2,S3` between the cuts (in cyclic order) as
`S0 S3 S2 S1`. Both operations produce Eulerian circuits: excursions all
start and end at `v`, so permuting them at `v` keeps a single closed trail
using every copy once; for interleaved cuts, `S0` ends at `w`, `S3` starts
at `w`, `S2` starts at `v`, `S1` starts at `w`, `S1` ends at `v`, `S0` starts
at `v`, so `S0 S3 S2 S1` is a closed trail using every copy once, and it is a
single circuit because the four arcs are consecutive segments of the single
circuit `C = S0 S1 S2 S3`. (Full proof: direct endpoint check.)

**Theorem U (adjacent-swap criterion, primitive form).** *Let `C` have primitive type sequence. Then `C` is the
unique Eulerian circuit of `G` up to rotation (as a type sequence) if and
only if no adjacent excursion swap and no adjacent pair swap produces a
cyclic type sequence different from that of `C`.*

This section proves the local agreement-increasing moves in all cases
(clean; unclean with `g` different from the previous `w`-copy; unclean with
`g` equal to it, by a pair swap). Connectivity of the labelled swap graph
(the path form of `(H_conn)`) is proved in
[x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C, independently
audited in [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md);
Theorem U uses only a swap path via the path lemma below, so termination
of the specific Lemma Move iteration is neither proved nor needed.
Repair R1 is applied in the corrected
single-block-move form of Lemma Move, Case clean (the auditor's
two-block transposition changed four boundary pairings, not two; the
single-block move below changes three, and the third is shown to have
already disagreed, by injectivity of the target pairing).

*Labelling and pairings.* Copies are labelled `e` with tail `t(e)`, head
`h(e)`, type `tau(e)`; parallel copies share a type, loops are ordinary
copies with `t(e)=h(e)` (a loop at `v` is always alone as an excursion at
`v`, since the next copy cyclically has tail `v`). For a labelled circuit
`D`, `pi_D(e)` is the next copy after `e`; at each vertex `v`, `pi_D`
restricts to a bijection from incoming copies (`h(e)=v`) to outgoing
copies (`t(e)=v`). Excursions at `v` in `D` are the blocks between
consecutive `v`-tails. A `D`-excursion `F` at `v` is a *cycle excursion*
for the pair `(D,D')` if `pi_{D'}(last(F)) != pi_D(last(F))` (equivalently
`F`, identified by its last copy, lies in a nontrivial cycle of
`pi_D^{-1} pi_{D'}` at `v`). For a copy `s`, `agr_s(D,D')` is the length of
the longest common prefix of `D` and `D'` linearized at `s`. The
disagreement measure is `M(D,D') = #{e : pi_D(e) != pi_{D'}(e)}`.

**Lemma (path; proved here).** *If `C` (primitive type) is joined to a
labelled circuit `D` of non-rotation type by a path in the labelled swap
graph (steps: adjacent excursion swaps and adjacent pair swaps in the
current circuit), then some adjacent swap of `C` has non-rotation type.*
*Proof.* Let `t` be the first step whose type is not a rotation of the
type of `C`; the previous circuit has type a rotation of `C` by some `r`.
Rotation by `r` preserves tails (read from types), hence `v`-occurrences,
excursion segmentation, consecutiveness and interleaving; the step, read
on types, is the corresponding adjacent swap of `C` rotated by `r`. Its
result is a non-rotation, so the corresponding swap of `C` is a
non-rotation. Parallel copies cause no difficulty: blocks are compared as
type segments. ∎

**Lemma Move (local agreement increase; proved here).** *Let `D != D'` be
labelled circuits, `E` a shortest cycle excursion of `D` for `(D,D')` at
`v`, `s = first(E)`. There is a sequence of allowed swaps in `D` to a
circuit `D1` with `agr_s(D1,D') > agr_s(D,D')`.*
*Proof.* Write `pi=pi_D`, `pi'=pi_{D'}`.
*Clean case:* `pi'=pi` on `E` except at `last(E)`, where they differ.
Then `D'` from `s` gives `E` then `a* = pi'(last(E))`, while `D` gives
`E` then `a = pi(last(E)) != a*`; `agr_s = |E|`. Let `B*` be the
`D`-block at `v` starting with `a*`; `B*` is not `E`: `a* != s`, for
`a* = s` would close the single cycle of `pi'` on the `|E|` copies of
`E` (interior pairings agree), forcing `|E| = L`, contrary to
`occ_D(v) >= 2` (a cycle excursion lies in a nontrivial permutation
cycle at `v`, so `v` has at least two excursions in `D`). Move `B*` in `D` to immediately after `E` by adjacent
excursion swaps at `v` (bubbling `B*` left across the blocks between
`E` and `B*`; there is at least one, else `pi(last(E))=a*`). The `E`
block is untouched, and from `s` the result gives `E` then `a*`, agreeing
with `D'` for at least `|E|+1` copies. (Boundary counting, repair R1 in
corrected form: a single block move changes `pi` only at the lasts of
`E`, of the block `X` preceding `B*` in `D`, and of `B*`. The last of
`E` becomes agreeing; the last of `X` already disagreed, since its
`pi`-successor was `a* = pi'(last(E))` and `pi'` is injective with
`last(X) != last(E)`; the last of `B*` changes by at most `+1`. Hence
`M(D1,D') <= M(D,D')` in this case.)
*Unclean case:* let `pin` be the first copy of `E` (in `E`-order,
`pin != last(E)`) with `pi'(pin) != pi(pin)`; put `w = h(pin)`,
`f = pi(pin)`, `g = pi'(pin)`, `A0` = prefix of `E` through `pin`.
Then `w != v` (otherwise `f` would be an interior `v`-tail in `E`),
`agr_s = |A0|`, and `A0` is a prefix of the `D'`-block starting with `s`.
Let `wprev` be the previous `w`-tail copy in `D` before `f`. It is not
in `E`: otherwise the `D`-excursion at `w` ending at `pin`, contained in
`E` as a proper subsegment, would be a cycle excursion (its last `pin`
disagrees) shorter than `E`, contrary to the choice of `E`. Hence `f` is
the first `w`-tail in `E`, `wprev` and `f` are consecutive `w`-tails in
`D` lying in the segments `A3` (from `wprev` to `s`) and `A0`
(the interval `wprev..f` contains no `w`-tail in its interior), and with
`vend` the first copy after `E` the four cuts are interleaved
`s, f, vend, wprev` cyclically. Let `Fw` be the `D`-excursion at `w`
ending at `pin` (segment `wprev..pin`, containing `s` in its `A0` part),
`Fnext` the excursion at `w` starting with `f`.
Subcase `g != wprev`: let `Eg` be the `D`-excursion at `w` starting with
`g`. `Eg` does not contain `s` (the excursion at `w` containing `s` is
`Fw`, and `Eg != Fw` since `g != wprev`), and `g` occurs in `D` after
`f` from `s` (`g` has tail `w`, so `g` is not in `A0`, whose tails contain
no `w` before `f`, and not in the interior of `A3`, whose only `w`-tail
is `wprev`; the remaining segments are `A1` after `f` and `A2` after
`E`). Bubble `Eg` at `w` to immediately after `Fw` (adjacent excursion
swaps at `w` across the excursions from `Fnext` to `Eg`; `Fw` itself is
never swapped). From `s` the result gives `A0` then `g`, agreeing with
`D'` for at least `|A0|+1` copies. The boundary count is as in the clean
case (`pin` becomes agreeing, the last of the block preceding `Eg`
already disagreed by injectivity of `pi'` since its successor was
`g = pi'(pin)` and it is not `pin`), so `M` does not increase here either.
Subcase `g = wprev`: the adjacent pair swap of `D` at `(v,w)` with cuts
`s (v), f (w), vend (v), wprev (w)` recombines the arcs
`A0,A1,A2,A3` (from `s` to `f`, `f` to `vend`, `vend` to `wprev`,
`wprev` to `s`) as `A0 A3 A2 A1`. From `s` the result gives `A0` then
`A3`, whose first copy is `wprev = g`, agreeing with `D'` for at least
`|A0|+1` copies. This is one allowed pair swap. (Its effect on `M` is
through the four arc-end copies; `pin` becomes agreeing and `last(E)`
already disagreed, while the other two arc ends may change either way.
No monotonicity of `M` is claimed for this subcase.) ∎

**Connectivity (proved in [x10-euler-conn2-506.md](x10-euler-conn2-506.md)
Theorem C; audited in
[x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md)).** *The
labelled swap graph of every directed Eulerian multigraph (loops and
parallel edges allowed) is connected: for every labelled circuits `C` and
`D'` in the same graph there is a swap path from `C` to `D'`.* This is the
path form of `(H_conn)` that Theorem U uses. Termination of the specific
Lemma Move iteration (recomputing a shortest cycle excursion at each
step) is neither proved nor needed: Lemma Move increases agreement from
the start of the current shortest cycle excursion, which need not be the
start chosen at the previous step, and no global potential (in particular
not `M`, and not the agreement from any fixed start, whose wrap-around
case is exactly the `g = wprev` configuration inside a containing
excursion) is proved here to be monotone under iteration. Finite checks
(Section 8) confirm Lemma Move's local increases and the statement of
Theorem U on small cases.

*Proof of Theorem U.* (`<=`) Each swap is an Eulerian circuit; a
non-rotation swap refutes uniqueness. (`=>`) Suppose `D'` has
non-rotation type. Take a labelled lift (assign copies of each type to
the positions of `D'`; endpoints match by type). By Theorem C of
[x10-euler-conn2-506.md](x10-euler-conn2-506.md) there is
a swap path from `C` to that lift; by the path lemma some adjacent swap
of `C` has non-rotation type. Primitivity is used so that rotation
classes are singletons under stabilisers: for imprimitive `C` the same
argument gives the criterion up to the rotation stabiliser, and the
branch below primitivity-checks `C` and rejects imprimitive outputs, so
the primitive form is the form used. ∎

*Check against `AABABB` and loops (finite, Section 8).* For
`C = AABABB`, `D' = AABBAB` at order `3`, the shortest cycle excursion is
unclean with `g = wprev` (the pair-swap subcase), and the pair swap of
`C` is directly the non-rotation `AABBAB` up to rotation: excursion swaps
alone are rotations, the pair swap is not, as the audit's verifier [F]
checks. Loops are excursions of length `1` at their vertex (see above);
parallel copies are labelled distinctly for pairings and compared as
type segments for swaps, so both regimes are covered by the definitions
and by the census of Section 8.

*Remark (finite evidence).* Verifier [B] checks the criterion against the
BEST count (Section 2.3) and brute-force enumeration on all primitive binary
words of lengths `4..9` at orders `2..4` (2,886 cases), and verifier [C]
against the BEST count on all primitive ternary words of lengths `3..7`
(9,528 cases). These are evidence only; the proof above uses Theorem C
of [x10-euler-conn2-506.md](x10-euler-conn2-506.md).

### 2.3 The BEST count (interpretation)

For reference, the BEST theorem (external standard) says the number of
labelled-copy Eulerian circuits of `G` starting with a fixed copy `e0`
(tail `w`) equals `T_w(G) · ∏_v (outdeg(v)-1)!`, where `T_w` is the number
of spanning arborescences directed toward `w`. Dividing by the
`∏_e mult(e)! / mult(e0)` labelled lifts of each type circuit starting with
the type of `e0`, and then by `mult(e0)` to pass to cyclic type circuits
(each cyclic circuit `C` contributes `mult(e0)/|stab(C)|` linear
representatives starting with `e0`'s type, `stab` its rotation stabiliser),
gives, as a sum over cyclic type circuits,

```
Σ_C 1/|stab(C)|  =  T_w(G) · ∏_v (outdeg(v)-1)! / ∏_e mult(e)!  =: Φ(G).
```

In particular, if a primitive circuit is present (its term is `1`), then
`Φ(G) = 1` iff the circuit is unique up to rotation. The determinant for
`T_w` costs `Θ(V^3)` arithmetic operations and is **not** used in the
branch (it would break the `O(nL)` bound uniformly in `L`); Theorem U is
the linear-candidate test actually evaluated. Verifier [B] recomputes `Φ`
exactly (determinant over `Fraction`) on small graphs.

## 3. Evaluating Theorem U in `O(nL)` overall: hashing with recorded bases

The test must run within the branch/verifier `O(nL)` budget. Candidates:
adjacent excursion swaps number `Σ_v occ(v) = L` (cyclic adjacent pairs per
vertex with `occ(v) ≥ 2`); adjacent pair swaps number
`Σ_{v<w} occ(v)·occ(w) ≤ L^2/2` (since `Σ_{v<w} a_v a_w = ((Σa)^2 - Σa^2)/2
≤ L^2/2`), so at most `L^2/2 + L ≤ L^2` candidates for `L ≥ 2`. Testing each
candidate by rebuilding its length-`L` sequence would cost `Θ(L^3)`; instead
the branch uses polynomial rolling hashes modulo a prime, with bases
recorded in the certificate so the deterministic verifier re-evaluates the
identical test.

*Prime.* Let `p` be the smallest prime `> 4L^2` (Bertrand: `p ≤ 8L^2`).
Finding `p` by the linear sieve up to `8L^2` costs `O(L^2)` word operations
(each composite is marked once, by its least prime factor; external
standard). Explicit count (repair R8): at most `8L^2` initialisation
operations, at most `8L^2` marking operations (one per composite
`≤ 8L^2`), and at most `8L^2` prime-list operations, total at most
`24L^2` word operations, the constant used in Theorem V. At the gate `n ≥ 9000L(u+23)` (Section 4),
`nL ≥ 9000(u+23)L^2 ≥ 234000 L^2 ≥ 29250 p`, so `p < 2^(w-14)` for word
size `w` with `2^w > nL` (words hold the counters up to `nL`): products of
two residues mod `p` fit in two words, `O(1)` word operations per field
operation.

*Bases and count.* Distinct edge types in `Dhat` (at most `L` of them) are
numbered `1..D` (`D ≤ L < p`) in sorted order; call the numbers `x_i` for
circuit `C` (one Hierholzer circuit, deterministic edge order). For a base
`B ∈ F_p^*` and a sequence `S` of length `L` over these numbers,
`H_B(S) = Σ_i x_i B^i mod p`. A candidate swap `W` is a concatenation of
`O(1)` arcs of the doubled circuit sequence, so `H_B(W)` is obtained in
`O(1)` field operations from prefix hashes of the doubled sequence
(precomputed in `O(L)` per base). The `L` rotation hashes of `C` are marked
in a boolean array of size `p` (`O(p) = O(L^2)` initialisation per base).
`W` is a rotation of `C` only if `H_B(W)` is marked for every base `B`
(equal strings have equal hashes: no false witness, deterministically, for
every choice of bases). The branch draws bases independently uniformly
from `F_p^*`, with count, for `b = ceil(log2 L)`,

```
r  =  3 + ceil((u+2)/b).
```

*Collision bound.* Fix two distinct length-`L` sequences `W ≠ R` over the
edge numbers (differences in `[-(L-1), L-1]`, nonzero mod `p` since
`L < p`). The difference `H_B(W) - H_B(R)` is a nonzero polynomial in `B` of
degree `< L` over `F_p`, hence has at most `L-1` roots: for uniform
`B ∈ F_p^*`, `Pr[H_B(W) = H_B(R)] ≤ (L-1)/(p-1) ≤ 1/(2L)` (using
`p - 1 ≥ 4L^2 - 1 ≥ 2L^2` for `L ≥ 1`). For independent bases the events
multiply; a union bound over at most `L^2` candidates and `L` rotations
each gives

```
Pr[ some non-rotation candidate W has H_B(W) marked for all r bases ]
  ≤ L^2 · L · (1/(2L))^r  ≤  2^-(u+1),
```

because `(2L)^r ≥ 2^(br) ≥ 2^(3b+u+2) ≥ 2^(u+2) · L^3` (using `2^b ≥ L`,
so `2L ≥ 2^b`, and `r ≥ 3 + (u+2)/b`), hence
`L^3/(2L)^r ≤ 2^-(u+1)`. For `L ≥ 15`, `b ≥ 4`, so
`r ≤ 4 + (u+2)/4 = (u+18)/4 ≤ (u+23)/4`.

*Work.* Per base: prefix hashes and rotation hashes `O(L)`, array
initialisation `O(p) ≤ 8L^2`, candidates `≤ L^2` at `≤ 20` field operations
each (at most 5 blocks: one subtraction and one multiplication by a power
per block, combined by multiply-add). Total per base `≤ 30L^2` field
operations for `L ≥ 15`. Over `r` bases: `≤ 30rL^2 ≤ 30L^2(u+23)/4`.
At the gate `nL ≥ 9000(u+23)L^2`, so the test costs at most
`30/(4·9000) = 1/1200` of `nL`; the sieve (`≤ 24L^2`) costs at most
`nL/9000`. Both are charged in Theorem V. The verifier reads the bases
from the certificate (exactly `r` values in `[1, p-1]`, checked against
the prescribed `r(L,u)` and sieve prime `p`), so it re-evaluates the
identical test deterministically.

## 4. The branch and verifier

**Branch `out_eu(u)`** (input `n, L`, reads, integer `u ≥ 3`; knows neither
`h` nor `B`; coins: `r` uniform bases in `F_p^*` as in Section 3, `r`
determined by `(L,u)`):

1. If `L < 15` or `n < T_eu(u,L) = T_inv(u+1,L)`: abstain (`O(1)`).
2. Steps 2–3 of `out_inv` at exponent `u+1` (imported (I-K14)): whole-read
   cyclic `15`-mer counts in a `4^15` direct array, integer tensor inversion
   by `56M`, divide by `56^15 n`, round to `Dhat`. If some `Dhat_c < 0` or
   `Σ_c Dhat_c ≠ L`: abstain.
3. Build `G_15(Dhat)` (support `≤ L` edges). Check indeg = outdeg at every
   support vertex and weak connectivity (one component on the support plus
   isolated vertices ignored); else abstain. Find one Eulerian circuit `C`
   by Hierholzer with the following fixed discipline (repair R3), used
   identically by the branch and the verifier: adjacency lists per vertex
   sorted by increasing edge code; stack algorithm popping the last
   pushed edge, pushing unused incident edges in decreasing code order
   (so they are popped in increasing code order), recording the circuit
   on backtracking (`O(L)`).
4. **Uniqueness test (new).** Compute the prime `p` (linear sieve), the
   bases, rotation-hash boolean arrays, and test every adjacent excursion
   swap and adjacent pair swap candidate of `C` (Section 3). If any
   candidate's hash is unmarked for some base (a witnessed non-rotation),
   abstain.
5. Output `g` (first letters of `C`, which is primitive-checked in the
   verifier; the branch also checks primitivity by prefix function and
   abstains if imprimitive — an imprimitive `C` cannot spell a truth in
   `C_506`, and on the good event with `S` primitive this does not occur)
   with certificate `C = (tag 18, sparse list of (15-mer, Dhat) with
   Dhat > 0, p, r, bases)`.

**Verifier `check_eu(g, C)`**, after the shared envelope (I-ENV):

1. Tag `18` is registered as an extension of the shared envelope
   (I-ENV), following the tag-`17` pattern of the k14 note: the shared
   envelope core is replaced by the sparse `D_15` core below, with the
   same header discipline (repair R4). Order of checks: shared-envelope
   caps and header fields first; reject if `n < T_eu(u,L)` before any
   base entry is read; reject unless `L ≥ 15`, `|g| = L`, tag `18`, `r`
   equals the prescribed function of `(L,u)`, and every base field is
   `≤ nL+n+1` (header caps, before the payload is read); distinctness
   of bases is not required. Then recompute the sieve prime `p` (step
   3) and reject unless each base lies in `[1, p-1]` and `p` equals the
   sieve prime. The certificate is a sparse list of distinct `15`-mer
   codes in `[0, 4^15)` with counts `≥ 1`, support `≤ L`, counts
   `≤ nL`, and every count field `≤ nL+n+1`.
2. Reject unless `g` is primitive (prefix-function test) and `D_15(g)`
   equals the certificate multiset.
3. Recompute `N_15` and `Dhat` from the reads exactly as in steps 2–3 of
   the branch at exponent `u+1`; reject unless the certificate expands to
   `Dhat` and the recorded bases are in `[1,p-1]` for the sieve prime `p`.
4. Recompute `G_15(Dhat)`, one Hierholzer circuit `C` (same discipline
   as branch step 3, repair R3: increasing-code adjacency, stack pop
   order as stated there), and the Section 3 test with the certificate
   bases; reject unless it passes and `g` is a rotation of the word
   spelled by `C`. (Soundness and completeness in fact survive any
   circuit choice, as Theorem E's proof shows, but the phrase
   "recomputed" refers to this fixed discipline.)

**Theorem V (work; proved here).** *`out_eu` and `check_eu` are worst-case
`O(nL)` word-RAM on every input (`n ≥ 1`; `O(1)`/`O(L)` abstention/rejection
below the gate by the envelope), with the test charged as follows.*

*Proof.* Steps 1–3 are Theorem V of the k14 note at exponent `u+1`
(imported (I-K14)): `O(nL)` increments, `15·4·4^15 ≤ 10^11 ≤ nL` tensor
operations at the gate (verifier [A]), `O(L)` sparse graph work (support
`≤ L`; the `4^14` vertex array initialisation is `2^28 ≤ 10^11 ≤ nL` at the
gate, absorbed in the same constant). Hierholzer is `O(L)` (each edge
pushed/popped once, per-vertex pointer advanced once). Primitivity is
`O(L)`. The sieve is `O(L^2)` (linear sieve to `8L^2`: at most `24L^2`
operations, decomposed as in Section 3 (R8); verifier
[E] checks the prime range on finite instances). The test: candidates
`≤ L^2` (Section 3); per base, prefix hashes `O(L)`, rotation marking
`O(p) = O(L^2)`, candidate hashes `O(L^2)` with `O(1)` field operations
each (at most `20` multiplications/additions mod `p` per candidate:
5 blocks, each block hash one subtraction and one multiplication by a
power, combined by multiply-add). Total test `≤ 30·r·L^2` field operations
with `r ≤ (u+23)/4` (Section 3, final choice), hence
`30rL^2 ≤ 30L^2(u+23)/4 = (15/2)(u+23)L^2 ≤ nL · (15/2)/9000 < nL/1000`
at the gate `nL ≥ 9000(u+23)L^2`. Sieve `24L^2 ≤ nL/9000` similarly.
Summing the imported `O(nL)` steps (constant `2` for reading+inversion at
the gate, as in the k14 proof: one increment per read position, tensor
`≤ nL`) with these charges gives total `≤ 3nL + O(L)` for `n ≥ 1` at the
gate, and `O(nL)` below it by abstention after the `O(1)` gate check (the
verifier's envelope scans `O(nL)` header fields only). ∎

**Theorem E.** *Proof.* Let `E` be the event `Dhat = D_15(S)`. By (I-FE15)
at exponent `u+1`, `Pr[E] ≥ 1 - 2^{-(u+1)}` for `n ≥ T_eu(u,L)`
(the k14 proof verbatim with `u ↦ u+1`: Bernstein at deviation `1/(2L)`
with `C_B` as above and union bound over `4^15` coordinates gives
`n ≥ C_B L (31 ln 2 + (u+1) ln 2)`, implied by `n ≥ 9000L(u+23)` by
verifier [A] slope/value checks).

*(P-complete).* Let
`S ∈ E_15`. On `E`, `Dhat = D_15(S)` and `C` is an
Eulerian circuit of `G_15(D_15(S))`, hence a rotation of `S` by definition
of `E_15`. `C` is primitive on `E` (`S` is primitive and `C` spells a
rotation of `S`), so the primitive form of Theorem U applies: every
adjacent swap of `C` is a rotation, so its
hash is marked for every base (equal strings, equal hashes): the test
passes deterministically given any bases, `check_eu` accepts, and the
output is a rotation of `S`. Probability `≥ Pr[E] ≥ 1 - 2^{-(u+1)} ≥
1 - 2^-u`.

*(P-sound).* Fix
`S ∈ C_506`, `|S| = L`. Suppose the branch returns a
verified `(g,C')` with `g` not a rotation of `S` (`g` is primitive by
verifier step 2, so the primitive form of Theorem U applies to `C`,
whose type is a rotation of the primitive `g`). On `E`, the verifier
checks `D_15(g) = Dhat = D_15(S)`, so both `g` and `S` spell Eulerian
circuits of `G_15(D_15(S))` with `g` not a rotation of `S`; `C` (the
branch's Hierholzer circuit, recomputed by the verifier under repair
R3) is one of them, and `[S] ≠ [C]` or `[g] ≠ [C]` gives an alternative
circuit to `C`, so by Theorem U some
adjacent swap candidate of `C` is a non-rotation. The
verifier accepted, so that candidate's hash was marked for all `r`
certificate bases — a collision event of probability `≤ 2^{-(u+1)}` over
the branch's independent bases (Section 3), uniformly in `S` and in the
reads (bases independent of reads). Hence
`Pr[wrong verified output] ≤ Pr[E^c] + 2^{-(u+1)} ≤ 2^-u`.

*Scale.* `T_eu(u,L) = T_inv(u+1,L) ≤ 10^18 · N*(B,L,2^{-(u+1)})` by
(I-K14) at exponent `u+1`, and `≤ 5·10^18·N*(B,L,2^-u)` by (I-YARD)
exponent shift and monotonicity (`N*(L,L) ≤ N*(B,L)`). ∎

*Remark.* `H_inv ⊂ E_15`: on `H_inv` the successor map is forced and a
single cycle (k14 definition), so the Eulerian circuit is unique. The
inclusion is strict by Section 6.

## 5. What the enlargement does not do

`E_15` is defined by the determinacy of `D_15` alone, like `H_inv`. Theorem
B of the k16 note (audited PASS with repairs, context only) shows `D_k` for fixed `k` cannot
separate the four-marker pair `S_m, rev S_m`; consistently, that pair lies
outside `E_15` (Section 7), so no contradiction arises: the branch decides
from `D_15(S)` only on the home class where `D_15(S)` determines `S`.
No claim is made for `h > L` soundness (slice scope, as in Theorem I);
ungated full `(P-sound)` for spectrum branches of this form is refuted in
the imported audited record (I-REF in [x10-decoder-506.md](x10-decoder-506.md)).
The strong-guard route to full `(P-sound)` (Theorem F12 of that note) is
conditional on Theorem SG, now OPEN (Lemma CV refuted, kernel-checked;
repair R5), and is not claimed here.

## 6. The witness at `L = 428` (Theorem W)

### 6.1 Construction (literal) and structural lemma

Let `P1, P2` be the two length-`200` words over `{C,G}` given by the first
and second blocks of the literal word below (they differ in exactly one
position, inside the read `…GCCGCGCCC…` / `…GCCGCGCGG…`), and let

```
S = A^14 P1 A^14 P2
```

i.e. the literal word (line breaks every 66 characters for readability; `A^14` is fourteen
`A` letters):

```
AAAAAAAAAAAAAAGGCCGGGCGGGCCCGGGGCCCCCCCGGGCCCCGGGCGGGGGGCGGCGGCGCG
GGCGGCGGGCCCGCGCGCGGGGGGCCGGGCGGGCGCGCCGCGGCCGCGCCCGCGCGCCGCCGCCGC
CCGGCCCCGGGGGGCCGCCCGCGCGCGCGCCGCCCCCGGGGGCCCGGGGCCGCCCCGCCCCCGCCG
CGGGCGGCCGCCGCGGAAAAAAAAAAAAAAGGCCGGGCGGGCCCGGGGCCCCCCCGGGCCCCGGGC
GGGGGGCGGCGGCGCGGGCGGCGGGCCCGCGCGCGGGGGGCCGGGCGGGCGCGCCGCGGCCGCGGC
CGCGCGCCGCCGCCGCCCGGCCCCGGGGGGCCGCCCGCGCGCGCGCCGCCCCCGGGGGCCCGGGGC
CGCCCCGCCCCCGCCGCGGGCGGCCGCCGCGG
```

(The verifier [D] contains this word as a single literal string and checks
every property below exactly; the line-break rendering here is the same
string split every 66 characters.)

**Lemma W1 (two-detour cycle; proved here).** *Let `G` be a directed
Eulerian multigraph whose distinct edges form a directed cycle split at
vertices `u ≠ w` into a path `Q` from `w` to `u` and two internally disjoint
directed paths `D1, D2` from `u` to `w`, every other vertex having distinct
indeg = outdeg = 1, `u` having distinct indeg `1` and outdeg `2`, `w` having
distinct indeg `2` and outdeg `1`. If edges of `Q` have multiplicity `2` and
edges of `D1, D2` multiplicity `1`, then `G` has exactly one Eulerian circuit
up to rotation (as a type sequence).*

*Proof.* At every vertex except `u` the outgoing type is forced; at `u` the
outgoing types are the first edges of `D1, D2`, each used once. Hence every
Eulerian type circuit is, starting at `w`, `Q D_a Q D_b` with
`{a,b} = {1,2}`. The two orders are rotations of each other by the block
`|Q D_1|`. ∎

Verifier [D] checks for the witness `S`: `G_15(D_15(S))` has no loops, exactly
one vertex `u` with distinct outdeg `2`/indeg `1` and one `w` with distinct
indeg `2`/outdeg `1`, all others distinct indeg = outdeg = 1, exactly two
detour paths `u→w` (15 edges each, multiplicity `1`), and every other edge
multiplicity `2` (199 edges). Lemma W1 therefore gives `S ∈ E_15`. Since
199 edges have multiplicity `2`, the `15`-windows of `S` are not pairwise
distinct, so `S ∉ H_inv` (k14 Lemma 4.2). Primivity is checked exactly
(prefix-function / all rotations in verifier [D]); the interval argument
(two `A`-blocks of length `14`, blocks differ) is recorded as the human
explanation, not needed for the finite check.

### 6.2 Membership in `RES \ H_R1 ∩ {k* ≥ 16}` (exact, modulo `REFL`)

* `k* = 214` (verifier [D], rolling base-`4` codes), in particular
  `k* ≥ 16` and the `15`-windows repeat.
* `R1mult` fails: the `8`-mer `CCGGGCGG` has total non-loop out-multiplicity
  `6 > 1` in `G_9(D_9(S))` (verifier [D] exhibits the maximum `6`); hence
  `S ∉ H_R1` (multiplicity reading) and `S ∉ H_V` (whose definition contains
  `R1` as a conjunct at `L ≥ 100`; `L = 428`).
* `H_ACAG^bal` is empty at `L = 428 < 1600` and `NP1-home` is empty at
  `L = 428 < 2000` by their stated scopes (I-DEF); independently, the longest
  cyclic `G`-run is `≤ 6 < ceil(428/8) = 54` and the exact period defects
  for `p ∈ {1,2,4}` (the divisors with `2p^2 ≤ L`) are `223, 215, 215 ≥ 2`
  (verifier [D]).
* `SUPERLIN`: letter counts `A:28, C:195, G:205, T:0`; none in `{1,2,3}`, so
  `S ∉ SING ∪ C2odd ∪ C3neq`. Exclusion from `REFL` is exactly the recorded
  reading (assumption, Section 1.1).
* `A_dag`: `S` has exactly nine unique cyclic `9`-mers, and for each the
  exact anchor weight `W(a) = Σ_{j: w_j ≠ a} 60^{-d(w_j,a)}` exceeds `1/20`;
  the minimum over the nine is
  `34294505102573/314928000000000` (verifier [D], exact `Fraction` sum over
  all `428` windows per candidate). Hence `S ∉ A_dag` (which needs a unique
  `9`-mer with `W ≤ 1/20`).
* Fibre: `S` primitive, `|S| = L`, so `S ∈ H_10` by (I-SPEC).

With `RES = H_10 \ [COVER_anchor ∪ SUPERLIN ∪ A_dag]` and
`COVER_anchor = (H_V ∪ H_ACAG^bal) ∪ NP1-home`, this gives
`S ∈ E_15 ∩ RES \ H_R1 ∩ {k* ≥ 16}` at `L = 428`, proving Theorem W modulo
the recorded `REFL` reading. The seeded search that found `S` is evidence
only; every property above is checked exactly on the literal word.

## 7. Coverage of `T_16` and what stays open

By Theorem E, the branch decodes
`E_15 ∩ T_16` (slice-sound, at `C_eu = 5·10^18`). This part is nonempty
(Theorem W, unconditional modulo `REFL`) and strict:

**Proposition (proved here modulo (I-K14F) and the `REFL` reading).**
*For every `m ≥ 16`, the four-marker word `S_m` (`C` at `{0,m,4m,10m}`, `A`
elsewhere, `L = 11m`) lies outside `E_15`.*

*Proof.* In `G_15(D(S_m))` consider the vertex `A^14` (literal fourteen `A`
letters). Its excursions in `S_m` include loop excursions (single edge
`A^15` inside the `A`-runs, which have length `≥ 15` for `m ≥ 16`) and, for
each `C`, an excursion leaving the run through that `C` and returning.
Some loop excursion is immediately followed in `S_m` by a `C`-excursion
(the run before each `C` has length `≥ 15`). Swapping these two adjacent
excursions at `A^14` (an adjacent excursion swap) moves one `A` across
that `C`: one cyclic gap increases by `1`, the next decreases by `1`.
The cyclic gap sequence is `(m, 3m, 6m, m)`; the four cases (repair R6)
give sorted multisets `(m, m+1, 3m-1, 6m+1)`, `(m-1, m, 3m+1, 6m)`,
`(m, m+1, 3m, 6m-1)`, `(m-1, m+1, 3m, 6m)`, each different from
`(m, m, 3m, 6m)` for `m ≥ 2` (the changed entries are readily checked
case by case; e.g. in the first case `3m-1` replaces `3m` and `6m+1`
replaces `6m`, and similarly in the other three). Rotations preserve the
sorted gap multiset, so the swapped circuit spells a different rotation
class. Hence `G_15(D(S_m))` has at least two Eulerian circuits. (This
proposition does not use Theorem U; the swap is exhibited directly.) ∎

Verifier [D] checks this specific swap at `m = 182` exactly (the swapped
edge sequence is not a rotation of the original). Since `S_m ∈ T_16` for
`m ≥ 182` by (I-K14F) (its `15`-windows repeat: the literal `A^15` occurs in
the long runs), `E_15 ∩ T_16 ⊊ T_16` (modulo the `REFL` reading).
Also `H_inv ∩ T_16 = ∅` (k14 Lemma 4.2: `H_inv` requires distinct
`15`-windows, i.e. `k* ≤ 15`), so the enlargement is exactly the new
coverage inside `T_16` proved here. **Open:** all of `T_16 \ E_15` (words
whose `G_15` has ≥ 2 Eulerian circuits, including both marker families);
no decoder there is proved. The k16 twelve-marker family is
**not** assessed here (context only).

## 8. Finite verifier

`python3 docs/research/verify_506_x10_euler.py` (standard library and
`fractions` only; exact arithmetic; no randomness; no floating point in any
decision or printed value). It checks:

- [A] the exact constants and gates of Theorem E at exponent `u+1`:
  `69/100 < ln 2 < 7/10` from the `atanh(1/3)` series, `e^2 < 8`, the slope
  and value-at-`u=3` checks for `9000(u+23) ≥ C_B(32 + u)ln2` with
  `C_B = 8·225·(59/56)^30 + (8/3)(59/56)^15`, `60·4^15 ≤ 10^11`, and the
  `N*` scale comparisons giving `C_eu = 5·10^18` (the factor `5` is (I-YARD),
  imported, not recomputed);
- [B] the BEST count `Φ` (exact determinant over `Fraction`) against
  brute-force rotation-class enumeration and against the adjacent-swap
  predicate on all primitive binary words of lengths `4..9` at orders
  `2..4` (2,886 cases: `Φ = 1` iff brute count `= 1` iff predicate unique);
- [C] the adjacent-swap predicate against `Φ` on all primitive ternary
  words of lengths `3..7` (9,528 cases);
- [D] the witness `S` of Section 6 on its literal string: length `428`,
  primitivity, letter counts, `k* = 214` (rolling codes), `R1mult` failure
  (maximum `6` at `CCGGGCGG`), exactly nine unique `9`-mers each with
  `W > 1/20` (minimum `34294505102573/314928000000000`), longest `G`-run
  `≤ 6`, period defects `≥ 2`, the Lemma W1 pattern on `G_15` (one `u`, one
  `w`, two 15-edge detours of multiplicity `1`, 199 edges of multiplicity
  `2`, no loops), the exact adjacent-swap scan (400 excursion candidates +
  79,600 pair candidates, all rotations), and the marker-family excursion
  swap at `m = 182` (a non-rotation);
- [E] the Bertrand prime bound `4L^2 < p ≤ 8L^2` on finite instances
  (`L ∈ {15,16,100,428}`, deterministic sieve) and the hash test's
  no-false-witness property on unique binary words (1,552 cases, bases
  `2,3,5,7`; the dead rotation-hash computation noted by the audit has
  been removed, repair R8 — the normalised rotation set actually used
  is unchanged);
- [F] literal `A`-power words (`A^15` occurs in the marker word);
- [G] the integer `r(L,u)` formula and runtime-ratio algebra on samples
  (the for-all-`u,L` inequalities are proved in Sections 3–4; samples are
  evidence only).

These finite checks are evidence for the statement of Theorem U on the
listed cases; connectivity is proved in
[x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C (Section 2).
Recorded output
2026-12-13 (re-run after repairs R1--R6, R8; check count unchanged):

```
[ok] [A] constants and gates at exponent u+1
[ok] [B] BEST/brute/adjacent-swap agreement (binary, 2886 cases)
[ok] [C] ternary adjacent-swap agreement (9528 cases)
[D-part] witness membership data ok; minW = 34294505102573/314928000000000 ; R1mult blocker vertex CCGGGCGG mult 6
[ok] [D] witness E15 structural pattern (u = GCGCCGCGGCCGCG , w = CCGCGCGCCGCCGC )
[ok] [D] witness swap scan: excursions 400, pairs 79600, all rotations
[ok] [D] marker family lies outside E15 (finite instance m=182)
[ok] [E] prime bound (finite instances)
[ok] [E] hash no-false-witness on unique words (1552 cases)
[ok] [F] literal A-power words
[ok] [G] runtime algebra samples
OK: all x10-euler checks passed (17013 checks)
```

## 9. Limitations and failed approaches

- **Theorem U is unconditional (primitive form).** Section 2 proves the
  local agreement-increasing moves in all cases (clean single-block move
  with corrected three-boundary counting, repair R1; unclean cases by
  bubbling, or by the pair swap when `g = wprev`, repair R2 local form)
  and the path lemma; connectivity of the labelled swap graph is proved
  in [x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C (audited
  in [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md)). What
  remains unproved is termination of the specific Lemma Move iteration
  (agreement is increased from the start of the current shortest cycle
  excursion, which changes from step to step, and no global monotone
  potential is established here); Theorem U uses only a swap path, so
  this does not affect Theorems U/E. The auditor's suggested two-block
  transposition is not used: it changes four boundary pairings, and `M`
  need not drop (finite census in the audit packet's working notes; the
  single-block move above is the corrected local step). Finite evidence
  [B][C] supports the criterion (12,414 cases).
- **Hashing introduces randomness into the branch** (bases recorded in the
  certificate; verifier deterministic given the certificate). Completeness
  is unaffected (no false witnesses); soundness budgets `2^{-(u+1)}` for
  collisions. Deterministic exact evaluation of the same test in `O(nL)`
  was not found (BEST determinant is `Θ(V^3)`); a deterministic
  `O(L)`-per-candidate rotation check via suffix structures was not
  developed here.
- **Slice scope only.** `(P-sound)` is proved at `B = L` as in Theorem I;
  full `(P-sound)` for `B > L` is open (conditional strong-guard route in
  [x10-decoder-506.md](x10-decoder-506.md) Theorem F12 is not claimed here).
- **`T_16 \ E_15` is open**, including both marker families. No decoder
  there is proved; no general lower bound is claimed.
- **`REFL` remains a recorded reading** (assumption), inherited from the
  audited k14 note; `RES` membership in Theorem W is modulo it.
- Failed approaches recorded: BEST-determinant uniqueness test
  (`Θ(L^3)`, breaks uniform `O(nL)`); suppression/core-collapse predicates
  (refuted by the `AABBA`/`AAABAB` small cases in exploration: core
  distinct-degree conditions do not characterise `Φ = 1`); single-vertex
  excursion reorderings as the only alternative (refuted by pair swaps);
  windows of four consecutive branch visits as candidates (refuted at
  `ABACBC`, verifier-scale exploration).
- Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone
  completion.

## Ledger

- **Question.** Repair the proof of Theorem U in the unique-Eulerian-circuit
  note (audit PASS with repairs R1--R6, R8; R2 load-bearing) so it can be
  merged into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`,
  Goal B): (1) prove the order-15 inversion branch with global Eulerian
  uniqueness decodes `E_15` within the scope lock (neither `h` nor `B`
  known, `N_A ≤ C N*` uniformly, worst-case `O(nL)`); (2) decide whether
  `E_15 ∩ RES \ H_R1 ∩ {k* ≥ 16}` is nonempty at `L ≥ 400` with an explicit
  literal witness; (3) describe the covered part of `T_16`. Definitions
  (`RES`, `H_R1`, `k*`, `A_dag`, recorded `REFL` reading) as merged.
- **Result.** (1) **Proved modulo the recorded imports and the `REFL`
  reading** (Theorem E): the modified branch is promise-certified on
  `E_15` at `C_eu = 5·10^18`, gate `T_inv(u+1,L)`, `O(nL)` worst-case
  (Theorem V with explicit charges, including the corrected sieve
  decomposition `≤24L^2`, repair R8, and the fixed Hierholzer discipline
  and tag-18 envelope ordering, repairs R3/R4). Theorem U is proved here
  (primitive form, repair R2b): Section 2 local moves in all cases and
  the path lemma, with connectivity of the labelled swap graph supplied
  by Theorem C of [x10-euler-conn2-506.md](x10-euler-conn2-506.md)
  (independently audited in
  [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md)).
  (2) **Nonempty** (Theorem W, unconditional modulo the recorded `REFL`
  reading; does not use Theorem U): literal witness at `L = 428` in
  `E_15 ∩ RES \ H_R1 ∩ {k* ≥ 16}`, `k* = 214`. (3) Covered part is
  `E_15 ∩ T_16` (nonempty by Theorem W, strict
  in `T_16` by the marker exclusion now with the four-case gap check,
  repair R6); `T_16 \ E_15` open. Status lines updated (repair R5: merged
  k16 note audited PASS with repairs; Theorem SG OPEN). No milestone
  completion, no general lower bound.
- **Epistemic class.** Analytical research note; connectivity imported
  audited ([x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C,
  [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md)); not
  Lean-checked. Theorem W proved modulo labelled audited imports and
  the recorded `REFL` reading. Theorem U (primitive) and Theorem E
  proved modulo the labelled audited imports of Section 1
  (BEST/Bertrand/linear-sieve cited as external standard; BEST used only
  for the count interpretation). Finite checks are exact computations,
  evidence only.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `X10'`
  slice `h = L` for soundness; single-strand oriented uniform-start reads;
  Definition P/V and `N*` as in composition3; the imported audited
  statements of Section 1.1 at their scopes; the recorded `REFL` reading;
  and connectivity of the labelled swap graph (Theorem C of
  [x10-euler-conn2-506.md](x10-euler-conn2-506.md), Section 2) for
  Theorems U/E.
- **Evidence.** Proofs in Sections 2--7 (Theorem U via Lemma Move + path
  lemma + Theorem C connectivity; Theorem V work charges; Theorem W via
  Lemma W1 and exact witness checks); verifier [A]--[G] of Section 8
  (17,013 exact checks: gates at `u+1`, BEST/brute/swap agreement on
  12,414 small cases, full witness membership including `W` minima and
  the 80,000-candidate swap scan, marker exclusion instance, prime bound,
  hash no-false-witness); audit verifier rerun budget is the audit note's
  (16,758 checks); `python3 scripts/check-research-docs.py`.
- **Failed approaches.** The original Case 1 pairing restoration
  (disconnects in general; auditor's `AABABB` mechanism) and the
  auditor's two-block transposition as a standalone `M`-drop (four
  boundary pairings change; `M` can stay equal — corrected here to the
  single-block move, whose third boundary pairing already disagreed by
  injectivity); the original Case 2 rotation paragraph (gaps (a)--(c) of
  the audit); BEST determinant (`Θ(L^3)`); core-collapse distinct-degree
  predicates (small counterexamples); consecutive-branch-visit windows
  (counterexample `ABACBC`); deterministic exact rotation checks in
  `O(1)` per candidate via suffix structures (not developed; hashing
  with recorded bases used instead). Global termination of the
  agreement-increasing iteration resisted the potentials `M`, shortest
  cycle length, and fixed-start agreement tried in this packet;
  connectivity was later proved by contraction induction in
  [x10-euler-conn2-506.md](x10-euler-conn2-506.md) (termination of the
  specific iteration remains open and is not needed).
- **Recommended next packet.** (a) Resolve `REFL` by a
  proved definition (blocks the `RES` caveat in Theorem W); (b) attack
  `T_16 \ E_15`; (c) deterministic `O(nL)` exact rotation checking to
  remove branch randomness; (d) full `(P-sound)` for `B > L` (Theorem SG
  now OPEN; not claimed here).
- **Audit repair table.**

  | Audit item | Change in this repair |
  |---|---|
  | R1 (Case 1) | Auditor's two-block transposition replaced by the single-block `B*` move (Lemma Move, clean case): three boundary pairings, third already disagreeing by injectivity, `M` non-increasing; connectivity discharged later by Theorem C of [x10-euler-conn2-506.md](x10-euler-conn2-506.md) |
  | R2 (Case 2) | Local moves proved in both subcases (`g != wprev` bubbling; `g = wprev` pair swap); connectivity discharged later by Theorem C of [x10-euler-conn2-506.md](x10-euler-conn2-506.md) (audited) |
  | R2b (stabilisers) | Theorem U restricted to primitive type circuits (the branch primitivity-checks) |
  | R3 (Hierholzer) | Fixed discipline stated identically for branch and verifier (increasing-code adjacency, stack order) |
  | R4 (tag 18) | Tag 18 registered as envelope extension (tag-17 pattern); gate rejection before base entries read; `r`/base header caps before payload |
  | R5 (stale status) | k16 note described as audited PASS with repairs (merged); Theorem SG marked OPEN (Lemma CV refuted); base line updated |
  | R6 (marker gaps) | Four-case sorted-gap check added to the marker exclusion proposition |
  | R8 (sieve/dead code) | Linear-sieve count decomposed (`≤8L^2` init + marks + lists `= ≤24L^2`); dead `rot_hashes` computation removed from verifier [E] |

- **Branch and commit.** Branch `research/506-s50-eulerfix-20261213`,
  based on `origin/research/506-s50-euleraudit-20261213` at `71c67dbb`
  with `origin/optimal-noisy` merged (signed). Files changed by this
  packet: `docs/research/x10-euler-506.md`,
  `docs/research/verify_506_x10_euler.py` (signed commits, no merge
  into `main`, no GitHub post).
