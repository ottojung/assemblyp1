# The `X10'` remainder after `E_16`: exact members in `NP1-home cap E_16` and in the `SUPERLIN` piece, a witnessed `E_16 cap T_16 \ E_15` at `L = 400`, and exact obstructions for sparse order-`k(L)` inversion and alignment on the frontier `T_16 \ E_16` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4 and O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1; independently audited in
[x10-remainder-audit-506.md](x10-remainder-audit-506.md) (PASS with repairs
R-1--R-4, applied here); not Lean-checked.** Session 50,
2026-12-13, branch `research/506-s50-x10rem-20261213`, based on
`origin/optimal-noisy` at `18df9b7a` (which contains
[x10-t16-506.md](x10-t16-506.md) and its audit
[x10-t16-audit-506.md](x10-t16-audit-506.md), merge 139). This packet takes
up the t16 audit's recommendations (a), (b), (c) in order, for the
remainder of the verified cover after repair R1 of that audit (its
Section 6): `(T_16 \ E_16)` together with the `NP1-home` and `SUPERLIN`
pieces intersected with `E_16^c`.

* **(a) Both intersections are nonempty (Theorems A1, A2, proved here).**
  The `L = 2000` word `S_NP` (one defect from `AC`-periodic, Section 3)
  lies in `P cap E_16`, where `P = {k* >= 16} cap (NP1-home \ A)` is the
  NP1-home remainder piece, and the literal word `S_SING` at `L = 400`
  (a letter of multiplicity 1, Section 3) lies in `U cap E_16`, where
  `U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A])`. Hence neither
  `E_16^c` intersection in the audit's R1 display can be dropped: the
  `E_16` branch genuinely shrinks the NP1-home and SUPERLIN pieces, and
  the exact remainder must keep the subtractions. (This resolves the
  audit's alternative "prove the intersections empty" in the negative,
  by exact members.)
* **(b) `E_16 cap T_16 \ E_15` is nonempty at `L = 400` (Theorem B,
  proved here modulo the recorded `REFL`/`C2odd`/`C3neq` readings).** The literal word
  `S400 = A^15 X A^15 Y` of Section 4 (blocks `X, Y` of length 185 over
  `{C,G}` differing in exactly one position) is primitive, has
  `k* = 200`, lies in `RES \ H_R1` (modulo the recorded readings,
  exactly as in the audited euler witness), has `Phi_16 = 1` by the
  two-detour Lemma W1 (finite shape check), and `Phi_15 > 1` by an
  explicit adjacent excursion swap at `A^14` (finite exact check). So
  the order-16 Eulerian branch of [x10-t16-506.md](x10-t16-506.md)
  Theorem E16 covers new `T_16` words at decoder lengths, witnessed.
* **(c) Two exact obstructions on the frontier `T_16 \ E_16` (proved
  here).** (i) No *exact-recovery spectrum-estimate* branch whose order
  `k = k(L)` is a function of `L` (dense tensor inversion, or its sparse
  union-bound variant, with the Lemma 3.1 gate) is `(P-complete)` on
  all of `T_16` at a gate `<= C N*` with `C` independent of `L`
  (Theorem C1): the four-marker family forces `k > m` at `L = 11m`,
  where the Bernstein gate coefficient `C_B(k) >= 8k^2 alpha^{2k}` has
  already driven gate/`N*` above `10^6` at `m = 182` (verifier [A]) and
  to infinity with `m`. (ii) The alignment statistic cannot cover the
  marker part of the frontier: every four-marker word `S_m` (`m >= 182`)
  fails hypothesis `(H)` (`W_1(S_m) > L/10`, Theorem C2), and the
  alignment branch is `(P-complete)` only on `(H)`. Both obstructions
  are for the named method families only, **not** general lower bounds:
  read-dependent order choice, likelihood statistics without exact
  `D_k` recovery, and other non-spectrum statistics are not ruled out.

**No decoder on all of `T_16 \ E_16` is proved.** The remainder after
this packet is stated exactly in Section 6. No milestone completion and
no general lower bound is claimed. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript
change.

Companion finite verifier:
[`verify_506_x10_remainder.py`](verify_506_x10_remainder.py)
(standard library only; exact integer and `Fraction` arithmetic; no
randomness; no floating point in any decision or printed value; about
4 seconds). Recorded output is in Section 7.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit
PASS, at that scope), **verified finite** (exact bounded computation;
evidence only), **open**, **conjecture** (labelled).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `alpha = 59/56`,
`L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P
and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1,
1.2, 3.2 (imported audited). `[S]` is the rotation class of the circular
word `S`. For `k >= 9`, `H^(k) = {S in H_10 : the L cyclic k-windows of
S are pairwise distinct}`, `k*(S) = min{k >= 9 : S in H^(k)}` (for
`L >= 9`), `E_k` is the order-`k` Eulerian class of
[x10-t16-506.md](x10-t16-506.md) Section 2, and `Phi_k(S)` is its BEST
count there. `T_16 = {S in RES \ H_R1 : k*(S) >= 16}` for `L >= 400`,
with `RES`, `H_R1`, `A_dag`, `SUPERLIN`, `NP1-home` as in Section 1.
`A = (H_V u H_ACAG^bal) u A_dag u H_R1`,
`P = {k* >= 16} cap (NP1-home \ A)`,
`U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A])`, following the merged
decoder-half cover and the t16 audit's Section 6.

- **Theorem A1 (proved here).** The word `S_NP` of Section 3.1
  (`L = 2000`, one defect from `AC`-periodic) lies in `P cap E_16`.
  In particular `NP1-home cap E_16` and `P cap E_16` are nonempty at
  `L = 2000`.
- **Theorem A2 (proved here).** The literal word `S_SING` of Section 3.2
  (`L = 400`, letter counts `A:30, C:165, G:204, T:1`) lies in
  `U cap E_16`. In particular the SUPERLIN remainder piece meets
  `E_16` at `L = 400`.
- **Theorem B (proved here modulo the recorded `REFL`/`C2odd`/`C3neq` readings).** The
  literal word `S400` of Section 4 lies in `E_16 cap T_16 \ E_15` at
  `L = 400`: `Phi_16(S400) = 1`, `Phi_15(S400) > 1`, `k*(S400) = 200`,
  `S400 in RES \ H_R1` modulo the recorded readings.
- **Theorem C1 (proved here modulo imports; obstruction for the named
  family).** No exact-recovery spectrum-estimate branch with order
  `k(L)` a function of `L` (Definition in Section 5.2) is
  `(P-complete)` on `T_16` with gate `<= C N*` uniformly in `L` for any
  fixed `C`.
- **Theorem C2 (proved here; obstruction for the alignment statistic).**
  For every `m >= 182` the four-marker word `S_m` fails `(H)`:
  `W_1(S_m) > L/10` at `L = 11m`. Hence the alignment branch does not
  cover the marker part of `T_16 \ E_16`.
- **Census (verified finite).** Binary `L = 17, 18`: every word with
  `k* >= 16` (272, resp. 396 words) lies in `E_15 cap E_16`
  (verifier [C]; `L = 19, 20` rows imported from the t16 verifier's
  recorded table). Marker family at `m = 16`: not in `E_15, E_16, E_17`
  by explicit swap witnesses (verifier [G]).

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM
`O(nL)` for `n >= 1` including preprocessing and output). This packet
works in the `X10'` slice `h = L` for soundness, as every audited
predecessor does; gap-map leaves O4 and O5
([m2-gap-map-506.md](m2-gap-map-506.md) Sections O4, O5) are the decoder
remainder at `B = L` and its slice `(P-sound)`.

### 1.1 Imports used in proofs

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-YARD) | `N*` monotone in `B`; `10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)` | composition3 `X5`(1)(3) via t16 Section 1.1 | imported audited |
| (I-DEF) | `H_10`, `RES`, `A_dag` (with weight `W`), `H_V`, `H_ACAG^bal` (`L>=1600`), `NP1-home` (`L>=2000`: `S_x = V_{x mod p}` off at most one position, `V` of minimal cyclic period `p`, `p|L`, `2p<=L`, `p<=H_max=sqrt(L/lnL)`), `SUPERLIN = SING u C2odd u C3neq u REFL` (`SING` = a letter of multiplicity 1), `H_R1`/`R1mult` (multiplicity reading), `COVER_anchor` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + reaudit PASS; [x10-decoder-506.md](x10-decoder-506.md) Section 2; [x10-decoder-half-506.md](x10-decoder-half-506.md) Sections 0.3, 2, 5.3 | imported audited definitions |
| (I-EUL) | Theorem U (adjacent-swap criterion, primitive form), Lemma W1 shape (two-detour graph), BEST count interpretation `Phi` | [x10-euler-506.md](x10-euler-506.md) Sections 2, 2.3, 6.1 + [audit](x10-euler-audit-506.md); Lemma W1 is re-proved here as Lemma 2.1 | imported audited; Theorem U unconditional via connectivity in [x10-euler-conn2-506.md](x10-euler-conn2-506.md) |
| (I-T16) | `E_k` classes, Proposition 2.1 (`E_k subset E_{k+1}`), Theorem E16 branch (tag 20, slice `(P-sound)` on `E_16`), Theorem O16, remainder display after audit repair R1 | [x10-t16-506.md](x10-t16-506.md) + [audit](x10-t16-audit-506.md) PASS with repairs R1-R8 (applied) | imported audited |
| (I-K16) | four-marker family `S_m` (`C` at `{0,m,4m,10m}`, `A` elsewhere, `L = 11m`): `S_m, rev S_m in T_16` for `m >= 182` (modulo `REFL`), `[S_m] != [rev S_m]`, `D_j(S_m) = D_j(rev S_m)` for `j <= m`, `k*(S_m) >= 6m-1` | [x10-k16-506.md](x10-k16-506.md) Section 3.1, Theorem B (audited PASS R-1..R-11) via t16 (I-K16) | imported audited at its scope |
| (I-FE) | order-`k` inversion lemma: `Var(T_c) <= k^2 alpha^{2k}/L`, `|T_c| <= alpha^k`, Bernstein at deviation `1/(2L)`, gate `n >= C_B(k) L (ln2)(v+2k+1)` with `C_B(k) = 8k^2 alpha^{2k} + (8/3) alpha^k` | [x10-t16-506.md](x10-t16-506.md) Lemma 3.1 + audit | imported audited |
| (I-H) | hypothesis `(H)`: `max_{1<=d<L} W_d(S) <= L/10` with `W_d(S) = sum_x beta^{H_{k_a}(x,d)}`, `k_a = max(1,ceil(ln L))`, `beta = 29/813`; alignment branch `(P-complete)` only on `(H) cap {L>=100}` | [full-read-dispatch-506.md](full-read-dispatch-506.md) Sections 0, 4 | imported audited |

The recorded `REFL` reading (k14/euler notes, carried by (I-DEF)): no
definition of `REFL` is proved in the repository; every word below
proved to avoid `REFL` has all letter counts outside `{1,2,3}`, so the
reading excludes it. The same caveat applies to `C2odd` and `C3neq`: no
proved definition of either is in the repository either, and the exclusion
of `S400` from them uses the recorded count-2 and count-3 readings (a
letter count in `{2}` resp. `{3}`), which its letter counts
`30, 179, 191, 0` also exclude. Theorems A1 and A2 do not depend on these
readings (A1 is about `NP1-home`, A2 is via the explicit `SING`
component); Theorem B's `RES` membership does, exactly as the audited
euler witness's does.

## 2. Two uniqueness lemmas

**Lemma 2.1 (W1 two-detour; proved here, same proof as
[x10-euler-506.md](x10-euler-506.md) Lemma W1).** *Let `G` be a directed
Eulerian multigraph whose distinct edges form a directed cycle split at
vertices `u != w` into a path `Q` from `w` to `u` and two internally
disjoint directed paths `D1, D2` from `u` to `w`, every other vertex
having distinct indeg = outdeg = 1, `u` having distinct indeg 1 and
outdeg 2, `w` having distinct indeg 2 and outdeg 1. If edges of `Q` have
multiplicity 2 and edges of `D1, D2` multiplicity 1, then `G` has
exactly one Eulerian circuit up to rotation (as a type sequence).*

*Proof.* At every vertex except `u` the outgoing type is forced; at
`u` the outgoing types are the first edges of `D1, D2`, each used once.
Hence every Eulerian type circuit is, starting at `w`, `Q D_a Q D_b`
with `{a,b} = {1,2}`. The two orders are rotations of each other by the
block `|Q D_1|`. `[]`

**Lemma 2.2 (S single-branch repeated excursions; proved here).** *Let
`G` be a directed Eulerian multigraph and `C` a primitive Eulerian
circuit spelling a word `S`. Suppose exactly one vertex `u` has
distinct outdegree `> 1` (in our uses, distinct outdegree 2), every
other vertex has distinct outdegree 1, and the `u`-excursions of `C`
(as type sequences) consist of `m >= 1` copies of one block `P` and at
most one further block `D`. Then `C` is the unique Eulerian circuit of
`G` up to rotation.*

*Proof.* Every vertex `v != u` has exactly one outgoing edge type, so
in any Eulerian circuit the successor of every edge with tail `!= u`
is forced as a type. Fix an Eulerian circuit `C'`. Its `u`-excursions
are trails from `u` back to `u` whose internal vertices are `!= u`;
each internal step is forced by the outgoing type at the current
vertex, and the first step is one of the (distinct) outgoing types at
`u`. Hence each `u`-excursion of `C'` coincides as a type sequence
with the excursion of `C` beginning with the same outgoing type at
`u`: following forced types from an edge of `C` stays inside that
edge's `C`-excursion until it returns to `u`, because `C`'s excursion
has no internal `u`-vertex and internal vertices have their unique
`C`-successor forced. So the multiset of `u`-excursion types of `C'`
equals that of `C`: `m` copies of `P` and at most one `D`. The cyclic
type sequence of `C'` is the concatenation of these blocks in some
cyclic order; with all but at most one block equal to `P`, every such
concatenation is a rotation of that of `C` (the position of the single
possibly-distinct block among identical `P` blocks does not change the
cyclic sequence; with no `D` block all blocks are `P`). Hence `C'` is
a rotation of `C`. `[]`

Both lemmas are used only through finite checks of their hypotheses on
literal words (verifier [D], [E], [F]); the checks are exact.

## 3. (a) The NP1-home and SUPERLIN pieces meet `E_16`

### 3.1 Theorem A1: an `NP1-home` member in `E_16` at `L = 2000`

Let `L = 2000` and

```
S_NP(x) = G if x = 0, A if x even nonzero, C if x odd   (x in Z_L),
```

i.e. the `AC`-periodic word with the single defect `A -> G` at position
0. Verifier [E] checks each item below exactly.

*Membership in `NP1-home`.* `p = 2` divides `L`, `2p = 4 <= L`, `V = AC`
has minimal cyclic period 2, off exactly one position `S_NP` agrees
with `V_{x mod 2}`, and `p <= H_max`: `2 <= sqrt(L/ln L)` iff
`4 ln L <= L`, and `ln 2000 < 11 ln 2 < 77/10` (since `2000 < 2^11` and
`ln 2 < 7/10`, verifier [H]), so `4 ln 2000 < 31 <= 2000`. `S_NP` is
primitive: `G` occurs once, so any period would repeat `G`.

*Not in `A`.* (i) Not `A_dag`, directly: the unique cyclic 9-mers are
the 9 windows containing `G`, and the minimum exact weight over them
is `167132989440001/10077696000000 > 1/20` (verifier [E]; this is also
Proposition N of the anchor note, imported, but the direct computation
is stronger). (ii) `R1mult` fails on `G_9(D_9(S_NP))`: the 8-mers
`ACACACAC` and `CACACACA` each have total non-loop out-multiplicity
996 > 1 (verifier [E]). Hence `S_NP notin H_R1` and
`S_NP notin H_V` (whose definition contains `R1` as a conjunct at
`L >= 100`). (iii) Not `H_ACAG^bal`: the letter `G` occurs once,
whereas that class needs every block `>= ceil(L/8) = 250`.

*`k* >= 16`.* The two alternating 15-mers occur `~1000` times each, so
the 15-windows are not pairwise distinct (verifier [E]).

*Membership in `E_16`.* In `G_16(D_16(S_NP))` the vertices are the
15-mers in the support (17 vertices; 18 edge types): the two periodic vertices
`alpha = (AC)^7 A`, `gamma = (CA)^7 C`, and the 15 defect vertices
containing `G` (the 16 defect 16-mer edges). The distinct-outdegree of `alpha` is 1 (successor
forced to `gamma`); every defect vertex has distinct outdegree 1
(forced successor along `S_NP`). The unique branch vertex is `gamma`:
its occurrences at odd positions `x` with the 15-window at `x` avoiding
position 0 total 993; all but one (at `x = 1985`, followed by the defect
letter `G`) are followed by the periodic letter `A`. Its excursions in
`S_NP` are therefore 992 copies of the 2-edge periodic block
`gamma -> alpha -> gamma` and one 16-edge defect block through the
`G`-windows back to `gamma` (verifier [E] counts 993 occurrences and
the block histogram `{2: 992, 16: 1}`). By Lemma 2.2, `G_16` has one
Eulerian circuit up to rotation: `S_NP in E_16`.

Hence `S_NP in P cap E_16`, proving Theorem A1. In particular the
first candidate one might try, `A^{L-1} B`, does **not** witness this:
it lies in `H_R1 subset A` (its `G_9` non-loop out-multiplicities are
`<= 1`), so it is outside `P`; the alternating base `AC` with a fresh
defect letter is what escapes `H_R1` while keeping the single-branch
structure (Section 8).

### 3.2 Theorem A2: a `SUPERLIN` member in `E_16` at `L = 400`

Let `S_SING` be the literal word (line breaks every 66 characters):

```
AAAAAAAAAAAAAAACGGGGGCGGGCCCGGCGGGGCCGGGCGCGGCCCCCGCCCGGCGCCCTCGGG
GGGCGGGCGGGCCGCGCGGGGGCCGGGGGCGGGGGCCGGGCGGGCGGCGCCCCCCGCCCGGGCCGG
CCCCCGGGGGGCCCGGCCCGGCGCGGCCGCGCGGCCCCGGCCCGCGGCGCCCGCGGGCGCGGGCGG
CGAAAAAAAAAAAAAAACGGGGGCGGGCCCGGCGGGGCCGGGCGCGGCCCCCGCCCGGCGCCCCCG
GGGGGCGGGCGGGCCGCGCGGGGGCCGGGGGCGGGGGCCGGGCGGGCGGCGCCCCCCGCCCGGGCC
GGCCCCCGGGGGGCCCGGCCCGGCGCGGCCGCGCGGCCCCGGCCCGCGGCGCCCGCGGGCGCGGGC
GGCG
```

It has the form `A^15 X' A^15 Y` with `X', Y` of length 185 differing
in exactly one position (block position 46, where `X'` carries the
unique `T` and `Y` carries the flipped `C/G` letter); the verifier
asserts this structure on the literal and checks every property below
on the literal itself. Letter counts are `A:30, C:165, G:204, T:1`.

*Membership in `U`.* `T` has multiplicity 1, so `S_SING in SING subset
SUPERLIN` (by the explicit component definition, no `REFL` reading
needed). `L = 400 < 2000`, so `NP1-home` is empty at this length and
`S_SING notin NP1-home`. Not in `A`: `R1mult` fails (131 vertices have
non-loop out-multiplicity `>= 2`; verifier [F]), so not in `H_R1` and
not in `H_V`; `H_ACAG^bal` is empty at `L = 400 < 1600`; and
`S_SING notin A_dag`: the minimum exact anchor weight over its 11
unique 9-mers is `43484882615767/839808000000000 > 1/20` (argmin
`GCGCCCTCG`, verifier [F]). The 15-windows repeat (the two blocks
share long stretches), so `k* >= 16` (verifier [F]).

*Membership in `E_16`.* `G_16(D_16(S_SING))` has the Lemma 2.1
two-detour shape: one branch vertex `u` (distinct outdegree 2, indegree
1), one `w` (indegree 2), `|Q| = 184` edges of multiplicity 2, and two
detours of 16 edges each of multiplicity 1 (verifier [F] checks the
partition of distinct edges, internal disjointness, and
multiplicities exactly). By Lemma 2.1 the circuit is unique up to
rotation: `S_SING in E_16`.

Hence `S_SING in U cap E_16`, proving Theorem A2.

**Corollary (exactness of audit repair R1).** Since
`P cap E_16 != empty` and `U cap E_16 != empty`, the remainder display
of the t16 audit (its Section 6) cannot be simplified by dropping
`E_16^c` from either piece. Both intersections in that audit's
assignment argument are realized by literal words.

## 4. (b) A witness in `E_16 cap T_16 \ E_15` at `L = 400`

Let `S400` be the literal word (line breaks every 66 characters):

```
AAAAAAAAAAAAAAACGCGGCCCCGGCCGGCCGCCGGCCGGGCGGCCCGGCGCGGCGGGGGCCGGC
CCGGGGCCCGCGGCGGGCGCCCGCCGCGGCCGCGGCGGGCGCGCGGCGGCGCGCGCGGGCGCGCCC
CCCCCGCGCCGGCGCCGGGCCGGCGCGCCCGGCCCGGCGCGCGCGGCGCCGGGGGCGGGGCGCCGC
GCAAAAAAAAAAAAAAACGCGGCCCCGGCCGGCCGCCGGCCGGGCGGCCCGGCGCGGCGGGGGCCG
GCCCGGGGCCCGCCGCGGGCGCCCGCCGCGGCCGCGGCGGGCGCGCGGCGGCGCGCGCGGGCGCGC
CCCCCCCGCGCCGGCGCCGGGCCGGCGCGCCCGGCCCGGCGCGCGCGGCGCCGGGGGCGGGGCGCC
GCGC
```

i.e. `S400 = A^15 X A^15 Y` where `X, Y` are length-185 words over
`{C,G}` differing in exactly one position (block position 62; the
verifier asserts this structure on the literal). Letter counts:
`A:30, C:179, G:191, T:0`. Every property below is checked exactly by
verifier [D] on this literal.

*Primitivity and `k*`.* `S400` is primitive (prefix-function check in
the verifier via divisor periods). `k*(S400) = 200`: the 15-windows
repeat (block stretches repeat), and the cyclic windows first become
pairwise distinct at `k = 200` (verifier [D] checks every
`k = 9..200`). In particular `k* >= 16`.

*In `E_16`.* `G_16(D_16(S400))` has the Lemma 2.1 shape with
`u = CGGCCCGGGGCCCGC`, `w = GCGGGCGCCCGCCGC`, `|Q| = 184` multiplicity-2
edges and two 16-edge multiplicity-1 detours (the windows covering the
single differing block position, in `X` and in `Y` respectively); all
other vertices have distinct indeg = outdeg = 1. By Lemma 2.1,
`Phi_16 = 1`: `S400 in E_16`. (Mechanism: at order 16 the block
difference is isolated in two detours between the same pair of branch
vertices, and the two detour orders are rotations of each other.)

*Not in `E_15`.* In `G_15(D_15(S400))` the vertex `A^14` occurs at
positions `0, 1, 200, 201`. The adjacent excursion swap of the blocks
starting at positions 0 and 1 (the single loop edge `A^15` at position
0, and the long excursion from position 1 through the `X` block to
position 200) is an Eulerian circuit of `G_15` (same 15-mer multiset;
verifier [D] rebuilds it and checks the multiset equality) whose
spelled word is not a rotation of `S400` (verifier [D] checks
non-membership in the doubled word). Intuitively it moves one `A`
across the `X` block, changing the `A`-run lengths `(15,15)` to a
non-rotationally-equal distribution. Hence `G_15` has at least two
circuit classes and `Phi_15(S400) > 1`: `S400 notin E_15` (the circuit
`S400` is primitive, so its class contributes 1 to `Phi_15`).

*In `RES \ H_R1` (modulo the recorded readings).*
`R1mult` fails: vertex `A^8` in `G_9` has the loop `A^9` plus the
non-loop edge `A^8 C` with multiplicity 2 (one per block), total
non-loop out-multiplicity `2 > 1`. Hence `S400 notin H_R1` and
`S400 notin H_V` (R1 conjunct at `L >= 100`). `H_ACAG^bal` is empty at
`L = 400 < 1600` and `NP1-home` is empty at `L = 400 < 2000` by their
stated scopes. Letter counts `30, 179, 191, 0` have none in `{1,2,3}`,
so `S400 notin SING u C2odd u C3neq` under the recorded count readings;
exclusion from `REFL` is exactly the recorded reading (assumption,
Section 1.1). `S400 notin A_dag`:
it has exactly 9 unique cyclic 9-mers (the windows covering the
differing position, up to collisions in the `{C,G}` blocks), and the
minimum exact anchor weight is
`150697253324563/1679616000000000 > 1/20` (argmin `GGCCCGCGG`).
With `RES = H_10 \ [COVER_anchor u SUPERLIN u A_dag]` this gives
`S400 in RES \ H_R1` modulo the recorded readings, and with `k* = 200 >= 16`,
`S400 in T_16`.

This proves Theorem B. Two remarks. First, the construction differs
from the runs-based words of the failed `L = 400` search recorded in
[x10-t16-506.md](x10-t16-506.md) Section 6: with only 9 unique 9-mers,
each having a near-mate in the other block plus `{C,G}`-block
neighbours at small Hamming distance, every unique 9-mer's weight
exceeds `1/20`. Second, at order 15 the same word has exactly two branch vertices
(`A^14` and one further vertex, from the distinct-outdegree histogram
of `G_15`), which is why the order-16 detour isolation does not descend
to order 15: at order 16 the vertex `A^15` occurs once per block with
two excursions whose swap is a rotation, while at order 15 each block
contributes two `A^14` occurrences and the loop/long excursion swap
above is visible.

## 5. (c) The frontier `T_16 \ E_16`: census, and two obstructions

### 5.1 Exact census for small `L`

Verifier [C] recomputes the binary census at `L = 17, 18`: 272 and 396
primitive words have `k* >= 16`, and every one has
`Phi_15 = Phi_16 = 1` (exact BEST determinants). The t16 verifier's
recorded table for `L = 19, 20` (1,216 and 2,200 words, same
conclusion) is imported audited finite evidence. So at binary lengths
`<= 18` the frontier `T_16 \ E_16` is empty (structural statement
only; `SHORT` is the scheduled decoder below 400 in any case). At
`L = 40` the word `w40` of the t16 note has `Phi_15 = 2`, `Phi_16 = 1`
(imported recorded), the mechanism scaled by Theorem B to `L = 400`.

For the marker family at `m = 16` (`L = 176`), verifier [G] recomputes:
primitive in both orientations, `k* = 95 = 6m-1`,
`D_15 = D_16 = D_17` literally equal to the reversal's, and explicit
adjacent excursion-swap witnesses of non-uniqueness at orders 15, 16,
17 (at vertex `C A^14`, `C A^15`, `C A^16` respectively, swapping a loop
excursion with the following `C`-excursion, moving one `A` across a
`C`). The exact recorded values `Phi_15 = 273819/4`,
`Phi_16 = 246905/4`, `Phi_17 = 333/2` from the t16 verifier are
imported; the witnesses here independently prove `Phi_k > 1`.

### 5.2 Theorem C1: obstruction for exact-recovery spectrum branches with order `k(L)`

**Definition (family `F`).** Fix a function `k(L)` with
`16 <= k(L) <= L`. A branch is in family `F(k(·))` if it (i) computes
`Dhat` at order `k(L)` by tensor inversion (`M^{⊗k}` applied to the
empirical cyclic `k`-mer frequencies of the reads) with rounding to
the nearest integer (sparse support restriction in the union bound is
allowed and does not change the per-coordinate Bernstein coefficient);
(ii) outputs a word determined by `Dhat` and independent coins
(independent of the reads and the truth); and (iii) its
`(P-complete)` certificate is the exact-recovery event
`E = {Dhat = D_{k(L)}(S)}`: at its gate `n_q`,
`Pr[E] >= 1 - 2^{-(u+1)}` (and for every `n >= n_q`), with
`n_q >= C_B(k) L (ln 2) (u + 1)` (the per-coordinate term of Lemma 3.1 in
(I-FE) is the weaker lower bound on the gate; the dense gate
`C_B(k) L (ln2)(v+2k+1)` at `v = u+1` is stronger, and a sparse union
bound over `s` candidates replaces `u+1` by `u+1+log2 s`).

**Theorem C1.** *No branch in `Union_L F(k(L))` is `(P-complete)` on
`T_16` with a gate `<= C N*(B,L,2^-u)` uniformly in `B >= L`, `L`, and
`u >= 3`, for any fixed `C`.*

*Proof.* Suppose such a branch with constant `C` exists; take `u = 3`.
For `m >= 182` let `L = 11m` and let `S_m, rev S_m in T_16` be the
four-marker pair (I-K16), with common `D = D_j` for every `j <= m`.

*Case `k(L) <= m`.* On the exact-recovery event `E` (probability
`>= 1 - 2^-4 = 15/16` at the gate, by the family's certificate),
`Dhat = D` is the same value for both truths, and the output is a
function of `(D, coins)` with coins independent of the truth. Let
`f(D,·)` be that function. `(P-complete)` for `S_m` gives
`Pr[f(D,coins) = [S_m]] >= 1 - 2^-3 - 2^-4 = 13/16` (correctness
probability `>= 7/8` is at most `Pr[E^c] + Pr_coins[f(D,·) = [S_m]]`).
Under `rev S_m` the same coins event has probability
`>= (15/16)(13/16) = 195/256 > 1/8`, so the output equals `[S_m]`, hence
is wrong for `rev S_m`, with probability `> 195/256`; correctness for
`rev S_m` is then `< 61/256 < 7/8`, contradicting `(P-complete)`.

*Case `k(L) > m`.* The gate is at least
`C_B(k) L (ln 2)(u+1) >= 8 k^2 alpha^{2k} L (69/100) * 4` at `u = 3`
(`C_B(k) >= 8k^2 alpha^{2k}` by definition, `ln 2 > 69/100` verifier
[H]). Uniform competitiveness at `B = L` (the hardest bound, by
monotonicity of `N*` in `B`, (I-YARD)) needs this gate
`<= C N*(L,L,2^-3) \le C * 15000 L (3 + ln L)` (I-YARD upper bound).
With `k >= m+1`, `alpha^{2k} >= alpha^{2m} >= (11/10)^m >= 1 + m/10`
(`alpha^2 = (59/56)^2 > 11/10`, Bernoulli; verifier [A]), the ratio
gate/`N*` is at least a constant times
`(m+1)^2 (1 + m/10) / (3 + ln(11m))`, which tends to infinity with `m`
(since `ln x <= 2 sqrt(x)` for `x >= 1`, the denominator is
`O(sqrt(m))` while the numerator is `Omega(m^3)`). Hence the ratio
exceeds `C` for large `m`, contradiction. At `m = 182` the ratio lower
bound already exceeds `10^6` exactly (verifier [A]). `[]`

**Scope (exact).** This rules out precisely the family `F`: branches
whose completeness is certified by exact recovery of the full order-`k`
spectrum by tensor inversion, with `k` a function of `L` only, dense or
sparse. It does not rule out: order chosen from the reads (the coupling
in Case 1 breaks, since the read law beyond `D_k` may separate the
pair); statistics that distinguish truths without recovering `D_k`
exactly (in particular, using `Dhat_k` only approximately, or
whole-read likelihoods); or non-spectrum statistics. Consistently with
(I-K16), the read law does separate `S_m` from `rev S_m`; the
obstruction is to the spectrum-estimate form at a uniform gate.

### 5.3 Theorem C2: the alignment statistic fails `(H)` on the marker family

**Theorem C2.** *For every `m >= 182`, `S_m` fails `(H)` at shift
`d = 1`: `W_1(S_m) > L/10` with `L = 11m`. Hence the alignment branch
is not `(P-complete)` on the marker part of `T_16`.*

*Proof.* `S_m` has `C` at `{0, m, 4m, 10m}` and `A` elsewhere; its
cyclic `A`-runs have lengths `m-1, 3m-1, 6m-1, m-1`, the longest being
`6m-1`. Let `k_a = ceil(ln L)` (I-H). For a starting position `x` whose
window `S[x..x+k_a]` ( `k_a+1` letters) lies inside the longest run,
`H_{k_a}(x,1) = 0`, so the summand `beta^{H} = 1` in `W_1`. There are
`(6m-1) - k_a` such positions. Now `k_a <= 11m/10`: indeed
`ln y <= y/10 - 1` for `y >= 2002` (the function `y/10 - 1 - ln y` is
increasing for `y > 10` and at `y = 2002` it is `> 200 - 1 - 77/10 > 0` by
verifier [H]'s bound `ln 2002 < 77/10` and monotonicity in `m`), so
`k_a = ceil(ln L) <= ln L + 1 <= 11m/10`. Hence
`W_1(S_m) >= 6m - 1 - 11m/10 = 49m/10 - 1 > 11m/10 = L/10` for
`m >= 1`. So `(H)` fails. The alignment branch is `(P-complete)` only
on `(H) cap {L >= 100}` (I-H), so it does not cover `S_m`. `[]`

At `m = 182` verifier [G] recomputes the exact sum:
`W_1 = 1299677218/660969 > 2002/10`, with `k_a <= 8`.

### 5.4 What is not ruled out

Imported audited obstructions already on record: spectrum-plus-pair
data is not complete (reflection mates at `L = 15`, x10-decoder
Section 7, via (I-DEF) context); the pair-list route `(H-List)` is open
in general. Not ruled out by anything here: a read-dependent order
`k(reads, L)` with a non-exact-recovery certificate (e.g. distinguishing
the two candidate circuits of an estimated `G_k` without recovering
all of `D_k`); whole-read likelihood scoring against candidate words
from a sparse spectrum estimate, with a `(P-sound)` certificate at
`B = L`; or lag statistics beyond alignment's `(H)` promise. No
general lower bound is known or claimed.

## 6. The exact remainder after this packet

At `B = L`, `L >= 400`, with `VC'`, `A`, `P`, `U` as in Section 0 and
`VC'' = VC' u E_16` (slice-sound by t16 Theorem E16, imported audited),
the t16 audit's Section 6 display (repair R1) stands, now with both
intersections witnessed nonempty:

```
H_10 \ VC'' = (T_16 \ E_16) u (P \ E_16) u (U \ E_16)   (disjoint),
```

where `P cap E_16 != empty` (Theorem A1, at `L = 2000`),
`U cap E_16 != empty` (Theorem A2, at `L = 400`), and
`E_16 cap T_16 \ E_15 != empty` at `L = 400` (Theorem B), so the
`E_16` branch strictly shrinks all three pieces relative to `VC'`, and
no subtraction can be dropped. Precisely:

1. **`T_16 \ E_16`**: open. It contains the four-marker family
   (`m >= 182`, modulo `REFL`) by (I-T16)/Theorem O16 of the t16 note;
   Theorem C1 rules out the exact-recovery spectrum family at every
   order function `k(L)`, and Theorem C2 rules out alignment on that
   family. Closing it needs a statistic outside those families with a
   slice `(P-sound)` certificate at `O(nL)` and gate `<= C N*`.
2. **`P \ E_16` and `U \ E_16`**: open at the same scope as before
   (NP1-home slice soundness; SUPERLIN pair decoders only), now
   intersected with `E_16^c` as R1 requires; Theorems A1/A2 show the
   intersections are genuinely removed by `E_16`, not vacuous.
3. **Full `(P-sound)` for `B > L`**: unchanged, open (guard half
   supplied by `Psi_long` in the audited record; slice branches here
   are at `B = L`).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_remainder.py` (standard library
and `fractions.Fraction` only; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision or printed value; about
4 seconds). It checks:

* [H] `ln 2 in (69/100, 7/10)` by the `atanh(1/3)` series with geometric
  tail; `ln 2000 < 77/10` from `2000 < 2^11`.
* [A] `K M = I` at `eps = 1/20`; `C_B(16)` exact fraction reproduced
  (recorded value from the t16 verifier); `C_B(17) > C_B(16)`,
  `C_B(20) > 2 C_B(16)`; `alpha^2 > 11/10`, `alpha^366 > 10^8`; the
  `m = 182` sparse-gate ratio lower bound exceeds `10^6`.
* [B] BEST `Phi == 1` iff Theorem-U swap-unique on 2,898 primitive
  binary cases (`L = 4..9`, orders `2..4`): validates the swap-test
  implementation used for witnesses.
* [C] Binary census `L = 17, 18`: counts 272, 396 with `k* >= 16`, all
  with `Phi_15 = Phi_16 = 1`.
* [D] `S400`: literal structure (`A^15`, one block difference at 62),
  primitivity, counts, `k* = 200`, `G_16` W1 hypotheses (partition of
  distinct edges into `Q` (184 edges, mult 2) and two 16-edge detours
  (mult 1), internal disjointness), order-15 excursion-swap witness at
  `A^14` positions 0,1 (Eulerian multiset equality + non-rotation),
  `R1mult` failure at `A^8`, min anchor weight
  `150697253324563/1679616000000000 > 1/20` over 9 unique 9-mers.
* [E] `S_NP` at `L = 2000`: one defect, `p = 2 <= H_max` arithmetic,
  `G_16` unique branch vertex `(CA)^7 C`, excursion histogram
  `{2: 992, 16: 1}`, direct min anchor weight
  `167132989440001/10077696000000 > 1/20`, `R1mult` failures, `G`-count,
  15-window repeat.
* [F] `S_SING`: `T`-count 1, primitivity, `G_16` W1 hypotheses, min
  anchor weight `43484882615767/839808000000000 > 1/20`, `R1mult`
  failure, 15-window repeat.
* [G] Marker family: `m = 16` primitivity, `k* = 95`, literal
  `D_15 = D_16 = D_17` equality with reversal, order-15/16/17 swap
  witnesses; `m = 182`: `D_16` equality, order-16 swap witness, exact
  `W_1 = 1299677218/660969 > L/10` at `k_a = 8`, longest-run count.

Recorded output 2026-12-13 (the two giant `ln 2` fractions elided):

```
[ok] [H] ln2 in (69/100,7/10) by atanh series: lower=<elided> upper_tail_ok
[ok] [H] ln(2000) < 11*7/10 = 77/10 < 8 since 2000 < 2^11 (integer check)
[ok] [A] K M = I exactly at eps=1/20 (56M integral: 59 diag, -1 off-diag)
[ok] [A] C_B(16) reproduced exactly: 1395182163613562295951991853856487841896634130842632099459/128176428603879402532689167928577701605642970486276096
[ok] [A] C_B(17) > C_B(16) and C_B(20) > 2*C_B(16) (exact Fractions)
[ok] [A] alpha^2 > 11/10 and alpha^366 > 10^8 (exact integer powers)
[ok] [A] sparse exact-recovery gate/N* lower bound at m=182 exceeds 10^6 (exact Fraction value > 10^6; numerator has 655 digits)
[ok] [B] BEST Phi==1 iff swap-unique on 2898 primitive binary cases L=4..9, orders 2..4
[ok] [C] L=17: primitive=131070, k*>=16 count=272, all in E_15 and E_16 (Phi15=Phi16=1)
[ok] [C] L=18: primitive=261576, k*>=16 count=396, all in E_15 and E_16 (Phi15=Phi16=1)
[ok] [D] S400 literal: L=400, primitive, A^15 X A^15 Y with X,Y differing only at 62, counts={'A': 30, 'C': 179, 'G': 191}
[ok] [D] k*(S400) = 200 exactly (15-windows repeat, 200-windows distinct, checked k=9..200)
[ok] [D] G_16 W1 shape: branch u=CGGCCCGGGGCCCGC w=GCGGGCGCCCGCCGC, |Q|=184 edges mult2, detours [16, 16] edges mult1 => Phi_16=1 by Lemma W1
[ok] [D] order-15 witness: adjacent excursion swap at A^14 occurrences 0,1 is an Eulerian circuit of G_15 spelling a non-rotation => Phi_15>1, S400 not in E_15
[ok] [D] R1mult fails (vertex A^8 non-loop out-mult 2); not A_dag: min W over 9 unique 9-mers = 150697253324563/1679616000000000 > 1/20 (argmin GGCCCGCGG); L=400<1600,2000 so H_ACAGbal and NP1-home empty by scope; counts outside {1,2,3} (REFL only via recorded reading)
[ok] [E] SNP(L=2000): primitive (unique G), one defect from AC-periodic (p=2), 4*ln(2000) < 4*77/10 <= 2000 so p<=H_max; NP1-home by definition
[ok] [E] G_16(SNP): unique branch vertex gamma=(CA)^7C, excursions = 992 copies of the 2-edge periodic block + 1 exceptional 16-edge defect block => Phi_16=1 by Lemma S
[ok] [E] not A_dag (direct: min W=167132989440001/10077696000000 > 1/20 over 9 unique 9-mers); R1mult fails at [('ACACACAC', 996), ('CACACACA', 996)] (so not H_V, not H_R1, not in A); G-count 1 < ceil(L/8) (not H_ACAGbal); 15-windows repeat so k*>=16
[ok] [F] SSING literal: L=400, T-count 1 (SING), primitive, G_16 W1 shape (|Q|=184, detours [16, 16]) => in E_16; min W over 11 unique 9-mers = 43484882615767/839808000000000 > 1/20 (argmin GCGCCCTCG); R1mult fails; L<2000 so not NP1-home; 15-windows repeat so k*>=16. Hence in SUPERLIN piece and in E_16.
[ok] [G] m=16 marker: primitive both orientations, k*=95=6m-1, D_15=D_16=D_17 equal to reversal (literal)
[ok] [G] m=16 marker: order-15 swap witness exc at ('CAAAAAAAAAAAAA', 0, 16) is a non-rotation circuit => Phi_15>1 (not in E_15)
[ok] [G] m=16 marker: order-16 swap witness exc at ('CAAAAAAAAAAAAAA', 0, 16) is a non-rotation circuit => Phi_16>1 (not in E_16)
[ok] [G] m=16 marker: order-17 swap witness exc at ('CAAAAAAAAAAAAAAA', 0, 16) is a non-rotation circuit => Phi_17>1 (not in E_17)
[ok] [G] m=182 marker: D_16 equal to reversal; order-16 witness exc at ('CAAAAAAAAAAAAAA', 0, 182) non-rotation => not in E_16 (imported T_16 membership at m>=182)
[ok] [G] (H) fails at m=182: k_a<=8 since ln(2002)<77/10<8; W_1 exact sum = 1299677218/660969 > L/10; analytic count: longest A-run 1091, at least 1083 windows with H=0 contribute 1 each

all checks passed (25 recorded checks)
```

## 8. Limitations and failed approaches

* **`T_16 \ E_16` is still open.** Theorems C1/C2 are obstructions for
  the two named method families only. A read-dependent order choice, a
  likelihood statistic that does not recover `D_k` exactly, or another
  non-spectrum statistic with a slice certificate remain possible
  routes; none is proved here.
* **Naive NP1 candidate fails (a).** `A^{L-1} B` lies in `E_16` under
  every order but also in `H_R1 subset A`, so it does not witness
  `P cap E_16`. The alternating-base defect construction of Section 3.1
  is needed to escape `H_R1`.
* **Runs-based (b) search (t16 note, Section 6) failed** because its
  candidates lay in `A_dag`; the two-block construction of Section 4
  avoids `A_dag` with only 9 unique 9-mers, each of weight `> 1/20`.
  The `S_SING` member of Section 3.2 is the same construction with the
  differing position carrying the unique letter `T`; at the
  `S400` seed the analogous word lies in `A_dag` (minimum weight
  `~0.0196`), so the literal seed matters and is checked exactly.
* **`REFL` caveat.** Theorem B's `RES` membership is modulo the recorded
  `REFL` reading (counts outside `{1,2,3}`), exactly as for the audited
  euler witness; no definition of `REFL` is proved in the repository.
  Theorems A1/A2 do not depend on it.
* **Unaudited.** This note and its verifier have no independent audit;
  the swap-test implementation is validated against BEST on 2,898 small
  cases (verifier [B]) but the `L = 400` W1-shape checks are finite
  computations on literals, not kernel-checked.
* Exactly `eps = 1/20`; no Lean, no manuscript change, no milestone
  completion, no general lower bound.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map
  leaves O4/O5 (the `X10'` decoder remainder at `B = L` and its slice
  `(P-sound)`), after the t16 packet and its audit R1: (a) are
  `NP1-home cap E_16` and the SUPERLIN analogue empty, or do they have
  exact members? (b) Is `E_16 cap T_16 \ E_15` nonempty at `L >= 400`?
  (c) Can the frontier `T_16 \ E_16` be attacked by a statistic with
  order growing in `L` (sparse inversion) or a non-spectrum statistic,
  under input-linear reads, `O(nL)` time and a `(P-sound)` certificate —
  or is there an exact obstruction for each method tried?
- **Result.** (a) Both nonempty, by exact members: `S_NP` at `L = 2000`
  in `P cap E_16` (single branch vertex in `G_16`, excursions
  `992 x P + 1 x D`, Lemma 2.2) and `S_SING` at `L = 400` in
  `U cap E_16` (SING, `G_16` two-detour shape, Lemma 2.1); the audit's
  `E_16^c` intersections cannot be dropped. (b) Nonempty at `L = 400`:
  literal `S400 in E_16 cap T_16 \ E_15` (modulo the recorded readings), `k* = 200`,
  `Phi_16 = 1` by W1, `Phi_15 > 1` by an explicit `A^14` excursion
  swap. (c) Exact obstructions: Theorem C1 — no exact-recovery
  spectrum branch with order `k(L)` (dense or sparse) covers `T_16`
  uniformly (marker forcing `k > m` vs Bernstein coefficient
  `C_B(k) >= 8k^2 alpha^{2k}`; ratio `> 10^6` already at `m = 182`);
  Theorem C2 — alignment fails `(H)` on every marker word
  (`W_1 > L/10`). Census: binary `L = 17, 18` frontier empty (all
  `k* >= 16` in `E_15 cap E_16`); marker `m = 16` outside
  `E_15, E_16, E_17` by swap witnesses. Remainder:
  `(T_16 \ E_16) u (P \ E_16) u (U \ E_16)`, disjoint, all three pieces
  genuinely shrunk by `E_16`.
- **Epistemic class.** Analytical research note: Theorems A1, A2, B,
  C1, C2 and Lemmas 2.1, 2.2 are proved here modulo the labelled
  audited imports of Section 1 (Theorem B modulo the recorded
  `REFL`/`C2odd`/`C3neq` readings for its `RES` membership); the census, literal memberships,
  W1-shape checks, swap witnesses and anchor weights are verified
  finite evidence (exact verifier [A]-[H]); the `L = 19, 20` census
  rows and marker `Phi` values are imported recorded finite evidence
  from the t16 verifier. Independently audited (PASS with repairs
  R-1--R-4, applied) in [x10-remainder-audit-506.md](x10-remainder-audit-506.md);
  not Lean-checked. No milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the packet's read model and
  scope lock; `h = L` for soundness (slice); the audited imports of
  Section 1.1; the recorded `REFL`/`C2odd`/`C3neq` readings only where
  Theorem B's `RES` membership is asserted.
- **Evidence.** Sections 2-6 and the exact verifier output of Section 7
  (`[A]`-`[H]`, 25 recorded checks).
- **Failed approaches.** `A^{L-1} B` as an `NP1-home cap E_16` witness
  (lies in `H_R1`, Section 3.1); runs-based `L = 400` witnesses in
  `A_dag` (t16 note Section 6, Section 4 remark); the `S400`-seed SING
  variant (lies in `A_dag`, minimum weight `~0.0196`, Section 8);
  sparse/dense exact-recovery inversion at growing order (Theorem C1);
  alignment statistic on the marker family (Theorem C2).
- **Recommended next packet.** (a) Independent audit of this note
  (Lemmas 2.1/2.2, Theorems A1/A2/B/C1/C2, W1-shape and swap-witness
  verifier code, `REFL` caveat). (b) Attack `T_16 \ E_16` with a
  read-dependent order choice or a non-exact-recovery statistic (e.g.
  circuit-list likelihood scoring on a sparse `G_k` estimate) with a
  slice `(P-sound)` certificate at `O(nL)`; Theorem C1's scope delimits
  exactly what must be avoided. (c) `P \ E_16` slice soundness
  (NP1-home) and `U \ E_16` at `O(nL)`.
- **Branch and commit.** `research/506-s50-x10rem-20261213`, based on
  `origin/optimal-noisy` at `18df9b7a`; commits on the branch (signed)
  — see `git log`.
