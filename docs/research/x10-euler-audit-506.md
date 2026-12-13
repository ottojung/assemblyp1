# Independent audit of `x10-euler-506.md`: the order-15 Eulerian-uniqueness branch, its adjacent-swap criterion, and the `L = 428` witness (#506 milestone 2, exactly `eps = 1/20`, Goal B)

Status: **independent audit; PASS with repair** (repairs R1–R7 in Section 11;
R2 is load-bearing for Theorem U's proof as written). Session 50,
2026-12-13, branch `research/506-s50-euleraudit-20261213`, based on
`origin/research/506-s50-euler-20261213` at `a256cfb8`. The audited note is
[x10-euler-506.md](x10-euler-506.md) with companion verifier
[verify_506_x10_euler.py](verify_506_x10_euler.py); I wrote neither. This
audit adds no new decoder and claims no milestone. Companion finite
verifier: [verify_506_x10_euler_audit.py](verify_506_x10_euler_audit.py)
(integers and `fractions.Fraction` only; deterministic seed; no floating
point in any decision or printed value).

**Update (2026-12-13).** Repair R2's named hypothesis is discharged for
the repaired note: connectivity of the labelled swap graph is proved in
[x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C and
independently audited in
[x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md) (**PASS**
with minor textual repair). Theorem U (primitive) and Theorem E in
[x10-euler-506.md](x10-euler-506.md) are therefore unconditional modulo
their recorded imports and the `REFL` reading; the verdicts below record
the audit of the original note as written at that time. Termination of
the specific Lemma Move iteration remains unproved and is not needed.

## 0. Verdict summary

| Item | Verdict |
|---|---|
| `E_15` definition; strict extension of `H_inv = H_10 ∩ {k* ≤ 15}` | **PASS** |
| Adjacent-swap criterion (Theorem U statement) | **PASS** (statement; evidence in §3) |
| Adjacent-swap criterion (Theorem U proof as written) | **FAIL** (Case 1 restoration unjustified; Case 2 rotation paragraph gaps; §4). Case 1 repair supplied; Case 2 repair required before merge |
| Test computable in `O(nL)` worst case without `h` or `B` (hashing, candidate count, prime, work charges) | **PASS with repair** (R3, R4, R8-minor in §11) |
| Order-15 spectrum estimation within `N_A ≤ C N*`, `C = 5·10^18`, uniformly in `B ≥ L`, `0 < δ ≤ 1/8`, at exactly `1/20` | **PASS** |
| Soundness (wrong genome not emitted, slice `B = L`) | **PASS with repair** (conditional on the Theorem U proof repair R2; logic otherwise correct, §7) |
| Completeness on `E_15` | **PASS with repair** (same condition) |
| Witness of Theorem W (`L = 428`, `k* = 214`, `E_15 ∩ (RES \ H_R1)`, unique Eulerian circuit at order 15) | **PASS** (modulo the recorded `REFL` reading, §8–§9; checked by my own code, including direct enumeration) |
| `REFL` reading: exactly what is assumed, whether the result needs it | **PASS as labelled assumption** (needed only for `¬SUPERLIN`; §9) |
| Status honesty (no milestone completion; overstatements) | **PASS with repair** (R5: stale `k16`/`SG` status lines for the current `optimal-noisy`, §10) |
| Merge into current `origin/optimal-noisy`; consistency with merged `k16` audit and `H_inv` statements | **PASS** textual (`git merge-tree` clean, §10) **with repair** R5 (semantic status lines) |

Overall: **PASS with repair.** The mathematics claimed is, in my judgement,
true, and every finite claim I rechecked held; but Theorem U's proof as
written does not prove the criterion (its Case 1 step is invalid without an
extra hypothesis it does not establish, and its Case 2 rotation argument is
asserted rather than shown). Theorem E is therefore proved modulo a repaired
Theorem U. Theorem W does not depend on Theorem U (Lemma W1 plus direct
enumeration suffice) and stands.

## 1. Method and scope

I read the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and the
accepted notes on `origin/optimal-noisy` (`x10-k14-506.md`,
`x10-k16-506.md`, `x10-k16-audit-506.md`, `x10-decoder-506.md`,
`composition3-promise-506.md`, `full-read-bl-anchor-506.md`,
`x10-resrep-506.md`, `shared-verify-composition-506.md`) before auditing,
used only the labelled audited imports the euler note itself uses, ran the
original verifier (17,013 checks, passes), and wrote the independent
verifier named above. Its differences from the original: abstract
multigraph enumeration (types with parallel copies, loops included)
instead of only word-product brute force; Bareiss fraction-free integer
determinants for the BEST count instead of `Fraction` elimination; the
witness is parsed from the note's own Section 6 rendering (catching any
transcription drift between note and verifier), not copied.

Exactly `eps = 1/20` throughout; no other noise rate is considered. No
general lower bound is claimed here or endorsed.

## 2. `E_15` and strict extension of `H_inv`: PASS

`E_15 = {S ∈ H_10 : L = |S| ≥ 15, G_15(D_15(S)) has exactly one Eulerian
circuit up to rotation}` is well-defined: vertices are the `14`-mers in the
support, one labelled copy per unit of `D_15`, circuits are cyclic type
sequences. Loops (`A^15`-type edges at `A^14`) and parallel copies are
ordinary edges; nothing in the definition excludes them.

Inclusion `H_inv ⊆ E_15`: `H_inv` (k14 note, audited) is the class where
every support `14`-mer has distinct out-degree `1` and the successor map is
a single cycle; Lemma 4.2 there gives `H_inv = H_10 ∩ {k* ≤ 15}`. On such a
graph a type circuit is forced edge-by-edge, hence unique up to rotation.
Correct.

Strictness: the Section 6 witness has repeated `15`-windows (my verifier
exhibits a `15`-mer of multiplicity `2`; the full multiplicity histogram is
`{2: 199, 1: 30}` over `229` types), so by k14 Lemma 4.2 it is not in
`H_inv`, while direct enumeration (§8) shows its `G_15` has exactly one
Eulerian type class. So `H_inv ⊊ E_15`. Correct, and independent of
Theorem U.

## 3. Theorem U statement: PASS (evidence)

Theorem U: a fixed Eulerian circuit `C` of a directed Eulerian multigraph
(unique type sequences, parallel copies sharing types) is the unique
circuit up to rotation iff no adjacent excursion swap and no adjacent pair
swap at `C` produces a non-rotation type sequence. This is the correct
form of the classical transposition criterion with the parallel-edge
correction: parallel copies are indistinguishable in type sequences, and
swapping two excursions (or arcs) with identical type sequences visibly
changes nothing, which is exactly how the predicate is stated.

Finite evidence from my verifier (evidence only, not a proof):

- exhaustive abstract census: all balanced weakly-connected multigraphs on
  1 vertex (loops, multiplicities 1–4), on 2 vertices (all multiplicity
  vectors in `{0,1,2}^4`, total ≤ 8), on 3 vertices (all simple graphs,
  total ≤ 7, plus all multiplicity vectors in `{0,1,2}^9` with total ≤ 6):
  233 graphs passing the Eulerian filter, predicate = enumeration =
  BEST `Φ = 1` on primitive circuits in every case;
- deterministic random census: 6,000 seeded graphs on 2–4 vertices,
  parallel copies sharing kinds: 603 Eulerian graphs tested, no
  counterexample, none capped;
- all primitive binary words, lengths 4–9, orders 2–4: 2,886 cases,
  predicate = brute rotation classes = `Φ = 1`;
- primitive ternary words, lengths 3–6, orders 2–3: 2,040 cases,
  predicate = `Φ = 1`.

Both swap types are necessary: on `AABABB` at order 3 (classes
`AABABB`, `AABBAB`) the excursion-only predicate returns "unique" while
the full predicate correctly returns "not unique" (my verifier [F],
independently reproduced). Loops and parallel edges occur throughout
these censuses (e.g. `A^15` loops in marker words, doubled edges in the
witness), so the statement is tested in the regime the note uses it.

## 4. Theorem U proof as written: FAIL (repairs R1, R2)

The proof chooses an alternative circuit `C'` and a type-preserving copy
labelling minimising the number `d` of vertices where the successor
pairings `π, π'` differ, then a shortest cycle excursion `E` of
`π_v^{-1}π'_v`. Two gaps:

**Case 1 (clean `E`) is invalid as written.** The text restores the pairing
at `v` along the whole cycle in `C'` and asserts the result is an Eulerian
circuit "after applying Case 2 to each of [the cycle's] excursions". This
is circular and, without the whole cycle being clean in `C'`, false:
restoring one vertex's pairing in a single circuit generally disconnects
it. Finite mechanism (my verifier [F]): for `AABABB`/`AABBAB` at order 3,
switching `C'`'s pairing at vertex `AB` to `C`'s pairing gives a successor
permutation with **2 cycles**, not one circuit. (In that instance the
shortest cycle excursion is not clean, so Case 2 is the operative branch;
the point is that the restoration step needs every cycle excursion intact
in `C'`, which minimality of `|E|` alone does not give.) The parenthetical
does not prove the other excursions clean — Case 2, even if proved, gives
a pair swap in `C`, not cleanness in `C'`.

*Repair R1 (supplied here).* Replace `d` by the disagreement measure
`M = #{incoming copies e : π'(e) ≠ π(e)}`, minimise `M` over alternative
`C'` and labellings, and keep `E` a shortest cycle excursion, assumed
clean. Let `x` be the incoming copy at `v` with `π(x)` = first edge of `E`
(`x` lies in `C`'s predecessor excursion at `v`, so `x ∉ E`). In `C'`,
`E` is a block (cleanness). Let `B_x` be the `C'`-excursion block at `v`
ending with `x` and `B_y` the block immediately preceding `E` in `C'`
(last copy `y`, `π'(y)` = first edge of `E`). `B_x ≠ B_y` (else
`π'(x) = π(x)`, contradicting `E` in a nontrivial cycle) and `B_x ≠ E`
(`x ∉ E`). Transpose the positions of `B_x, B_y` in `C'`: still a single
circuit (permuting blocks at one vertex), `x` now agrees with `π`, `y`
cannot newly disagree (`y` disagreed before, since `π(y) ≠ π'(y)` =
first(`E`) `= π(x)` and `π` is injective), so `M` drops by ≥ 1. By
minimality the result `C''` is a rotation of `C`. Its `v`-blocks are `C`'s
excursions, and `C'` is `C''` with `B_x, B_y` transposed; if the two blocks
had equal type sequences the swap would be invisible, contradicting
`C'` non-rotation. Hence a transposition of two `C`-excursions at `v` is a
non-rotation; adjacent transpositions generate the full symmetric group on
the cyclically ordered excursions (adjacency is rotation-invariant), so
some adjacent excursion swap at `v` is a non-rotation. This proves Case 1
without touching other excursions of the cycle. (The degenerate case
`|excursions at v| = 2` cannot occur for a clean nontrivial cycle
excursion: then `B_x` would have to be both `E`'s predecessor block and
distinct from it.) A copy-labelling remark: minimising `M` over
type-preserving labellings is legitimate because the measure and the
block argument are stated for the chosen labelling, and an alternative
type circuit has, by definition, some labelling.

**Case 2 (unclean `E`) rotation paragraph is asserted, not proved.** The
construction of the interleaved cuts and the pair swap is correct, and
both operations do produce Eulerian circuits (endpoint check in the note
is right). What is not proved is: "if the pair swap is a rotation by `p`,
then … the excursion at `w` ending at that occurrence is a cycle excursion
… of length at most `|E|`, with equality only when `p = 0`". Specifically:
(a) a rotation of type sequences need not map the four chosen cuts to
themselves — it maps `v`-occurrences to `v`-occurrences, but the image
excursion is some other excursion of `C`, and no argument bounds its
length by `|E|` (the relevant swapped-side `w`-excursion has length
`|S3| + |S2|`, unrelated to `|E| = |S0| + |S1|`); (b) "is a cycle
excursion" under a type-sequence rotation with parallel copies is not
justified — the pairing-difference property is about the minimising copy
labelling, and rotation of type sequences does not preserve it without
argument; (c) the `p = 0` subclaim ("the two swapped arcs have identical
type sequences") needs the length/counting step spelled out. In the
`AABABB` instance the pair swap is directly a non-rotation, so the
*statement* survives there; the proof step does not.

*Repair R2 (required).* Supply a rigorous Case 2: e.g. prove the
rotation-impossibility using minimality of `M` (as in R1) together with
the first differing visit — the clean prefix `S0` of `E` is contiguous in
`C'`, and a block transposition at `w` in `C'` either reduces `M` or is
exactly the degenerate configuration in which the `C`-pair-swap is a
non-rotation — or downgrade Theorem U to a statement with this case as an
explicit open step and mark Theorem E conditional. Until then Theorem E
must be read as conditional on Theorem U. I did not find a
counterexample to the statement in §3's censuses; the gap is in the proof,
not (as far as finite evidence shows) in the claim.

Minor: restrict Theorem U to primitive type circuits (sufficient for the
branch, which primitivity-checks), or address rotation stabilisers;
the BEST remark already notes `Φ = Σ_C 1/|stab(C)|`. Repair R2b.

## 5. Evaluating the test in `O(nL)`: PASS with repair

Recomputed independently [A]:

- Candidates: excursion swaps `Σ occ(v) = L`; pair swaps
  `≤ ((Σa)^2)/2 ≤ L²/2`; total `≤ L²/2 + L ≤ L²` for `L ≥ 2`. Correct.
- Prime: smallest prime `p > 4L²` is `≤ 8L²` by Bertrand; linear sieve to
  `8L²` is `O(L²)` (state the constant explicitly: initialisation plus one
  mark per composite `≤ 3·8L² = 24L²` operations; repair R8). At the gate
  `nL ≥ 9000(u+23)L² ≥ 234000 L²`, so `p ≤ nL/29250 < 2^{w-14}` for
  `2^w > nL`; products of residues fit in two words. Correct.
- Collision bound: for distinct `W ≠ R`, `H_B(W) − H_B(R)` is a nonzero
  polynomial over `F_p` of degree `< L` (coefficients in `[-(L-1), L-1]`,
  nonzero mod `p` since `L < p`), so `Pr ≤ (L-1)/(p-1) ≤ 1/(2L)`;
  union over `≤ L²` candidates and `L` rotations with
  `r = 3 + ⌈(u+2)/b⌉`, `b = ⌈log₂L⌉`, gives
  `L³/(2L)^r ≤ 2^{-(u+1)}` since `(2L)^r ≥ 2^{br} ≥ 2^{u+2}·L³`. Correct;
  `r ≤ (u+18)/4 ≤ (u+23)/4`. Bases uniform in `F_p^*`, independent of reads;
  verifier deterministic given the certificate. No false witness
  deterministically (equal strings, equal hashes) — my verifier checks
  this on the witness and on the original's unique-word census; correct.
- Work: per base `O(p)` array initialisation `≤ 8L²`, prefixes/rotations
  `O(L)`, candidates `≤ L²` at `≤ 20` field operations (4 blocks in fact:
  pre/excursion/excursion/post or `S0 S3 S2 S1`; the note's "at most 5" is
  safe) ⇒ `≤ 30L²` per base, `≤ 30rL² ≤ nL/1200` at the gate; sieve
  `≤ nL/9000`. `p` and bases depend only on `(L, u)` and the branch's coins;
  neither `h` nor `B` is used anywhere in the branch or verifier. Correct.

Repairs: R3 (fix one Hierholzer discipline — e.g. adjacency lists in
increasing code order, stack pop order stated — used identically by branch
and verifier; strictly speaking soundness/completeness survive differing
choices because any circuit found is a rotation on the home class and the
verifier's own circuit is a deterministic function of the reads, but the
note's phrase "recomputed by the verifier" should not silently assume
identity of implementations). R4: register tag 18 explicitly as an
extension of the shared envelope (the merged envelope in
[shared-verify-composition-506.md](shared-verify-composition-506.md)
§2.2 lists tags `{0..9}` and a length-`L` STRUCT core; euler's `D_15` core
and tag 18 follow the tag-17 pattern of the k14 note — say so, and order
the checks so `n < T_eu` rejects before any base entries are read, with
`r` and each base field capped before payload read). The original
verifier's [E] hash block contains a dead `rot_hashes` computation; the
normalised `rots` set actually used is correct. No effect on claims.

## 6. Spectrum estimation and the constant `5·10^18`: PASS

The statistical content is imported (I-FE15: order-15 inversion,
`V_15 = 225α^30`, `C_B = 8V_15 + (8/3)α^15`, Bernstein at deviation
`1/(2L)`, union over `4^15`) and the exponent shift is `u ↦ u+1` with gate
`T_eu(u,L) = T_inv(u+1,L) = max(9000L(u+23), 10^11/L)`. I recomputed the
exact rational checks [A]: `69/100 < ln2 < 7/10` (atanh series),
`e² < 8`, `C_B·ln2 ≤ 9000` and `35·C_B·ln2 ≤ 9000·26`, hence
`9000(u+23) ≥ C_B(u+32)ln2` for all `u ≥ 3` (slope + value), and
`60·4^15 ≤ 10^11`. Scale:
`T_eu ≤ 10^18·N*(B,L,2^{-(u+1)})` by the k14 Theorem I scale at `u+1`, and
`N*(B,L,2^{-(u+1)}) ≤ 5·N*(B,L,2^-u)` by the imported exponent shift
(X2′(c): five-run majority, `10·2^{-3t} ≤ 2^{-(t+2)}`), with
`N*(L,L,·) ≤ N*(B,L,·)` by monotonicity. Hence `C_eu = 5·10^18` uniformly
in `B ≥ L` and for `δ = 2^-u`, `u ≥ 3`, i.e. `δ ≤ 1/8`. The branch knows
neither `h` nor `B`; the gate uses only `(n, L, u)`. Correct as stated,
at its slice scope.

## 7. Soundness and completeness logic: PASS with repair (conditional on R2)

Modulo Theorem U, the argument is correct:

- *Completeness on `E_15`:* on the good event `Dhat = D_15(S)` (probability
  `≥ 1 − 2^{-(u+1)}`), the Hierholzer circuit is a rotation of `S`, every
  adjacent swap is a rotation (Theorem U), hashes always mark, so the test
  passes for every choice of bases and `check_eu` accepts. Probability
  `≥ 1 − 2^-u`. Correct.
- *Soundness on the slice `B = L`:* if a verified wrong `g` is returned on
  the good event, `D_15(g) = Dhat = D_15(S)` with `[g] ≠ [S]`, so some
  adjacent-swap candidate of the verifier's circuit is a non-rotation
  (Theorem U); acceptance forces its hash to be marked for all `r` bases —
  a collision event of probability `≤ 2^{-(u+1)}` conditioned on the reads
  (bases independent, candidate determined by `Dhat`). Total
  `≤ 2^{-(u+1)} + 2^{-(u+1)} = 2^-u`. Correct.

Scope honesty: `(P-sound)` is claimed only at `B = L`, exactly as in the
k14 Theorem I; full `(P-sound)` for `B > L` is explicitly not claimed.
No overstatement here.

## 8. The witness (Theorem W): PASS

Parsed from the note's Section 6 rendering (428 letters; the rendering and
both verifiers agree). Independently recomputed:

- length 428, primitive, counts `A:28, C:195, G:205, T:0`, none in
  `{1,2,3}`;
- `k* = 214`: the 214-windows are pairwise distinct and the 213-windows
  collide (first colliding pair at positions 115, 329, common run 213);
  by monotonicity of window distinctness this gives `k* = 214 ≥ 16`, and
  the `15`-windows repeat (exhibited multiplicity-2 `15`-mer), so
  `S ∉ H_inv`;
- `R1mult` fails on `G_9`: maximum total non-loop out-multiplicity `6` at
  vertex `CCGGGCGG`; hence `S ∉ H_R1` (multiplicity reading) and
  `S ∉ H_V` (`H_V = (H ∩ R1 ∩ {L ≥ 100}) ∪ {L ≤ 9}`, `L = 428`);
- `H_ACAG^bal`, `NP1-home` are empty at `L = 428` by their stated scopes
  (`L ≥ 1600`, `L ≥ 2000`); independently, longest cyclic `G`-run `6 < 54 = ⌈428/8⌉`,
  and period defects for the divisors `p ∈ {1,2,4}` (the only divisors with
  `2p² ≤ 428`; divisors of 428 are `1,2,4,107,214,428`) are `223, 215, 215 ≥ 2`;
- `A_dag`: exactly nine unique cyclic `9`-mers, each with exact anchor
  weight `W(a) = Σ_{j: w_j ≠ a} 60^{-d(w_j,a)} > 1/20`, minimum
  `34294505102573/314928000000000` (recomputed with `Fraction`s over all
  428 windows per candidate);
- `E_15`: `G_15` has no loops, one vertex with distinct out/in `2/1`
  (`u = GCGCCGCGGCCGCG`), one with `1/2` (`w = CCGCGCGCCGCCGC`), all others
  `1/1`; multiplicities `199` edges ×2 and `30` ×1 (two 15-edge detours).
  Lemma W1's proof is correct (circuits from `w` are `Q D_a Q D_b`, the two
  orders rotations by `|Q D_1|`). Moreover my verifier enumerates the type
  circuits directly: exactly **one** rotation class (756 DFS nodes) —
  stronger than the pattern check alone — and the exact swap scan
  (400 excursion + 79,600 pair candidates) finds every candidate a
  rotation, as does the Section 3 hash test for bases `2,3,5,7,11,13`.
- fibre: primitive, `|S| = L`, so `S ∈ H_10` by (I-SPEC).

Hence `S ∈ E_15 ∩ RES \ H_R1 ∩ {k* ≥ 16}` modulo `REFL` (§9). Theorem W
stands, and does not use Theorem U.

The marker-family exclusion (`S_m ∉ E_15`, `m ≥ 16`) is also correct; the
proof as written omits the four-case sorted-gap check. Repair R6: with
cyclic gaps `(m, 3m, 6m, m)`, moving one `A` across a marker changes an
adjacent gap pair to `(g+1, g'−1)`; the four resulting sorted multisets
`(m, m+1, 3m−1, 6m+1)`, `(m−1, m, 3m+1, 6m)`, `(m, m+1, 3m, 6m−1)`,
`(m−1, m+1, 3m, 6m)` each differ from `(m, m, 3m, 6m)` for `m ≥ 2`. My
verifier checks the swapped sequence at `m = 182` is an Eulerian circuit
with the same `D_15` and different sorted gaps. With (I-K14F),
`E_15 ∩ T_16` is nonempty (witness) and strict in `T_16` (markers,
`m ≥ 182`), modulo `REFL`. `T_16 \ E_15` open — as stated.

## 9. The `REFL` reading: PASS as labelled assumption

Exactly what is assumed: `SUPERLIN = SING ∪ C2odd ∪ C3neq ∪ REFL`, and the
recorded reading (x10-resrep Proposition N14(f), k14 Lemma 5.4(f), repair
F11 of x10-res) is that reflection-mate family members have a
three-marker letter — a letter occurring exactly 3 times (the concrete
family of anchor Proposition R: three `C` markers). Under that reading,
every word in this packet with all letter counts outside `{1,2,3}` —
the witness (`28,195,205,0`) and the marker family (`L−4, 4, 0, 0`) — is
outside `REFL`. No definition of `REFL` is proved in the repository; the
name denotes the routed family only. The euler note states this
assumption in Sections 0, 1.1, 6.2 and 9, and Theorem W is explicitly
"modulo the recorded `REFL` reading". That is honest. The result *needs*
the reading only for the `¬SUPERLIN` conjunct of `RES` membership; every
other conjunct in §8 is checked unconditionally. No repair needed beyond
keeping the qualifier wherever `RES` membership is asserted (the note
does).

## 10. Merge compatibility and status honesty: PASS with repair

`git merge-tree --write-tree origin/optimal-noisy HEAD` on this branch
(`a256cfb8` over `b7fd80c0`) returns tree
`c19f63bad7ba0edac2dcd6440c06c58d10b20312`, exit 0: the euler files merge
textually cleanly into current `origin/optimal-noisy` (`941a9281`).
Semantic consistency:

- Merged `x10-k16-506.md` (audited PASS with repairs R-1..R-11) records
  global Eulerian uniqueness as an *unproved* route and proves
  bounded-order blindness on the marker pair. The euler note proves the
  route on `E_15` and places the marker pair outside `E_15`; no
  contradiction with Theorem B (which concerns `D_k` at fixed `k` on
  words whose `D_15` does not determine the truth).
- Merged `H_inv` statements (k14 Theorem I, Lemma 4.2) are used, not
  contradicted; `H_inv ∩ T_16 = ∅` in the euler note follows from
  Lemma 4.2 as stated there.

Status repairs needed before merge (R5): the euler note describes the k16
note as "unaudited … `010e8efb`; audit running" — superseded: the merged
k16 note is audited PASS with repairs, repairs applied. And
`x10-decoder-506.md` on current `optimal-noisy` now marks the strong guard
Theorem SG **OPEN** (Lemma CV refuted, kernel-checked); the euler note's
Section 5 / recommended-packet references to the Theorem F12 route should
say "conditional on Theorem SG, now open", not imply the audited guard
stands. Neither affects Theorems E/W as scoped. The note's "based on
`b7fd80c0`" line is historical and should be updated at integration.

## 11. Exact repairs

- **R1 (Case 1).** Replace the restoration paragraph of Theorem U's proof
  with the disagreement-measure block-transposition argument in §4 above.
- **R2 (Case 2, load-bearing).** Prove the pair-swap rotation-impossibility
  (§4 gaps (a)–(c)), or downgrade Theorem U/Theorem E to conditional with
  the case named open. **R2b.** State Theorem U for primitive type
  circuits, or handle stabilisers.
- **R3.** Fix the Hierholzer discipline identically in branch and verifier.
- **R4.** Register tag 18 as an envelope extension (tag-17 pattern);
  order gate rejection before reading base entries; cap `r`/base fields
  in the header checks.
- **R5.** Update status lines per §10 (k16 audited; Theorem SG open;
  base line at integration).
- **R6.** Add the four-case sorted-gap check to the marker exclusion
  proposition (§8).
- **R8-minor.** State the linear-sieve operation count (`≤ 24L²`) as
  initialisation + one mark per composite; remove the dead rotation-hash
  computation in the original verifier [E] if that file is touched.

With R1, R3–R6, R8 applied and R2 proved (or Theorem E explicitly
conditioned), the packet is mergeable. Without R2, merge only with
Theorem E labelled conditional on Theorem U Case 2.

## 12. My verifier

`python3 docs/research/verify_506_x10_euler_audit.py` — [A] constants,
gates, scale, hash algebra, Bertrand primes; [B] abstract census + random
census + binary words (BEST `Φ` via Bareiss, brute classes, criterion);
[C] ternary words; [F] `AABABB` mechanism; [D] witness parsed from the
note (membership, direct `G_15` enumeration = 1 class, swap scan, hash);
[E] marker swap at `m = 182`. Recorded output:

```
[ok] [A] constants, gates, scale and hash algebra
[ok] [B] abstract multigraph census (233 graphs)
[ok] [B] random abstract census (603 graphs, 0 capped/skipped)
[ok] [B] binary words BEST/brute/criterion (2886 cases)
[ok] [C] ternary words (2040 cases)
[ok] [F] AABABB mechanism (excursion-only insufficient; restoration disconnects)
[D] witness: excursion candidates 400, pair candidates 79600, all rotations; DFS nodes 756
[ok] [D] witness membership, E15 uniqueness (direct), swap scan and hash
[ok] [E] marker family outside E15 at m=182 (finite instance)
OK: all euler-audit checks passed (16758 checks)
```

## 13. Limitations of this audit

The Theorem U statement verdict rests on finite censuses plus the
classical criterion's plausibility, not on a new proof of Case 2; I
report Case 2 as a proof gap, not a counterexample. The `REFL` verdict
inherits the repository-wide recorded reading. `T_16 \ E_15` remains
open; no decoder there, no general lower bound, no milestone completion.
No Lean.

## Ledger

- **Question.** Careful independent audit of `x10-euler-506.md` +
  `verify_506_x10_euler.py` (Theorem E at `C = 5·10^18`, Theorem W at
  `L = 428`, `k* = 214`) before merging into `optimal-noisy`: `E_15`
  vs `H_inv`; adjacent-swap criterion incl. loops/multi-edges and
  `O(nL)` evaluation without `h`/`B`; estimation budget; soundness and
  completeness; witness; `REFL`; status honesty; merge-tree vs current
  `origin/optimal-noisy`.
- **Result.** **PASS with repair.** `E_15` strictly extends `H_inv`;
  criterion statement correct (5,762 independent finite cases incl. abstract
  multigraphs, plus the original's 12,414 word cases); hashing/`O(nL)`/constant accounting correct; witness
  verified independently (direct enumeration: one class); `REFL` honestly
  labelled and needed only for `¬SUPERLIN`. **Theorem U's proof as
  written is FAIL**: Case 1 restoration invalid (repair supplied, R1);
  Case 2 rotation argument gaps (R2 load-bearing). Theorem E therefore
  conditional until R2 is proved. Merge-tree clean; status lines need
  R5 updates. No milestone claimed.
- **Epistemic class.** Independent audit note; analytical; finite parts
  exact (integers/`Fraction` only). Not Lean-checked.
- **Assumptions.** #506 scope lock (exactly `1/20`); imported audited
  statements at their scopes (I-P, I-YARD, I-FE15, I-K14, I-DEF, I-SPEC,
  I-ENV as extended per R4); recorded `REFL` reading; slice `B = L` for
  soundness as in the audited predecessors.
- **Evidence.** This note §§2–10; my verifier (16,758 checks, §12);
  original verifier rerun (17,013 checks, passes);
  `git merge-tree` clean (tree `c19f63b…`); `AABABB` finite mechanism
  showing both the necessity of pair swaps and the failure of naive
  pairing restoration.
- **Failed approaches.** Searched for counterexamples to the criterion
  statement (exhaustive abstract multigraphs to 3 vertices, 6,000-graph
  random census, word censuses) — none found; the statement appears true.
  Attempted to rescue Case 2 by rotation-length bounds — the needed
  length/cycle-excursion claims do not follow from minimality as stated;
  reported as R2 rather than papered over.
- **Recommended next packet.** Prove Theorem U Case 2 (R2) — the single
  load-bearing repair — then apply R1, R3–R6, R8 and merge. Separately:
  resolve `REFL` by a proved definition; attack `T_16 \ E_15`.
- **Branch and commit.** Branch `research/506-s50-euleraudit-20261213`
  (based on `origin/research/506-s50-euler-20261213` at `a256cfb8`).
  Files: `docs/research/x10-euler-audit-506.md`,
  `docs/research/verify_506_x10_euler_audit.py`. Signed commits; no merge
  into `main`; no GitHub post.
