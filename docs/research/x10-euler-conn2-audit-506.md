# Independent audit of `x10-euler-conn2-506.md`: Theorem C, the contraction induction, and the Lift Lemma (#506 milestone 2, exactly `eps = 1/20`, Goal B)

Status: **independent audit; PASS with a minor textual repair** (Section 10;
no mathematical repair is needed). Session 50, 2026-12-13, branch
`research/506-s50-eulerconn2audit-20261213`, based on
`origin/research/506-s50-eulerconn2-20261213` at `5d811b49`. The audited note
is [x10-euler-conn2-506.md](x10-euler-conn2-506.md) with verifier
[verify_506_x10_euler_conn2.py](verify_506_x10_euler_conn2.py), checked
against [x10-euler-506.md](x10-euler-506.md) and its audit
[x10-euler-audit-506.md](x10-euler-audit-506.md),
[x10-euler-conn-506.md](x10-euler-conn-506.md) (repaired) and its audit
[x10-euler-conn-audit-506.md](x10-euler-conn-audit-506.md); I wrote none of
them. Companion finite verifier:
[verify_506_x10_euler_conn2_audit.py](verify_506_x10_euler_conn2_audit.py)
(standard library only; integers only; deterministic; no floating point in
any decision or printed value). It enumerates circuits by depth-first
search from a fixed edge, not by the audited verifier's transition systems.

Exactly `eps = 1/20` throughout; no other noise rate is considered. No
milestone is completed, no decoder on all of `T_16` is proved, and no
general lower bound is claimed. No Lean; no manuscript change.

## 0. Verdict summary

| Item | Verdict |
|---|---|
| Theorem C is exactly `(H_conn)` as Theorem U uses it (labelled circuits, the two swaps, loops/parallel edges, vertex set) | **PASS** |
| Lemma Move in pi-form is what `x10-euler-506.md` Section 2 proves | **PASS** |
| Contraction step: `G'` Eulerian, same labelling kind, strictly smaller instance | **PASS** |
| Lift Lemma 3.1–3.3 (excursion swaps away from `v`, at `v`; pair swaps away from `v`) | **PASS** |
| Lift Lemma 3.4 (pair swaps at `(v,y)`; Steps A–B; vacuity `E in S1 => u != v`) | **PASS** |
| Earlier objection: induction hypothesis inherited by a swapped circuit | **PASS** (does not arise here) |
| Audited verifier coverage, in particular the constructive lift checks [C] | **PASS** (evidence; proof is Sections 1–4 of the note) |
| Conclusions for Theorems U and E (scope, imports, constants) | **PASS with repair** (textual only, Section 10) |
| Independent small-multigraph break attempt (own exhaustive verifier) | **PASS** (no counterexample; Section 9) |

Overall: **PASS with minor textual repair.** I tried to break Theorem C at
exactly the places the predecessors flagged: the pi-form reading of the
imported Lemma Move, the contraction applied to the induction hypothesis,
and the short-side pair swap where the naïve one-step lift is false. The
proof survives each check by reading, and my independent verifier
constructs the lift in every case of the proof on the census, including the
hard cases. The literal Lemma Move iteration in `(H_conn)` remains
unproved and is not needed, exactly as the note says.

## 1. Theorem C against `(H_conn)` as Theorem U uses it: PASS

Definitions are the merged note's: vertices of the labelled swap graph are
labelled Eulerian circuits up to rotation (cyclic copy sequences; copies
labelled and distinct even when parallel), steps are adjacent excursion
swaps and adjacent pair swaps as defined at `x10-euler-506.md` lines
169–187. Loops are ordinary copies (a loop at `v` is alone as a
`v`-excursion) and parallel copies share a type but are distinct vertices'
edges, which is exactly the labelled reading Theorem U's path lemma uses:
the lemma's proof compares type segments only after the labelled path is
given, and its rotation observation preserves tails, hence occurrences.
Theorem C quantifies over *every* pair of labelled circuits in *every*
directed Eulerian multigraph, so in particular over the pairs
`(C, labelled lift of D')` with `C` primitive of non-rotation type that the
`(=>)` proof of Theorem U invokes (merged note line 312: "there is a swap
path from `C` to that lift"). The merged `(H_conn)` also asserts the
specific Lemma Move iteration reaches `D'` and says "Equivalently" the
swap graph is connected; the note proves the connectivity half and records
that iteration termination is neither proved nor needed. That is the
correct split: connectivity is sufficient for Theorem U (Lemma 1.1 of
[x10-euler-conn-506.md](x10-euler-conn-506.md), audited), and the note does
not overclaim the iteration. My verifier [T] checks both texts and the
exact anchors of the six Section 5 edits.

## 2. Lemma Move in pi-form: PASS

The merged proof (lines 233–293) is three constructions, and each lands on
the pi statement the contraction needs, not merely on agreement increase:

- *Clean.* `B*` (the `D`-block at `v` starting with `a* = pi'(last(E))`)
  is bubbled to immediately after `E`, so `pi_{D1}(last(E)) = a*`.
  `B* != E` because `a* = s` would close `pi'` on `E` alone, forcing
  `|E| = L`, against `occ_D(v) >= 2` for a cycle excursion.
- *Unclean, `g != wprev`.* The `w`-excursion `Eg` starting with
  `g = pi'(pin)` is bubbled to immediately after `Fw` (ending at `pin`),
  so `pi_{D1}(pin) = g`. `Eg` cannot contain `s` (that excursion is `Fw`
  and `g != wprev`), and `g` occurs after `f` from `s` by the segment
  argument in the proof; `Fw` is never itself swapped.
- *Unclean, `g = wprev`.* The pair swap with cuts `s, f, vend, wprev`
  recombines `A0 A1 A2 A3` as `A0 A3 A2 A1`, so `pi_{D1}(pin)` is the
  first copy of `A3`, namely `wprev = g`.

Existence of a shortest cycle excursion is finite and nonempty whenever
the two rotation classes differ: some `P_v` differs (equal `P` means equal
rotation class, imported from the conn note Section 2), so
`pi_D^{-1} pi_{D'}` at `v` has a nontrivial cycle. The unclean subclaims
(`w != v`, `pin != last(E)`, `wprev notin E` by minimality against the
shorter `w`-cycle excursion ending at `pin`) are all used and all proved
in the merged text. I read this against the original audit's R2: R2
objected to the *original* Case 2 rotation paragraph of the unaudited
note; the repaired Lemma Move replaces it by the local constructions
above, and the pi-form is a faithful restatement of what those
constructions achieve. My verifier asserts, for every shortest cycle
excursion instance on the census graphs with at most 40 circuits, the
side claims (`w != v`, `wprev notin E`, `Eg != Fw`) and both conclusion
forms (pi-agreement at `last(E)` resp. `pin`, strict agreement increase
from `first(E)`): 40,454 instances, all passing.

## 3. Contraction and induction: PASS

Fixing a pair `e -> f` with `h(e) = t(f) = v` and replacing the block `ef`
by one edge `E : u -> w` keeps every degree balanced (`E` restores the
out-degree at `u` and in-degree at `w`; `v` loses one in and one out) and
keeps the labelling kind (old copies retain labels, `E` is a new labelled
copy, loops and parallels among the rest unchanged). When `S_{e,f}` is
nonempty, a circuit of `G` in `S_{e,f}` maps to a spanning closed trail in
`G'`, so `G'` is weakly connected on its support; expansion is the inverse
operation. The induction is on `|E|` with `|E'| = |E| - 1`, applied only
when both endpoints `D1, D'` lie in `S_{e*,f*}` (Lemma Move imposes
`pi_{D1}(e*) = pi_{D'}(e*) = f*`, and `e* != f*` because `pi_{D'}` is an
`L`-cycle with `L >= 3`). The base cases `L = 1` (one loop) and `L = 2`
(two loops, or a 2-cycle; in both cases one labelled circuit up to
rotation) are correct and are checked directly in my verifier [K].
One point I probed: `r_v = 1` cannot occur for the chosen pair, because
`e*` is a copy where the pairings differ, so `r_v >= 2` in `G`; the
general statements in Section 2 of the note are nevertheless correct for
`r_v = 1` as well (the merged arc is then the whole circuit).

## 4. Lift Lemma, Sections 3.1–3.3: PASS

*3.1 (excursion swaps at `x != v`).* The `x`-arcs of `C` and `C'` differ
only by expanding `E` to `ef` inside the unique arc containing it; the
three subcases (`x = u`: arc starting with `E`/`e`; `x = w`: arc ending
with `E`/`f`; `x = u = w != v`: arc `[E]`/`[e,f]`) are exhaustive, cyclic
order and adjacency are preserved, and the verifier constructs exactly
this one-step lift on the census (51,540 instances).

*3.2 (excursion swaps at `v`).* `r'_v = r_v - 1` (the `f`-occurrence is
removed; if `u = v` the two consecutive occurrences `e,f` merge into the
single `E`-occurrence). A swapped pair not involving the merged arc `PF'`
stays cyclically adjacent in `C` because the merged slot expands to the
consecutive pair `P,F`. If `PF'` swaps with a neighbour `X`, the two-swap
rotations (`P,F,X -> F,X` then `P,X`; `X,P,F -> X,P` then `X,F`) are
adjacent excursion swaps at each step and land on `lift(N')`; the
intermediate may leave `S_{e,f}`, which Lemma 3.1 explicitly allows and
nothing downstream forbids. Census instances: 3,408 non-merged, 6,816
merged-arc rotations in my verifier.

*3.3 (pair swaps with `v` not involved).* The inserted tails on expansion
are `e` (tail `u`) and `f` (tail `v`); since `v` is neither cut vertex,
only `e` matters, and an interior inserted `e` would already be an
interior `E`-tail in `C'`, contradicting forward-consecutiveness there.
Inserted tails therefore sit only at segment boundaries (cut edge `E`
itself, corresponding to `e` when the cut vertex is `u`), interleaving is
preserved, and the same cuts in `C` recombine the expanded segments to
`lift(N')`. I checked the boundary subcases `x = u`, `y = u`, `y = w`
against the proof text; all are covered by the same tail argument.
Census instances: 34,704 in my verifier.

## 5. Lift Lemma, Section 3.4: Steps A–B and the vacuity claim: PASS

This is the load-bearing case and the one I attacked hardest.

*Vacuity.* Segments are half-open (`S_i` starts at its cut and excludes
the next cut). The `v`-forward arc is `S0+S1` from `v1` to `v2`; every edge
of `S1` lies strictly between `v1` and `v2`, hence interior to that arc.
If `u = v`, `E` is itself a `v`-tail in `C'`, so `E in S1` would be an
interior `v`-tail, contradicting consecutiveness of the `v`-pair. Hence
`E in S1` implies `u != v`. The argument is correct, and both verifiers
assert its finite form (`E in S1` with `u = v` never occurs).

*Outside case (`E in S2` or `S3`).* No inserted `f` lies in `S0+S1`, so
the `v`-pair stays forward-consecutive. On the `y`-forward arc `S1+S2`
the only possible inserted tail is `e` when `y = u`; an interior `E` in
`S2` contradicts `y`-consecutiveness in `C'`, and `E` as first edge of
`S2` means `E = v2`, forcing `u = v = y`, excluded since `y != v`. The
one-step lift is then legal and lands on `lift(N')` (15,360 instances in
my verifier).

*Inside case, `E in S0` (Step A through `f`).* The pair `(f, v2)` is
forward-consecutive: the arc `f -> v2` is a suffix of expanded `S0`
followed by `S1`, both free of interior `v`-tails in `C'` (inserted `e`
when `u = v` precedes `f`, so `E = v1` here and `f` is not interior).
Interleaving `f,y1,v2,y2` holds because `f` sits inside segment `S0`
between `v1` and `y1`. The `y`-arc contains no `E`.

*Inside case, `E in S1` (Step A through `f`).* The pair `(v1, f)` is
forward-consecutive: the arc `v1 -> f` consists of old edges interior to
the `v`-forward arc, plus inserted `e` of tail `u != v` (vacuity above).
For the `y`-pair, if `y = u` and `E` is not the `y1` edge itself, `E`
would be an interior `y`-tail on `S1+S2` in `C'`; if `E = y1`, the
inserted `e` is at the arc boundary and `f` is not a `y`-tail. If
`y != u`, neither inserted tail has tail `y`. Interleaving
`v1,y1,f,y2` holds since `f` is inserted inside `S1`. Cut positions are
distinct because `v`-cuts and `y`-cuts have different tails. Census
instances: 6,864 in `S0` and 6,864 in `S1` in my verifier, with the
Step A pair swap's legality asserted by the move constructor (it refuses
non-consecutive or non-interleaved cuts).

*Step B.* After Step A, `R` and `lift(N')` agree on every `P_x` with
`x != v`: at `y` because the transposed predecessor pair is the same pair
read back through the contraction (a segment ending in `E` in `C'`
expands to end in `f`, which is exactly the `y = w` case, including
`y = u = w`), and elsewhere because a pair swap changes pairings only at
its two cut vertices and the lift preserves the remaining pairings under
the `e`/`E` and `f`/`E` correspondence. Lemma A then gives the same
`v`-arcs, and Lemma B reorders them by adjacent excursion swaps at `v`.
I probed the `y = u` and `y = w` predecessor identifications specifically;
both are correct, and my verifier asserts the Step B preconditions
directly (per-edge `pi` agreement at every head `!= v`, and equal sets of
`v`-arcs) before bubbling. The naive one-step lift fails exactly here —
the note's `((0,1),(0,1),(1,0),(1,0),(1,1),(1,1))` example is in the
census ranges and is exercised — and Steps A–B repair it as claimed.

## 6. The earlier inheritance objection: PASS (does not arise)

The original euler audit (R1/R2) invalidated a proof that restored a
pairing along a whole cycle in an alternative circuit and assumed the
result was a single circuit. The contraction induction makes no such
assumption: one pairing is imposed once by Lemma Move, both endpoints of
the remaining contracted path lie in `S_{e,f}` by construction, the
induction hypothesis is applied to the strictly smaller graph `G'`, and
every auxiliary circuit in the lift (the `S`-violating intermediate in
3.2, the Step A circuit `R`) is an ordinary circuit of `G` reached by
allowed swaps. No connectivity statement is assumed for any auxiliary
circuit. The objection therefore does not apply.

## 7. The audited verifier's coverage: PASS

I reran `verify_506_x10_euler_conn2.py` (14,856,608 checks, passes) and
read its [C] block against Section 3 of the note. [C] is constructive, not
a reachability sampling: for every occurring pair `e -> f` it checks the
contraction bijection in both directions against an independent
transition-system enumeration of `G'`, then for every typed move of `G'`
it builds the proof's exact lift (same move; the two-swap merged-arc
rotation; Step A pair swap through `f` followed by Step B bubbling), with
the Step B preconditions asserted, and checks it lands on `lift(N')`.
Case counters confirm the hard cases occur and are exercised:
`pair-v-S0` and `pair-v-S1` 78,952 each, `exc-v-merged` 94,896, alongside
the easy cases. Moves whose result is the same rotation class (e.g. an
excursion swap at `r_v = 2`) are discarded by the neighbour generator;
their lift is the identity, so nothing is lost. [M] checks the pi-form on
all ordered circuit pairs of census graphs with at most 120 circuits
(62,330 pairs), and [B] checks connectivity on the full census plus the
targeted families. This is finite evidence only — the proof is Sections
1–4 — but it tests the lemma as stated, including the hard case, and it
agrees with my independent reimplementation (Section 9).

## 8. Conclusions for Theorems U and E: PASS with repair

Removing `(H_conn)` changes no statement: Theorem U remains the primitive
form with the type-level reading (parallel copies share a type; circuits
compared as cyclic type sequences), and Theorem E keeps
`T_eu(u,L) = T_inv(u+1,L)`, `C_eu = 5 * 10^18`, worst-case `O(nL)`
word-RAM, `(P-complete)` on `E_15` for every `B >= |S|`, and `(P-sound)`
only on the slice `B = L`. Theorem W never used Theorem U and is
unchanged; `T_16 \ E_15` and `(P-sound)` for `B > L` remain open. The
minor textual repair (Section 10) is that the conn2 note's Section 5
summary lists Theorem E's imports as `(I-P), (I-YARD), (I-FE15), (I-K14),
(I-SPEC)` and `REFL` — exactly the list in the Theorem E heading of the
merged note — while the surrounding results also carry the already
recorded imported-audited qualifiers `(I-DEF)`, `(I-ENV)`, `(I-LN)` and,
for the strictness half of the coverage statement, `(I-K14F)`. The six
edits in Section 5 of the audited note preserve all of those qualifiers;
the integrator must not let the new unconditional wording drop them.

## 9. My verifier and break attempt

`python3 docs/research/verify_506_x10_euler_conn2_audit.py` (default mode)
checks: [T] the statement match and the ten exact edit anchors in
`x10-euler-506.md`; [K] the `L = 1, 2` base cases and the note's degenerate
graph; [B] connectivity on the census (1,422 graphs, 4,877 circuits —
agreeing with both predecessor verifiers); [L] Lemma Move pi-form with
its proof side-claims asserted (40,454 instances); [C] the contraction
bijection and constructive lift on census graphs with at most 40 circuits
(14,184 pairs, 125,556 moves; no pair skipped by the circuit cap), with
all case counters nonzero, including `pair-v-S0`/`pair-v-S1` (6,864 each)
and the vacuity assertion. Recorded output 2026-12-13:

```
[ok] [T] (H_conn) path form/use, Theorem C content, six edit anchors
[ok] [B] connected on census (1422 graphs, 4877 circuits)
[ok] [L] Lemma Move pi-form: 40454 instances (clean=31544, unclean-bubble=3150, unclean-pair=5760)
[ok] [C] contraction/lift constructive: pairs=14184, moves=125556, exc-other=51540, exc-v-nonmerged=3408, exc-v-merged=6816, pair-other=34704, pair-v-outside=15360, pair-v-S0=6864, pair-v-S1=6864
OK: all conn2-audit checks passed (1624549 checks)
```

The `--extended` mode additionally runs connectivity on the earlier
audit's exhaustive ranges beyond the census (2 vertices mult `<=4` edges
`<=9`: 64 graphs; 3 vertices mult `<=3` edges `<=11`: 2,164; 4 vertices
mult `<=2` edges `<=9`: 9,535; 5 vertices mult `<=1` edges `<=10`: 47,424;
59,187 graphs total). No disconnected swap graph was found in any of
these ranges. Recorded extended output (2026-12-13):

```
[ok] [B+] exhaustive beyond census: 59187 graphs, 1018464 circuits
OK: all conn2-audit checks passed (64689256 checks)
```

This is evidence only; the proof is the note's Sections 1–4.

## 10. Exact repairs

- **R1 (textual, conclusions wording).** In the six edits to
  `x10-euler-506.md`, keep the recorded qualifiers: Theorem E is
  unconditional modulo `(I-P), (I-YARD), (I-FE15), (I-K14), (I-SPEC)` and
  the `REFL` reading as its heading already states, with `(I-DEF)`,
  `(I-ENV)`, `(I-LN)` untouched in Section 1.1 and the coverage
  proposition in Section 7 still "modulo (I-K14F) and the `REFL`
  reading". No constant, scope, or statement changes.
- No mathematical repair to Theorem C, Lemma Move's pi-form, the
  contraction, or the Lift Lemma is needed.

## 11. Merge compatibility

`git merge-tree --write-tree origin/optimal-noisy HEAD` exits 0 (clean
merge, checked on this branch before push). The audit files
are new; the Section 5 edits touch only `x10-euler-506.md`, the status
addendum of `x10-euler-audit-506.md`, and leaf O6 of
`m2-gap-map-506.md`.

## Ledger

- **Question.** Careful independent audit of the claimed proof of
  `(H_conn)` in `x10-euler-conn2-506.md` (Theorem C by contraction
  induction; Lemma Move pi-form imported; Lift Lemma with the short-side
  Steps A–B) before it is merged into `optimal-noisy`: exact statement
  match with Theorem U's use, the imported Lemma Move, the contraction
  step, every Lift Lemma case including the vacuity claim, the earlier
  inheritance objection, the audited verifier's constructive coverage,
  and the conclusions for Theorems U/E at unchanged scope and constants;
  plus an independent exhaustive break attempt on small multigraphs with
  loops and parallel edges (#506 milestone 2, exactly `eps = 1/20`).
- **Result.** **PASS with minor textual repair.** Theorem C is proved in
  the form Theorem U uses (a swap path between any two labelled circuits;
  the literal Lemma Move iteration remains open and unneeded). Lemma
  Move's pi-form is exactly what the merged proof constructs; the
  contraction is balanced, weakly connected on its support, and strictly
  smaller; the Lift Lemma is correct in every case, including `E` in the
  short side by Step A (pair swap through `f`) and Step B (bubbling at
  `v`), with the vacuity `E in S1 => u != v` correct for half-open
  segments. The earlier inheritance objection does not arise. Theorem U
  (primitive) becomes unconditional; Theorem E becomes unconditional
  modulo its recorded imports and the `REFL` reading, at unchanged scope
  and constants (`C_eu = 5 * 10^18`). No counterexample was found in the
  census or the exhaustive extended ranges.
- **Epistemic class.** Independent audit note; analytical proof review
  cross-checked by exact finite computation (integers only). Not
  Lean-checked.
- **Assumptions.** The #506 scope lock (exactly `eps = 1/20`); the
  definitions of `x10-euler-506.md` Section 2; the recorded imports of
  that note at their scopes; the `REFL` reading as recorded there.
- **Evidence.** This note Sections 1–9; my verifier (1,624,549 checks in
  default mode); the audited verifier rerun (14,856,608 checks, passes);
  predecessor verifiers rerun after the Section 5 edits
  (`verify_506_x10_euler.py` 17,013 passes;
  `verify_506_x10_euler_conn.py` 7,683 passes;
  `verify_506_x10_euler_audit.py` 16,758 passes). The conn audit's
  verifier [H] text extraction is superseded by those edits (it looks
  for the former `(H_conn)` wording in the euler note, now replaced by
  the Theorem C connectivity paragraph); its connectivity census is
  independently reproduced by my verifier [B] and `--extended` mode.
- **Failed approaches.** Attacked the short-side lift at the boundary
  subcases (`E = v1`, `E = y1`, `y = u`, `y = w`, `u = v`, `u = w`,
  `r_v = 1`): each is excluded or handled by the tail argument, and the
  constructive census checks (including the note's degenerate graph)
  confirm it. Searched the exhaustive extended ranges for a disconnected
  labelled swap graph: none found. No gap in the pi-form reading of
  Lemma Move was found.
- **Recommended next packet.** Apply the six Section 5 edits (done on
  this branch) and close leaf O6 of the gap map; separately, resolve
  `REFL` by a proved definition and attack `T_16 \ E_15`. Termination of
  the specific Lemma Move iteration is not needed for Theorems U/E.
- **Branch and commit.** `research/506-s50-eulerconn2audit-20261213`,
  based on `origin/research/506-s50-eulerconn2-20261213` at `5d811b49`
  with `origin/optimal-noisy` merged. Files:
  `docs/research/x10-euler-conn2-audit-506.md`,
  `docs/research/verify_506_x10_euler_conn2_audit.py`, plus the Section 5
  edits to `docs/research/x10-euler-506.md`, the status addendum to
  `docs/research/x10-euler-audit-506.md`, and the O6 closure in
  `docs/research/m2-gap-map-506.md`. Signed commits; no merge into
  `main`; no GitHub post.
