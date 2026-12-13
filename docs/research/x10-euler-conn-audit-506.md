# Independent audit of `x10-euler-conn-506.md`: the `(H_conn)` statement, the low-degree case, the excursion lemma, the parity invariant, the bouquet case and the census (#506 milestone 2, exactly `eps = 1/20`, Goal B)

Status: **independent audit; PASS with repairs** (R1, R2 below; neither affects
the note's main status claim that `(H_conn)` is open). Session 50, 2026-12-13,
branch `research/506-s50-eulerconnaudit-20261213`, based on
`origin/research/506-s50-eulerconn-20261213` at `1e11b20f`. The audited note is
[x10-euler-conn-506.md](x10-euler-conn-506.md) with verifier
[verify_506_x10_euler_conn.py](verify_506_x10_euler_conn.py); I wrote neither.
The statement audited is `(H_conn)` of the repaired, merged
[x10-euler-506.md](x10-euler-506.md) (audited in
[x10-euler-audit-506.md](x10-euler-audit-506.md)), whose scope imports
[composition3-promise-506.md](composition3-promise-506.md) and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
adds no decoder and claims no milestone. Companion finite verifier:
[verify_506_x10_euler_conn_audit.py](verify_506_x10_euler_conn_audit.py)
(standard library only; integers only; deterministic; no floating point in any
decision or printed value; about five seconds).

Exactly `eps = 1/20` throughout; no other noise rate is considered. No general
lower bound is claimed or endorsed. No Lean; no manuscript change.

## 0. Verdict summary

| Item | Verdict |
|---|---|
| `(H_conn)` quoted exactly as merged and used as the Euler note uses it | **PASS** (verbatim; the note correctly observes that Theorem U consumes only a swap path, and explicitly does not prove the merged note's "equivalently") |
| Low-degree case: Lemma 3.1, Theorem D2, Corollary 3.2 | **PASS** (proof correct; independently rechecked, including the stronger labelled form) |
| Excursion lemma, Lemma X1 | **PASS with repair** (statement true; the induction step at lines 240–247 is invalid; repaired proof in §4 below) |
| Does the "corrected" excursion lemma correct a merged note? | **PASS (nothing to correct)** (the strong form occurs in no merged note and is cited by none; the correction is internal to `x10-euler-conn-506.md` §5) |
| Parity invariant, Lemma Q1 | **PASS with repair** (the lemma is true but the invariant is trivially constant; "triviality is not proved" is wrong) |
| Bouquet case, Proposition B1 | **PASS** (proof correct; 189 census graphs rechecked) |
| Census: coverage, counts, evidence-only status | **PASS** (1,422 graphs, 4,877 circuits, 660 low-degree graphs independently reproduced; the 7,683 check count decomposes exactly) |
| Status honesty (no unproved case claimed closed) | **PASS with repair** (minor textual/stated-status errors R2; no mathematical overclaim about `(H_conn)`) |
| Counterexample to `(H_conn)` beyond the census | **none found** (evidence only; 59,187 graphs in exhaustive extended ranges, plus nine targeted families) |
| Merge into `origin/optimal-noisy` (`523ece11`) | **PASS** (`git merge-tree` clean) |

Overall: **PASS with repairs.** Every mathematical statement the note proves is
true in the instances I could test, and its central status claim is correct:
`(H_conn)` is neither proved nor refuted there, and connectivity of the
labelled swap graph remains open. The two defects are local to the excursion
lemma's induction (repairable, repaired here) and to the parity lemma's
self-assessment (the invariant is trivial, so it cannot obstruct
connectivity). No counterexample to `(H_conn)` was found.

## 1. Method and scope

I read the scope lock and the merged notes on `origin/optimal-noisy` that
govern this line: `x10-euler-506.md`, `x10-euler-audit-506.md`,
`x10-k14-506.md`, `x10-k16-506.md`, `composition3-promise-506.md` and
`joint-input-linear-goal-506.md`, then the audited note and its verifier. I ran
the original verifier (7,683 checks, passes, about one second) and wrote an
independent verifier with a different enumeration method: circuits are
enumerated as transition systems (a bijection `In(v) -> Out(v)` at every vertex
whose successor map is one cycle), not by the original's depth-first edge
sequence search, and the two move types are recomputed from the definitions of
`x10-euler-506.md` Section 2. I also wrote the scratch searches quoted in §8
and §9 with the same exact machinery.

All arithmetic is integer; no decision uses floating point. Finite results are
labelled evidence and are never used to claim `(H_conn)`.

## 2. The `(H_conn)` statement: PASS

The note quotes `(H_conn)` at lines 40–45. The merged statement is at
`x10-euler-506.md` lines 295–303:

> *For every labelled Eulerian circuits `C` (primitive type) and `D'` in the
> same graph, iterating Lemma Move from `C` towards `D'` (recomputing a
> shortest cycle excursion at each step) reaches `D'` in finitely many steps.
> Equivalently, the labelled swap graph is connected.*

My verifier extracts both texts and compares them after whitespace
normalisation: they are identical, including the `primitive type` restriction
on `C` and the `Equivalently` clause. The note's Section 1 is also right that
the merged note's proof consumes only a path: `x10-euler-506.md` line 312 says
"By `(H_conn)` there is a swap path from `C` to that lift", and the path lemma
(lines 220–231) needs nothing more. Lemma 1.1 of the audited note is therefore
correct: connectivity of the labelled swap graph suffices for Theorem U.

Two precise remarks, both already made by the note:

- The merged note asserts "Equivalently, the labelled swap graph is
  connected". The implication *iteration terminates ⇒ a swap path exists* is
  immediate; the converse is not proved anywhere, and the audited note says so
  (lines 49–54 and 114–117). The merged note's "equivalently" is thus an
  unproved assertion, not a fact; the audit's finding is that Theorem U does
  not need it.
- The note's actual target is connectivity, which is *weaker* than the full
  merged hypothesis (termination of the specific Lemma Move iteration). This
  is a sufficient form, not the full stated hypothesis, and the note labels it
  as such throughout ("sufficient form", "this packet treats connectivity as
  the target"). No overclaim.

Verdict: **PASS**. The statement is quoted exactly, and the weakening is
explicit and justified for the use made of it.

## 3. The low-degree case: PASS

This section assumes `r_v = indeg(v) = outdeg(v) <= 2` at every vertex.

**Lemma 3.1 (interleaving).** The endpoint check is the merged note's; I
recomputed the pairing effect directly. At an interleaved pair with cuts
`s (v), f (w), vend (v), wprev (w)` and arcs `S0 S1 S2 S3`, the pair swap gives
`S0 S3 S2 S1`. At `v` the two incoming arc-ends are the ends of `S3` and `S1`
and the two outgoing starts are those of `S0` and `S2`; before the swap
`S3 -> S0`, `S1 -> S2`, after it `S1 -> S0`, `S3 -> S2` — the transposition. At
`w` dually. Since `r_v = r_w = 2`, each bijection is replaced by the other.
Fact 2.2 (a rotation preserves every `P_v`) then separates `C'` from `C`. The
result is one circuit because the segment permutation `(0 3 2 1)` is a
four-cycle. Correct.

**Theorem D2 (laminar uniqueness).** Proof read line by line. The induction on
the number of `r = 2` vertices is sound:

- Under "no interleaved pair", the excursions of `r = 2` vertices form a
  laminar family: two such intervals that cross exhibit the alternating
  `v,w,v,w` pattern, and two excursions of one vertex are complementary.
- For a minimal excursion `E` at `v`, no `r = 2` occurrence lies strictly
  inside `E`. One occurrence of `w` inside and one outside would interleave
  with `v`; two inside would produce a `w`-excursion strictly inside `E`,
  contradicting minimality.
- Hence all internal vertices of `E` have `r = 1`; the outgoing edge at such a
  vertex is forced, so every circuit traverses `E` contiguously. After `E`
  ends at `v`, the only unused outgoing edge at `v` is the first edge of the
  other excursion `F` (the first edge of `E` is used), and dually; so `P_v` is
  forced in every circuit.
- Deleting `E` leaves a balanced weakly connected `G'` (the internal vertices
  of `E` disappear, and `E`, `F` share only `v`), circuits biject with those of
  `G'`, and the restricted circuit inherits "no interleaved pair". Induction.

The base case (`r = 1` everywhere: one directed cycle) is correct.

I rechecked more than the note's verifier does. The note's verifier checks
only type classes (`nt == 1`); my verifier checks the stronger labelled claim
`len(C) == 1` for every census circuit with no interleaved pair: 532 circuits,
no failure. **Corollary 3.2** is the contrapositive and is correct.

Verdict: **PASS**.

## 4. The excursion lemma: PASS with repair

**Lemma X1.** *Let `C` be a circuit of primitive type, and suppose every
adjacent excursion swap of `C` produces a cyclic type sequence that is a
rotation of that of `C`. Then every vertex has at most two distinct excursion
contents.*

The statement is true (I verified it on every qualifying census circuit, and
in fact the stronger fact that every permutation of the excursion blocks of
such a circuit is a rotation). But the proof at lines 240–247 is not valid as
written:

> By Lemma 2.1 every permutation of the blocks is reachable by adjacent swaps,
> and each intermediate is a circuit; by hypothesis each adjacent swap is a
> rotation, so by induction **every** permutation of the blocks yields a
> rotation of `C`.

The hypothesis is stated for `C` only. After the first adjacent swap the
circuit `C'` is a rotation of `C` as a *type sequence*, but it is in general
not a rotation of `C` as a labelled circuit, so the hypothesis does not apply
at `C'`, and the induction has no induction hypothesis to use. (At `r_v = 2`
the swapped circuit is a rotation of `C`, but for `r_v >= 3` it is not.) The
final "More directly" sentence then invokes "every rearrangement", which is
weaker than what is available and also unproved.

*Repair R1 (complete).* Do not induct over permutations. Fix `v` with excursions
`E_1,...,E_r` and contents `s = (s_1,...,s_r)` in cyclic order. For each `i`,
the swap of the adjacent blocks `E_i, E_{i+1}` is an adjacent excursion swap
of `C`, hence its type sequence is a rotation of `C`'s. Reading the
`v`-excursions of a rotation of `C` gives a cyclic shift of `s`. Hence:

> for every `i`, the cyclic word obtained from `s` by transposing `s_i` and
> `s_{i+1}` is a cyclic shift of `s`.  (★)

Now the combinatorial lemma: *a cyclic word satisfying (★) has at most two
distinct letters.* Proof: suppose it has at least three. Choose `i` with
`s_i != s_{i+1}` (such an adjacent pair exists). Let `t` be the word after the
swap; by (★) `t` is a rotation, say `t(j) = s(j - k)`. Since the swap is
visible, `k != 0`. Since `t(j) = s(tau(j))` with `tau = (i i+1)`, the word `s`
is invariant under `pi = tau o rho_k` (`rho_k` the rotation by `k`). Let
`d = gcd(k, r)`. If `d = 1`, `rho_k` is one `r`-cycle and `tau` transposes two
of its elements, so `pi` has two cycles and `s` takes at most two values:
contradiction. If `d >= 2`, the cycles of `rho_k` are the residue classes mod
`d`, so `i` and `i+1` lie in different cycles; `tau` merges them, and `i`,
`i+1` lie in one cycle of `pi`, forcing `s_i = s_{i+1}`: contradiction. Hence
at most two distinct contents. ∎

The note's Remark (lines 259–262) is correct given the lemma: if `r_v >= 2`
and all excursions at `v` have one content `E`, then `C = E^{r_v}` is
imprimitive.

My verifier additionally checks the combinatorial core exhaustively for all
cyclic words of length `<= 8` over three letters; this is a cross-check of the
general proof above, not the proof.

Verdict: **PASS with repair**; the repaired proof above closes Lemma X1.

## 5. Does the excursion lemma "correct" a merged note?

**No, and there is nothing to list.** The strong form `r_v <= 2` for every `v`
(the "tempting conclusion") is refuted in Section 5 of the audited note. I
searched every merged `docs/research/*-506.md` for the strong form and for an
"excursion lemma", and searched the histories of `x10-euler-506.md` and
`x10-euler-audit-506.md` (`git log -S`) for it: it occurs in no merged note. It
is cited by no merged note or line. The only occurrences are inside
`x10-euler-conn-506.md` (lines 60–64, 233–262, 264–281, 356–358) and its
verifier's docstring. So the "corrected form" is a correction of an internal
tempting claim, not of repository content; nothing outside the note needs
updating.

Verdict: **PASS** (the premise of the question does not hold).

## 6. The parity invariant: PASS with repair

**Lemma Q1.** In the low-degree case each adjacent pair swap flips the pairing
at exactly two vertices (Lemma 3.1) and each adjacent excursion swap changes no
pairing (it is a rotation, Section 3). Hence the parity of
`#{v : P_v(C) != P_v(C0)}` is invariant. That is correct.

But the note then says "This is an invariant only; it is not proved trivial
here" and lists as open "whether the parity invariant of Lemma Q1 is trivial"
(lines 218–231, 359–361), and treats the census's single parity class as
evidence. The invariant *is* trivially constant: starting from `C0` the count
is `0`, every move changes it by `0` or `+-2`, so it is always even. In
particular it cannot obstruct connectivity, and the census's "single parity
class" is automatic, not evidence. My verifier checks 2,408 pair swaps (each
flips exactly two vertices, i.e. four edge-successor values) and 4,414
excursion swaps (each changes none), and confirms the even parity on all 660
low-degree census graphs.

Verdict: **PASS with repair**: replace "it is not proved trivial here" and the
Section 9 open item by "trivial: the parity is always even; no obstruction".

## 7. The bouquet case: PASS

**Proposition B1.** If exactly one vertex `v` has `r_v >= 2`, every non-`v`
vertex has one in- and one out-edge, so each edge lies on a forced path from
`v` to `v`; the graph decomposes into `r_v` arcs at `v`, determined by `G`
alone (weak connectivity forces every cycle through `v`, since a vertex
shared by two cycles would have degree `>= 2`). A circuit is exactly a cyclic
order of the arcs, and adjacent excursion swaps realise all adjacent
transpositions of the cyclic order, hence all cyclic orders. Every
intermediate is a circuit. Connected. The proof is correct.

Finite recheck: 189 census graphs have exactly one branching vertex; all have
one swap component. The two instances of the note have 24 and 6 circuits, as
recorded.

Verdict: **PASS**.

## 8. The census: PASS

The note's Section 7 lists the ranges: all balanced weakly connected directed
multigraphs on `1` vertex (multiplicity `<= 4`, `<= 6` edges), `2` (`<= 3`,
`<= 8`), `3` (`<= 2`, `<= 7`), `4` (`<= 1`, `<= 8`), parallel copies sharing a
type. The verifier's `all_multigraphs` enumerates exactly those multiplicity
vectors and filters balanced and weakly connected; there is no hidden filter.
My independent transition-system enumeration gives **1,422 graphs, 4,877
circuits, 660 graphs with `r_v <= 2`**, matching the recorded output, and the
full swap graph is connected on every one of the 1,422 graphs. The recorded
`7,683` checks decompose exactly as

```
7 ([A]) + 4,219 ([B]) + 1,422 ([C]) + 1,373 ([D circuits]) + 660 ([D parity]) + 2 ([E]) = 7,683.
```

The note is explicit that the census is "finite evidence, not a proof of
connectivity" (Section 7) and the status line and ledger repeat it. The
conclusions drawn from it are stated as evidence only. The type-level caveat of
Section 8 is also correct: the graph `0->2, 1->0, 1->2, 2->1, 2->1` has two
labelled circuits, one type class, a primitive circuit with an interleaved pair
`(1,2)`, and the two outgoing copies at vertex `2` share the type `(2,1)`; so
"different labelled circuit" does not imply "non-rotation type swap", and the
note does not claim the type-level step.

Verdict: **PASS**.

## 9. Counterexample search beyond the census: none found (evidence)

With the same exact machinery I searched for a disconnected labelled swap graph
beyond the census ranges: exhaustive on `2` vertices (multiplicity `<= 4`,
`<= 9` edges: 64 graphs), `3` vertices (`<= 3`, `<= 11` edges: 2,164),
`4` vertices (`<= 2`, `<= 9` edges: 9,535), `5` vertices (`<= 1`, `<= 10`
edges: 47,424), plus the targeted families in the verifier (5+5 two-vertex
edges, high-degree loop families, `K_3` doubled, `K_3` with two loops at each
vertex, the theta graph, a doubled figure-eight, a graph with a bridge between
two blobs). **No disconnected swap graph was found**: the exhaustive extended
ranges contain the `2`-, `3`- and `4`-vertex census ranges, so together with
the four `1`-vertex census graphs this covers 59,191 distinct graphs and the
targeted families. This is evidence for `(H_conn)`, not a proof; it does not
change the note's open status. The exhaustive ranges are available as
`python3 docs/research/verify_506_x10_euler_conn_audit.py --extended`.

One caution about the note's own wording: its Section 9 mentions "earlier
working searches on 2-5 vertices" that are not recorded anywhere in the note,
so they are not reproducible. The search above is recorded and reproducible.

## 10. Status honesty: PASS with repair

No case is claimed closed that is not. All four named results are true; Lemma
X1's proof gap is repaired in §4. `(H_conn)` is explicitly stated as neither
proved nor refuted, Theorems U/E remain conditional, no milestone is claimed,
and no status line of `x10-euler-506.md` is changed. The following textual
errors should be repaired before merge:

- **R2a.** Status line 9: "the exact finite census of Section 6 finds no
  counterexample" — the census is Section 7 (cf. line 71).
- **R2b.** Section 9 line 354: "The low-degree case is the only general case
  proved" — Proposition B1 (bouquet) is also a proved general case.
- **R2c.** Lines 218–231 and 359–361: the parity invariant is trivial (see §6).
- **R2d.** Section 9 line 353: "earlier working searches on 2-5 vertices" is
  not recorded; either drop it or cite a reproducible search.

Verdict: **PASS with repair**.

## 11. Merge compatibility

`git merge-tree --write-tree origin/optimal-noisy HEAD` on this branch
(`origin/optimal-noisy` = `523ece11`) exits `0` with a clean tree (no
conflicts): the audit files are new files and do not touch anything merged
after the audited note's base. The audited note's base `21743dd1` is an
ancestor of `523ece11`, and `x10-euler-506.md` is byte-identical between
`21743dd1` and current `origin/optimal-noisy`, so the statement audited is
the merged one.

## 12. My verifier

`python3 docs/research/verify_506_x10_euler_conn_audit.py` (integers only;
deterministic; no floating point). It [H] compares the `(H_conn)` quote with the
merged note and checks that Theorem U's proof uses a path; [A] rechecks
`AABABB`; [S5]/[S8] recheck the Section 5 and Section 8 examples; [X1] checks
the excursion lemma on the census, the combinatorial core exhaustively, and
the all-block-permutations strengthening; [Q1] checks the pairing effects and
the triviality of the parity invariant; [D2] checks the strong labelled
low-degree statement; [B1] checks the bouquet case; [C] reproduces the census
counts and the 7,683-check decomposition; [B+] searches beyond the census
(`--extended` for the exhaustive ranges). Recorded output (default mode):

```
[ok] [H] (H_conn) verbatim; Theorem U uses only a swap path
[ok] [A] AABABB: excursion swaps rotations; pair swap connects
[ok] [S5] strong excursion form false: primitive, unique class, r=3, 2 contents
[ok] [S8] type-level converse false: interleaved pair, one type class
[ok] [X1] census conclusion, combinatorial core, all block permutations
[ok] [Q1] pair swaps 2408, excursion swaps 4414: parity invariant is trivial (always even)
[ok] [D2] strong low-degree uniqueness on 532 no-interleaving circuits
[ok] [B1] bouquet case on 189 census graphs and the two instances
[ok] [C] census: 1422 graphs, 4877 circuits, 660 r<=2; 7683 = 7+4219+1422+1373+660+2
[ok] [B+] 2 vertices, 5+5 edges no loops: 2880 circuits, one component
[ok] [B+] 2 vertices, loops 5,1 cross 2: 2880 circuits, one component
[ok] [B+] 2 vertices, loops 4,4 cross 1: 576 circuits, one component
[ok] [B+] 1 vertex, 7 loops: 720 circuits, one component
[ok] [B+] K3 doubled: 2592 circuits, one component
[ok] [B+] K3 plus two loops each: 648 circuits, one component
[ok] [B+] theta: 192 circuits, one component
[ok] [B+] figure-eight doubled: 4 circuits, one component
[ok] [B+] bridge between blobs: 4 circuits, one component
OK: all x10-euler-conn audit checks passed (39736 checks)
```

The `--extended` output (tail, after the same family lines; exhaustive ranges
beyond the census; 98,923 checks in that mode) is:

```
[ok] [B+] exhaustive beyond census nv=2 mult<=4 edges<=9: 64 graphs
[ok] [B+] exhaustive beyond census nv=3 mult<=3 edges<=11: 2164 graphs
[ok] [B+] exhaustive beyond census nv=4 mult<=2 edges<=9: 9535 graphs
[ok] [B+] exhaustive beyond census nv=5 mult<=1 edges<=10: 47424 graphs
[ok] [B+] extended exhaustive search: 59187 graphs, no counterexample
OK: all x10-euler-conn audit checks passed (98923 checks)
```

## 13. Limitations of this audit

The low-degree, excursion, parity and bouquet verdicts are proof reviews
cross-checked by finite recomputation; only the finite parts are machine
checked. The `(H_conn)` statement verdict is textual and mathematical reading,
not formalisation. The no-counterexample verdict is finite evidence. The
`REFL` reading and the statistical scope are inherited from the merged Euler
note and are not re-audited here. `(H_conn)` remains open.

## Ledger

- **Question.** Independent audit of `x10-euler-conn-506.md` +
  `verify_506_x10_euler_conn.py` before merge into `optimal-noisy`: is
  `(H_conn)` stated exactly as the merged Euler note uses it, are the
  low-degree case, the excursion lemma, the parity invariant and the bouquet
  case proved, does the "corrected" excursion lemma correct a merged note,
  does the census cover what it says and stay evidence-only, is the status
  honest, and is there a counterexample among small instances beyond the
  census?
- **Result.** **PASS with repairs.** `(H_conn)` is quoted verbatim and the
  note correctly shows only a swap path is used (the merged "equivalently" is
  unproved and the note says so). The low-degree Theorem D2 and the bouquet
  case are correct. The excursion lemma is true but its induction step is
  invalid; a complete repair is supplied (§4). The parity invariant is true
  but trivially constant; the note's "triviality open" is wrong (§6). Nothing
  in a merged note cites the refuted strong excursion form, so nothing needs
  correcting outside the note. The census counts are exactly reproduced. No
  counterexample to `(H_conn)` found in the 59,187 graphs of the exhaustive
  extended ranges (plus the `1`-vertex census graphs and the targeted
  families). `(H_conn)` remains open and the note says so.
- **Epistemic class.** Independent audit note; analytical; finite parts exact
  (integers only). Not Lean-checked.
- **Assumptions.** #506 scope lock (exactly `1/20`); the definitions of
  `x10-euler-506.md` Section 2 and the scope imports of
  `composition3-promise-506.md` at their scope; the recorded `REFL` reading of
  the merged Euler note is not re-audited here.
- **Evidence.** This note §§2–11; my verifier (recorded output §12);
  the original verifier rerun (7,683 checks, passes); `git merge-tree` clean.
- **Failed approaches.** Tried to break Theorem D2 with graphs where a
  single `r = 2` occurrence sits inside a minimal excursion: this forces an
  interleaving or a smaller excursion, so no counterexample. Tried to find a
  merged note containing the strong excursion form: none exists. Searched
  59,187 graphs beyond the census for a disconnected swap graph: none found.
- **Recommended next packet.** Prove connectivity of the labelled swap graph in
  the remaining multi-excursion case (or find a counterexample with a smarter
  invariant search); repair the four textual items R2a–R2d in
  `x10-euler-conn-506.md` before it is merged; do not update the Theorem U/E
  status lines until the general proof closes.
- **Branch and commit.** `research/506-s50-eulerconnaudit-20261213`, based on
  `origin/research/506-s50-eulerconn-20261213` at `1e11b20f`. Files:
  `docs/research/x10-euler-conn-audit-506.md`,
  `docs/research/verify_506_x10_euler_conn_audit.py`. Signed commits; no merge
  into `main`; no GitHub post.
