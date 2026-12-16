# Independent audit of the shared-one `L = 5` break-point and shared-edge packet: Theorem 2.1, Proposition 3.1, Exhibit S and the new censuses (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-L5-1-R-L5-4, applied on this
branch to [x10-o1-l5-506.md](x10-o1-l5-506.md) and the O1 gap-map entry; no
Lean; no manuscript change.** Session 50, 2026-12-16, branch
`research/506-s50-o1l5audit-20261216`, based on
`origin/research/506-s50-o1l5-20261216` at `365b50ec` with
`origin/optimal-noisy` merged (at `3a4db6e0` at audit merge time; both sides
of the gap map kept). Audited object:
[x10-o1-l5-506.md](x10-o1-l5-506.md) with
[verify_506_x10_o1_l5.py](verify_506_x10_o1_l5.py),
[verify_506_x10_o1_l5_search.go](verify_506_x10_o1_l5_search.go) and the O1
entry of [m2-gap-map-506.md](m2-gap-map-506.md), against the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre
truths, unknown `h >= L >= 2`; `n` iid uniform-start reads of length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly
in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` including
preprocessing and output). Audited imports:
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) as repaired by
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (repairs R-F1-R-F2),
[x10-o1-share-506.md](x10-o1-share-506.md) with its review (R-S1-R-S8), and
[x7-o1-r0-506.md](x7-o1-r0-506.md) with its review (R-r0-1-R-r0-6), at their
audited scopes.

The audit verifiers are
[verify_506_x10_o1_l5_audit.py](verify_506_x10_o1_l5_audit.py) (113 exact
checks, all passing, about 3 m 41 s) and
[verify_506_x10_o1_l5_audit_search.go](verify_506_x10_o1_l5_audit_search.go)
(two-pass streaming census searcher), both written from the definitions for
this audit with no code imported from the packet verifier or the packet Go
searcher: cycles from an iterative distinct-vertex DFS from the minimum
vertex, normalized marginals grouped by SHA-256 digests of the exact reduced
rationals with exact cross-multiplied rechecks, fibres from an own
backtracking enumeration over edge-type counts, and Euler-fibre quotients
from exact rational Gaussian elimination (packet: Bareiss; mine:
Fractions). P5 marginals were checked over *all* offset sets, not only
through 0. The packet verifier was rerun (Sec. 6): `OK 76 checks passed`;
the packet Go searcher was rerun at all its documented caps (Sec. 4).

## 0. Verdicts

| # | Packet claim | Audit verdict |
|---|---|---|
| 1 | Lemma 1.1 and Theorem 2.1: Conjecture 5.1 at `L = 3, 4` for arbitrary pairs including shared-edge petals (the fibre-note proof never uses edge-disjointness), against [x10-o1-fibre-506.md](x10-o1-fibre-506.md) as repaired by R-F1-R-F2 | **PASS with repair** R-L5-1 (the `L = 4` proof omitted the length-1 loop subcase; theorem and extension claim correct) |
| 2 | Proposition 3.1 (exact break-point at `L >= 5`; no offset triple is a vertex, pinning counts not forced to 1) and Exhibit P5 (`000110111001 / 000100111011`, all counts 2 at shared vertex `0011`) | **PASS** (every finite number reproduced exactly, over all offset sets) |
| 3 | Refutation of the unweakened fibre bound by `S = 0011001` at `L = 3` (singleton fibre, `k = 3`, two shared edges; `F`/`Q` table at `1 <= m,m2 <= 3`), and replacements Remark 4.1, Corollary 4.2 (conditional), Corollary 4.3 (unconditional disjunction); shared-edge `k >= 2` residual labelled open | **PASS with repair** R-L5-2 (unbounded "(m,1)-type" quotient wording narrowed to the tabulated range; all mathematics correct) |
| 4 | New censuses (ternary `L = 5` to 18: 9,336,856 cycles, 258 pairs; ternary `L = 6` to 16: 24 pairs; quaternary `L = 5,6` to 12: 6 pairs each; quaternary `L = 4` to 12: 0 pairs; zero shared-one pairs everywhere) and reproduction of the audited `B(2,4)` and partial-`B(2,6)` numbers | **PASS with repair** R-L5-3 (every census number reproduced on my searcher; the degree-3-only runs quoted in Sec. 5.3 and ledger (iv) were auxiliary in the packet and are now backed by audit verifier `[E]`/`[F]`/`[G]`) |
| 5 | Scope: Conjecture 5.1 open for `L >= 5`; O1 stays OPEN; no other leaf upgraded | **PASS** |
| 6 | The packet verifier (76 checks) and the Go searcher: rerun; checks test the stated claims and are not vacuous | **PASS** (reruns green and exact; remarks in Sec. 6, none affecting a stated claim) |

The honest summary: the mathematical content of the packet is correct.
Lemma 1.1 is the balance algebra with no hidden hypothesis; Theorem 2.1
really does extend the `L = 3, 4` shared-one exclusion to shared-edge pairs
because neither case uses edge-disjointness; Proposition 3.1 pinpoints the
break at `L = 5` with a checkable exhibit; Exhibit S really kills the
edge-disjoint-free fibre bound; and Corollaries 4.2-4.3 are the strongest
true replacements, with the residual honestly labelled open. Every census
number in Sec. 5.2 reproduces on independent code at the claim caps. The
repairs are a missing loop subcase sentence, an unbounded quotient phrase
narrowed to its table, backing for two auxiliary degree-3-only runs, and
one wrong adjective in the gap-map entry. O1 stays **OPEN** and nothing
else is upgraded.

## 1. Lemma 1.1 and Theorem 2.1 (`L = 3, 4`, shared edges allowed) — PASS with repair R-L5-1

**Lemma 1.1.** With `c_S = m 1_C + m2 1_Y` and `S` `r`-balanced against `C`,
`T_A(S) = m T_A(C) + m2 T_A(Y)` by linearity of marginals in the window
multiset, and balance gives `T_A(S) = (h/p) T_A(C)`, so
`m2 T_A(Y) = (m2 q/p) T_A(C)` and `m2 >= 1` cancels. I checked the base
identity `T_A(S) = T_A(C) + T_A(Y)` on Exhibit S at degrees 1, 2, 3 over all
offset sets (audit `[A]`). No simplicity, disjointness or vertex hypothesis
is used, exactly as stated. This is the same algebra the share note's
Theorem 4.3(2) proof already flags as hypothesis-free ("only its algebra is
used", as repaired R-S3); Lemma 1.1 correctly extracts it, so the
triple-balance conclusion for shared-edge petals is not an extrapolation
beyond the audited proof. The import table's "used via Lemma 1.1" is
accurate.

**Theorem 2.1, `L = 3`.** `A = (0,1,2)` is the full window. A simple cycle
has distinct windows (a repeated window repeats its `(L-1)`-mer prefix), so
`1_C, 1_Y` are 0-1 and equal normalized marginals give equal supports, equal
lengths and `1_C = 1_Y`. The support is one directed cycle (in-degree =
out-degree = 1 on its vertices), whose Euler circuit is unique up to
rotation, including the length-1 loop; hence `C = Y` as edge sets,
contradicting distinctness. Edge-disjointness is never invoked. Correct.

**Theorem 2.1, `L = 4`.** `A = (0,1,2)` is the shared vertex `X`, counted
once in each simple cycle, so normalization at `X` forces `|C| = |Y|` and
then exact vertex-multiset equality. For `|C| = |Y| > 1`, equal supports
contradict exactly one shared vertex. **Repair R-L5-1:** the subcase
`|C| = |Y| = 1` was missing — equal supports of size 1 are consistent with
exactly one shared vertex, and the contradiction there is that both cycles
are the (unique) loop at `X`, hence equal. The note now carries this
sentence with a dated repair bracket. With it the proof is complete; the
theorem was true as stated, and the fibre note's Theorem 3.2 has the same
one-sentence compression (its audit verdict stands, the case being
one line). Alphabet independence holds: every step is symbolic in the
letters, loops included.

**Extension claim.** Neither case uses edge-disjointness at any step:
simplicity supplies the 0-1 vectors and the count 1, and the shared-one
hypothesis supplies the support mismatch. Theorem 2.1 therefore strictly
extends fibre Theorem 3.2 to shared-edge pairs and in fact needs no `gcd`
hypothesis either (Conjecture 5.1 includes one; the theorem proves the
stronger `gcd`-free statement at `L = 3, 4`). Finite sanity: complete
`B(2,2)`, `B(2,3)`, `B(3,2)` contain no equal-degree-3 pair at all (audit
`[T]`), as the `L = 3` argument predicts. Items relying on R-F1/R-F2 check
out: Corollaries 4.1-4.2 of the fibre note are used below only at their
repaired edge-disjoint scope, and the bouquet citation is not used here.

## 2. Proposition 3.1 and Exhibit P5 — PASS

**Break-point.** (a) For `L >= 4` the degree-3 marginal is not the window
multiset; the exhibit below shows equal normalized degree-2,3 (indeed
degree-1,2,3) marginals do not imply equal window multisets. (b) At
`L >= 5` every degree-3 pattern has length 3 while a vertex has
`L - 1 >= 4` letters, so no offset triple is a vertex and simplicity cannot
force triple counts to 1. Audit `[C]` checks the arithmetic directly
(`3 < L-1, L` for `5 <= L <= 9`; equalities exactly at `L = 4`, `L = 3`).

**Exhibit P5, checked over all offset sets** (audit `[B]`, stronger than the
packet's through-0 representatives): `A = 000110111001`,
`B = 000100111011` are simple, distinct, length 12; equal normalized
marginals at degrees 1, 2, 3; separated at degree 4; window multisets
differ by 8 windows each way with 4 shared edges; all 12 vertices shared;
`Q(1,1) = 32` by my Fraction determinant (packet: Bareiss). At the shared
vertex `X = 0011` the four triple restrictions are
`(0,1,2) -> 001`, `(1,2,3) -> 011`, `(0,1,3) -> 001`, `(0,2,3) -> 011`,
each occurring **exactly twice in each word** — the packet's eight pinning
counts are exact. (Minor wording point, not a repair: the pair is *binary*;
it sits inside the ternary universe `B(3,4)`. The note itself does not call
it ternary; the gap-map entry did, fixed by R-L5-4 in Sec. 7.)

**Consequences.** The Sec. 3.1 consequence is labelled "open, not a
theorem", which is the correct epistemic level: length rigidity and
triple-support combinatorics are stated as open, and the Sec. 3.2 remark
that degree-3 data never gives `k = 1` in complete `B(2,5)` is finite
evidence only. I verified that sentence in Sec. 4 below (audit `[F]`:
29384 degree-3 pairs, pair set identical to the `(2,3)` set, none
shared-one). Length rigidity (`|C| = |Y|` on every kept pair) holds in
every range I reproduced, including `B(2,5)` and partial `B(2,6)`
(pair-length histograms are diagonal throughout); it remains unproved in
general and the note does not claim otherwise.

## 3. Exhibit S, Remark 4.1, Corollaries 4.2-4.3 — PASS with repair R-L5-2

**Exhibit S** (audit `[A]`, own fibre enumeration): at `L = 3`,
`S = 0011001` has `c_S = 1_C + 1_Y` with `C = 0011`, `Y = 010` simple and
distinct; shared vertices `{00, 01, 10}` (`k = 3`), shared edges
`{001, 100}`; the fibre is `{S}` (primitive: length 7 prime, non-constant);
the petals differ at degrees 1, 2, 3 over all offset sets, and `S` is
neither pair- nor triple-balanced against `C`, so S touches only the fibre
step, as the note says. The earlier `Y = 0010` is correctly rejected:
`0010` contributes the extra window `000` absent from `c_S`. Exact table
reproduced independently (my `F` by enumeration, `Q`/`t_w` by Fraction
elimination): `(1,1),(1,2),(1,3),(2,1),(3,1)`: `F = Q = 1`,
`t_w = 4,9,16,18,48`; `(2,2)`: `F = 2, Q = 3/2, t_w = 32`;
`(2,3),(3,2)`: `F = 2, Q = 2, t_w = 50,75`; `(3,3)`: `F = 4, Q = 10/3,
t_w = 108`. Hence fibre Theorem 2.1 is false without edge-disjointness:
`F(1,1) = 1` with `k = 3 >= 2`. **Repair R-L5-2:** the phrases "at every
`(m,1)`-type multiplicity" (Sec. 4.3 and ledger (ii)) asserted the table's
bound for all multiplicities; they are narrowed to the tabulated range
`1 <= m <= 3` with dated brackets. The refutation itself needs only
`(1,1)`, so nothing mathematical changes.

**Remark 4.1.** A shared edge `e` contributes prefix and suffix to both
vertex sets; if they differ then `k >= 2`, and prefix = suffix forces
`e = a^L`. Correct, and it correctly places the shared-edge `k = 1` subcase
inside Theorem 2.1.

**Corollary 4.2 (conditional).** Steps checked: connectivity (imported,
audited) gives `k >= 1`; Lemma 1.1 gives equal normalized degree-2,3, hence
degree-1 by summing over one pattern coordinate; distinctness plus equal
degree-1 marginals forces `gcd(|C|,|Y|) > 1` — if the gcd were 1, each
length would divide every letter count of its cycle, simplicity then
forces length 1, and both loops sit at the shared vertex, hence are equal
(the R-F1 re-derivation, restated correctly); `k = 1` then contradicts
Conjecture 5.1 *as stated* in share Sec. 5, whose main statement carries no
edge-disjoint hypothesis (only its parenthetical PB1 equivalent does), so
the application to shared-edge petals is at the conjecture's stated scope;
`k >= 2` with edge-disjoint petals contradicts fibre Theorem 2.1 as
repaired. Conclusion (shared-edge petals, `k >= 2`) follows.

**Corollary 4.3 (unconditional).** If triple-balanced and `k = 1`,
Lemma 1.1 gives the third disjunct; if triple-balanced, `k >= 2` and
edge-disjoint, fibre Theorem 2.1 contradicts `F = 1`, leaving the second
disjunct; otherwise the first holds. With `k >= 1` from connectivity the
case split is exhaustive, so the disjunction is proved. The Sec. 4.3
discussion correctly says the shared-edge `k >= 2` triple-balance residual
has no example and is not ruled out; it is labelled open in the note, the
verdict table and the ledger. The per-instance Euler-fibre quotient remark
is the audited BEST identity at its audited scope.

## 4. Exact searches — PASS with repair R-L5-3

**Method and counting convention.** I read the packet Go searcher and
reimplemented the scan independently (audit Go searcher, two-pass
streaming: a digest map, a second enumeration keeping only buckets of
multiplicity >= 2, then exact cross-multiplied rechecks), and independently
again in Python (audit `[D]`/`[E]`/`[F]`/`[G]`). The convention matches the
note's Sec. 5.1 statement: circular words with distinct `(L-1)`-mers, all
lengths `>= 1` (length-1 loops counted — every length histogram begins
`1:q`), each directed cycle once from its minimum vertex. Through-0 offset
representatives suffice for equality of two circular words (rotation
reindexes patterns bijectively); my Exhibit P5 check over all offset sets
confirms the convention on the exhibit, and both packet implementations use
it consistently. Grouping is sound in both packet searchers: the Go hash is
a deterministic function of the exact normalized data, so equal marginals
always land in one bucket (no false negatives; collisions only merge, and
`exactEqual` rechecks filter), and the Python verifier groups by exact
reduced-fraction signatures. The Go DFS records closures at
`nd <= maxlen` and extends only at `nd < maxlen`, so the length cap is
complete. In every reproduced range `pairsAll = pairsGcd` (no equal pair
has `gcd = 1`), and I checked shared-one over *all* equal pairs as well as
the `gcd > 1` pairs the note tabulates: zero everywhere.

**Censuses at the claim caps (my searcher, detail column = pairs with both
lengths in the stated detail range).**

| Run | Cycles | Pairs (`gcd>1`) | Shared-one | Detail | `Q(1,1)` on detail |
|---|---|---|---|---|---|
| `3 4 18`, detail 16 | 9,336,856 | 258, hist `12:3 13:6 14:9 15:12 16:18 17:54 18:156` | 0 | 48 pairs, all equal lengths, all degree-4 separated | 32 on all 48 |
| `3 5 16`, detail 14 | 3,103,161 | 24, hist `4:3 6:3 7:6 8:6 16:6` | 0 | 6 pairs, equal lengths, degree-4 separated | 4 on all 6 |
| `4 4 12`, detail 12 | 1,613,194 | 6, hist `12:6` | 0 | 6 pairs, equal lengths, degree-4 separated | 32 on all 6 |
| `4 5 12`, detail 12 | 1,844,542 | 6, hist `4:6` | 0 | 6 pairs, equal lengths, degree-4 separated | 4 on all 6 |
| `4 3 12`, detail 12 | 892,682 | 0 | 0 | — | — |

Subsumed rows follow from the same runs' cycle-length histograms (e.g.
`3 4 16`: 1,581,700 cycles cumulative; `3 5 14`: 428,461 cycles and 6 pairs
from the pair-length histogram; `4 5 10`, `4 4 8/10`, `4 3 8/10` likewise),
and I verified each cumulative count against the note's table. All
pair-length histograms are diagonal (`|C| = |Y|`). The genuinely ternary
count recounts exactly: 12 of the 48 ternary `L = 5` cap-16 pairs use three
letters (the count is 12 under union, either-word and both-word readings),
and the note's example `0121112212221121 / 0121122212211121` occurs
verbatim. One audit run (`4 5 12`) was killed by SIGKILL with empty output
under concurrent machine load and was rerun in the foreground to the
numbers above; no partial output was used. Total independent searcher
compute was about 15 minutes single-threaded, inside the packet's
40-minute bound, with streaming memory (digest map plus candidate words)
well under the 3 GB budget. These are evidence only; the note labels them
so.

**Cross-reproductions.** Complete `B(2,4)`: 179 cycles, 12 pairs, histogram
`12:1 13:2 14:3 15:4 16:2`, 0 shared-one, every pair equal-length,
degree-4 separated, `Q = 32` (audit `[E]` and Go) — the audited universe.
Partial `B(2,6)` to length 24: 163,225 cycles, 386 pairs, histogram
`0:1 2:1 4:6 5:2 6:5 8:18 9:4 10:13 11:18 12:36 13:6 14:14 15:14 16:16
18:1 19:2 20:8 21:12 22:29 23:62 24:118` — identical to the fibre audit's
histogram, 0 shared-one (audit `[E]` and Go; pair-lengths all equal).

**Repair R-L5-3.** The degree-3-only statements (Sec. 5.3, third bullet;
Sec. 3.2 remark; ledger (iv)) are *true* — my audit verifier reproduces all
three: `B(2,4)` degree-3 pairs = `(2,3)` pairs (12); complete `B(2,5)`
degree-3 pairs = `(2,3)` pairs (29,384, identical pair sets, all equal
lengths, 0 shared-one, minimum shared vertices 4; audit `[F]`); ternary
`L = 5` cap 14 degree-3 pairs = `(2,3)` pairs (18 of 261,142 cycles, 0
shared-one; audit `[G]`). But neither committed packet searcher tests
degree-3 equality alone, so at packet merge these runs were auxiliary and
unbacked. The note now says so with a dated bracket pointing at audit
`[E]`/`[F]`/`[G]`. Sec. 5.4's out-of-memory caps are recorded failed
approaches with no numbers used; I did not attempt those caps and the note
claims nothing for them.

## 5. Scope — PASS

Theorem 2.1 is claimed only at `L = 3, 4`; Proposition 3.1 and the ledger
leave `L >= 5`, length rigidity and the shared-edge residual open; the
status block, verdict table and gap-map entry all keep O1 **OPEN** with no
branch, selector or constant change. The packet's diff against
`origin/optimal-noisy` is exactly the note, its two search programs and the
O1 gap-map entry (plus, on this audit branch, the two audit programs, this
review, the repairs and the AUDIT-STATUS paragraph); no other leaf is
touched or upgraded, and imports are used at their audited scopes (R-F1's
edge-disjoint restriction is precisely what Corollaries 4.2-4.3 are built
around).

## 6. Packet verifier and Go searcher — PASS

Reruns: `python3 docs/research/verify_506_x10_o1_l5.py` prints
`OK 76 checks passed` (about 4 m 33 s here). The auxiliary Go searcher
reproduces every documented run in its header at the stated caps, including
the `B(2,6)` histogram above and `3 4 18` (9,336,856 cycles, 258 pairs).
Non-vacuity, section by section:

* `[A]` substantive: window-sum, simplicity, `k = 3`, the shared-edge set,
  the singleton fibre by enumeration, unequal marginals, non-balance, and
  all nine `F`/`Q` values reproduce on my independent code. One dead-code
  remark: the helper `primitive()` at line 91 is a tautology (`or True`)
  but is never called; section `[A]` uses the correct `is_primitive()`.
  No check depends on the dead helper.
* `[B]` substantive: every P5 quantity (including `Q = 32` and the eight
  pinning counts) reproduces; my all-offset check is stronger.
* `[C]` true but repetitive: the same arithmetic (`3 != 4`, `3 != 5`) is
  asserted once per offset triple (12 checks inflating the count). The
  underlying claim is the one-line length comparison, correctly stated.
* `[D]` substantive on counts and histograms (all seven caps reproduce on
  two further implementations); the sub-check `1 not in hist` is vacuous
  in the four zero-pair ranges, exactly as in the fibre packet — the pair
  counts themselves are the content there.
* `[E]` substantive at both universes (12 and 386 pairs, histograms).

The Go searcher's completeness argument (deterministic hash of exact
normalized data, exact recheck, no false negatives) is correct as read in
Sec. 4; collisions can only merge buckets. The arena design matches the
note's Sec. 5.4 boundary discussion. No check is false; the remarks above
concern redundancy and one unused helper, not correctness.

## 7. Repairs applied (2026-12-16)

* **R-L5-1 (Theorem 2.1, `L = 4` proof).** Length-1 loop subcase made
  explicit: equal supports of size 1 force both cycles to be the loop at
  the shared vertex, contradicting distinctness.
* **R-L5-2 (Sec. 4.3 and ledger (ii)).** "Every `(m,1)`-type multiplicity"
  narrowed to "every tabulated `(m,1)` multiplicity, `1 <= m <= 3`", the
  range the `F`/`Q` table establishes.
* **R-L5-3 (Sec. 5.3, third bullet).** The `B(2,5)` degree-3-only run (and
  ledger (iv)) flagged as auxiliary in the packet — neither committed
  searcher tests degree-3 alone — with the independent audit verifier
  `[E]`/`[F]`/`[G]` now reproducing all three degree-3-only statements.
* **R-L5-4 (gap-map O1 entry).** Exhibit P5 adjective corrected from
  "ternary" to "binary" (the pair is binary, found within `B(3,4)`).

Overall for merge into `optimal-noisy`: **PASS with repairs** R-L5-1-R-L5-4 (repairs applied on this branch to [x10-o1-l5-506.md](x10-o1-l5-506.md) and the O1 gap-map entry; Lemma 1.1, Theorem 2.1 at `L = 3, 4` for arbitrary pairs, Proposition 3.1 with Exhibit P5, Exhibit S with Remark 4.1 and Corollaries 4.2-4.3, and every Sec. 5 census reproduce exactly on the independent verifier [verify_506_x10_o1_l5_audit.py](verify_506_x10_o1_l5_audit.py) (113 checks) and the independent streaming searcher [verify_506_x10_o1_l5_audit_search.go](verify_506_x10_o1_l5_audit_search.go), the packet verifier reruns green at 76 checks and its Go searcher at all documented caps, and O1 stays OPEN)
