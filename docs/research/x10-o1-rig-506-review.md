# Independent audit of the length-rigidity and Euler-fibre packet (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-O1R-1-R-O1R-6, applied on
this branch to [x10-o1-rig-506.md](x10-o1-rig-506.md) and the O1 gap-map
entry; no Lean; no manuscript change.** Session 50, 2026-12-19, branch
`research/506-s50-o1rigaudit-20261219`, based on
`origin/research/506-s50-o1rig-20261219` at `73e947f2` with
`origin/optimal-noisy` merged first (already an ancestor; both sides of the
gap map kept). Audited object: [x10-o1-rig-506.md](x10-o1-rig-506.md) with
[verify_506_x10_o1_rig.py](verify_506_x10_o1_rig.py), against leaf O1 /
E10 of [m2-gap-map-506.md](m2-gap-map-506.md) and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown `h >= L >= 2`, branching
allowed; `n` iid uniform-start oriented reads of length `L`; the estimator
gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`,
including preprocessing and output).

Audited imports: [x7-q3-506.md](x7-q3-506.md) with
[x7-q3-audit-506.md](x7-q3-audit-506.md) (R1-R5), and the earlier O1 packets
with their reviews -- [x7-o1-arm-506.md](x7-o1-arm-506.md) /
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) (R1-R4),
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) /
[x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md) (R1-R5),
[x7-o1-tb-506.md](x7-o1-tb-506.md) /
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1-R-TB7),
[x7-o1-r0-506.md](x7-o1-r0-506.md) /
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (R-r0-1-R-r0-6),
[x10-o1-share-506.md](x10-o1-share-506.md) /
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) (R-S1-R-S8),
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) /
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) (R-F1-R-F2), and
[x10-o1-l5-506.md](x10-o1-l5-506.md) /
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) (R-L5-1-R-L5-4). Only
repaired forms are used; R-L5-1..4 and every earlier repair stay in force.

The audit verifier is
[verify_506_x10_o1_rig_audit.py](verify_506_x10_o1_rig_audit.py) (550 exact
checks in the default run, `OK`, about 22 s, 271 MB peak RSS; `--deep` runs
16,248 exact checks including a larger theta/corollary grid and an
independent Exhibit S fibre word count giving `F(1,1) = 1`, about 13 s, 273
MB peak RSS). It was written from the definitions for this audit, with no
code imported from the packet verifier and none of its routines reused:
cycles by an own minimum-vertex iterative DFS over integer-encoded de Bruijn
vertices, normalized marginals as exact reduced integer vectors, determinants
by an own fraction-free Bareiss elimination (cross-checked against an exact
fraction determinant), the theta arborescence count by an own Laplacian
construction, shared-path chaining by an own successor walk, and the Exhibit
S fibre by an own brute-force distinct-word enumeration. The packet verifier
was rerun as well: `OK 550 checks passed`, about 8 s, 272 MB peak RSS.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | Theorems 2.1, 2.2, Lemma 2.4; the `r = 1` exclusion and its counts | **PASS with repair** R-O1R-3 (the `L = 3` proof's window-multiset sentence is false for general circular words; the theorem is correct for simple cycles) |
| 2 | Lemma 3.1 (`t_w = (m+m2)^s m^{a-1} m2^{b-1}`) | **PASS** (proof re-derived; exact on the theta grid and on Exhibit S) |
| 3 | Theorem 3.2 (`Q = (m+m2-1)!/(m! m2!)`, independent of `s, a, b`) | **PASS with repair** R-O1R-2 (the second displayed equality printed the reciprocal) |
| 4 | Corollary 3.3 (`Q = 1` iff `min(m, m2) = 1`) | **PASS** |
| 5 | The identity alone cannot exclude the shared-edge residual (Exhibit S: `Q = 1` with `F = 1`); the general `r >= 2` quotient is not computed | **PASS** (no overclaim) |
| 6 | Conjecture 2.3 stays a conjecture; the branch is unchanged (fixed `Q` audited on `H7^Q`, `Res400` the exact home-slice residual, no uniform-in-`Q` branch or lower bound) | **PASS** (no label upgraded) |
| 7 | Failed approaches recorded and not used; the discarded first census; all 30176 words simple | **PASS** |
| 8 | The packet verifier: rerun, non-vacuous, exact parsing, further mutations | **PASS with caveats** (see Sec. 7; no repair to the verifier) |
| 9 | Scope: O1 OPEN, no leaf upgraded, milestone 2 not complete, no merged statement contradicted, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS** |
| 10 | The gap-map update: accurate, labelled unaudited, upgrades no label | **PASS with repair** R-O1R-1 (the `r >= 2` phrase was false) |

The honest summary: the proofs of Theorem 2.1, Theorem 2.2, Lemma 2.4,
Lemma 3.1, Theorem 3.2 and Corollary 3.3 are correct, and every finite
number in the note reproduces exactly on independent code, including both
complete de Bruijn universes and the shared-path histogram. The repairs are
one reciprocal in a displayed formula, one overbroad proof sentence, three
cross-references, one `r >= 2` phrase and one self-contradictory
parenthetical. No label is upgraded; `O1` stays **OPEN**.

## 1. Theorems 2.1 and 2.2, Lemma 2.4, and the `r = 1` counts

**Theorem 2.1.** The proof is correct. At `p = |C| <= L - 1` the lag `p` is an
available offset, `M_p(C)` is diagonal because `C_{x+p} = C_x`, and the
normalized degree-2 marginal equality gives `M_p(Y) = (q/p) M_p(C)`,
diagonal; hence `p` is a circular period of `Y`. A simple cycle is primitive
(a power has a repeated `(L-1)`-mer prefix), and a primitive circular word of
length `q` with circular period `p` has `q | p` (the minimal circular period
is `q`). Exchanging roles gives `p | q`, hence `p = q`. The sharpness
instance `C = 0011`, `L = 5`, `Y = C^3` reproduces exactly: `M_4(C)` is
diagonal with counts `(0,0): 2`, `(1,1): 2`, `Y` has length `12`, equal
normalized degree-2 marginals, and is imprimitive.

**Theorem 2.2.** The `L = 4` argument is correct: `(0,1,2)` is a vertex, a
simple cycle contains each vertex once, so `T_A(C)` is `1` on `V(C)` and
proportionality forces `V(C) = V(Y)` and `p = q` (a shared vertex set already
forces `C = Y`, but the theorem only claims `p = q`). The `L = 3` conclusion
is also correct: `T_A` is 0-1, so equal normalized marginals give equal
window multisets and equal lengths; for a simple cycle the support graph has
out-degree one everywhere, hence is one directed cycle whose Euler circuit
is unique up to rotation, so `C = Y`. The sentence "a circular word is
determined by its window multiset" is however false in general: `001011` and
`001101` at `L = 3` have the same 3-mer multiset and are not rotations
(reproduced in the audit verifier, Sec. [B]). **Repair R-O1R-3** narrows the
sentence to simple cycles.

**Lemma 2.4.** Correct: from `q' T_A(C) = p' T_A(Y)` with `gcd(p', q') = 1`,
`p' | T_A(C)` and `q' | T_A(Y)`; the counts sum to `p = d p'` (resp.
`q = d q'`) and each positive count is at least `p'` (resp. `q'`), so every
support has size at most `d`; `p' > 1` makes every positive count at least
`2`. The proof uses only the marginal equality at one degree, as stated.

**The `r = 1` exclusion and its counts.** My own complete `B(2,5)` census
(30176 simple cycles, every one re-checked simple) gives the shared-path
histogram of the 29384 equal-`(2,3)` pairs exactly

```
r:      0     2     4      6      8     10
count:  1     5   688  16554  10120   2016
```

so `r` is even and never `1`; one pair has `r = 0`
(`000100111011` / `000110111001`, length 12, no shared edge). The packet's
parenthetical counts `(4:54, 8:10120, 10:2016)`: the `8` and `10` entries
match, `4:54` does not -- the exact value is `4:688` (the histogram sums to
`29384` only with `688`; it is a typo in the packet, not in the note). The
note's Sec. 2.5 sentence ("always even and never 1") is correct; the ledger's
and gap map's `r >= 2` was not. **Repair R-O1R-1** removes it.

## 2. Lemma 3.1 and Theorem 3.2

**Lemma 3.1.** The arborescence argument is valid: rooting at `tail(D)`,
every vertex outside `D` has one edge type along its private path, every
non-root vertex of `D` has the `m + m2` parallel `D`-edges, and following
any choice of outgoing edges reaches the root (private path to `w`, or `D`
to `u` and then a private path), so no choice closes a cycle; the product of
out-degrees over non-root vertices is `(m+m2)^s m^{a-1} m2^{b-1}`, and
`t_w` is root-independent for an Eulerian digraph. I reproduced it with an
own Laplacian construction on the grid `1 <= s, a, b, m, m2 <= 4` (1024
parameter points, every determinant exact), and on the actual two-petal graph
of Exhibit S (`s = 2`, `a = 2`, `b = 1`; `t_w = 4, 9, 16, 18, 48, 32, 50,
75, 108` for the multiplicity pairs tabulated in the L5 review).

**Theorem 3.2.** The proof is correct after the display repair: the
`m^{a-1}((m-1)!)^{a-1}` terms collapse to `(m!)^{a-1}`, the
`(m+m2)^s ((m+m2-1)!)^{s+1}/((m+m2)!)^s` terms to `(m+m2-1)!`, and one `m!`
and one `m2!` remain in the denominator, giving
`Q = (m+m2-1)!/(m! m2!)`, independent of `s, a, b`. The grid check is exact
at all 1024 points, and Exhibit S matches the formula. But the note's second
displayed equality was printed as `1/((m+m2) binom(m+m2,m))`, which is the
reciprocal of the truth and fails already at `m = m2 = 1` (`1` against
`1/4`); the proof below and Corollary 3.3 use
`binom(m+m2,m)/(m+m2)`. **Repair R-O1R-2.**

## 3. Corollary 3.3

Correct. `Q = binom(m+m2,m)/(m+m2)`; for `min(m,m2) = 1` this is `1`, and
for `m, m2 >= 2`, `binom(m+m2,m) >= binom(m+m2,2) = (m+m2)(m+m2-1)/2 >
m+m2` (the binomial coefficient is minimal at the boundary among the
interior indices, and `m+m2 >= 4`). The audit verifier checks
`Q = 1 <=> min = 1` and `Q > 1 <=> min >= 2` for `1 <= m, m2 <= 12`. The
note's induction sketch is terse but the claim is true.

## 4. What the Euler-fibre identity cannot do

The note does not overclaim. `F(c)` is the number of words in the fibre and
`Q <= F`; in the `r = 1` configuration `Q = 1` exactly when
`min(m, m2) = 1`, so a necessary condition for `F = 1` is *satisfied* there
-- the identity gives no exclusion. This is not merely logical: Exhibit S
(`L = 3`, `S = 0011001`, `C = 0011`, `Y = 010`) has `Q(1,1) = 1` and I
recomputed `F(1,1) = 1` by an own exhaustive Euler-circuit enumeration (the
unique word is the rotation class of `S`). The note explicitly says the
general `r >= 2` quotient with extra shared vertices is not computed
(Sec. 3.4), and it does not use the identity to settle the residual.

## 5. Labels and the branch

Conjecture 2.3 is labelled a conjecture in the verdict table, the statement
and the ledger, and is assumed nowhere. The branch statements are the
audited ones: `out_7^{(Q)}` is promise-certified on `H7^Q` for every fixed
`Q` (x7-q3 Theorems 3.1, 4.1; gap-map E31/E32, PROVED-AUDITED), the
home-slice residual is `Res400` (x7-q3 §6.1 as repaired R3), and no
uniform-in-`Q` branch or lower bound is claimed. The note upgrades no label:
the new proofs are labelled "proved here", the censuses "verified finite",
the rigidity statement at `L >= 5` stays open.

## 6. Failed approaches and the censuses

All four failed approaches are recorded in the ledger and none is used:
degree-2 marginals without simplicity (refuted by the primitive 12/16 pair);
the `L = 3, 4` vertex-pinning at `L >= 5` (no offset triple is a vertex);
the Euler quotient alone (Section 4 above); and the discarded first
de Bruijn census. The discarded script is not in the repository, so its
wrong overlap cannot be inspected; what can be checked is that every
reported number comes from a correct reconstruction, and it does: my own
census, built independently, reproduces `179 / 353 / 12` at `B(2,4)` and
`30176 / 3727830 / 29384` at `B(2,5)`, the exact length-pair histograms
(`(12,12):1, (13,13):2, (14,14):3, (15,15):4, (16,16):2` at `B(2,4)`; all
pairs equal-length at `B(2,5)`), the shared-path histogram, and -- re-checked
word by word -- all 30176 reconstructed words have distinct `5`-mers.

## 7. The packet verifier

Rerun: `OK 550 checks passed` in about 8 s at 272 MB peak RSS, matching the
packet. Per-section check counts (instrumented): `[A] 6`, `[B] 9`,
`[C] 10`, `[D] 10`, `[E] 515`; every section executes.

* **Exact parsing.** Every decision is an exact equality on integers,
  dictionaries or `Fraction`s (`==` on counts, histograms, quotient
  dictionaries); there is no substring test.
* **Non-vacuous.** Not just the rerun: my independent verifier reproduces
  every checked claim (both universes, the primitive groups, the theta grid,
  the `B(2,4)` quotients, Exhibit S and its fibre) with its own code.
* **Further mutations.** I ran 18 textual mutations on copies (the target
  file is untouched). Caught (11): `Y = C*3 -> C*2`; "simple" with `L`
  instead of `K` in `[B]`; the `[B]` grouping at degree 3;
  `Q(1,1) -> Q(2,2)`; the expected `Q` count `12 -> 11`; `B(2,5)` search cap
  `32 -> 31`; a degree-3 grouping replaced by degree 2; the shared-path
  histogram `688 -> 54`; the expected `Q(2,2) = 3/2 -> 2`; dropping the
  minimum-vertex condition in the cycle DFS; shortening the triple offset
  range. A second batch of 5 mutations of the current file was rerun for
  this audit and all were caught: `B(2,5)` cycle count `30176 -> 30175`;
  shared-path histogram `688 -> 54`; `Q(1,1) = 32 -> 31`; the degree-3 pair
  count replaced by the degree-2 count (statement-level); the Exhibit S
  quotient `Q(3,3) = 10/3 -> 3`. Survived (7): `37 -> >=37` (weakened),
  removal of the `179` check, removal of the even-`r` check, removal of the
  all-simple check, the theta grid `1..3 -> 1..2` (range narrowing),
  `word_of` first letter -> last (rotation-equivalent, not a semantic
  change), and removal of the `sec_C()` call. The survivors are check
  removals/weakenings and range
  narrowings: the verifier does not pin its total check count, so a deleted
  section still prints `OK`. This is a caveat, consistent with the earlier
  verifiers of this chain; the value-level and statement-level mutations are
  caught.

## 8. Scope

`O1` stays **OPEN**; no leaf is upgraded; milestone 2 is not claimed
complete; no merged statement is contradicted (the x7-q3 imports are used at
their audited scope). The note states exactly `epsilon = 1/20` and no other
noise rate, and neither it nor its verifier introduces a new axiom, `sorry`
or `admit` (there is no Lean change at all: the target commit touches only
three files under `docs/research/`).

## 9. The gap-map update

The O1 entry's new paragraph is accurate after R-O1R-1: the cycle and pair
counts, the length-pair data, the shared-path histogram, the theta formulas,
Corollary 3.3, Exhibit S and the "general `r >= 2` quotient not computed"
sentence all match the note and my recomputation. It was labelled "not
independently audited" (as required before this audit) and upgraded no
label: O1 stays **OPEN**, and no branch, selector or constant changes. This
audit appends an AUDIT-STATUS and leaves the label `OPEN`.

## Repairs applied (2026-12-19)

* **R-O1R-1 (ledger Result and gap-map O1 paragraph).** "an even number
  `r >= 2` of shared paths" is false for the one equal pair with no shared
  edge; narrowed to "an even number `r` of shared paths, never `r = 1`
  (one pair has `r = 0`)".
* **R-O1R-2 (Theorem 3.2 display).** `= 1/((m+m2) binom(m+m2,m))` replaced
  by `= binom(m+m2,m)/(m+m2)`; the reciprocal is false at `(1,1)`. The first
  formula and the theorem are unchanged.
* **R-O1R-3 (Theorem 2.2, `L = 3` proof).** "a circular word is determined
  by its window multiset" narrowed to simple cycles; `001011` and `001101`
  at `L = 3` are a counterexample to the general sentence.
* **R-O1R-4 (cross-references).** Verdict row 1: Proposition 2.5 ->
  Proposition 2.6; verdict row 4: Proposition 2.4 -> Proposition 2.5;
  Sec. 3.3: verifier `[E]` -> `[C]`.
* **R-O1R-5 (Sec. 4).** "exactly the ones on the critical path" narrowed to
  a route statement; no necessity of the path is proved.
* **R-O1R-6 (Sec. 5).** The parenthetical "(not part of the default run)"
  contradicted the rest of the sentence and is removed.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R-1-R-O1R-6 (applied on this audit branch to [x10-o1-rig-506.md](x10-o1-rig-506.md) and the O1 gap-map entry; every packet item passes after the repairs, and O1 stays **OPEN**)
