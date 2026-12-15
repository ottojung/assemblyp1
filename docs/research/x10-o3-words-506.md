# O3 all-words bordered lag lemma: exact reformulation, the lag conditions alone do not force spectrum proportionality (exact witness), exhaustive binary search `L <= 12`, `h <= 24` with no counterexample; the lemma stays OPEN (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-15** ([x10-o3-words-506-review.md](x10-o3-words-506-review.md), PASS
with repairs R-WORDS-1 to R-WORDS-3 below). No Lean formalization, no milestone completion. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3words-20261215`, based on `origin/optimal-noisy` with
`origin/research/506-s50-o3lagaudit-20261215` (the O3-lag audit, commit
`7946a3bc`) merged first because `origin/optimal-noisy` did not yet contain it.

**Audit repair note (2026-12-15, R-WORDS-1 to R-WORDS-3).** R-WORDS-1: the
auxiliary arc-based counts in Sec. 4 (6020 and 2640) are **not** reproduced by
the companion verifier and their rotation-normalisation counting convention
was not stated; they are withdrawn as audited numbers and retained only as
an unreproduced exploratory report. The audited exhaustive result is the
all-words necklace search of Sec. 4 (190,384 solutions), whose completeness
does not depend on the arc enumeration. R-WORDS-2: Sec. 7 misstated the
verifier modes; the code has no `--full` flag -- the default run is the full
`L <= 12`, `h <= 24` search and `--quick` restricts it to `L <= 8`,
`h <= 20` (Sec. 7 corrected). R-WORDS-3: the companion verifier's header
comments misstated the `--quick` range (`L <= 7`) and described Block C as
checking arcs "except possibly at P's offsets"; the code checks full arcs
(header corrected). No mathematical statement is changed by R-WORDS-2/3.

This packet continues the all-words bordered lag lemma of
[x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 4, independently reviewed in
[x10-o3-lag-review-506.md](x10-o3-lag-review-506.md) (PASS; LAG-TILE and
LAG-FIBRE proved; exhaustive search over the stated range, extended there to
`L <= 5`, `h <= 3L`, empty). The goal was to settle the lemma: prove
`spectrum(S) = c spectrum(g)` from the lag hypotheses for every word, or
exhibit an explicit singleton-fibre counterexample. **Neither is obtained.**
What is obtained here: the exact hypotheses, three exact structural lemmas
(integrality `h = c m`, the full arc structure, the gap/overlap balance), the
exact small case `L = 2`, the exact case `h = m`, an exact witness showing
that the lag conditions alone are insufficient (so any proof must use the arc
structure), and an exhaustive binary search over all words for `L <= 12`,
`h <= 24` with no counterexample.

Companion finite verifier:
[`verify_506_x10_o3_words.py`](verify_506_x10_o3_words.py) (standard library
only; exact integer arithmetic; no randomness; no floating point in any
decision). The universal statements are the proofs in this note; the verifier
checks the displayed instances and the exhaustive search.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The hypothesis set, exactly | **STATED** (Sec. 1): `(a)`, `(b)` exact, lag proportionality for every `s < L` and every letter pair, `S in C_506` (all-words fibre), `P` count-1 with `r <= 3`, span `<= floor(19L/20)`, `m in [L, 6L/5)`. |
| 2 | `h = c m`, `c` a positive integer | **PROVED HERE** (Lemma WORDS-INT, Sec. 2.1), from `(a)` and integrality alone. |
| 3 | Arc structure | **PROVED HERE** (Lemma WORDS-ARC, Sec. 2.2): every `P`-occurrence `p` of `S` carries the full length-`m` arc `S[p+x] = g[theta+x]` for **all** `x in Z_m`, `theta` the `P`-position in `g`. The arcs are full, not partial: at `x` in the offset set the `P`-occurrence itself supplies the letter. |
| 4 | Gap/overlap balance | **PROVED HERE** (Lemma WORDS-BAL, Sec. 2.3): the multiset of letters on uncovered positions equals the multiset of overlap extras `sum_{y: cover(y)>=2} (cover(y)-1) e_{S[y]}`. |
| 5 | Small cases | **PROVED HERE**: `L = 2` (Sec. 2.4) and `h = m` (Sec. 2.5). |
| 6 | Do the lag conditions alone force spectrum proportionality? | **NO, REFUTED** (Prop. LAG-SEP, Sec. 3.1): explicit `L = 6`, `m = 7`, `c = 3` pair with every lag-pair count proportional and a different `L`-spectrum. Exact witness, and it satisfies no arc hypotheses for any count-1 `P`. |
| 7 | The primitive-only pair of OBS-PRIM | **ALL-WORDS NON-COUNTEREXAMPLE** (Sec. 3.2): it satisfies `(a)`, `(b)`, all lags, and `spectrum(S) = 2 spectrum(g)`; `g^2` is the rival. Only the primitive-only convention is refuted by it. |
| 8 | All-words bordered lag lemma | **OPEN** (Secs. 4--5). No proof and no counterexample. |
| 9 | O3 | **UNCHANGED, OPEN** (Sec. 6). No leaf upgraded; milestone 2 not complete. |

## 1. Setting and exact hypotheses

Scope lock, benchmark, `C_506` and `R1reg` as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1.1:
`eps = 1/20`, symmetric substitution, `n` iid uniform-start oriented reads of
common length `L`, truth `S in C_506`: a primitive circular DNA word of length
`h >= L >= 2` whose own-length `L`-spectrum fibre is a singleton over **all**
circular words. The estimator receives neither `h` nor `B`.

**The lag lemma's data (exact form, as in the verifier's Block G of
[x10-o3-lag-506.md](x10-o3-lag-506.md), and as in LAG-FIBRE's "exactly").**
Let `g` be a circular word, `m = |g|` with `L <= m < 6L/5`, and let `P` be a
labelled pattern of `g` on offsets `0 = d_1 < ... < d_r`, `r <= 3`,
`d_r <= floor(19L/20)`, with `count_g(P) = 1`; write `theta` for its unique
occurrence position in `g`. Let `S` be a circular word, `h = |S| <= Bcap`,
and `c = h/m`. Assume

```
(a)  count_S(P)                 = c           (exactly: (h/m) * count_g(P)),
(b)  count_S(Q_{x,a})           = c count_g(Q_{x,a})   for all x in Z_m, a in Sigma,
(lag) count_S(a,b at lag s)     = c count_g(a,b at lag s)
                                for every 0 <= s < L and every letter pair (a,b),
```

where `Q_{x,a} = P | {(x,a)}` (with `(x,a)` replacing nothing: if `x` is already
an offset with a different label, both counts are `0`). The lag condition at
`s = 0` is the letter-count condition `multiset(S) = c multiset(g)`.

**Question (all-words bordered lag lemma).** Does it follow that `h = m` (i.e.
`c = 1`) and `S` is a rotation of `g`?

The formulation with tolerances at `B = L` is Lemma B-L-EXACT of
[x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 2.2; this note is about the
combinatorial (exact) statement, which is the one LAG-FIBRE and the search use.
The word "bordered" refers to `g` (or `S`) having a border; nothing below
assumes `g` primitive or unbordered.

## 2. Exact structural consequences

Throughout, `S` satisfies `(a)`, `(b)` and `(lag)` for one fixed count-1
pattern `P` of `g`, `m in [L, 6L/5)`, and `c = h/m` is written as if integral
(Lemma WORDS-INT proves it is).

### 2.1 Lemma WORDS-INT (`h` is an exact multiple of `m`)

**Statement.** `count_S(P) = h/m`; since `count_S(P)` is a nonnegative integer
and `h > 0`, `m | h`. Write `c = h/m in Z_{>=1}`.

*Proof.* `(a)` is `count_S(P) = (h/m) count_g(P) = h/m` because
`count_g(P) = 1`. The left side is an integer, so `m | h`; `(a)` also gives
`c = count_S(P) >= 1`. `[]`

The lemma statement of Sec. 4.1 of the lag note does not state `h = c m`
explicitly; it is a consequence of `(a)`.

### 2.2 Lemma WORDS-ARC (the arcs are full)

**Statement.** Let `A = {p in Z_h : S[p + d_j] = P_j for all j}` be the
`P`-occurrence starts of `S`; `|A| = c`. Then for every `p in A` and every
`x in Z_m`,
```
S[p + x] = g[theta + x].
```

*Proof.* Fix `p in A`, `x in Z_m`. If `x = d_j` for some `j`, then
`S[p + x] = P_j` and `g[theta + x] = P_j` (the occurrence at `theta`), done.
Otherwise `x` is not an offset of `P`; put `a = g[theta + x]`. The pattern
`P | {(x,a)}` occurs at `theta` in `g`, so `count_g(P | {(x,a)}) >= 1`; by
`(b)`, `count_S(P | {(x,a)}) >= c = |A|`. Every occurrence of
`P | {(x,a)}` is an occurrence of `P`, and `S` has exactly `|A| = c` of
those, so every `p in A` is an occurrence of `P | {(x,a)}`, i.e.
`S[p + x] = a = g[theta + x]`. `[]`

Consequently `S` is covered by the `c` full arcs `p + [0, m)` and all `c`
arcs spell the same rotation `w = rot_theta(g)`; at a position covered by
several arcs the phases agree (the letter is well defined). This is what the
search below enumerates, and it is what makes the arc-based searches complete
for the `(a)`+`(b)`+`(lag)` hypothesis set.

### 2.3 Lemma WORDS-BAL (gap/overlap balance)

**Statement.** With `cover(y) = #{p in A : y in p + [0,m)}` and
`Gap = {y : cover(y) = 0}`, `Ov(y) = cover(y) - 1` for covered `y`,
```
multiset{S[y] : y in Gap}  =  sum_{y: cover(y) >= 2} Ov(y) e_{S[y]}
```
as multisets over letters.

*Proof.* Summing the arcs as multisets: `c multiset(g) = sum_{p in A}
multiset(arc_p) = sum_y cover(y) e_{S[y]} = multiset(S) +
sum_{y: cover>=2} (cover(y)-1) e_{S[y]} - sum_{y in Gap} e_{S[y]}`. By
`(lag)` at `s = 0`, `multiset(S) = c multiset(g)`, hence the middle two terms
are equal. (Also `sum_y cover(y) = c m = h`, so `|Gap| = sum Ov(y)`.) `[]`

### 2.4 The case `L = 2` (proved)

If `L = 2` then `m in [2, 2.4)` forces `m = 2`, and the length-2 spectrum is
exactly the multiset of pairs at lag 1, so `(lag)` at `s = 1` gives
`spectrum(S) = c spectrum(g)`. With `S in C_506` and `c >= 2`, `g^c` is a rival
of `S` of length `h` (LAG-FIBRE), contradicting the singleton fibre; hence
`c = 1`, `h = m`, and `S` is a rotation of `g`. **The all-words lag lemma
holds for `L = 2`.**

### 2.5 The case `h = m` (proved)

If `c = 1` then `h = m` and the single arc covers the circle: `S[p + x] =
g[theta + x]` for all `x in Z_m` by WORDS-ARC, so `S` is a rotation of `g`.
`[]`

### 2.6 What is not proved

For `c >= 2` and `L >= 3` neither `h = m` nor `spectrum(S) = c spectrum(g)` is
proved here. LAG-TILE ([x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 4.2) gives
`S` a rotation of `g^c` when all gaps equal `m`; LAG-FIBRE gives the fibre
contradiction once the spectrum is proportional. The missing step is exactly
the passage from lag proportionality to spectrum proportionality.

## 3. The lag conditions alone, and the primitive-only pair

### 3.1 Proposition LAG-SEP (the lag conditions alone are insufficient)

**Statement.** Let `L = 6`,
```
g = 0001011,   S = 000101100100101000111   (m = 7, h = 21, c = 3).
```
Then `count_S(a,b at lag s) = 3 count_g(a,b at lag s)` for every `s < 6` and
every pair `(a,b)`, but `spectrum(S) != 3 spectrum(g)`. Moreover for every
count-1 pattern `P` of `g` with `r <= 3` and span `<= floor(19L/20) = 5`,
condition `(a)` or `(b)` fails at this `S`.

**Verification.** Exact, in Block B of the verifier: all six lag-pair
multisets are computed and compared; the length-6 window multisets are
compared; and each count-1 pattern is tested for `(a)` and `(b)` (none
passes). In particular this `S` is **not** a counterexample to the lag lemma:
the arc hypotheses are what exclude it.

**Why it matters.** Any proof of `spectrum(S) = c spectrum(g)` that uses only
the lag conditions is impossible; the proof must use `(a)`/`(b)` (the arc
structure of WORDS-ARC), or the fibre property of `S`.

### 3.2 The primitive-only pair is not an all-words counterexample

The pair of Theorem OBS-PRIM ([x10-o3-border-506.md](x10-o3-border-506.md)
Sec. 2.2), `g = A^L C`, `P = AC`, `S = A C A^{L-1} C A^L`, satisfies `(a)`,
`(b)`, every lag `< L`, and `spectrum(S) = 2 spectrum(g)` (checked exactly at
`L = 400, 401` in Block A of the verifier): its two arcs are full and the
window multisets coincide. `S` is primitive; the rival `g^2` has the same
spectrum and is not primitive. Hence it refutes only the primitive-only
convention, exactly as LAG-FIBRE says; it is not a counterexample here.

## 4. Exhaustive search (finite evidence, complete for its range)

**Method.** For binary words: enumerate every circular `g` of length `m` up to
rotation (FKM necklaces; the count is checked against the exact necklace
formula), every count-1 pattern `P` of `g` with `r <= 3` and span
`<= floor(19L/20)`, every `c >= 2`, and every circular `S` of length `h = c m`
up to rotation, **all words `S`, primitive or not**. Words are bucketed by
`(multiset of letters, lag-pair multiset for every s < L)`, so only `S` with
`lag_pairs(S,s) = c lag_pairs(g,s)` for all `s < L` reach the exact check;
those are then tested for `(a)`, `(b)`, and finally for
`spectrum(S) = c spectrum(g)`. The enumeration is complete because all
conditions are invariant under rotation of `S` and of `g`, and because
`d_1 = 0` is no loss (shifting a pattern's offsets shifts its occurrence
starts).

**Result.** For every `L = 3..12`, every `m` with `L <= m < 6L/5`, every
`c >= 2` with `h = c m <= 24`: **no counterexample**; all 190,384 matching
solution triples have `spectrum(S) = c spectrum(g)`. In particular no solution
in this range has an `L`-window outside the spectrum of `g`.

**Auxiliary arc-based runs (complete by WORDS-ARC; see R-WORDS-1).** With the
arc enumeration of WORDS-ARC (starts `0 = p_1 < ... < p_c`, overlap
consistency, all balanced gap fills), exploratory runs were reported as:
`L = 6`, `m in {6,7}`, `c <= 4` (so `h <= 28`) gives 6020 solutions, and
`L = 8`, `m in {8,9}`, `c <= 3` (so `h <= 27`) gives 2640 solutions; every one
has `spectrum(S) = c spectrum(g)`. *(Audit repair R-WORDS-1, 2026-12-15:
these two counts are not reproduced by the companion verifier, their
counting convention was not stated, and they are not relied on; only the
all-words necklace search above is audited.)*

**Status.** Finite evidence only. It does not prove the lemma, and it does not
exclude a counterexample outside the enumerated ranges. It is consistent with
the lemma being true; it is also consistent with a counterexample existing at
larger `h`.

## 5. The exact open statement

**Open problem WORDS-LAG.** With the hypotheses of Sec. 1: prove that
`spectrum(S) = c spectrum(g)` (equivalently, by `h = cm`, that the multiset of
length-`L` windows of `S` is `c` copies of that of `g`), or find one explicit
instance with `S in C_506` (singleton all-words fibre) where it fails.

A counterexample to the lemma in the form asked must additionally be
singleton-fibre: by LAG-FIBRE, a solution with `spectrum(S) = c spectrum(g)`
and `S in C_506` forces `S` to be a rotation of `g^c`, hence `c = 1` by
primitivity. So the open set is exactly: solutions with
`spectrum(S) != c spectrum(g)` and `S in C_506`.

**Strongest true replacements currently available.**
- `L = 2`: the lemma holds (Sec. 2.4).
- `h = m`: `S` is a rotation of `g` (Sec. 2.5).
- All gaps equal `m`: `S` is a rotation of `g^c` (LAG-TILE, imported).
- Spectrum proportionality assumed: the fibre contradiction follows
  (LAG-FIBRE, imported).
- Every solution with `L <= 12`, `h <= 24` (binary, all words) is
  spectrum-proportional (Sec. 4; evidence, not proof).

## 6. What this changes for O3

**At `B > L` (O3 proper, `R1reg = {L < h < 6L/5}`).** Nothing changes. The
all-words bordered lag lemma remains the missing bridge between the lag
hypotheses and the fibre contradiction for bordered `S in C_506`, and it is
still unproved. O3 stays **OPEN**.

**At the `B = L` slice.** Nothing changes either. By Lemma B-L-EXACT of
[x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 2.2 (audited, item 1 PASS) the
combinatorial core at `m = h = L` is empty without any border, fibre,
primitivity or lag hypothesis, and the slice belongs to O4, not to O3 proper.
The lag lemma is irrelevant there.

No leaf changes status, no constant changes, milestone 2 is not complete.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o3_words.py` (standard library only,
exact arithmetic; `--quick` for a short run of about 20 s; the full run takes
about 7 min on billy-dev and reproduces the reported `L <= 12`, `h <= 24`
range and its 190,384 solutions):

- **A.** OBS-PRIM at `L = 400, 401`: `h = 2m`, `(a)`, `(b)`, every lag `< L`
  and the width-`L` spectrum proportional; `S`, `g` primitive; `g^2` a
  non-primitive rival.
- **B.** LAG-SEP witness: every lag-pair count proportional, the spectra
  different, and no count-1 pattern passes `(a)` and `(b)`.
- **C.** Structural identities on displayed solutions: `h = c m`; overlap
  consistency of the arcs; arc agreement with `S`; the gap/overlap balance;
  spectrum proportionality.
- **D.** Exhaustive binary search, complete for its range (default run:
  the reported `L <= 12`, `h <= 24`; `--quick` restricts it to `L <= 8`,
  `h <= 20`; there is no `--full` flag): necklace counts against the exact
  formula, and no counterexample. *(Corrected by R-WORDS-2, 2026-12-15.)*
- **E.** LAG-TILE instance: `S = g^c` with all gaps `m` is a rotation of
  `g^c`, non-primitive for `c >= 2`, with proportional spectrum.

## 8. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`: settle
the all-words bordered lag lemma -- from the lag hypotheses as stated in
[x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 4.1, prove
`spectrum(S) = c spectrum(g)` for every word `S`, or exhibit an explicit
singleton-fibre counterexample, and state the strongest true replacement.

**Result.** Neither settlement is obtained. New exact results: `h = c m` is
forced (`c in Z_{>=1}`); the `c` `P`-occurrence arcs are **full** length-`m`
copies of a rotation of `g` (all offsets, including `P`'s); the gap/overlap
balance identity holds; the lemma holds for `L = 2` and for `h = m`; the lag
conditions alone do **not** force spectrum proportionality (explicit
`L = 6`, `m = 7`, `c = 3` witness), so a proof must use the arc structure or
the fibre property; the OBS-PRIM pair is not an all-words counterexample
(spectrum proportional, `g^2` rival); exhaustive binary search over all words
for `L <= 12`, `h <= 24` finds no counterexample (190,384 solutions, all
spectrum-proportional). **The all-words bordered lag lemma stays OPEN.**

**Epistemic class.** Analytical proofs for WORDS-INT, WORDS-ARC, WORDS-BAL,
the `L = 2` and `h = m` cases; an exact finite refutation for LAG-SEP (and for
the OBS-PRIM exclusion); exhaustive finite computation as evidence for the
searched ranges (complete for those ranges, not a proof). No general lower
bound, no Lean, no milestone completion. Unaudited.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention of `C_506`; exact arithmetic in `(a)`, `(b)` and the lag conditions;
imported LAG-TILE and LAG-FIBRE at the scope of
[x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 4.2 (audited PASS); binary
alphabet in the finite search.

**Evidence.** Secs. 2--5; `verify_506_x10_o3_words.py`; the exhaustive runs
reported in Sec. 4.

**Failed approaches.** Proving the lemma from the lag conditions alone
(refuted by LAG-SEP). Treating the primitive-only OBS-PRIM pair as an
all-words counterexample (`g^2` rival, LAG-FIBRE). Searching with an arc model
that ignores `P`'s own offsets as witnesses (WORDS-ARC shows the arcs are
full, so the arc enumeration is complete; the earlier concern that it might
not be was resolved here). Classifying all solutions as "periodic-defect"
type (false: e.g. `g = 0110111`, starts in no common residue class, still
spectrum-proportional; the classification idea is recorded as failed, not
as a claim). Expecting a small counterexample: none for `L <= 12`, `h <= 24`.

**Recommended next packet.** (i) Prove WORDS-LAG in the `c = 2` case as a
named class (classification of two-arc solutions), then extend. (ii) Or find
a non-periodic structural invariant of the phase-jump function that forces the
`L`-spectrum, and prove it. (iii) Or a counterexample at larger `h` (arc
enumeration is cheap for `c = 2`; the necklace search is exhaustive only to
`h <= 24`).

**Branch and commit.** `research/506-s50-o3words-20261215`, based on
`origin/optimal-noisy` (`81fa301a`) with `origin/research/506-s50-o3lagaudit-20261215`
(`7946a3bc`) merged first; this note and its verifier are committed on that
branch (signed commits; `Co-authored-by` per AGENTS.md).
