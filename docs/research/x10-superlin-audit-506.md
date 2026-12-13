# Independent audit of the X10' `SUPERLIN` obstruction note (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, not the author's note. Session 50, 2026-12-13,
branch `research/506-s50-supobaudit-20261213`, based on `origin/optimal-noisy`
at `0d97f0e2`. Audited packet: `docs/research/x10-superlin-506.md` and
`docs/research/verify_506_x10_superlin.py` at `876f1e6a` of
`origin/research/506-s50-x10sup-20261213` (itself based on `origin/optimal-noisy`
at `ad1839e0`), read out of the object store. The audited branch was not
edited. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is
considered. No Lean, no manuscript or slide change, no merge, no GitHub post.
This audit does not complete milestone 2, does not discharge `X10'`, and
claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Companion finite check:
[`verify_506_x10_superlin_audit.py`](verify_506_x10_superlin_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision; runs in seconds; written independently of the shipped verifier, which it does not import).
Recorded output is in Section 8. The shipped verifier was also run, from the
object store, and its output is discussed in Section 5.4.

Sources read on `origin/optimal-noisy`: the anchor note
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) with
[full-read-bl-anchor-audit-506.md](full-read-bl-anchor-audit-506.md) and
[full-read-bl-anchor-reaudit-506.md](full-read-bl-anchor-reaudit-506.md);
[x10-decoder-506.md](x10-decoder-506.md) with
[x10-decoder-audit-506.md](x10-decoder-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md);
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md); and
[near-periodic-final-506.md](near-periodic-final-506.md) for the `NP1-home`
home class.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited
note's claims; **proved here** means re-derived in this audit; **imported
audited** means a named note with an independent audit at that scope;
**verified finite** means exact bounded computation, evidence for the listed
instances only; **open** is unchanged from the source notes.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every membership claim for `S` and `T` by the exact definitions (`C_506`, primitivity, `C3neq`, `SUPERLIN`, `COVER_anchor`, `H_V`, `H_ACAG^bal`, `NP1-home`, `A_dag`, `H_R1`) | **PASS with repair R1** (the `A`-power word notation is not literal; every membership claim is correct) |
| 2 | Homometricity at every lag and non-rotation, exactly | **PASS with repair R2** (Lemma 2's rotation shift is miscomputed; the conclusion is correct) |
| 3 | Precise meaning of "lag-statistic estimator"; does the conclusion follow for exactly that class; does it say too much | **PASS with repair R3** (true for reversal-invariant lag statistics; false as literally worded for ordered counts) |
| 4 | Does the obstruction extend to all `L >= 400`; is the claim limited correctly | **PASS with repair R4** (it extends to every `L >= 30`; the note's limitation is correct but conservative) |
| 5 | Status labels, imports inside audited scope, finite checks as evidence only, shipped verifier output reproduced | **PASS with repairs R5-R7** |

Overall: **PASS with repairs.** No FAIL. No repair changes the verified
membership, homometricity or rotation-class facts; R3 changes the statement
of the obstruction class, R4 strengthens the scope, R1, R2 and R5-R7 are
exactness-of-statement repairs.

## 1. The pair and the membership claims (item 1)

The pair is `S = C` at `{0, 67, 268}` and `T = C` at `{134, 201, 335}`,
`A` elsewhere, `L = 402 = 6*67`. The verifier builds the words from those
position sets.

### 1.1 Repair R1: the `A`-power notation is not literal

The note writes `S = C A^67 C A^201 C A^134` and
`T = C A^134 C A^67 C A^201`. With the standard reading of `A^k` as a run
of `k` letters `A`:

- `C A^67 C A^201 C A^134` has length `1+67+1+201+1+134 = 405`, not 402,
  and its `C` positions are `{0, 68, 270}`, not `{0, 67, 268}`
  (verified finite, block [A]);
- `T = C A^134 C A^67 C A^201` has length 405 and `C` positions
  `{0, 135, 203}`; under the "gap" reading (exponent = distance to the next
  `C`) it gives `{0, 134, 201}`, a rotation of the stated `{134, 201, 335}`,
  but not the stated set.

So the exponents are gap lengths for `S`; for `T` they are not literally that
either (the gap reading gives only a rotation of the stated set). The
position sets, the verifier and every membership statement below are correct;
only the displayed words are wrong. Correct forms: `S = C A^66 C A^200 C A^133`
and, starting at the `C` at 134, `T = C A^66 C A^133 C A^200`. This is repair
R1: state positions, or use these run forms.

### 1.2 Membership claims, each re-derived from the definition

| Claim | Exact definition (source) | Audit |
|---|---|---|
| `S, T in C_506` | primitive circular word with singleton own-length `L`-spectrum fibre, `h >= L` (composition3 §1.1) | correct. At `h = L` the fibre is automatic: the `h = L` windows are the `L` rotations, so any word with the same multiset is one of them. Primitivity is checked directly (no nontrivial rotation fixes either word, block [E]). |
| primitivity | no nontrivial rotation fixes the word | correct. A rotation fixing the word fixes the 3-element `C`-set; a stabilizer of a 3-set has order dividing 3 (an order-2 rotation has no fixed point), and order 3 means equilateral. Gaps `{67,134,201}` are distinct. Verified finite, block [E]. |
| `S, T in C3neq` | pair-list count-3 non-equilateral class (pairlist §4, Theorem 4.3) | correct: exactly 3 `C`'s; the triple is equilateral iff it is `{p, p+L/3, p+2L/3}` (here `L/3 = 134`); `{0,67,268}` and `{134,201,335}` are not of that form. Verified finite, block [F]. |
| `C3neq subseteq SUPERLIN` | `SUPERLIN = SING u C2odd u C3neq u REFL` (anchor §5.2) | correct by definition. |
| `S, T notin H_V` | `H_V = ((H) cap R1 cap {L>=100}) u {L<=9}` (x10-decoder §2) | correct: `R1mult` fails at vertex `A^8` (non-loop out-multiplicity 3), and `L = 402 > 9`. Verified finite, block [G]. |
| `S, T notin H_ACAG^bal` | balanced four-block class `A^s C^{m2} A^t G^{m4}`, all blocks `>= ceil(L/8)`, `L >= 1600` (x10-decoder §2; full-read-blocks §4.1) | correct: `G`-count `0 < ceil(402/8) = 51` (the class is also empty at `L < 1600`). Verified finite, block [H]. |
| `S, T notin NP1-home` | near-periodic total-1 home class, `L >= 2000` (x10-decoder §2; near-periodic-final Theorem C) | correct: `L = 402 < 2000`, so the class is empty. Verified finite, block [H]. |
| `S, T notin COVER_anchor` | `COVER_anchor = (H_V u H_ACAG^bal) u NP1-home` | correct from the three rows above. |
| `S, T notin A_dag` | primitive length-`L` word with a cyclic 9-mer occurring exactly once and `W(a) <= 1/20`, `400 <= L <= 4^9`, empty for `L > 4^9` (anchor §2) | correct: gaps `> 8`, so no 9-window has two `C`'s; `A^j C A^{8-j}` occurs exactly 3 times for each `j`, and `A^9` occurs `L-27 = 375` times. No 9-mer is unique, so no unique 9-mer has `W <= 1/20`. Verified finite, block [I]. |
| `S, T notin H_R1` | `H_R1 = {S in H_10 : L >= 10 and R1mult(G9(D(S)))}` (x10-decoder §2) | correct: `S in H_10` (the `C_506` row above) and `R1mult` fails at `A^8`. Verified finite, block [G]. |

Hence `S, T in (SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`, the target set
(verified finite, block [J]). The note's `H_V` shorthand omits the
`{L <= 9}` summand, which is harmless at `L = 402`.

## 2. Homometricity and rotation classes (item 2)

Both are re-derived with an independent implementation (blocks [C], [D]).

- **Identical ordered pair counts at all 402 cyclic lags.** Direct
  computation for every lag agrees. Independent structural check: for a
  binary word with exactly three `C`'s, the full ordered pair matrix at lag
  `d` is determined by `n_d = pc(d)[(C,C)]`:
  `pc(d)[(C,A)] = pc(d)[(A,C)] = 3 - n_d` and `pc(d)[(A,A)] = L - 6 + n_d`;
  and `n_d` is the multiplicity of `d` in the ordered distance multiset of
  the `C`-positions, `{67,134,201,201,268,335}`, which is equal for `S` and
  `T`. Also `n_d = n_(L-d)`, as it must be.
- **`T` is a rotation of the reflection of `S`.** Checked explicitly: with
  the linear reverse convention, `T` equals `reflect(S)` rotated by 200
  (unique shift); in the note's convention `i -> 402-i`, the shift is 201.
- **Different rotation classes.** The cyclic gap sequences `(67,201,134)` and
  `(67,134,201)` are not cyclic shifts of each other, and the canonical
  (minimal) rotations differ.
- **Lemma 2's arithmetic.** The note says `{0,335,134}` "rotated by 134
  gives `{134, 201, 335}`". It does not: `{0,335,134}+134 = {134,67,268}`.
  The correct shift is 201 (`{0,335,134}+201 = {201,134,335}`). This is
  repair R2; the conclusion of Lemma 2 (and its distance-multiset proof) is
  unaffected.

The note's Lemma 2 proof is otherwise correct: reflection preserves the pairwise distance multiset of the `C`'s, and the pair counts of a binary word are determined by that multiset and the letter counts.

## 3. The meaning of "lag-statistic" (item 3)

### 3.1 The note does not define it, and the three readings differ

The note says "any statistic that is a function of letter counts and pair
counts at lags (i.e. any lag-statistic statistic)" and "(the statistics
computable from the reads in `O(nL)` without resolving per-read rotation
offsets)". For a read `w` and lag `d` let `M_d(w)[(a,b)]` be the linear
ordered pair count `#{j : 0 <= j <= L-1-d, w[j]=a, w[j+d]=b}`. The three
readings:

- **V1 (reversal-invariant):** any function of the read multiset that is
  unchanged when every read is reversed (`f(w_1,..,w_n) = f(rev w_1,..,rev w_n)`).
  This contains all unordered pair-count statistics at every lag
  (`M_d + M_d^T`), and any function of them.
- **V2 (all ordered lag counts):** any function of the read multiset through
  the family `(M_d)_d` of ordered pair counts at all lags.
- **V3 (the `O(nL)` subclass of V2):** ordered lag counts at a bounded
  number of lags per read, the natural `O(nL)` subclass.

### 3.2 V1: the theorem is true, with a correct proof

**Definition L1 (lag-type statistic).** A statistic of the read multiset is
of lag type if it is a function of the ordered pair counts at lags
`(M_d)_{d=0}^{L-1}` of the reads (letter counts are `M_0`) and is invariant
under reversing every read. In particular every function of the unordered
lag profiles `(M_d + M_d^T)_d` is of lag type.

**Theorem (proved here).** *If `T` is a rotation of the reflection of `S`
then the law of the reads from `T` is the reverse of the law from `S`:
`q_T(y) = q_S(rev y)` for every read `y`. Hence every V1 statistic has the
same distribution under `S` and under `T`, and since `[S] != [T]`, every
estimator based on a V1 statistic errs on one of them with worst-case error
`>= 1/2`.*

Proof: `T` rotation of `reflect(S)`, the start is uniform (so rotations are
interchangeable), and `K(a,b) = K(b,a)`: a noisy read from `T` is a noisy
reflection of a rotation of `S`, i.e. the reverse of a noisy read from `S`.
An output is a rotation of at most one of `[S]`, `[T]`, so the two losses sum
to at least 1 pointwise. `[]`

This is verified exactly: `K` symmetry and row sums (block [K]); the toy
`L = 6` instance with gaps `(1,2,3)` vs `(1,3,2)` and `eps = 1/20`, all 4096
reads enumerated with `Fraction`s, `q_T(y) = q_S(rev y)` for every read
(block [K]); and the full unordered lag profile has identical distributions
under the two words (block [K]). The conclusion is independent of `n`.

### 3.3 V2 is false

**Lemma (proved here; checked exhaustively for `n <= 7`).** *The full ordered
profile `(M_d)_d` determines the read `w`.*

Proof: `M_{L-1}` is the single pair `(w[0], w[L-1])`. Inductively, suppose
`w[0..k-1]` and `w[L-k..L-1]` are known. In `M_{L-1-k}` the pairs are
`(w[i], w[i+L-1-k])`, `i = 0..k`; those with `1 <= i <= k-1` are fully known,
and the remaining two have respectively the known first letter `w[0]` and the
known second letter `w[L-1]`, so their other letters are determined as the
multiset difference (ties are harmless: equal values). `[]`

Since the `n = 1` read laws differ (below) and `M` is injective, the
distribution of the full profile differs. Exact separation: every rotation
of `T` is at Hamming distance `>= 2` from `S` (three `C`'s, at most two
align), so
`P_T(S) <= (19/20)^400/3600` while `P_S(S) >= (19/20)^402/402`, and
`3600*19^2 > 402*400` (block [K]). So "any statistic that is a function of
pair counts at lags" is false under V2.

### 3.4 V3 is also not covered, already at one lag

At `L = 402`, `eps = 1/20`, the statistic `M_101[(C,A)]` is computable in
`O(L)` per read, i.e. `O(nL)` total, and its exact distributions under `S`
and under `T` differ. The verifier computes `P(M_101[(C,A)] = k)` for
`k = 0..3` exactly, as integers `V[k]` with `P(k) = V[k]/(402 * 60^402)`
(independent noisy letters per position, generating polynomial factored
over the chains `j, j+101, j+202, ...`), and finds `V_S != V_T` with all four
entries different (block [K]). The noiseless distributions over the 402
rotations already differ at lag 101 (block [K]), and the toy `L = 6` read
laws differ in their ordered lag-1 counts as well (block [K]).

Consequently the note's proof sentence "the read law is iid across reads and
position-symmetric within a read (uniform start), so the distribution of any
such statistic under `S` equals its distribution under `T`" is not correct:
the read law is rotation-invariant, not position-symmetric and not
reversal-invariant. The correct argument is the reversal identity of
Section 3.2. Repair R3: define the class as V1 (or as L1), or say
"reversal-invariant lag statistics"; the obstruction is true exactly there.

### 3.5 Why `S` and `T` are easy to tell apart by non-lag methods

At `h = L` every read is a complete noisy rotation of the genome, so the
reads contain the whole genome up to rotation, and because reads are forward
traversals the orientation is carried too. `S` and `T` are different rotation
classes and the two read laws differ (Section 3.3), so whole-read statistics
separate them: the likelihood-ratio test between the two laws has error
exponentially small in `n` (the Chernoff information is positive because the
laws differ), and `O(nL)` time is enough to evaluate it on every read. No
lag statistic is needed. The note states this honestly: Section 3
Scope says oriented read information is "not ruled out", and Section 4 says
a non-lag decoder "could in principle close the piece, but no such `O(nL)`
decoder is known or proved here". "In principle" understates the pair,
where the separation is easy and exact, but the note does not claim a
general lower bound and does not hide the escape.

## 4. Does the obstruction extend to all `L >= 400`? (item 4)

Yes, to every `L >= 400`; the construction and every membership except the
`A_dag` line also work for every `L >= 30` (where `A_dag` is not used). The
note claims only the `L = 402` instance and says that extending it "would require a
general homometric-pair construction in the target set, which is not proved
here". That limitation is correctly stated (no overclaim), but it is not
essential; the construction is general:

**Proposition G (general homometric family; proved here).** Let `L >= 30`
and let `g1, g2, g3 >= 9` be pairwise distinct with `g1+g2+g3 = L`. Put

```
S = C A^(g1-1) C A^(g2-1) C A^(g3-1),
T = C A^(g1-1) C A^(g3-1) C A^(g2-1).
```

Then `S` and `T` are primitive members of `C_506` with identical letter
counts (`A: L-3, C: 3`), identical ordered pair counts at every lag and
different rotation classes; for `L >= 400` both lie in
`(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`.

Proof:

1. **Homometric.** The `C`-distance multiset is `{+-g1, +-g2, +-g3}` for
   both; for a binary word with three `C`'s the pair matrix at each lag is
   determined by it (Section 2).
2. **Different rotation classes.** The gap sequences `(g1,g2,g3)` and
   `(g1,g3,g2)` are not cyclic shifts when the gaps are pairwise distinct.
3. **Primitive.** A rotation fixing the word fixes the 3-element `C`-set; as
   in Section 1.2 that forces an equilateral triple, which distinct gaps are
   not. At `h = L` the fibre is automatic, so `S, T in C_506` and in `H_10`.
4. **`C3neq`, hence `SUPERLIN`.** Three `C`'s, non-equilateral.
5. **Not `H_R1`, not `H_V`.** All gaps are `>= 9`, so each `C` is preceded by
   at least eight `A`'s and `A^8 -> A^7 C` occurs exactly three times: vertex
   `A^8` has non-loop out-multiplicity 3. (For `L <= 5000` the full `G9`
   computation is run; for larger `L` the structural certificate is exact.)
6. **Not `H_ACAG^bal`.** `G`-count `0 < ceil(L/8)`.
7. **Not `NP1-home`.** For `L < 2000` the class is empty. For `L >= 2000`,
   suppose a `p`-periodic `W`, `p | L`, `p <= sqrt(L/ln L)`, is at Hamming
   distance `<= 1` from `S`. At least two of the three `C`'s of `S` are
   matched, in one residue class mod `p`, so `W` has `C` at all `L/p`
   positions of that class while `S` has at most three `C`'s: at least
   `L/p - 3 >= sqrt(L ln L) - 3 > 1` defects, contradiction.
8. **Not `A_dag`.** Gaps `>= 9` give at most one `C` per 9-window, so each
   `A^j C A^{8-j}` occurs exactly 3 times and `A^9` occurs `L-27 >= 3`
   times: no unique 9-mer. (For `L > 4^9`, `A_dag` is empty.)

`[]`

The note's pair is the instance `L = 402`, gaps `(67,201,134)`. The verifier
checks the certificates exactly for every `L = 30..300` (direct pair counts for
`L <= 120`) and, including the target-set membership, for `L` in
`{400, 401, 402, 403, 500, 999, 1000, 1599, 1600, 1999, 2000, 2001, 4000,
262144, 262145, 10^6}` (block [M]); the general statement is the proof above. Repair R4: replace "single instance" by
Proposition G.

## 5. Status labels, imports, finite checks, verifier output (item 5)

### 5.1 Imports

Every import of the note points to a note present on `origin/optimal-noisy`,
at an audited scope. The cited commits exist: `37e84131` (re-audit of the
anchor) and `2f7a4fd8` (audit of the X10' decoder) are ancestors of
`origin/optimal-noisy`, as is `ad1839e0` (the packet base); `876f1e6a` is the
packet tip on `origin/research/506-s50-x10sup-20261213`.

- `(I-DEF)`: anchor Section 2, 5.2 and x10-decoder Section 2, at their
  corrected scopes. The note says "re-audited PASS at `37e84131`"; the
  re-audit's verdict is **PASS with repairs** (its one substantive error was
  the anchor's set *equality* `OPEN = A_dag u SUPERLIN u RES`, now corrected
  in the anchor note to the cover plus exact identity). The definitions used
  here are the corrected ones; the label should say "PASS with repairs"
  (R5).
- `(I-DECOMP)`: x10-decoder Section 6.2, audited **PASS with repairs
  R-1..R-4** at `2f7a4fd8`; the audit verifies the set identity on all 32
  membership patterns. This audit re-derives the identity independently
  (block [J]).
- `(I-HR1)`: x10-decoder Theorems R12-C/R12-S/V12, audit **PASS** (item 1),
  slice `(P-sound)` at `C0 = 3x10^12` (item 2). Correct.
- `(I-ANCH)`: anchor Theorem A, Theorem V, Corollary V.1, re-audit item 2a
  **PASS**. Correct.
- `(I-X5)`: composition3 `X5(1)(3)`: `N*` nondecreasing in `B` and
  `10^-8 L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`. Correct.
- `(I-P)`: Definition P and V, composition3 Section 3.2. Correct.

Nothing unaudited is used in a proof; the note's own construction and the
reversal/consequence arguments are its only non-imported inputs.

### 5.2 Status labels

Consistent overall: "research note, new result", "no Lean, no manuscript,
no milestone-completion claim, no general lower bound", and the pair facts
are labelled "verified finite" as evidence for the `L = 402` instance only.
The one label issue is R5 (re-audit "PASS" vs "PASS with repairs") and R3
(Theorem O labelled "proved here" for an undefined class).

### 5.3 Finite checks

The shipped verifier's 442 `[ok]` lines include 18 unconditional `ok(...)`
assertions (e.g. all of `[J]`, `[K]`, `[L]`, and summary lines in `[B]`-`[I]`),
which are consequences of earlier checks or prose restatements rather than
independent computations. In `[I]` the junction check is `len > 0` rather
than exactly 9 (the printed count is 9). These are minor (R6): the actual
computations do support the note's finite claims, and the verifier is exact
(`Counter`/`frozenset`, no floating point).

### 5.4 The shipped verifier's output

`python3 verify_506_x10_superlin.py` (from `876f1e6a`, run here) exits 0 in
about 0.15 s with 443 output lines and
`OK: all 442 x10-superlin obstruction checks passed`; it is reproducible.
The note's Section 8 "Recorded output 2026-12-13" is **abridged**: the 402
`[C] pair counts match at lag d` lines are replaced by one line
`[C] pair counts match at lag 0 … lag 401`, and the line
`[ok] [C] same cyclic gap multiset` is omitted. All other lines match
exactly. The abridgement should be labelled (R7).

## 6. What the note gets right

- The pair is exactly what it says (positions), and every membership in
  `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)` is correct from the audited
  definitions.
- Homometricity at all 402 lags and non-rotation are correct (and hold for
  the general family, Proposition G).
- The obstruction *is* real for reversal-invariant lag statistics, with the
  exact reversal identity as the correct proof; the `>= 1/2` error argument
  is right.
- The note is honest that this is not a general lower bound, that oriented
  read information is not ruled out, and that superlinear all-lag methods
  distinguish `S` from `T`.
- No milestone completion, no Lean, no manuscript claim.

## 7. Repairs

- **R1.** Section 2 and the ledger: the `A`-power words are not literal.
  Use the position sets, or `S = C A^66 C A^200 C A^133` and
  `T = C A^66 C A^133 C A^200` (cyclic).
- **R2.** Lemma 2: "rotated by 134" should be "rotated by 201" (note's
  reflection convention; 200 with the linear reverse).
- **R3.** Theorem O: define "lag statistic" as reversal-invariant (L1), or
  state the theorem for unordered pair counts; delete "position-symmetric
  within a read"; cite the reversal identity `q_T = q_S o rev`. Under the
  literal ordered reading the claim is false (exact noisy counterexample at
  `L = 402`, `M_101[(C,A)]`, block [K]).
- **R4.** Section 5: replace "single instance" by Proposition G (every
  `L >= 400`, construction for `L >= 30`), keeping the finite verification as
  evidence.
- **R5.** Section 1 table: "re-audited PASS" -> "re-audited PASS with
  repairs (definitions at the corrected scope)".
- **R6.** Section 8: say that some `ok(...)` lines are restatements, and
  strengthen the `[I]` junction check to exactly 9.
- **R7.** Section 8: paste the exact shipped output, or label it
  "abridged".

## 8. Finite verifier

`python3 docs/research/verify_506_x10_superlin_audit.py` (standard library
and `fractions.Fraction`; exact; no randomness; no floating point; seconds). It checks the membership claims, homometricity at every lag,
non-rotation, the read-law reversal identity (exact toy laws at `L = 6` with
`eps = 1/20`; exact noisy single-lag distributions at `L = 402`), the three
readings of "lag-statistic", the decomposition identity, and the general
family.

Recorded output 2026-12-13 (71 checks):

```
[ok] [A] L = 402 = 6*67
[ok] [A] L >= 400 (A_dag range 400 <= L <= 4^9)
[ok] [A] C positions {0,67,268} and {134,201,335}
[ok] [A] literal C A^67 C A^201 C A^134 has length 405, not 402
[ok] [A] literal C A^67 C A^201 C A^134 has C positions {0,68,270}, not {0,67,268}
[ok] [A] correct run notation S = C A^66 C A^200 C A^133
[ok] [B] identical letter counts
[ok] [B] counts are A=399, C=3, G=0, T=0
[ok] [B] letter counts: A=399, C=3, G=0, T=0 for both
[ok] [C] ordered pair counts agree at all 402 lags
[ok] [C] C-position ordered distance multisets agree
[ok] [C] T is a rotation of the reflection of S (unique shift)
[ok] [C] lag 0: pair matrix determined by the C-C count 3
[ok] [C] lag 1: pair matrix determined by the C-C count 0
[ok] [C] lag 67: pair matrix determined by the C-C count 1
[ok] [C] lag 134: pair matrix determined by the C-C count 1
[ok] [C] lag 201: pair matrix determined by the C-C count 2
[ok] [C] lag 268: pair matrix determined by the C-C count 1
[ok] [C] lag 335: pair matrix determined by the C-C count 1
[ok] [C] lag 401: pair matrix determined by the C-C count 0
[ok] [C] C-C counts satisfy n_d = n_(L-d)
[ok] [D] gap sequences (67,201,134) and (67,134,201) differ as cyclic sequences
[ok] [D] T's gap sequence is not a cyclic shift of S's
[ok] [D] different rotation classes (canonical forms)
[ok] [E] S is primitive
[ok] [E] T is primitive
[ok] [E] |S| = |T| = L, so h = L is allowed
[ok] [E] no nontrivial rotation fixes S or T
[ok] [F] both have exactly 3 C's
[ok] [F] both gap triples are non-equilateral
[ok] [F] same gap multiset {67,134,201}
[ok] [F] neither C-set is the equilateral triple {p,p+134,p+268}
[ok] [F] both in C3neq (count-3, non-equilateral); SUPERLIN = SING u C2odd u C3neq u REFL
[ok] [G] S: vertex A^8 has non-loop out-multiplicity 3
[ok] [G] T: vertex A^8 has non-loop out-multiplicity 3
[ok] [G] R1mult fails for both (some vertex has non-loop out-multiplicity > 1)
[ok] [G] hence neither is in R1; since |S| = L = |T|, neither is in H_R1
[ok] [G] H_V = ((H) cap R1 cap {L>=100}) u {L<=9}; L=402 and R1 fails, so neither is in H_V
[ok] [H] ceil(402/8) = 51
[ok] [H] G-count 0 < 51: not in H_ACAG^bal = A^s C^m2 A^t G^m4
[ok] [H] L = 402 < 2000: NP1-home is defined empty at this length
[ok] [H] not in COVER_anchor = (H_V u H_ACAG^bal) u NP1-home
[ok] [I] exactly 10 cyclic 9-mer types
[ok] [I] every 9-mer type occurs at least twice: no unique 9-mer
[ok] [I] A^9 occurs L-27 = 375 times
[ok] [I] the 9 junction types A^j C A^(8-j) each occur exactly 3 times
[ok] [I] A_dag needs a unique cyclic 9-mer with W(a) <= 1/20; none is unique, so neither is in A_dag
[ok] [J] both in (SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)
[ok] [J] H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER) \ (A_dag u H_R1)) u (NP1-home \ VC) on all 32 patterns
[ok] [K] K is symmetric: K(a,b) = K(b,a)
[ok] [K] every row of K sums to 1
[ok] [K] K >= 0
[ok] [K] toy read laws normalised
[ok] [K] toy L=6, eps=1/20: q_T(y) = q_S(reverse y) exactly for all 4096 reads
[ok] [K] toy L=6: q_S != q_T (the read laws differ)
[ok] [K] toy L=6: full unordered lag profile has identical distributions under S and T
[ok] [K] toy L=6: ordered lag-1 count distribution differs under S and T
[ok] [K] noiseless L=402: ordered pair-count distribution at lag 101 differs, S vs T
[ok] [K] exact noisy L=402, eps=1/20: P(M_101[(C,A)] = k), k <= 3, differs, S vs T
[ok] [K] exact noisy L=402: all four entries k = 0..3 differ
[ok] [K] exact noisy L=402: under S, M_101[(C,A)] and M_101[(A,C)] differ at k <= 3
[ok] [K] every rotation of T is at Hamming distance >= 2 from S
[ok] [K] exact: P_S(S) >= (19/20)^402/402 > (19/20)^400/3600 >= P_T(S)
[ok] [K] hence the n=1 read laws differ, so the full ordered lag profile is not identically distributed
[ok] [L] V1 reversal-invariant lag statistics: exact distributional identity holds
[ok] [L] V2 all ordered lag counts: the full profile determines the read (exhaustive n <= 7)
[ok] [L] V2 is false as a distributional claim: the exact noisy L=402 check [K] separates
[ok] [L] V3 O(nL) ordered single-lag statistics are not covered by the note's proof
[ok] [M] family certificates hold for every L = 30..300 (pair counts checked for L <= 120)
[ok] [M] family in the target set for all listed large L (incl. L > 4^9 and L >= 2000)
[ok] [M] the note's own L=402 pair (gaps 67,201,134) is an instance of the general family
OK: all 71 x10-superlin audit checks passed
```

The computations are evidence for the listed instances only; the class
statements are the proofs in Sections 1-4.

## 9. Ledger

- **Question.** Careful independent audit of the X10' `SUPERLIN`
  obstruction note (`x10-superlin-506.md`, #506 milestone 2, exactly
  `eps = 1/20`): membership, homometricity, the meaning of the
  lag-statistic class, the scope of the obstruction, and the status labels
  and imports.
- **Result.** PASS with repairs, no FAIL. Every membership claim is
  correct; the homometric pair at `L = 402` is exact and not a rotation
  pair; the obstruction theorem is correct for reversal-invariant lag
  statistics (with the exact proof `q_T = q_S o rev`) but is too broadly
  worded for ordered pair counts, where an exact `eps = 1/20` counterexample
  exists at one `O(nL)` lag; the construction in fact works for every
  `L >= 400` (pair certificates for every `L >= 30`), not only `L = 402`.
- **Epistemic class.** Independent research audit with exact finite
  verification. Proved here: the reversal identity, the general family
  (Proposition G), the profile-determines-read lemma. Verified finite: the
  `L = 402` instance, the toy exact read laws, the exact noisy single-lag
  distributions, the family for `L = 30..300` and sixteen larger lengths.
  Imported audited: the definitions and the decoder-half decomposition from
  the anchor, x10-decoder and composition3 notes at their corrected scopes.
  Open: an `O(nL)` decoder on `(SUPERLIN \ COVER) \ (A_dag u H_R1)`
  (with or without non-lag information); no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`
  slice; primitive circular singleton-fibre truths of unknown length
  `h >= L`; `n` iid uniform-start oriented reads; the audited definitions
  of `SUPERLIN`, `COVER_anchor`, `A_dag`, `RES`, `H_R1`, `NP1-home`.
- **Evidence.** Sections 1-5; the exact verifier output in Section 8; the
  shipped verifier run (442 checks, reproducible); source notes and audits
  at the commits named in Section 5.1.
- **Failed approaches.** Reading "pair counts at lags" as ordered counts
  (false: the full ordered profile determines the read, and a single
  ordered lag already separates `S` from `T`); treating the note's
  `A`-power words as literal strings (length 405); trusting the "rotated by
  134" arithmetic (the shift is 201); assuming the `L = 402` instance is
  special (the family is general).
- **Recommended next packet.** (i) Restate Theorem O for reversal-invariant
  lag statistics (L1) and adopt Proposition G. (ii) Decide whether
  `SUPERLIN \ COVER` is excluded from the `X10'` home class or handled by a
  non-lag `O(nL)` route; at `h = L` whole-read information separates the
  pair, but no decoder on the whole class is known. (iii) Continue with
  `RES \ H_R1` and `NP1-home \ VC`.
- **Branch and commit.** Branch `research/506-s50-supobaudit-20261213`,
  based on `origin/optimal-noisy` at `0d97f0e2`; this note and
  `verify_506_x10_superlin_audit.py` are the only files added (signed
  commit, no merge into `main`, no GitHub post).
