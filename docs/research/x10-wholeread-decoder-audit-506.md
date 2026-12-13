# Independent audit of the `X10'` whole-read decoder note: reversal symmetry, the `L/2` mirror family, and its sharpness (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, not the author's note. Overall verdict: PASS with
repairs (R-1 to R-14). No FAIL of a theorem's mathematical content; the
displayed words are wrong as written (notation, R-1), and several proof steps
are invalid or incomplete although their statements are true and are repaired
here.** Theorem A is correct and its proof is complete. Theorem B1's
membership proof is correct except for one wrong count that does not affect
the conclusion. Theorem B2's equality range rests on Lemma B1, which is true
but whose proof in the note is invalid in the `|A| = 1` case; the sharpness at
`k = 3m+1` is only checked for three instances in the note and is proved here
for every `m`. Theorem C is correct. No general lower bound, no milestone
completion. Exactly `eps = 1/20`; no other noise rate is considered.

Audited material: `docs/research/x10-wholeread-decoder-506.md`
(656 lines) and `docs/research/verify_506_x10_wholeread_decoder.py` (299
lines), at `c7d88ec3` on `origin/research/506-s50-x10whole-20261213`, based on
`origin/optimal-noisy` at `b566b9dc` with
`origin/research/506-s50-x10sup-20261213` (`876f1e6a`) and
`origin/research/506-s50-x10np1-20261212` (`e0016114`) merged first (two
signed merge commits, `0ababcc0` and `cf3adf22`; verified in the branch
history). My own tree is `research/506-s50-wholeaudit-20261213`, branched
from that tip.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Companion verifier for this audit:
[`verify_506_x10_wholeread_decoder_audit.py`](verify_506_x10_wholeread_decoder_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision; about 15 s, 253
checks). It was written independently of the audited note's verifier and
shares no code with it. A `[gap]` line in its output records an exact
discrepancy between the audited note's text and the checked fact. Recorded
output is in Section 14.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited
note's claims; **proved here** means re-derived in this audit; **imported
audited** means a named note with an independent audit at that scope;
**verified finite** means exact bounded computation, evidence for the listed
instances only; **open** is unchanged from the source notes.

## 0. Verdict table

| # | Packet item | Verdict |
|---|---|---|
| 1 | Notation of `S_m`, `T_m`: lengths, positions of the `C`'s, `T_m` a rotation of `rev S_m` | **FAIL as displayed** (R-1, R-2); the intended family is correct |
| 2 | Theorem A: statement and proof (`q_{rev S}(y) = q_S(rev y)`) | **PASS** |
| 3 | Corollary A1 and Lemma A2 (reversal-invariant branches cannot be `(P-complete)`) | **PASS** |
| 4 | Lemma A3 (symmetric offset sets) and the AP remark | **PASS with repair R-3** |
| 5 | The "What Theorem A covers" paragraph | **PASS with repairs R-4** |
| 6 | Lemma 2.1 (`h = L`: `C_506` is primitive) and Lemma 2.2 (the oriented law separates rotation classes) | **PASS** |
| 7 | Theorem B1: membership in `H_10`, distinct classes, outside `VC u NP1-home`, for every `m >= 67` | **PASS with repairs R-5, R-10, R-11, R-12** |
| 8 | Theorem B2: `W_k(S_m) = W_k(T_m)` for every `k <= 3m` | **PASS with repair R-6** |
| 9 | Theorem B2: `W_k(S_m) != W_k(T_m)` at `k = 3m+1` | **PASS with repair R-7** (proved here for all `m`) |
| 10 | Theorem C: the explicit `O(nL)` asymmetric separating statistic | **PASS** |
| 11 | Every use of Theorem O is in the corrected form | **PASS with repair R-8** |
| 12 | The open pieces and `(P-complete)` as defined in the audited imports | **PASS** (identity exact; reading caveat R-10) |
| 13 | Status lines and conclusions: Goal C, Goals A and B not achieved, no general lower bound | **PASS with repairs R-13, R-14** |
| 14 | The shipped verifier and its recorded output | **PASS with repairs R-9, R-11, R-13** |

Overall: **PASS with repairs.** R-1 and R-2 are notation/arithmetic in displays
and one proof line; R-3 to R-9 are small exact errors or missing steps, each
with a short repair; R-10 and R-11 are readings and instance checks; R-12 to
R-14 are wording. No repair changes a theorem's mathematical content, a class,
or an open/proved label, except R-7, which upgrades the sharpness from
verified finite to proved.

## 1. What was audited, and how

The audited note is the `h = L` (`B = L`) half of `X10'`: the three open pieces
`(RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)`
of [x10-decoder-506.md](x10-decoder-506.md) Section 6.2, with
`VC(L) = (H_V u H_ACAG^bal) u A_dag(L) u H_R1(L)` for `L >= 400`. Its claims
are:

- **Theorem A.** `q_{rev S}(y) = q_S(rev y)` exactly, so a branch whose output
  depends only on a reversal-invariant statistic is `(P-complete)`-impossible
  on a home class containing a chiral pair (`[S] != [rev S]`).
- **Theorem B.** For every `m >= 67`, the pair
  `S_m = C A^m C A^{3m} C A^{2m}`, `T_m = C A^{2m} C A^m C A^{3m}` at
  `L = 6m` lies in `H_10`, in distinct rotation classes, outside
  `VC u NP1-home`, and has equal cyclic `k`-window multisets for every
  `k <= L/2` and different ones at `L/2 + 1`.
- **Theorem C.** The pair is separated by an explicit `O(nL)` asymmetric
  long-range statistic, so the obstruction is not against all `O(nL)` methods.

I checked the statements and proofs line by line against the definitions of
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 3.2
(Definition P, Definition V, `C_506`, `N*`) and the imported piece
definitions of [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md)
Sections 2, 5.2 and [x10-decoder-506.md](x10-decoder-506.md) Section 2. I
wrote the companion verifier independently: it re-implements the words, the
channel, the read law, the window multisets and the membership tests, and it
also checks the exact set identity behind the piece decomposition on all 32
membership patterns (a complete Boolean test). It imports nothing from the
audited note.

Since the note's own words are a central question of the packet, Section 2
records the exact discrepancy first.

## 2. Notation of `S_m`, `T_m` (item 1) -- FAIL as displayed, repair R-1

The note writes (Sections 0, 4.1, 4.2, Theorem B)

```
S_m = C A^m C A^{3m} C A^{2m},   T_m = C A^{2m} C A^m C A^{3m},   L = 6m,
```

and in the same line "(`C` at positions `{0, m, 4m}`)" for `S_m` and
"`{2m, 3m, 5m}`" for `T_m`. These two descriptions are inconsistent. The
literal word `C A^m C A^{3m} C A^{2m}` has length `6m + 3`, not `6m`, and its
`C` positions are `{0, m+1, 4m+2}`; for `T_m` they are `{0, 2m+1, 3m+2}`
(exact, verifier [A]). This is the same non-literal `A`-power notation as in
the SUPERLIN note (the packet context reports that its independent audit
found the same issue there): in
[x10-superlin-506.md](x10-superlin-506.md) the displayed
`S = C A^67 C A^201 C A^134` has `C` at `{0, 67, 268}` and length 402, so
`A^67` there denotes a run of 66 `A`'s (the exponent counts positions up to
and including the next `C`). I confirmed that SUPERLIN discrepancy directly
from the note's own parenthetical (`C` at `{0, 67, 268}` with `L = 402`); the
words actually verified there are the intended ones, built from the `C`
positions, not the literal parse.

The intended word (the one the note's parenthetical and its verifier use) is

```
S_m: C at {0, m, 4m}, A elsewhere,   T_m: C at {2m, 3m, 5m}, A elsewhere,
|S_m| = |T_m| = 6m = L,   letter counts (L-3, 3),
```

i.e. `S_m = C A^{m-1} C A^{3m-1} C A^{2m-1}` for `m >= 1`. For `m = 67` this is
exactly the SUPERLIN pair: `S_67` has `C` at `{0, 67, 268}` and `T_67` at
`{134, 201, 335}` (verifier [A]).

**Consequence.** Under the literal reading, `T_m` is **not** a rotation of
`rev S_m` (verifier [A]), so the mirror statements of Theorem B would be
about a different pair. Under the intended reading they are the claimed pair.
The shipped verifier's `family(m)` constructs the intended words from the
`C` positions, so its finite checks do not apply to the displayed words.

**Repair R-1.** Define `S_m, T_m` by the `C` positions (as the parenthetical
already does), or write the literal `C A^{m-1} C A^{3m-1} C A^{2m-1}` /
`C A^{2m-1} C A^{m-1} C A^{3m-1}`, or add the SUPERLIN convention "`A^k`
abbreviates `A^{k-1}` in this display". Then `L = 6m` and all gap arguments
are about the intended words.

## 3. Theorem A (item 2) -- PASS

**Statement.** For every circular word `S` of length `h` and every `L >= 2`,
`q_{rev S}(y) = q_S(rev y)` for every read `y` of length `L`.

**Proof checked.** With `T_i = S_{-i}` (a rotation of `rev S`), substituting
`s' = -(s + L - 1)` in the sum over starts gives
`q_T(y) = (1/h) sum_{s'} prod_{j'} K(S_{s'+j'}, y_{L-1-j'}) = q_S(rev y)`. The
rotation invariance `q_{rot S} = q_S` (Lemma 3.0) is correct. The argument does
not use any property of `K` beyond the read law, so it is exact for the 5%
channel (and, incidentally, any substitution channel). The note defines
`rev(w)_i = w_{|w|-1-i}`, consistent with the proof.

**Independent check.** Verifier [B] enumerates all reads exactly with
`Fraction`s for seven `(h, L)` pairs, including `h < L`, `h = L` and `h > L`:
`q_{rev S}(y) = q_S(rev y)` holds for every read and `q_S` sums to 1. The
proof is not merely a finite check, and I found no gap.

**Corollary A1 and Lemma A2 (item 3) -- PASS.** `Y ~ q_S` implies
`rev Y ~ q_{rev S}` by Theorem A, so a reversal-invariant `F` has the same
law under `S` and `rev S`. Lemma A2's disjoint-events argument is correct:
equal probabilities of `[G] = [S]` and `[G] = [T]`, which are disjoint when
`[S] != [T]`, give success `<= 1/2 < 1 - 2^-u` for `u >= 3`. Verifier [B]
checks Corollary A1 exactly on a toy statistic for `h = 3, 4`, `L = 2`,
`n = 2`.

## 4. Lemma A3 and the AP remark (item 4) -- PASS with repair R-3

**Statement checked.** `cnt_{D,a}(rev y) = cnt_{-D,a}(y)` exactly, and if
`D = -D` as an ordered tuple with a permutation `sigma` and `a_i = a_{sigma(i)}`
then `cnt_{D,a}` is reversal-invariant. The proof (`x' = L-1-x`) is correct.
Verifier [B] checks the first identity exactly for several `D`, `a`, `y`.

**Repair R-3.** The note says "Arithmetic progressions `{0, t, 2t}` satisfy
`D = -D` iff `3t = 0 (mod L)`". The exact criterion is `3t = 0` **or**
`2t = 0 (mod L)`: at `t = L/2` the ordered tuple `(0, t, 2t) = (0, L/2, 0)`
equals `(0, -t, -2t)`, while `3t = 3L/2 != 0 (mod L)` for `L > 2` (verifier
[B], `L = 6, 8`). This does not affect the note's use: when `3t = 0` the AP
triple is reversal-invariant (checked), and the note only claims that.

## 5. The "What Theorem A covers" paragraph (item 5) -- PASS with repairs R-4

**Repair R-4 (two overclaims).** The paragraph lists "unordered `j`-point
profiles at every offset set (symmetric or not, ...)" and "`k`-mer count
multisets" as reversal-invariant. Both are correct only in symmetric form:

- For an unordered `j`-point profile with offset set `D`, reversal replaces
  `D` by `-D`. For `j = 2` the profiles at `D` and `-D` coincide, but for
  `j >= 3` they need not: `y = AAAAAAACACC` over `{A,C}` at `L = 11` with
  `D = {0, 1, 3}` has profile `{AAA: 5, AAC: 3, ACC: 3}` while its reversal has
  `{AAA: 4, AAC: 6, CCC: 1}` (exact multiset computation). The statistic is
  invariant if `D = -D` up to translation, or after averaging over the dihedral
  orbit of `D`.
- The oriented `k`-mer count multiset of a read is not reversal-invariant in
  general: for `y = AABC` and `k = 2` the 2-mer multisets are `{AA, AB, BC, CA}`
  and, for `rev y = CBAA`, `{AA, AC, BA, CB}`. It is invariant if each `k`-mer
  is identified with its reversal.

The precise Theorem A, Corollary A1 and Lemma A2 are unaffected.

## 6. Lemma 2.1 and Lemma 2.2 (item 6) -- PASS

Lemma 2.1: at `h = L` the truth class is exactly the primitive words. The proof
is correct (a word `X` of length `L` with the same `L`-window multiset has `X`
itself as its window at 0, hence is a rotation of `S`; primitivity is part of
the definition of `C_506`, and `a^L` shows the fibre condition alone does not
exclude non-primitive words). Lemma 2.2: `q_S = K^{tensor L} mu_S` with
`K` invertible (`K M = I`, verifier [A]); the clean window law `mu_S` determines
the rotation multiset. Verifier [B] reproduces the `h = L` binary census for
`L = 3, 4, 5` exactly: equality of oriented read laws iff the same rotation
class.

## 7. Theorem B1: membership (item 7) -- PASS with repairs

**Statement (intended reading).** For every `m >= 67`, `S_m, T_m in H_10(L)`,
primitive, `[S_m] != [T_m]`, and not in `H_V u H_ACAG^bal u NP1-home u A_dag u H_R1`;
hence in `H_10 \ (VC u NP1-home)` and, by the audited identity, in one of the
two open pieces.

**Checked.**
- `H_10`: length `L = 6m` and primitive (three distinct `C`-gaps), so in
  `C_506(L)` by Lemma 2.1. Verified for `m = 67, 68, 71, 100, 200, 334`.
- `[S] != [T]`: gap cycles `(m, 3m, 2m)` and `(m, 2m, 3m)`, no cyclic shift
  common.
- `H_R1` and `H_V`: `R1mult` fails at `A^8`, whose non-loop out-edge is
  `A^8 C` with multiplicity 3 (one per `C`); the multiplicity reading is the
  audited reading of `R1`.
- `H_ACAG^bal`: `G`-count 0, while the class needs a `G`-block of length at
  least `ceil(L/8)` (and `L >= 1600`).
- `NP1-home`: a word of that class has a divisor period `p | L`,
  `p <= H_max = sqrt(L/ln L)`, `2p <= L`, and `D_p <= 2` (one defect affects
  two comparisons). Since `L >= 402 > e^5`, `ln L > 5` and `p < m`; for every
  `q <= m`, `D_q = 6 - 2 P_q` with `P_q` the number of unordered `C`-pairs at
  distance `q`, and `P_q = 0` for `q < m`, `P_m = 1`, so `D_q = 6` or `4 > 2`.
  The verifier checks this for every `q <= m` (not only divisors) for all six
  `m`, including `m = 334`, where `L = 2004 >= 2000`, so the `NP1-home`
  regime applies and the NP1 step is required there. The note's
  verifier checks only divisors of `L`, and only for `S`; the proof covers all
  `q <= m` and both words (the gap multisets are equal).
- `A_dag`: no 9-mer is unique (all counts at least 2; the 9 junction types
  each occur exactly 3 times), so no unique 9-mer with `W <= 1/20` exists.

**Repairs.**
- **R-5.** The note says "`A^9` occurs `L - 9` times". Exact: `L - 27` (nine
  junction types times three `C`'s is 27 windows containing a `C`; `L = 402`
  gives 375, not 393; verifier [D]). The conclusion "no unique 9-mer" is
  unchanged.
- **R-10.** `H_V`'s `R1` is read with multiplicity. That reading is audited for
  `H_R1` (`R1mult`; x10-decoder Section 2 and audit R-4), but the sources do
  not spell it out for `H_V` specifically. State the reading explicitly; if
  the distinct-edge reading were used, `R1mult` failure alone would not
  exclude `H_V` (the word would also have to fail `(H)`). The note's `(c)` is
  correct only under the multiplicity reading, which I checked is the one used
  throughout the audited decoder note.
- **R-11.** The verifier [C] checks `D_q` and the 9-mer counts only for `S_m`;
  add `T_m` (or note that the arguments are symmetric because the two words
  have the same `C`-gap multiset).
- **R-12.** "For `L > 4^9`, `A_dag(L)` is empty by definition": `A_dag` is
  defined for `400 <= L <= 4^9`; emptiness for `L > 4^9` is Proposition E of
  [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md), not the definition.

**Corollary B2** (piece refinement) is conditional on the component reading
of `SUPERLIN`, which the note labels as interpretation; the unconditional part
(`H_10 \ (VC u NP1-home)` implies one of the two pieces) is an exact Boolean
implication, checked in verifier [G].

## 8. Theorem B2: the mirror depth (items 8 and 9) -- PASS with repairs

### 8.1 Equality for every `k <= 3m` (item 8), repair R-6

The proof reduces to Lemma B1: for a binary word `X` where every cyclic
`k`-window has at most two `C`'s, the window multiset `W_k(X)` is
reflection-palindromic. For the family at `k <= 3m` the hypothesis holds:
a window with all three `C`'s would have a complementary arc of length
`L - k >= 3m` free of `C`'s, but every arc of `3m` consecutive positions
contains a `C` (the open `C`-gaps are `m-1, 3m-1, 2m-1`; verifier [E] checks
this for `m = 1, 5, 67`). Then `W_k(T_m) = W_k(rev S_m) = rev(W_k(S_m)) =
W_k(S_m)` (Lemma B0, correct).

**Repair R-6.** Lemma B1 is true (exhaustive check for all binary words with
`L <= 14` found no counterexample; verifier [C]), but the note's proof of the
`|A| = 1` case is invalid: it asserts "for fixed `i` the other `C`'s are at
offsets `+-d` mod `L` from `c_i` for some `d`", which is false in general
(`X = CACAAA`, `k = 4`: from the `C` at 0 the other `C` is at offset 2, and
`{2, -2 mod 6} = {2, 4} != {2}`; verifier [C]). A correct argument:

- the `|A| = 2` case is as in the note: the multiplicity of `{a, a+d}` is
  `P_d`, the number of ordered `C`-pairs at directed distance `d`, independent
  of `a`;
- for `|A| = 1`, let `T2(a)` be the number of windows with exactly two `C`'s,
  one at offset `a`. Then `T2(a) = sum_{d=1}^{k-1-a} P_d + sum_{d=1}^{a} P_d`,
  which is symmetric under `a <-> k-1-a`. Each `C_i` is at offset `a` in
  exactly one window, so `n_C = mu(a) + T2(a)`, hence
  `mu(a) = n_C - T2(a) = mu(k-1-a)`.

The verifier checks `mu(a) = n_C - T2(a)` exactly on examples. With this, the
equality range is proved for every `m`, and it is checked exhaustively for all
`k <= 3m` at `m = 1..12, 30, 67` and at selected `k` for `m = 334`
(verifier [E]).

### 8.2 The first differing order `k = 3m+1` (item 9), repair R-7

**Repair R-7.** The note's Theorem B2 asserts `W_{3m+1}(S_m) != W_{3m+1}(T_m)`
for every `m >= 1` but its proof only says "verified exactly for `m = 9, 30,
67`" plus a structural remark that the mirror argument no longer applies.
That is a finite check, not a proof. A proof for every `m`:

- at `k = 3m+1`, a window contains all three `C`'s iff its complement, of
  length `3m-1`, avoids `C`'s. The open `C`-gaps are `m-1, 3m-1, 2m-1`, so
  the complement must be exactly the open gap of length `3m-1`, and there is
  exactly one such window;
- its `C`-offset set is `{0, 2m, 3m}` (verified for `m = 9, 67, 334, 1000`);
- the reversed pattern is `{0, m, 3m}`, which would require consecutive gaps
  `m` then `2m`, but the cyclic gap cycle is `(m, 3m, 2m)`, whose adjacent
  pairs are `(m, 3m), (3m, 2m), (2m, m)`. So `{0, m, 3m}` is never a window;
- hence `W_k(S_m)` is not reflection-palindromic, and
  `W_k(T_m) = rev(W_k(S_m)) != W_k(S_m)`.

The verifier checks each step for the listed `m` (the structural argument is
the proof; the instances are checks).

**Corollary B3** (spectrum-statistic blindness) then follows for `m >= 67`
and `k <= 3m`. Its total-variation slack is correct in conclusion
(`1/2 + 2^-v < 1 - 2^-u` for `u >= 3`, `v <= u-1`), though the sentence "each
output law is within `2^-v` ... hence the success probabilities differ by at
most `2^-v`" should say why: both laws are mixtures with the same success
component and failure weight at most `2^-v`, so their TV distance is at most
`2^-v` (the triangle inequality alone would give `2^{1-v}`).

## 9. Theorem C (item 10) -- PASS

At offsets `(0, m, 4m)` the `(C, C, C)` count is exactly 1 for `S_m` (at
`x = 0`) and 0 for `T_m` (`x = 2m` hits `0` instead of `C`, `x = 3m` hits
`4m != C`, `x = 5m` hits `0 != C`), checked for `m = 9, 67, 334`. The statistic
is a fixed-offset count over each read, `O(L)` per read, `O(nL)` total, and
the offset set is asymmetric (`-{0,m,4m} = {0, 2m, 5m}`), consistent with
Lemma A3. This correctly shows that the family is not an obstruction to all
`O(nL)` statistics. The AP triple profiles also agree on the pair for the
tested `t` (verifier [F]).

## 10. Use of Theorem O (item 11) -- PASS with repair R-8

**Repair R-8.** Section 0 says Theorem O "shows the same `L = 402` pair is not
separated by any function of letter counts and ordered pair counts at all
lags", and Section 7 says pure lag statistics are "already blocked by Theorem
O at the same pair". The SUPERLIN note's Theorem O is audited only for
reversal-invariant lag statistics (the packet's audit context; independently,
its own "failed approaches" admits that ordered pair counts can distinguish a
reversal pair). The correct statement here is:

- for **this pair** the ordered pair counts agree literally at every lag
  (proved in the note's Section 3: `pc(d)[(C,C)]` is determined by the common
  `C`-distance multiset `{m, 2m, 3m, 3m, 4m, 5m}`, and the other entries follow
  from the identical letter counts `(L-3, 3)`), so any function of them agrees
  on the pair, independently of Theorem O's scope;
- Theorem O should be cited as covering reversal-invariant lag statistics
  only.

The note's sentence "that statistic class is disjoint from the one of Theorem
A in general" is also wrong: the classes intersect (a transposition-symmetric
function of pair counts is both a lag statistic and reversal-invariant).
Repair: "neither class contains the other". The I-HOM row's status "context:
the note is unaudited" is stale if the SUPERLIN audit exists as the packet
reports; no proof in the note depends on it, which the note states correctly.

## 11. Open pieces and `(P-complete)` (item 12) -- PASS

Definition P in [composition3-promise-506.md](composition3-promise-506.md)
Section 3.2 is used correctly: `(P-complete)` quantifies over the full home
class `H_q`, all `B >= |S|`, all `u >= 3` and all `n >= N_q` with
`N_q <= c_q N*(B,L,2^-u)`, and requires a verified certificate for a rotation
of `S` with probability at least `1 - 2^-u`; Lemma A2 correctly refutes it from
two indistributed classes. The piece decomposition
`H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u
(NP1-home \ VC)` with `VC = (H_V u H_ACAG^bal) u A_dag u H_R1` is an exact
Boolean identity given `H_V, H_ACAG^bal, A_dag, H_R1, SUPERLIN subset H_10`
(verified on all 32 membership patterns, verifier [G]); it is the audited
identity of x10-decoder Section 6.2. The only reading caveat is R-10.

The note's claim "hence in one of the two open pieces" is the exact
implication `in H and not VC and not NP1 => (RES and not R) or
(SUPERLIN and not COVER and not (A or R))`, included in [G].

## 12. Status lines and conclusions (item 13) -- PASS with repairs R-13, R-14

**PASS.** The status line is honest about the epistemic class ("research note,
new results proved here; not independently audited"), and the conclusions are
honest: **Goal C** is claimed only in a restricted statistic-class form, **Goal
A is not achieved** (no new `O(nL)` decoder with a slice certificate), **Goal B
is not achieved** (no subfamily closed exactly), and no general word-RAM lower
bound is claimed. Theorem C explicitly prevents reading the obstruction as a
general lower bound, which is the right caution. The scope is exactly
`eps = 1/20` throughout, and no milestone completion is claimed.

**Repairs.**
- **R-13.** "about three seconds" for the shipped verifier: measured 5.7 s on
  this machine. Say "about six seconds".
- **R-14.** The ledger says "Theorems A, B1, B2, C, Lemmas A2, A3, B0, B1,
  2.1, 2.2 are proved here". After R-5, R-6 and R-7 this is correct, but as
  shipped B2's sharpness is only verified finite for three `m` and B1's
  `|A| = 1` proof in Lemma B1 is invalid. Update the ledger to reflect the
  repaired proofs, or label those two steps "verified finite" as shipped.

## 13. The shipped verifier (item 14) -- PASS with repairs

`python3 docs/research/verify_506_x10_wholeread_decoder.py` runs in 5.7 s and
prints exactly the 88 `[ok]` lines recorded in the note's Section 8 (compared
line by line; no difference). It uses exact integers and `Fraction`s only.

**Repairs.**
- **R-9.** The `e^5 < 402` check is `sum_{k<40} 5^k/k! < 402` with the comment
  "tail positive". A partial sum of a positive series does not upper-bound the
  series: this does not prove `e^5 < 402`. The conclusion is true and can be
  certified by adding a tail bound (the audit verifier does: partial sum plus
  geometric tail `< 402`, and separately `e^7 > 402` from a partial sum).
- **R-11.** As above: `[C]` checks `D_q` and the 9-mer counts only for `S`.
- The verifier constructs the family from `C` positions (`family(m)`), i.e. it
  checks the intended words, not the displayed ones (R-1).

## 14. Independent verifier

[`verify_506_x10_wholeread_decoder_audit.py`](verify_506_x10_wholeread_decoder_audit.py)
(standard library and `fractions.Fraction` only; exact arithmetic; no
randomness; no floating point in any decision; 253 checks, about 15 s). It
re-implements every object independently: the literal and intended words, the
channel, the exact read law over all reads, the window multisets, the
membership tests, the set identity and the budget arithmetic. It asserts the
exact facts (including the corrected counts) and prints a `[gap]` line for
each discrepancy with the note's text. It imports neither the audited
verifier nor any other branch verifier.

Run and recorded output (2026-12-13):

```
python3 docs/research/verify_506_x10_wholeread_decoder_audit.py
[gap] m=1: the note writes 'L = 6m' but the displayed word has length 9 (non-literal A-power notation, as in the SUPERLIN note)
[gap] m=1: the note computes rev S_m's C positions as L-c = [0, 2, 5] and rotates by 3m; the correct positions are L-1-c = [1, 4, 5] and the rotation is 3m-1
[gap] m=2: the note writes 'L = 6m' but the displayed word has length 15 (non-literal A-power notation, as in the SUPERLIN note)
[gap] m=2: the note computes rev S_m's C positions as L-c = [0, 4, 10] and rotates by 3m; the correct positions are L-1-c = [3, 9, 11] and the rotation is 3m-1
[gap] m=67: the note writes 'L = 6m' but the displayed word has length 405 (non-literal A-power notation, as in the SUPERLIN note)
[gap] m=67: the note computes rev S_m's C positions as L-c = [0, 134, 335] and rotates by 3m; the correct positions are L-1-c = [133, 334, 401] and the rotation is 3m-1
[gap] L=6 t=3: the note's Lemma A3 says D = -D iff 3t = 0, but (0,t,2t) = (0,-t,-2t) also when 2t = 0 mod L
[gap] L=8 t=4: the note's Lemma A3 says D = -D iff 3t = 0, but (0,t,2t) = (0,-t,-2t) also when 2t = 0 mod L
[gap] Lemma B1 is true but the note's proof of the |A|=1 case is invalid; a correct argument: mu(a) = n_C - T2(a) with T2(a) = sum_{d<=k-1-a} P_d + sum_{d<=a} P_d, symmetric in a <-> k-1-a
[gap] m=67: the note says A^9 occurs L-9 = 393 times; exact count is L-27 = 375
[gap] m=68: the note says A^9 occurs L-9 = 399 times; exact count is L-27 = 381
[gap] m=71: the note says A^9 occurs L-9 = 417 times; exact count is L-27 = 399
[gap] m=100: the note says A^9 occurs L-9 = 591 times; exact count is L-27 = 573
[gap] m=200: the note says A^9 occurs L-9 = 1191 times; exact count is L-27 = 1173
[gap] m=334: the note says A^9 occurs L-9 = 1995 times; exact count is L-27 = 1977
[gap] the note's verifier [C] checks only the 40-term partial sum e5 < 402 with 'tail positive'; that does not imply e^5 < 402 (a tail bound is needed, supplied here)
OK: 253 independent audit checks passed
```

The `[ok]` lines (253) are deterministic and all pass; the `[gap]` lines are
the findings above.

## 15. Summary of repairs

| Repair | Where | Exact repair |
|---|---|---|
| R-1 | Sections 0, 4.1, 4.2, Theorem B | Define `S_m, T_m` by `C` positions (or write `A^{m-1}` etc.); the literal `A`-powers give length `6m+3`. |
| R-2 | Section 4.1 | `rev S_m` has `C` at `L-1-c`, not `L-c`; the rotation taking it to `T_m` is `3m-1`, not `3m`. |
| R-3 | Lemma A3 remark | `D = -D` iff `3t = 0` **or** `2t = 0 (mod L)`. |
| R-4 | "What Theorem A covers" | Unordered `j`-point profiles are invariant only for `D = -D` up to translation (or after symmetrization); `k`-mer multisets only up to reversal of each `k`-mer. |
| R-5 | Theorem B1 proof (f) | `A^9` occurs `L-27` times, not `L-9`. |
| R-6 | Lemma B1 proof | Replace the false `+-d` step by `mu(a) = n_C - T2(a)`, `T2(a) = sum_{d<=k-1-a} P_d + sum_{d<=a} P_d`. |
| R-7 | Theorem B2 sharpness | Add the structural proof (unique 3-`C` window with pattern `{0,2m,3m}`; `{0,m,3m}` is not a window) or label it verified finite. |
| R-8 | Sections 0, 3, 7 | Cite Theorem O at its corrected scope; attribute the pair-count agreement to the direct proof; "neither class contains the other", not "disjoint". |
| R-9 | Shipped verifier [C] | Add a tail bound for `e^5 < 402`. |
| R-10 | Theorem B1 proof (c) | State that `H_V`'s `R1` uses the multiplicity reading. |
| R-11 | Shipped verifier [C] | Check `T_m` too, or state the symmetry. |
| R-12 | Theorem B1 proof (f) | `A_dag(L)` emptiness for `L > 4^9` is anchor Proposition E, not the definition. |
| R-13 | Section 8 | "about three seconds" -> "about six seconds" (5.7 s). |
| R-14 | Ledger | Update "proved here" for B2 sharpness and Lemma B1 after R-6/R-7, or label as shipped. |

None of R-1 to R-14 changes the note's mathematical conclusions under the
intended reading: Theorem A is correct; the family is in `H_10 \ (VC u
NP1-home)`; the mirror depth is `L/2` and is sharp at `L/2 + 1`; and the pair
is separated by an `O(nL)` asymmetric statistic. The repairs are to displays,
proof steps and labels.

## 16. Ledger

- **Question.** Independent audit of `x10-wholeread-decoder-506.md` and its
  verifier (#506 milestone 2, exactly `eps = 1/20`): each theorem's statement
  and proof, membership for several `m` including `m = 67`, the window
  equality range and first differing `k`, the open-piece and `(P-complete)`
  definitions against the audited imports, the notation of `S_m, T_m`, the
  use of Theorem O in its corrected form, and the honesty of the status lines.
- **Result.** **PASS with repairs R-1 to R-14.** No theorem's mathematical
  content fails. `S_m, T_m` have the same non-literal `A`-power notation as the
  SUPERLIN note (displayed length `6m+3`, `C` at `{0,m+1,4m+2}`); the intended
  words (length `6m`, `C` at `{0,m,4m}` / `{2m,3m,5m}`) are the ones the
  proofs and verifier use. Lemma B1 is true but its proof is invalid in the
  `|A| = 1` case; the sharpness at `k = 3m+1` is only checked for three `m` and
  is proved here for every `m`. Theorem A, Theorem C, Lemma 2.1, Lemma 2.2 and
  the piece identity are correct.
- **Epistemic class.** Independent audit note with exact finite verification.
  The verdicts on proofs are mathematical re-derivation; the finite claims are
  exact computations (253 checks), evidence for the listed instances only.
  No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `h = L`
  slice; the audited definitions of `C_506`, `H_10`, Definition P/V, `N*`,
  and the piece classes; the multiplicity reading of `R1` (R-10).
- **Evidence.** Verdicts and repairs in Sections 2-13; the independent
  verifier in Section 14; the audited note's own verifier reproduced exactly
  (88 checks).
- **Failed approaches.** Searching for a counterexample to Lemma B1 on all
  binary words up to `L = 14` found none (so the lemma was not refuted, only
  its proof); searching for a mismatch of the window multisets in the family
  up to `k = 3m` at `m = 1..12, 30, 67` found none; the literal reading of the
  displayed words fails the mirror relation, which is why R-1 is needed.
- **Recommended next packet.** (i) Apply R-1 to R-14 to the note (a repair
  packet). (ii) The C-position histogram decoder on the family with a full
  `(P-complete)` proof at an explicit constant, as the note recommends; the
  orientation-sensitive asymmetric statistic of Theorem C is the starting
  point. (iii) Extend the mirror-depth family beyond three `C`'s and decide
  whether the depth is always `L/2`.
- **Branch and commit.** Branch `research/506-s50-wholeaudit-20261213`,
  based on `origin/research/506-s50-x10whole-20261213` at `c7d88ec3` (itself
  on `origin/optimal-noisy` at `b566b9dc` with `876f1e6a` and `e0016114`
  merged). This note and
  `verify_506_x10_wholeread_decoder_audit.py` are the only files added. No
  merge into `main`, no GitHub post.
