# Independent audit of the second `B = L` repair note: corrected `U2` census, pair-list proof and `T_sep` repairs, `X10'` map (#506, milestone 2)

Status: **independent audit**, not the author's note. Session 49, 2026-12-12,
branch `research/506-s49-brp2audit-20261212`, based on `origin/optimal-noisy`
at `d930849` (the newest tip, pulled first). Audited: the three files added by
the packet on `origin/research/506-s49-bldrep2-20261212` at `62462a5` --
`full-read-bl-repairs2-506.md`, `verify_506_full_read_bl_repairs2.py` and
`verify_506_full_read_bl_repairs2_census.c` -- read out of the object store;
the audited branch is not on this branch, so it is cited by name and commit
rather than linked. I did not edit the audited branch. Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript or slide change, no merge, no GitHub post. This audit
does not complete milestone 2, does not discharge `X10'` for all `L`, and
claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at `d930849`:
[full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) with
[full-read-bl-decoder-audit-506.md](full-read-bl-decoder-audit-506.md),
[full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md) with
[full-read-bl-decoder-fix-audit-506.md](full-read-bl-decoder-fix-audit-506.md),
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) with
[full-read-bl-pairlist-audit-506.md](full-read-bl-pairlist-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md),
and the scope lock. The source constants quoted by the map were spot-checked
in their notes (`14000` dispatch, `500` alignment, `24000` blocks,
`C = 350`, `C_0 = 7000`, `c_q = 3.5 x 10^10`, `s <= 16L-3` near-periodic).

Companion finite check:
[verify_506_full_read_bl_repairs2_audit.py](verify_506_full_read_bl_repairs2_audit.py)
(standard library only; exact integers and `Fraction`s; no floating point in
any decision; seeded random words are exact enumerations, not Monte Carlo
estimates). Auxiliary exact census, the auditor's own implementation:
[verify_506_full_read_bl_repairs2_audit_census.c](verify_506_full_read_bl_repairs2_audit_census.c)
(FKM necklace generation and all-words enumeration; it imports nothing from
the audited census).

Labels: **proved** (argument written in the source or here as noted),
**imported** (proved in an audited note named), **verified finite** (exact
bounded computation, evidence only), **open**, **conjecture** (labelled,
unproved).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. `U2 = 0` at `L <= 9`, `12, 156, 324, 2460, 8712` at `L = 10..14`, own enumeration with `R1` as source == target; restated coverage claims | **PASS** |
| 2. Count-2 lister matches brute force; corrected per-orbit `<= 2` proof | **PASS** |
| 3. `T_sep = O(M 4^9 L^9)` included; `C0 = 10^13` survives (`160*17 + 1663*27 = 47621 <= 10^5`); `O(nL log L)` withdrawn where stated | **PASS with a minor remark**: the sentence `T_sep >= 4^9 L^9` is not a proved lower bound (it is the worst-case upper-bound term); the withdrawal itself is correct |
| 4. The phase `eps_k F_b(k)` and the convolution reduction with a second run on reversed vectors, all values | **PASS with a minor labelling remark**: the differing letters are `C,G`, not `A,G`, and `X = 2` is `G` under `LET = 'ACGT'`; the mathematics is correct |
| 5. The restated `X10'` `(P-complete)` map at `B = L`, including the `L < 400` `SHORT` rows | **PASS** |
| 6. Verifier and census run and are exact; merge safety | **PASS with a minor remark**: one recorded output message differs by an `(exact)` suffix; merge clean, no merge commits |

Overall: no fatal error. The repairs demanded by the two prior audits are
made correctly; the corrected `U2` values reproduce an independent
enumeration; the remaining remarks are labelling/bookkeeping, not
mathematical defects.

## 1. The `R1` predicate and the corrected `U2` census (item 1)

**Independent enumeration (verified finite).** I wrote my own census program
(`verify_506_full_read_bl_repairs2_audit_census.c`) from the definitions,
with two enumerations of primitive DNA necklaces: FKM/Duval generation with a
minimal-period filter, and all `4^L` words with a period filter (rotation-
invariant counts divided by `L`). It classifies each class by the true `R1`
(at most one non-loop out-edge per de Bruijn vertex, counted with
multiplicity, loop iff the 8-mer source equals the 8-mer target) and by the
shipped first-symbol predicate (`a == v[0]`). Both enumerations agree at
every `L <= 14`, and the run is:

```
L:       2  3  4  5  6  7  8  9     10    11    12     13     14
U2:      0  0  0  0  0  0  0  0     12   156   324   2460   8712
shipped U2 (L>=12):                 --    --   132    192   1980
```

So `U2 = 0` at `L <= 9` and `U2 = 12, 156, 324, 2460, 8712` at `L = 10..14`
(not `0,0,132,192,1980`), and the exact remainder first becomes nonempty at
`L = 10`. The shipped `R1` column is `1397536, 5161764, 19169130` at
`L = 12,13,14`, and the shipped predicate accepts every primitive class at
`L <= 11` (its `R1` column equals the total there); both match the note.
My independent Python FKM enumeration reproduces every recorded column for
`L <= 10`.

**Closed forms and partition (proved arithmetic).** The `total`,
`singleton`, `no singleton` and `exactly one` columns equal
`(1/L) sum_{d|L} mu(d) 4^{L/d}`,
`(h_4(L) - 4^L + sum mu(d) 4^{L/d})/L`, `(4^L - h_4(L))/L` and
`4 h_3(L-1)`, where `h_q(t)` counts words with no letter exactly once. The
partition `total = R1 + (not R1, singleton) + U2` holds -- but it holds for
*any* predicate, so it is not evidence that `R1` is the right one; only the
independent enumeration is.

**Instances (exact).** `AAACAACAAC` at `L = 10` is primitive, has no
singleton, is not `R1` (vertex `AACAACAA` has two non-loop exits) and is
accepted by the shipped predicate. The `L = 30` reflection mate is primitive,
has no singleton and is not `R1`, hence lies in `U2` at `L < 100`. An
explicit `L = 100` word (recorded in the verifier) is primitive, satisfies
`R1`, and satisfies `(H)` with `max_d W_d = 1.114663 <= 10`: the
`H_V`-slice parenthetical of the shared-verify audit ("`R1` forces `h > L`")
is indeed false, and at `L = 10` `104742` of `104754` primitive classes are
`R1`.

**Restated coverage claims (checked against the sources).** The `U2` formula
is exactly the decoder repair note §3.1 formula; at `L <= 14` the classes
`(H)`, `H_ACAG^bal` and `NP1-home` are vacuous, so `U2 = {not R1, no
singleton}` there. The statements "`U2` is nonempty" (now from `L = 10`),
"`U2` is empty for `L <= 11`" (false), "`132, 192, 1980`" (superseded) and
"first nonempty at `L = 12`" (superseded) are correctly restated. No value at
`L = 15..29` is computed, and no all-`L` emptiness or nonemptiness statement
is proved; the large-`L` nonemptiness is by the explicit families. These
values were already recorded in the prior fix audit §2.3, so this note is a
confirmation rather than a discovery, but the independent run agrees.

## 2. Count-2 lister and the corrected per-orbit proof (item 2)

**Lister against brute force (verified finite).** I implemented the lister of
Theorem 3.1 independently: fix the candidate `A' = A`, choose the particular
solution with `P_X = A` and the cyclic recursion
`P_b(x + Delta) = R_b(x) - P_b(x)`, form the admissible kernel coefficient set
per orbit as the intersection of `{(-1)^j (e_a - P(x_j))}` (with `a = X` forced
at an `X` position), enumerate the product, keep 0/1 unit-vector words and
then those with the exact pair signature. For every count-2 word at
`L = 4..7` (`180, 720, 3060, 12852` words) it equals the brute-force pair
class; the per-orbit admissible set has size at most `2`; `|class| <= 2^g`
with `g = gcd(Delta,L)`; and it is a singleton when `L/g` is odd. The
witnesses at `L = 12, 16, 18` give pair classes `3, 4, 6`. On `80` seeded
random count-2 words up to `L = 48`: max per-orbit `2`, every odd-cofactor case
a singleton, and every fully enumerated `g <= 6` case at most `2^g`.

**The corrected proof (proved).** I re-derived it. In an orbit containing an
`X` position, `P_X = A` gives `1 + (-1)^j c_X = 1`, so `c_X = 0`, and each
`c_b`, `b != X`, is pinned: at most one admissible value. In an orbit with no
`X` position and `n = L/g` even, for admissible `c, c', c''` the word
conditions at consecutive positions `j, j+1` give
`(-1)^j(c - c') = e_{a_j} - e_{a'_j}` and the negation at `j+1`, hence
`e_{a_{j+1}} - e_{a'_{j+1}} = e_{a'_j} - e_{a_j}`. Matching supports gives
`a_{j+1} = a'_j`, `a'_{j+1} = a_j` when `a_j != a'_j`, and `c = c'` otherwise.
If three admissible values were pairwise distinct, the same matching for
`(c,c')` and `(c,c'')` would give `a_{j+1} = a'_j = a''_j`, a contradiction.
The sign bookkeeping is correct (the audited note's original had the signs
mixed up). The product over the `g` orbits gives `|pair class| <= 2^g`; the
lister is the Theorem 3.1 lister with the candidate `A' = A`, and its full
pair-signature check is exact (the parallelism condition is implied).

## 3. `T_sep`, `C0` and the `O(nL log L)` withdrawal (item 3)

**`T_sep` is included (proved).** `T_sep <= M sum_{r=3}^9 4^r L^r` and
`sum_{r=3}^9 (4L)^r <= (4/3)(4L)^9` for `L >= 1`, so
`T_sep = O(M 4^9 L^9)` appears in the restated Theorem 5.2 and Corollary 5.4
and in the map's pair-list rows. The audited note's Theorem 5.1 already had
it; the repair is that Theorem 5.2 and Corollary 5.4 no longer claim
`O(nL log L)` for cases with a separator search.

**The `C0` arithmetic (proved arithmetic).**
`C(9) = 4(162 alpha^18 + (2/3) alpha^9) = 1662.0446...`, `alpha = 59/56`, so
`1662 < C(9) < 1663`. With `M <= L^5`, `Q_L <= 9*4^9 L^8` and
`2N_all = 2 C(M,2) Q_L <= 9*4^9 L^18 < 2^22 L^18`, hence
`log2(2N_all) < 22 + 18 log2 L`. Since `log2 L <= (100/69) ln L`,
`u = t + 44` and `t >= 3`:

```
160*17 + 1663*27 = 47621 <= 10^5 = 10^13 * 10^-8,
```

so `C0 = 10^13` still suffices with `T_sep`. For Corollary 5.4 (`M <= 2`),
`2N_all = 2Q_L <= 18*4^9 L^8 < 2^23 L^8` and
`160*17 + 1663*25 = 44295 <= 10^5`. The old displayed check
`29328 <= 3*10^4` is true but charges only `log2(2M)`; it is superseded, not
wrong arithmetic.

**Withdrawal (correct).** Cases (a), (b) have `M = 1`, no separator test, so
`O(nL log L)` stands. Cases (c), (d) and Corollary 5.4 have `M` possibly
`>= 2`, and the proved bound contains the `L^9` separator term; at the sharp
scale `nL log L = O(L^2 (ln L)^2)`, which does not dominate it. The note
withdraws those claims and keeps `O(nL log L + T_sep)`-type bounds. This is
right, including for case (c) with `g = O(1)`: `M = O(1)` does not make the
separator search `O(nL log L)`.

**Minor remark.** The sentence `T_sep >= 4^9 L^9 for any M >= 1` is not a
proved lower bound. `T_sep` is the cost of the separator search; with `M = 1`
there is no search, and a separator of order `r = 3` costs only `O(L^3)`. The
verifier's comparison `4^9 L^9` against `nL log2 L` checks the worst-case
bound, not the actual cost. The withdrawal conclusion is unaffected (even
`O(L^3)` exceeds `nL log L` at the sharp scale). A second minor point: the
`K = 17` display uses `(16 - 100/69)`, while the consequence needs
`(17 - 100/69)`; the displayed premise is stronger, so the implication is
valid, but the display is not tight.

## 4. The phase and the convolution reduction (item 4)

**Phase (proved, verified finite).** For the `L = 30` reflection mates
`C` at `{0,9,19}` and `{0,9,20}`: their pair data are equal and they are
distinct rotation classes. With `A, A'` the `C`-indicators,
`A' * conj(A') = A * conj(A)`, i.e. `|hat A'| = |hat F_X|`, so every phase
`eps_k = hat A'(k)/hat F_X(k)` has modulus one. For every letter `b`,
`A'_b * F_X = A' * F_b` in `Z[x]/(x^L-1)` holds exactly -- this is
`hat A'_b = eps_k hat F_b` -- while the uncorrected display
`hat A'_b = hat F_b` fails at `b = C, G`. The pair-data conclusion is
unchanged.

**Minor labelling remark.** The note and the verifier's message say the
uncorrected display fails for `b = A, G`; with `LET = 'ACGT'` the two
differing indices are `1, 2`, i.e. `C, G`, and the code's comment `X = 2  # C`
should read `G`. The check itself is a valid statement for the letter of
index `2` (the identity holds for any `X` with nonzero transform), so this is
cosmetic.

**Convolution (proved, verified finite).** With `S = s(u) s(reverse(v))` of
length `2N`, `Q_d(A,G) = (u*v)(2N-1-d)` for `d in [N,2N-1]`, so the forward
run gives `z in [0,N-1]`. The second run on `(reverse(u), reverse(v))` gives
`(u*v)(2N-2-w)`; with `w = 2N-1-d` this is `(u*v)(d-1)`, covering
`z in [N-1,2N-2]`. The two runs cover every `z in [0,2N-2]`, and I checked
all values for `20` seeded random pairs of lengths `N = 3..7`. The symmetry
step is false: `u = v = [1,0]` gives `(u*v)(0) = 1 != 0 = (u*v)(2)`.

## 5. The `X10'` `(P-complete)` map at `B = L` (item 5)

**The interface (source fact).** The quote matches Definition P of
`composition3-promise-506.md` §3.2: `H_10 = {S in C_506 : |S| = L}`; at
`B = L` the condition `B >= |S|` forces `|S| = L`; `(P-complete)` asks one
branch `out_10` for a `VERIFY_u`-accepted certificate for a rotation of `S`
with probability `>= 1 - 2^-u`, `N_10 <= c_10 N*(L,L,2^-u)`, `O(nL)` work;
`(P-sound)` is the separate all-truths-`<= B` clause.

**The `L < 400` `SHORT` row (imported audited).** `short-read-shared-verify-506.md`,
audited PASS with local repairs: tag `10` extends the ten-tag `VERIFY_u` to
an eleven-tag one (permitted by Definition V, which fixes one predicate for
each `u`); `check_SHORT` runs in `O(nL)` with the absolute constant `2^1016`
because `L < 400` caps `4^L`; `(P-sound)` holds with `C_0 = 2^4096` (the
audit's repair: the line `n >= 2^4096 c_B L^3 u` is false at `B = L`, but the
separate `10^-8` bound gives `s >= A`); `(P-complete)` holds on
`H(L) = R0 u R1 u R2 u R3` with `c_q = 2^4140`. At `B = L`, `h = L` and
`K4 > L` (since `K = ceil(L sqrt(V^L)) > L` and `K4 >= 64K`), so `R4` is
empty and `R0-R3` is *every* truth. Hence the row covers all truths for
`L < 400`, and `X10'` is discharged at `B = L` for `L < 400`; this is the
audit's conclusion, at its caveats (`u`-uniformity only for `O(log n)`-bit
`u`; one block-C envelope label).

**The other rows (checked against the sources).**
`H_V union H_ACAG^bal` is `shared-verify-composition-506.md` Corollary 4.5
(audited): `C_BL = 3 x 10^14 >= 125*2.4 x 10^12`, `>= 125*2 x 10^12` and
`>= 4 G_=/c_= = 4 x 10^13`, `O(nL)`, one fixed `VERIFY_u`. It is a proper
subclass of `H_10` (e.g. the `L = 10` `U2` word is outside both `H_V` and
`H_ACAG^bal`). The `h`-correct rows (spectrum `L <= 9`, `R1` Euler, `(H)`
alignment with the work guard, `H_ACAG^bal`, `NP1-home`, unique letter,
pair-list (a)-(d)) are marked as supplying no verified certificate, matching
the sources' statuses; Theorem C is conditional on `(H-List)`. The
`NP1-home` constants `C = 350`, `C_0 = 7000`, `c_q = 3.5 x 10^10` and the
range `s <= 16L-3` are the near-periodic-final values; `24000` is the blocks
constant; `500` the alignment constant; `14000` the dispatch constant. The
`H_V` parenthetical correction is §1 above; it changes no constant. The open
row is correctly restricted to `L >= 400` outside the listed subclasses, and
`(P-sound)` outside the `G*` clause remains open.

## 6. Verifier, census and merge safety (item 6)

**Audited Python verifier (ran, exact).** `python3 verify_506_full_read_bl_repairs2.py`
at `62462a5` exits `0` in about `20 s` here. Its output has `43` lines and is
identical to the recorded §4 block except one message: the recorded line
`160*17 + 1663*27 = 47621 <= 10^5, and 10^5 = 10^13 * 10^-8, so C0 = 10^13
suffices with T_sep (exact)` is printed without the final `(exact)`. So the
recorded output is not byte-exact; the check itself passes. The arithmetic
is exact: `Fraction`/integers throughout, floats appear only inside message
formatting (`float(C9)`, two scale messages), no `math.log`, and the random
words are seeded.

**Audited C census (ran, exact).** Compiled clean with `-Wall -Wextra`.
`./census fkm 14` and `./census exhaustive 14` both print
`14 19172790 19158654 6058428 13114362 5740188 5424 8712`, matching the
§1.3 row (the exhaustive mode takes a few minutes). Both modes agree with my
own census at every `L <= 14`.

**Merge safety (clean).** At `origin/optimal-noisy = d930849`: the merge base
with `62462a5` is `e9922c3`; `git merge-tree --write-tree origin/optimal-noisy
62462a5` exits `0` (tree `50279f6...`); `git rev-list --merges
origin/optimal-noisy..62462a5` is empty -- the range is exactly
`5875f18, 62462a5`, two signed commits adding files under `docs/research/`.
The audited branch was not modified.

## 7. Limitations

- The census is a finite computation to `L = 14`; it proves no all-`L`
  statement, and `U2` at `L = 15..29` is not computed.
- The count-2 lister is checked exhaustively only `L = 4..7` (and randomly to
  `L = 48`); the general lister of Theorem 3.1 is not independently
  implemented here.
- The imported branch statements (`SHORT`, `V`/ACAG, near-periodic,
  alignment, blocks, dispatch, `X5`) are used at their audited scopes; this
  audit re-reads them but does not re-prove their statistical theorems.
- `(H-List)` remains a labelled conjecture, `O(nL)` for every primitive truth
  and full `(P-sound)` remain open, and no lower bound is claimed.
- No Lean, no manuscript change, no milestone completion. Exactly
  `eps = 1/20`.

## Ledger

- **Question.** Do the second-round repairs to the `B = L` decoder and
  pair-list notes go through: the `R1` census with `U2` recomputed and its
  status restated; the count-2 lister and the corrected per-orbit proof; the
  inclusion of `T_sep` with `C0 = 10^13` and the withdrawal of the
  `O(nL log L)` claims; the phase `eps_k F_b(k)` and the convolution second
  run; the restated `X10'` map at `B = L` including the `L < 400` `SHORT`
  rows; and do the verifier and census run exactly and merge cleanly?
- **Result.** Yes, with minor labelling/bookkeeping remarks. My own two
  primitive-necklace enumerations (FKM and all-words) agree at every
  `L <= 14` with `R1` as source == target: `U2 = 0` at `L <= 9` and
  `12, 156, 324, 2460, 8712` at `L = 10..14`, so `U2` is nonempty from
  `L = 10`; the shipped `132, 192, 1980` are the first-symbol predicate's.
  The corrected count-2 lister matches brute force for every count-2 word
  `L = 4..7`, with at most two admissible values per orbit (the corrected
  proof is valid), `|pair class| <= 2^g`, odd-cofactor singletons, the
  witnesses `3, 4, 6`, and random checks to `L = 48`. `T_sep = O(M 4^9 L^9)`
  is included, `160*17 + 1663*27 = 47621 <= 10^5` keeps `C0 = 10^13`, and
  the `O(nL log L)` claims are withdrawn exactly for the cases with a
  separator search; the sentence `T_sep >= 4^9 L^9` is not a proved lower
  bound. The `L = 30` mates satisfy `A'_b * F_X = A' * F_b` for every `b`
  with a unit phase, and the uncorrected display fails at `b = C, G` (the
  note says `A, G`); the convolution is fully recovered by the second run on
  reversed vectors (all values for 20 seeded pairs), and the symmetry step
  is false. The `X10'` map is supported by its sources: at `B = L` the
  `SHORT` row covers every truth for `L < 400` (because `K4 > L`), the
  `H_V union H_ACAG^bal` row is Corollary 4.5 at `C_BL = 3 x 10^14`, the
  `H_V` slice correction is right (an explicit primitive `L = 100` word is
  `R1` and `(H)`), and no row overclaims. The audited verifier runs in about
  20 s with exact arithmetic and the audited census reproduces its table in
  both modes; the one recorded-output difference is a message suffix. The
  branch merges cleanly into the current `optimal-noisy` tip (`d930849`) and
  has no merge commits.
- **Epistemic class.** Independent audit of an analytical research note.
  Proofs here: the per-orbit argument, the phase identity re-derivation, the
  convolution second-run coverage, the constant bookkeeping, and the `H_V`
  slice counterexample. Verified finite: the auditor census `L <= 14` (two
  enumerations), the count-2 census `L = 4..7`, random count-2 to `L = 48`,
  the witnesses, the phase instance, the convolution instances. Imported
  audited: the coverage map, the branch statements, `X5` bounds.
  Conjecture/imported conjecture: `(H-List)` and its polynomial pair-class
  bound. No Lean, no kernel-checked result, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; the `B = L` slice with the slice
  promise; primitive circular singleton own-length spectrum fibre truths;
  `n` iid uniform-start oriented single-strand reads; imported audited
  statements at their audited scope; the audited branch read from the object
  store without editing it.
- **Evidence.** §§1-6; `verify_506_full_read_bl_repairs2_audit.py` and
  `verify_506_full_read_bl_repairs2_audit_census.c`; the audited verifier and
  census runs at `62462a5`; the `git merge-tree` and merge-commit checks.
- **Failed approaches.** Trusting the partition identity to validate the
  census (it holds for any predicate). Reading the shipped `a == v[0]`
  helper as `R1`. Reading `T_sep`'s worst-case upper bound as a lower bound.
  Labelling the phase letters by the note's messages rather than by
  `LET = 'ACGT'`. Reading `R4` as nonempty at `B = L` (`K4 > L`). Treating
  `H_V` at `B = L` as the `L <= 9` part only. Expecting the recorded verifier
  output to be byte-identical (one suffix differs).
- **Recommended next packet.** (i) Correct the three cosmetic items (the
  recorded output suffix; `b = A, G` -> `b = C, G` and `X = 2` -> `G`; the
  `K = 17` display to `17 - 100/69`) and the `T_sep` lower-bound phrasing.
  (ii) Enumerate `U2` at `L = 15..29` with the true `R1`. (iii) Attack
  `(H-List)` in the equilateral count-3 and count-2 even large-`g` gaps.
  (iv) `X10'` `(P-complete)` for `L >= 400`.
- **Branch and commit.** `research/506-s49-brp2audit-20261212`, based on
  `origin/optimal-noisy` at `d930849`; this note, the audit verifier and the
  audit census program are committed on it (signed) and pushed to origin.
  Not merged. The audited branch at `62462a5` was not modified.
