# Independent re-audit of the audited orient packet (#506 milestone 2, exactly `eps = 1/20`, slice `B = L`): repaired `Lambda`, Lemma 2.3 and downstream, R-O3, R-O7 and the small repairs

Status: **independent re-audit note.** Session 50, 2026-12-15, branch
`research/506-s50-x10orientreaudit-20261215`, based on
`origin/research/506-s50-x10orientaudit-20261215` at `b8fb49be` (merge
`origin/optimal-noisy` at `bc56a343` into it first; merge commit `b2d63ef6`).
The objects re-audited are [`x10-orient-506.md`](x10-orient-506.md) and
[`verify_506_x10_orient.py`](verify_506_x10_orient.py) after the audit repairs
`62bb3d63`, together with the audit note
[`x10-orient-audit-506.md`](x10-orient-audit-506.md) and its verifier
[`verify_506_x10_orient_audit.py`](verify_506_x10_orient_audit.py) at
`b8fb49be`. I wrote none of them; no claim of the audit is trusted here
without a check. Exactly `eps = 1/20` symmetric substitution; no other noise
rate is considered. No Lean, no manuscript change, no milestone completion,
no general lower bound, no GitHub post.

Companion finite verifier:
[`verify_506_x10_orient_reaudit.py`](verify_506_x10_orient_reaudit.py)
(written from scratch for this re-audit; standard library and
`fractions.Fraction` only in every decision; no floating point). It touches
branch code only as the *object under test*: `derived_lags` is extracted
verbatim from `verify_506_x10_orient.py` with `ast`, and the witness literals
`W`/`W2` are extracted with `ast` from `verify_506_x10_big_e16.py`; the note's
formula and every property are implemented independently. Recorded output is
in Section 9.

Labels: **source fact** (definition or goal), **proved here** (argument in
this note), **verified finite** (exact bounded computation; evidence only),
**imported audited** (statement of another note at its audited scope),
**repair** (a defect fixed on this branch), **remark** (no defect).

## 0. Summary verdicts

| Item (packet order) | Verdict |
|---|---|
| (1) repaired `Lambda` definition = what `verify_506_x10_orient.py` computes on `W435`, `W441`, `W33`, `S_U` and random `SING` words | **PASS** (Section 2) |
| (2) re-prove repaired Lemma 2.3 and everything downstream (`Theorem COMP`, `Theorem REV`, `|Lambda| <= 37`, the 1184 union count, `O(nL)`), and `Lambda` candidate-only | **PASS** (Section 3) |
| (3) R-O3 stated honestly everywhere; locate the imported `(P-sound)` `C_0`; is `C_0 <= 2 x 10^10` shown anywhere? | **PASS with repair** (the note is qualified; the gap map O5 sentence was not; `C_0` is nowhere displayed, so no) (Section 4) |
| (4) R-O7 and the scope table | **PASS** (with a scope clarification) (Section 5) |
| (5) spot-check R-O2, R-O4, R-O5, R-O9 wording | **PASS** (Section 6) |
| additional: R-O8's example `q_{ACG} != q_{CGA}` | **FAIL as written**, repaired to `q_{ACG} != q_{AGC}` (Section 7) |

**Overall: PASS with repairs.** No theorem of the note is refuted. The
repaired `Lambda` is the verifier's set, Lemma 2.3 is true for it on `SING`
and the downstream uses re-derive. The audit's R-O3 qualification is correct
and necessary; it was missing from one gap-map sentence (repaired). The only
false statement found is the R-O8 counterexample, which is a wording defect,
not a theorem defect (the general read-law statement is true).

## 1. What was read and how it was checked

Read in full: [`x10-orient-506.md`](x10-orient-506.md) and
[`x10-orient-audit-506.md`](x10-orient-audit-506.md), the companion verifiers
[`verify_506_x10_orient.py`](verify_506_x10_orient.py) and
[`verify_506_x10_orient_audit.py`](verify_506_x10_orient_audit.py), and the
merged [`m2-gap-map-506.md`](m2-gap-map-506.md) O4/O5 entries. Read for the
imports and scopes: [`joint-input-linear-goal-506.md`](joint-input-linear-goal-506.md)
(scope lock), [`x10-anchor-506.md`](x10-anchor-506.md) Theorem A/A' with
[`x10-anchor-audit-506.md`](x10-anchor-audit-506.md),
[`x10-big-e16-506.md`](x10-big-e16-506.md) with
[`x10-big-e16-audit-506.md`](x10-big-e16-audit-506.md), and the
`C_0` occurrences of the merged notes (Section 4).

Method: every mathematical statement of the repair set R-O1--R-O9 was
re-derived by hand; every claim that admits a finite check was recomputed by
the independent verifier. The branch's own verifiers were run only to confirm
that their recorded terminal lines still reproduce
(`all checks passed (58 recorded checks)` and `all checks passed (88 recorded
checks)`); no decision here cites them.

## 2. Item (1): the repaired `Lambda` definition against the verifier: PASS

**The definition as now written** ([`x10-orient-506.md`](x10-orient-506.md)
Section 0, post-R-O1): for a candidate word `g` of length `L`, with
`SingPos(g)` the positions `x` with `m_{g_x}(g) = 1`,

```
Lambda(g) = {1}
  u { (y-x) mod L : x, y in SingPos(g), x != y }
  u { d(x,b), -e(x,b) : x in SingPos(g), b present in g, b != g_x },
```

where `d(x,b)` is the least `d >= 1` with `g_{x+d} = b` and `e(x,b)` the least
`e >= 1` with `g_{x-e} = b`, cyclically.

**What the verifier computes** (`derived_lags` of
[`verify_506_x10_orient.py`](verify_506_x10_orient.py)): `{1}`; every
`(y-x) mod L` for ordered distinct singleton positions; for every singleton
position `x` and every present letter `b != w[x]`, the forward scan distance
`d` and `(-d) mod L` for the backward scan distance; then `discard(0)`.

These are the same set term by term. The `discard(0)` is a no-op for
`L >= 2`: singleton positions are distinct mod `L`, `d >= 1`, and
`-e mod L = L-e` with `1 <= e <= L-1` because `b != g_x` is present
elsewhere. The note's sentence "(at most four such positions, one per
letter)" is correct: a position is in `SingPos` only when its letter has
multiplicity one, and there is at most one such position per letter.

**Independently checked values** (my implementation of the note formula vs
the extracted branch function; exact equality of sorted lists):

| Word | `Lambda` (both agree) | Note record |
|---|---|---|
| `W435` | `[1, 6, 9, 429, 432, 434]` | Section 8 `[E]`: same |
| `W441` | `[1, 6, 9, 435, 438, 440]` | Section 8 `[E]`: same |
| `W33` | `[1, 16, 17, 32]` | not recorded |
| `S_U` | `[1, 100, 200, 300, 1700, 1800, 1900, 1999]` | not recorded |

**Exhaustive and random agreement** (block [A]): all `21840` DNA words of
length `2..7`; all `6561` ternary words of length `8`; `300` random DNA words
of length below `15`; `120` random `SING` words of length below `90` (one
letter forced unique); and random `SING` words at `L = 100, 399, 400, 435,
441, 1000`. No mismatch. The pre-repair formula on `W435` gives
`[1, 6, 9, 426, 429, 434]`, reproducing the R-O1 defect: the repair changes
the set, and the repaired set is the one the verifier computes.

**Verdict: PASS.**

## 3. Item (2): Lemma 2.3 re-proved and the downstream uses: PASS

### 3.1 Lemma 2.3 (reversal transpose and lag-set negation)

**Statement.** Let `rev(w)_i = w_{-i mod L}`. For every word `S` and all
`p, a, c`,

```
N_p(rev S)(a,c) = N_p(S)(c,a),
mu_p(rev S)(a,c) = (1/L)[alpha^2 L + alpha beta(m_a+m_c) + beta^2 N_p(S)(c,a)].
```

If `S in SING`, then `Lambda(rev S) = {L-p mod L : p in Lambda(S)}` and
`Gamma(rev S) = Gamma(S)`.

**Proof (the transpose identity).** `N_p(rev S)(a,c) = #{x : rev S_x = a,
rev S_{x+p} = c} = #{x : S_{-x} = a, S_{-x-p} = c}`; substituting
`y = -x-p` gives `#{y : S_y = c, S_{y+p} = a} = N_p(S)(c,a)`. The `mu`
identity follows by substituting this into the mean formula.

**Proof (the lag-set negation).** Let `x` be a singleton position of `S`
(the letter `S_x` occurs once). Then `-x` is a singleton position of
`rev S`, and for `b` present, `b != S_x`:

* `d_{rev S}(-x,b) = min{d >= 1 : (rev S)_{-x+d} = b} = min{d : S_{x-d} = b}
  = e_S(x,b)`;
* `e_{rev S}(-x,b) = min{e >= 1 : (rev S)_{-x-e} = b} = min{e : S_{x+e} = b}
  = d_S(x,b)`.

So the contribution `{d, -e}` at `x` becomes `{e, -d} = -{d, -e}` at `-x`.
Ordered singleton-singleton differences become `(-y)-(-x) = -(y-x)`. The
base element: `x` being singleton, the letters at `x-1` and `x+1` differ from
`S_x`, so `e_S(x, S_{x-1}) = 1` and `L-1 in Lambda(S)` (similarly in
`rev S`). Hence `-Lambda(S) subset Lambda(rev S)` including the base element,
and applying the same argument to `rev S` (whose reversal is a rotation of
`S`) gives the reverse inclusion. `Lambda` is rotation invariant (Section 2),
so the identity is class-level.

**Proof (`Gamma`).** Under `SING`,
`Gamma(rev S) = max_{p in Lambda(rev S)} max_{a,c} |N_p(rev S)(a,c) -
N_p(rev S)(c,a)| = max_{q in Lambda(S)} max_{a,c} |N_q(S)(c,a) -
N_q(S)(a,c)| = Gamma(S)`, using `Lambda(rev S) = -Lambda(S)` and
`N_{L-q}(S)(a,c) = N_q(S)(c,a)`.

**Without `SING` the negation fails** as the note records: `AAA` has
`Lambda = {1}` and `-Lambda = {2}`. My checker also exhaustively confirms it
is the exceptional behaviour: for all `17808 SING` DNA words of length
`2..7`, `Lambda(rev) = -Lambda` and `Gamma(rev) = Gamma`; for all DNA words
of length `2..5`, all `p, a, c`, `N_p(rev S)(a,c) = N_p(S)(c,a)` (block
[B], [C]).

### 3.2 `|Lambda| <= 37`

At most four singleton positions (one per letter) and at most four present
letters give `1` (base) `+ 4*3` (ordered singleton pairs)
`+ 4*(4-1)*2` (nearest occurrence in each direction) `= 37`. The exhaustive
scan of all DNA words `L = 2..7` sees maximum `6`; the formal bound is the
count, not the observed maximum.

### 3.3 `Lambda` is candidate-only

`Lambda(g)`, `m_b(g)`, `N_p(g)` and `mu_p(g)` are functions of the candidate
`g`; step 2 uses only the read letter counts and step 4 loops over
`Lambda(g)`. No truth `S` enters the verifier. Confirmed in the definition and
in the verifier's `derived_lags(w)` signature (one argument).

### 3.4 Union count 1184 and Lemma 4.1

For a fixed lag `p`, `F_p(a,c)` is a function of the `nL` channel coordinates
after conditioning on the `n` read rotations, and changing one coordinate
changes at most the two pair indicators starting at `i-p` and `i`: bounded
difference `2/(nL)`, `sum c_i^2 = 4/(nL)`. McDiarmid at `t = tau_L` gives
`2 exp(-tau_L^2 n L / 2)`. The union over at most `37` lags and `16` letter
pairs is `2 * 37 * 16 = 1184` times that. The lag set is data-dependent, but
the bound is uniform over every set of at most `37` lags, so conditioning on
the candidate `g` (a function of the reads) gives the same bound; this is
exactly the R-O4 wording now in the note. The budget at
`n = 200L(u+2)`: `tau_L^2 n L / 2 = (196/675)^2 * 100 (u+2)`, and
`(196/675)^2 * 100 > 7/10` while `(196/675)^2 * 100 * 2 - 8 > 0`, so
`E(u) >= (7/10)(u+2) + 8` for every `u >= 3` (not only `u = 3..59`); with
`ln 2 <= 7/10` and `ln 1184 < 8` this gives `1184 exp(-E) <= 2^-(u+2)`
(block [E] proves the rational bounds `e > 27/10`, `e < 14/5`, `e^7 > 1024`,
`(27/10)^8 > 1184`).

### 3.5 Theorem COMP

For `S in H_SING16` and `g = [S]` returned by `ANCHOR` at `u' = u+2`:
`Lambda(g) = Lambda(S)` and `mu_p(g) = mu_p(S)` by rotation invariance. On the
counts event, steps 2 and 3 pass (`m_b(S) = 1` for the singleton `b` and
`mhat(g) = mhat(S)`); on the pairs event, step 4 passes. Failures:
`2^-(u+2)` (`ANCHOR`) `+ 2^-(u+2)` (counts) `+ 2^-(u+2)` (pairs)
`= (3/4) 2^-u < 2^-u`. The read count covers `ANCHOR`'s
`N_q = 4L(u+4) <= 200L(u+2)` for `u >= 3`, and
`200L(u+2) <= 2 x 10^10 N*` follows from `(I-YARD)` and `ln L > 2` for
`L >= 400` (block [E]); `B >= L` uniformity is `X5(1)` monotonicity. No use of
`Lambda` beyond `|Lambda| <= 37` and rotation invariance. Correct.

### 3.6 Theorem REV

For `S in SING` with `Gamma(S) >= 1`, let `p0` witness it. Then
`p = L - p0 in Lambda(rev S) = Lambda(g)` for `g = [rev S]`, and the
asymmetry at `p` equals that at `p0` by
`N_{L-p0}(S)(a,c) = N_{p0}(S)(c,a)`. Hence
`|mu_p(g) - mu_p(S)| >= beta^2/L = (196/225)/L = 3 tau_L`. On the pairs event
around the truth centre, `|F_p - mu_p(g)| >= 3 tau_L - tau_L = 2 tau_L >
tau_L`, so step 4 rejects. For `S notin SING`, `rev S notin SING` and step 2
rejects. Both cases fail with probability at most `2^-(u+2)`. Correct (the
parenthetical "(step 4)" in the theorem statement applies to the `SING` case;
the non-`SING` case is step 2, as the proof says).

### 3.7 Worst-case `O(nL)`

Step 1 `O(L)`; steps 2--3 one `O(nL)` pass; step 4 at most `37` passes
`O(nL)`; `Lambda(g)` and all `N_p(g)` from `g` in `O(L)` (at most four
singleton positions, each a cyclic scan over at most `L`); the imported
`ANCHOR` is `O(nL)`. Total `O(nL)` word-RAM for `n >= 1`, length-blind.
Correct.

**Verdict: PASS** for all of Section 3.

## 4. Item (3): R-O3 honesty and the constant `C_0`: PASS with repair

**What R-O3 repaired.** Definition P has a `(P-sound)` clause. The wrapper's
`(P-sound)` on `H^(16)` truths is inherited from `ANCHOR` Theorem A'
([`x10-anchor-506.md`](x10-anchor-506.md)) at read scale `C_0 N*` with an
absolute but undisplayed `C_0`. The note's displayed comparison
`200L(u+2) <= 2 x 10^10 N*` is against the *lower* yardstick, so it shows the
`(P-complete)` constant, not that the branch's `n` reaches the soundness
scale. Unless `C_0 <= 2 x 10^10` is displayed, the `(P-sound)` statement at
`n = 200L(u+2)` is method-level.

**Where `C_0` is.** Only in [`x10-anchor-506.md`](x10-anchor-506.md) Theorem
A' proof: "`n >= C_0 N*(L,L,2^-u)` with an absolute `C_0`". Its audit
[`x10-anchor-audit-506.md`](x10-anchor-audit-506.md) Section 3 records: "the
absolute constant `C_0` is never displayed, but the failure exponents are
linear in `n` and `N* >= 10^-8 L(u+ln L)`, so some absolute `C_0` exists for
`C_506` at `B = L`." There is no numeric value for `ANCHOR`'s `C_0`.

Other merged notes display `C_0` values for *other* branches -- e.g.
`2 x 10^12` ([`alignment-promise-check-506.md`](alignment-promise-check-506.md)),
`3 x 10^13` ([`full-read-bl-anchor-506.md`](full-read-bl-anchor-506.md)),
`5 max(3 x 10^13, C_0^g)`
([`full-read-bl-anchor-soundness-506.md`](full-read-bl-anchor-soundness-506.md)),
`2^60`/`2^65` ([`full-read-bl-guard-close-506.md`](full-read-bl-guard-close-506.md)).
They are different constants for different verifiers and do not bound
`ANCHOR`'s `C_0`.

**Is `C_0 <= 2 x 10^10` shown anywhere?** No. The only ANCHOR constant is
undisplayed, and the displayed constants elsewhere are for other branches.
So the R-O3 qualification cannot be discharged from the merged notes.

**Honesty audit of every occurrence.**

* `x10-orient-506.md` Theorem SOUND-PART: qualified (R-O3 applied), and the
  residual is correctly described. I tightened one ambiguous phrase: the
  first sentence now says "at the import's read scale `C_0 N*`", and the
  parenthetical now names the residual as "a wrong candidate that is either
  non-reversal or a reversal rival with `Gamma(S) = 0`" (the `L = 400`
  witness is such a rival, so "wrong non-reversal candidate" would have been
  too narrow).
* `x10-orient-506.md` Section 9 honesty list: "the constant `C = 2 x 10^10`"
  is now "the completeness constant `C = 2 x 10^10` ... (the soundness side
  has the undisplayed imported `C_0`)".
* `x10-orient-506.md` ledger: the `N_A <= C N*` phrase occurs only in the
  **Question**; the **Result** attaches `C = 2 x 10^10` to the
  `(P-complete)` clause and says "Not proved: full `(P-sound)`". Honest.
* `m2-gap-map-506.md` O4: now says "with completeness constant
  `C = 2 x 10^10`".
* `m2-gap-map-506.md` O5: **was not honest**: "the `(P-sound)` gap for this
  branch is exactly truths in `SING \ H^(16)` with a wrong non-reversal
  candidate (plus `B > L`)" was stated at the branch's `n` and omitted
  `Gamma = 0` reversal rivals. Repaired to "at the import's read scale
  `C_0 N*` ... exactly ... with a wrong candidate outside Theorem REV's case
  (plus `B > L`); at the branch's `n = 200L(u+2)` this needs the undisplayed
  `C_0 <= 2 x 10^10`".
* `x10-orient-audit-506.md` Section 0 table: "`C = 2 x 10^10` covers
  `N_A <= C N*` uniformly -- PASS for the `(P-complete)` half; R-O3 for the
  full statement". Honest.
* Nothing in either note claims the full `N_A <= C N*` bound. The only
  `N_A <= C N*` occurrence in the orient note is the ledger Question.

**Verdict: PASS with repair** (one gap-map sentence; one note phrase
tightened). `C_0 <= 2 x 10^10` is not shown anywhere.

## 5. Item (4): R-O7 and the scope table: PASS

**R-O7.** The orient note uses `ANCHOR` only at `L >= 400` (Theorem COMP,
and the Section 7 table preamble). The anchor note states Theorem A for
`L >= 17`; the anchor audit's Section 2 verdict is "PASS with repair on the
gap-map slice `L >= 400`" and says "the range `16 <= L < 400` is not
established by the recorded bounds". The audit's later repair appendix
(R-A11/R-A12) argues the repaired statement for `L >= 17` but ends: "The
independent re-audit of this repaired statement is still open: this record
is the repair, not its audit." So the only independently certified range is
`L >= 400`, and the note's use is exactly there. I refined the import-table
parenthetical to record the appendix's `L >= 17` claim and its open
re-audit; the previous "(the audited range; the source note states `L >= 17`,
its audit certifies `L >= 400`)" was conservative but could read as denying
the appendix.

**Scope table** (`x10-orient-506.md` Section 7, preamble `L >= 400`): each
cell matches what is proved. `(P-complete)` on `U ∩ H_SING16 ∩ E_16^c` is
Theorem COMP (with nonemptiness at `L = 435, 441` from the audited [I-BIG]);
`(P-sound)` there is only reversal rejection under `Gamma >= 1` plus the
imported `H^(16)` slice, marked open in general; `U ∩ (H^(16))^c` is open on
both halves; `SING \ H^(16)` is marked as the exact obstruction. O4/O5 stay
OPEN. No row claims a decoder or a full `(P-sound)`.

**Verdict: PASS.**

## 6. Item (5): spot checks R-O2, R-O4, R-O5, R-O9: PASS

**R-O2** (`x10-orient-506.md` Section 6, Obstruction B). The repaired argument:
if `b` is the singleton at `x`, then symmetry at lag `p` for the pair
`(b, S_{x+p})` forces `S_{x+p} = S_{x-p}`. Correct: `N_p(b, S_{x+p}) = 1`
(only `i = x` has `S_i = b`), so symmetry gives
`N_p(S_{x+p}, b) = 1`, i.e. some `i` with `S_i = S_{x+p}` and `S_{i+p} = b`;
the second forces `i = x-p`, hence `S_{x-p} = S_{x+p}` for every `p`, so `S`
is invariant under the reflection about `x` and `[S] = [rev S]`. The note's
claim that the unrecorded seeded search is replaced is right: `264921` no
longer occurs in the note (only in the audit's description of the removal).
Exhaustively, all-lag-symmetric `SING` DNA words of length `2..6` are exactly
rotations of their reversal (`828` words; block [B]); `CW` is primitive,
non-`SING`, has a distinct reversal class and symmetric pair matrices at
every lag (block [G]). The `L = 400` witness `AACACGC A^393` added by the
audit is verified in Section 3.7-like style in block [D]:
`Lambda = [1, 2, 398, 399]`, `Gamma = 0`, primitive `SING`, distinct reversal.

**R-O4** (Lemma 4.1). The repaired proof conditions on the `n` read rotations
(the `nL` channel coordinates are then independent) and on the candidate
`g` for the data-dependent lag set; the bounded-difference constant and the
union bound are uniform in both, so the bound is unconditional. Correct
(Section 3.4).

**R-O5** (Obstruction A). The repaired acceptance argument no longer uses a
coupling: under truth `S*`, the candidate `g*` has the same counts as `S*`
(`A^28 G^4 T^1`) and the same pair matrices (hence the same centres `mu_p`) at
every `p in Lambda(g*)`, so the counts and pairs concentration bounds apply
under `S*` exactly as they would under `g*`; the acceptance probability is
`>= 1 - 2^-(u+2) - 2^-(u+2)`. Correct. The finite content
(`Lambda(g*) = [1,5,26,32]`, equal counts and pair matrices, distinct
classes, `S* in SING \ H^(16)`) is re-verified in block [D].

**R-O9** (gap map O4). The repaired sentence says the `S_U`/`S_U'` pair is
separated at candidate lag `400` (also `500, 1500, 1600`). Verified exactly
at `Lambda(S_U')`: the full lag-100 pair matrices are equal, and the only
separating lags in `Lambda(S_U')` are `[400, 500, 1500, 1600]` (block [D]).
The method claim (the candidate-derived lag set strictly extends the
single-lag-100 method) survives.

**Remark on R-O6.** The verifier's `[C]` block now has no vacuous numeric
loop: `(14/5)^2 < 400` and `200 * 10^8 = 2 x 10^10` are checked as exact
integers, and the final `check(True, ...)` is a summary of the documented
implication, not a numeric assertion. The verifier still reports `58`
checks.

**Verdict: PASS.**

## 7. Additional finding: R-O8's example is false; repair

The repaired sentence in `x10-orient-506.md` Section 0 reads:

> ... the read law itself is not reversal-invariant; `q_{ACG} != q_{CGA}` as
> distributions on oriented reads.

The general statement is true and important: `q_{rev S}(y) = q_S(rev y)`,
and the read law is not reversal-invariant (for `S` with `[rev S] != [S]`).
But the example is wrong: `CGA` is a rotation of `ACG` (rotate `ACG` left by
one), and the read start is uniform, so `q_{ACG} = q_{CGA}` exactly. The
correct reversal pair is `AGC = rev(ACG)`: `[ACG] != [AGC]` and
`q_{ACG} != q_{AGC}` (checked exactly over all `64` reads, block [F]). I
repaired the example; the main claim is unchanged. This is a wording defect
of R-O8, not a defect of a theorem.

## 8. Repairs applied on this branch

| Repair | Where | What |
|---|---|---|
| RR-O8 | `x10-orient-506.md` Section 0 | the false example `q_{ACG} != q_{CGA}` replaced by the exact `q_{ACG} != q_{AGC}` (with `q_{ACG} = q_{CGA}` noted) |
| RR-O3a | `x10-orient-506.md` Theorem SOUND-PART | "at the import's read scale `C_0 N*`"; residual parenthetical names `Gamma = 0` reversal rivals |
| RR-O3b | `x10-orient-506.md` Section 9 | "the constant" identified as "the completeness constant", soundness side noted |
| RR-O3c | `m2-gap-map-506.md` O5 | the unqualified "exactly ... at the branch's `n`" (P-sound) gap sentence qualified; `C_0 <= 2 x 10^10` noted as needed but undisplayed |
| RR-O3d | `m2-gap-map-506.md` O4 | "with completeness constant `C = 2 x 10^10`" |
| RR-O7 | `x10-orient-506.md` Section 1 table | the anchor audit's later `L >= 17` appendix claim recorded together with its still-open re-audit |

No theorem statement was changed; the repairs are scope and wording (plus
the corrected example).

## 9. Recorded output

`python3 docs/research/verify_506_x10_orient_reaudit.py` (74 recorded
checks; the full `[ok]` list is printed by the script). Selected lines:

```
[A] W33: note formula Lambda = verifier Lambda = [1, 16, 17, 32]
[A] S_U: note formula Lambda = verifier Lambda = [1, 100, 200, 300, 1700, 1800, 1900, 1999]
[A] W435: note formula Lambda = verifier Lambda = [1, 6, 9, 429, 432, 434]
[A] W441: note formula Lambda = verifier Lambda = [1, 6, 9, 435, 438, 440]
[A] note formula = verifier on all 21840 DNA words L=2..7
[A] note formula = verifier on all 6561 ternary words L=8
[A] note formula = verifier on 120 random SING words L<90
[A] note formula = verifier on a random SING word L=1000
[A] pre-repair formula on W435 = [1, 6, 9, 426, 429, 434] (R-O1 defect)
[A] repaired formula on W435 = [1, 6, 9, 429, 432, 434] (recorded note value)
[B] Lambda(rev) = -Lambda on all 17808 SING DNA words L=2..7
[B] L-1 in Lambda for every SING word L=2..7
[B] |Lambda| <= 37 (max seen 6 on L=2..7)
[B] non-SING AAA: Lambda={1} but -Lambda={2}
[B] all-lag-symmetric SING words L=2..6 are rotations of their reversal (828 such words; R-O2 argument)
[C] N_p(rev S)(a,c) = N_p(S)(c,a) for all DNA S L=2..5, all p, a, c
[C] Gamma(rev S) = Gamma(S) on all SING DNA words L=2..7
[C] one asymmetry unit = 3*tau_L exactly (196/225 = 3*196/675)
[D] W33 Gamma = 1 at lag 16: N_16(A,C)=1, N_16(C,A)=0
[D] S_U Gamma = 1 attained at lag 100
[D] S_U lag 100: N_100(T,C)=1, N_100(C,T)=0
[D] W435 Gamma = 8 at lag 1: (A,C) 22 vs 30
[D] W441 Gamma = 8 at lag 1: (A,C) 23 vs 31
[D] W435 in SING and in H^(16)
[D] W441 in SING and in H^(16)
[D] Lambda(AACACGC A^393) = [1, 2, 398, 399]
[D] Gamma = 0 on that Lambda: the reversal rival is not rejected
[D] Lambda(g*) = [1, 5, 26, 32]
[D] obstruction pair matrices equal at every lag of Lambda(g*)
[D] S_U/S_U' full lag-100 pair matrices equal
[D] S_U/S_U' separated at Lambda(S_U') lags [400, 500, 1500, 1600] (not only 400)
[E] pair exponent E(u) >= (7/10)(u+2)+8 for u=3..59
[E] counts exponent 75(u+2)/4 >= (7/10)(u+2)+21/10 for u=3..59
[E] (27/10)^8 > 1184, hence ln 1184 < 8
[E] (14/5)^2 < 400, so L >= 400 gives ln L > 2
[E] 3*2^-(u+2) = (3/4)*2^-u < 2^-u
[F] q_{rev S}(y) = q_S(rev y) for all DNA S and y, L=2..4
[F] q_ACG EQUALS q_CGA: CGA is a rotation of ACG, so the R-O8 example is wrong
[F] q_ACG differs from q_AGC (distinct rotation classes): corrected example
[G] CW has symmetric pair matrices at every lag (Obstruction B)
all checks passed (74 recorded checks)
```

The branch verifiers still report `all checks passed (58 recorded checks)`
([`verify_506_x10_orient.py`](verify_506_x10_orient.py)) and
`all checks passed (88 recorded checks)`
([`verify_506_x10_orient_audit.py`](verify_506_x10_orient_audit.py)), and
`python3 scripts/check-research-docs.py` passes.

## 10. What remains open

* **Full `(P-sound)`**, and with it the full `N_A <= C N*` bound: open. The
  `H^(16)` slice needs `C_0 <= 2 x 10^10` displayed (or a direct bound at
  `n = 200L(u+2)`), and `SING \ H^(16)` needs a new statistic or off-home
  analysis.
* **A decoder for `U ∩ (H^(16))^c`**: the present object is a verifier, not
  an estimator.
* **`B > L`**: untouched.
* **Composition into `X10'`**: O4/O5 stay OPEN.

## Ledger

- **Question.** Re-audit the repairs R-O1--R-O9 made by
  [`x10-orient-audit-506.md`](x10-orient-audit-506.md) to the orient packet,
  in particular: does the repaired `Lambda` formula match the verifier and is
  Lemma 2.3 true for it; do Theorem COMP/REV and the `37`/`1184`/`O(nL)`
  bounds re-derive; is R-O3 stated honestly everywhere and is `C_0` located;
  are R-O7 and the scope table right; are R-O2/R-O4/R-O5/R-O9 worded
  correctly?
- **Result.** **PASS with repairs.** (1) PASS: the repaired `Lambda` equals
  `derived_lags` on `W435`, `W441`, `W33`, `S_U`, all DNA words `L=2..7`,
  all ternary `L=8` and random `SING` words to `L=1000`. (2) PASS: Lemma 2.3
  re-proved for `SING` (transpose, lag negation, `Gamma` preservation), the
  `|Lambda| <= 37`, `1184` and `O(nL)` bounds re-derived, `Lambda`
  candidate-only, Theorem COMP and REV proofs correct. (3) PASS with repair:
  the note is qualified; `C_0` is only "an absolute C_0" in
  [`x10-anchor-506.md`](x10-anchor-506.md) Theorem A', never displayed
  ([`x10-anchor-audit-506.md`](x10-anchor-audit-506.md) Section 3), and
  `C_0 <= 2 x 10^10` is shown nowhere; the gap map O5 sentence was
  unqualified and is repaired. (4) PASS: the note uses `ANCHOR` at the
  certified `L >= 400`; the audit's `L >= 17` repair appendix explicitly
  awaits re-audit. (5) PASS: R-O2 proof valid, R-O4 conditioning correct,
  R-O5 acceptance argument valid, R-O9 separating lags exactly
  `[400, 500, 1500, 1600]` at `Lambda(S_U')`. Additional repair: R-O8's
  example `q_{ACG} != q_{CGA}` is false (rotation equality); corrected to
  `q_{ACG} != q_{AGC}`.
- **Epistemic class.** Independent re-audit: analytic re-derivation plus
  exact finite computation (integers and `Fraction`); no Monte Carlo is used
  in any decision. The repairs are scope/wording, not new mathematics.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the slice
  `h = L` (`B = L`); `L >= 400` where `ANCHOR` is used; the audited imports of
  the orient note's Section 1 at their audited scopes; `SING` for Lemma 2.3.
- **Evidence.** Sections 2--7;
  [`verify_506_x10_orient_reaudit.py`](verify_506_x10_orient_reaudit.py)
  (74 exact checks); the branch verifiers' reproduced terminal lines;
  `python3 scripts/check-research-docs.py`.
- **Failed approaches.** Treating the printed pre-repair `Lambda` formula as
  the verifier's object (it gives `[1, 6, 9, 426, 429, 434]` on `W435`, not
  the recorded `[1, 6, 9, 429, 432, 434]`, and fails Lemma 2.3); citing
  `q_{ACG} != q_{CGA}` as a reversal counterexample (they are rotations);
  discharging the R-O3 qualification from the merged notes (no numeric value
  of `ANCHOR`'s `C_0` exists anywhere).
- **Recommended next packet.** Ordered-triple statistic at candidate-derived
  lags for the `SING \ H^(16)` residual (exact mean, gap and concentration;
  test `S*`/`g*` and `AACACGC A^393`), or a displayed `C_0 <= 2 x 10^10` for
  the `ANCHOR` slice; a decoder for `U ∩ (H^(16))^c` remains the harder
  direction.
- **Branch and commit.** Branch `research/506-s50-x10orientreaudit-20261215`,
  based on `origin/research/506-s50-x10orientaudit-20261215` at `b8fb49be`
  with `origin/optimal-noisy` at `bc56a343` merged in (merge commit
  `b2d63ef6`); checker commits `708d69bd`, `06b9ceb5`; repairs `c6b05f35`;
  plus this note's commit. Signed per `AGENTS.md`, pushed to `origin` by the
  ssh URL. No merge into `main`, no GitHub post.
