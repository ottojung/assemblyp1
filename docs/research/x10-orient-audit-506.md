# Independent audit of `x10-orient-506.md` (#506 milestone 2, exactly `eps = 1/20`, slice `B = L`): **PASS with repairs**

Status: **independent audit note.** Session 50, 2026-12-15, branch
`research/506-s50-x10orientaudit-20261215`, based on
`origin/research/506-s50-x10orient-20261215` at `f85a5fd0` (merge
`origin/optimal-noisy` at `30b9ad89` into it first; merge commit
`3d44c038`). The audited objects are [`x10-orient-506.md`](x10-orient-506.md)
and [`verify_506_x10_orient.py`](verify_506_x10_orient.py) at `f85a5fd0`. I
wrote neither. This audit adds no decoder and no constant; it adjudicates the
note as written, with exact repairs R-O1--R-O9 applied on this branch. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion, no general lower bound,
no GitHub post.

Companion finite verifier:
[`verify_506_x10_orient_audit.py`](verify_506_x10_orient_audit.py) (written
from scratch for this audit; standard library and `fractions.Fraction` only in
every decision; no floating point except the single labelled seeded Monte
Carlo block [L], which is evidence only). Recorded output is in Section 12.

Labels: **source fact** (definition or goal), **proved** (argument in the
audited note or here), **verified finite** (exact bounded computation;
evidence only), **audited import** (statement of another note at its audited
scope), **conjecture/open**, **repair** (a defect fixed on this branch),
**remark** (no defect).

## 0. Summary verdicts

| Item (packet order) | Verdict |
|---|---|
| `mu_p` re-derived from the literal read law `q_S`, including the window/wrap convention | **PASS** (exact enumeration; Section 2) |
| Letter mean `E[C_b/n] = (14/15)m_b + L/60` | **PASS** (Section 2) |
| Reversal-transpose law `N_p(rev S)(a,c) = N_p(S)(c,a)` | **PASS** (Section 3) |
| `Lambda` definition, `|Lambda| <= 37`, candidate-only, `Lambda(rev)` relation, `Gamma` definition | **PASS with repairs R-O1** (the printed formula is not the set the verifier uses and misses the backward direction; Section 3) |
| McDiarmid bounded differences | **PASS with repair R-O4** (condition on the rotations and on the candidate; Section 4) |
| Union count `1184` | **PASS** (Section 4) |
| Counts budget and pair budget at `n = 200 L (u+2)` | **PASS** (Section 4) |
| Worst-case `O(nL)` cost | **PASS** (Section 3) |
| Theorem COMP composed with the merged `ANCHOR` theorems at their scopes | **PASS with repair R-O7** (`ANCHOR` Theorem A is audited at `L >= 400`, not `L >= 17`; the note uses `L >= 400`; Section 5) |
| `C = 2 x 10^10` covers `N_A <= C N*` uniformly | **PASS for the `(P-complete)` half; R-O3 for the full statement** (`(P-sound)` inherits the undisplayed `C_0`; Section 5) |
| Force-`SING` step | **PASS** (Section 7) |
| Theorem REV and every witness `Gamma` value | **PASS with repair R-O1** (Section 6) |
| Obstruction A (`[J]`) | **PASS with repair R-O5** (acceptance argument reworded; Section 8) |
| Obstruction B and census (`[G]`) | **PASS with repair R-O2** (the open `SING` question is decided negatively; an unrecorded search claim is removed; Section 8) |
| Single-lag/multi-lag `[F]` | **PASS with repair R-O9** (separated at 400, but not only at 400; Section 8) |
| `[H]` mean enumeration (`3376` cases) | **PASS** (independent enumeration; Section 2) |
| Monte Carlo `[I]` | **PASS** (labelled evidence only; Section 9) |
| Honesty, scope, gap map, no milestone completion | **PASS with repair R-O8** (read-law wording; Section 10) |

**Overall: PASS with repairs R-O1--R-O9.** No theorem of the note is refuted.
The two substantive defects are R-O1 (the printed `Lambda` formula is not the
object used by the verifier, and Lemma 2.3 is false for it) and R-O3 (the
`(P-sound)` gap statement at the branch's read count relies on an undisplayed
constant). R-O2, R-O4, R-O5, R-O7, R-O8 and R-O9 are small or wording
repairs. The mean law, the reversal-transpose law for `N_p`, the McDiarmid
constants, the union count, both budgets, the work bound, Theorem COMP's
error composition, the force-`SING` step, the named witnesses and the
obstruction pair of `[J]` all check out independently.

## 1. What was read

Read in full: [`x10-orient-506.md`](x10-orient-506.md) and
[`verify_506_x10_orient.py`](verify_506_x10_orient.py) at `f85a5fd0`, and the
merged [`m2-gap-map-506.md`](m2-gap-map-506.md) O4/O5 entries. Read for the
definitions and the imports: [`joint-input-linear-goal-506.md`](joint-input-linear-goal-506.md)
(scope lock), [`composition3-promise-506.md`](composition3-promise-506.md)
§§1, 1.2, 3.2 (`C_506`, `H_10`, `N*`, Definition P, Definition V, `X5(3)`),
[`x10-anchor-506.md`](x10-anchor-506.md) §0 and Theorems A, A' with
[`x10-anchor-audit-506.md`](x10-anchor-audit-506.md),
[`x10-pe16-506.md`](x10-pe16-506.md) Lemma 4.2 with
[`x10-pe16-reaudit-506.md`](x10-pe16-reaudit-506.md),
[`x10-big-e16-506.md`](x10-big-e16-506.md) Theorem 2 with
[`x10-big-e16-audit-506.md`](x10-big-e16-audit-506.md),
[`x10-pu-remainder-506.md`](x10-pu-remainder-506.md) Theorems A, B with
[`x10-pu-remainder-audit-506.md`](x10-pu-remainder-audit-506.md),
[`x10-decoder-half-506.md`](x10-decoder-half-506.md) §2 and
[`x10-t16-506.md`](x10-t16-506.md) §2 for the class definitions.

The branch's code was not reused: the audit verifier implements the read law,
the moment formulas, the lag sets, the witnesses, the census and the
obstruction from scratch. Its `[G]` block reads the `W`/`W2` literals from the
audited [`verify_506_x10_big_e16.py`](verify_506_x10_big_e16.py) with `ast` only
to confirm that the audited note's `L = 435`/`441` literals are the same words;
no code is imported.

## 2. The mean law from the literal read law: PASS

The literal law is `q_S(y) = (1/L) sum_{r in Z_L} prod_{i in Z_L}
K(S_{i+r}, y_i)` with cyclic indices and `K(a,a) = 19/20`,
`K(a,b) = 1/60` (`a != b`). Lemma 2.1 is the source definition at `h = L`, and
my [A] block checks that every channel row sums to `1` and that `q_S` is
normalised by full enumeration for DNA `L = 2, 3` and `ACGT`.

Lemma 2.2: `E[F_p(a,c)] = (1/L) sum_x K(S_x,a) K(S_{x+p},c)`, and expanding
`K(u,v) = alpha + beta 1[u=v]` gives `mu_p = (1/L)[alpha^2 L + alpha beta
(m_a+m_c) + beta^2 N_p(a,c)]` with `alpha = 1/60`, `beta = 14/15`. My [B] block
enumerates `q_S` over **all** reads and accumulates `F_p` with the same cyclic
pair convention `y_{i+p mod L}` (and `S_{i+r mod L}` in the law): all DNA
truths `L = 2,3` (2304 truth/lag/pair cases), all binary truths `L = 2..5`
(784 cases) and six quaternary `L = 4` truths (288 cases) agree exactly with
the closed form, and `E[C_b/n]` agrees with `(14/15)m_b + L/60`
(Section 12). This is the wrap convention of the note: the read is a cyclic
word of length `L`, both in the law and in the pair statistic. The note's own
`[H]` covers a different case selection (`3376 = 784 + 2304 + 288` by its
loops); the arithmetic `3376` is correct and my independent selection
confirms the same formula. **PASS.**

## 3. Reversal transpose, the derived lag set, and work: PASS with repair R-O1

**Reversal transpose (PASS).** `N_p(rev S)(a,c) = N_p(S)(c,a)` follows by
substituting `y = -x-p`; my [C] block checks it for every DNA word `L = 2..5`
and every lag and letter pair, together with the `mu_p(rev S)` identity. The
`mu` identity also gives `Gamma(rev S) = Gamma(S)` once the lag set is
reversal-antisymmetric (below).

**Repair R-O1 (the printed `Lambda` formula).** The note printed

```
{ d(x,b), -d(x,b) : x in SingPos(g), b present, b != g_x },
```

with `d(x,b)` the forward distance. That set is **not** the one the companion
verifier computes, and it misses the backward direction (it is itself
symmetric, but `Lambda(rev)` is not its negation). On `W435`:

* the printed formula gives `Lambda = [1,6,9,426,429,434]`;
* `derived_lags` in the verifier gives `[1,6,9,429,432,434]`, which is also
  the value the note records in Section 8 `[E]`;
* the printed set is itself symmetric (`-Lambda = Lambda`), but
  `Lambda(rev W435)` under the printed formula is `[1,3,6,429,432,434]`,
  different from `Lambda(W435)`. Hence Lemma 2.3 (`Lambda(rev) = -Lambda`)
  is false for the printed formula.

The verifier's set is the nearest occurrence in **each** direction, written as
forward lags: `{ d(x,b), -e(x,b) }` with `e(x,b)` the backward distance. That
is the natural reading of the note's own proof sentence ("next-letter
distances in `rev g` are prev-letter distances in `g` and conversely") and of
the packet description ("next/prev-letter distances"). The repair changes the
formula, not the verifier, and keeps `|Lambda| <= 1 + 12 + 24 = 37`. After the
repair my [D] block checks, for every DNA word `L = 2..7`: rotation
invariance of `Lambda`, `Lambda(rev) = -Lambda` for `SING` words, and
`Gamma(rev) = Gamma(S)`.

**A second scope point in the same lemma.** Without `SING` the negation
relation can fail even for the repaired set: `AAA` at `L = 3` has
`Lambda = {1}` but `-Lambda = {2}`. The repair adds the `SING` hypothesis to
Lemma 2.3 and splits Theorem REV's proof (if `S notin SING` then `rev S` is
rejected by step 2). With a singleton at `x`, the predecessor of `x` is a
different letter, so `L-1` is in `Lambda` and `1` negates; the repair's proof
records this.

**`|Lambda| <= 37` and candidate-only (PASS).** The count is `1 + 4*3 + 4*3*2
= 37` (one base lag, at most twelve ordered singleton-singleton lags, at most
twenty-four nearest-occurrence lags). My [D] block checks `|Lambda| <= 37` on
every DNA word `L = 2..7` (max seen `6`) and on the named witnesses. The lag
set is computed from the candidate `g` only: `Lambda(g)` is rotation-invariant
and step 4 of the verifier loops over `Lambda(g)`; no truth is used. **PASS.**

**Work (PASS).** Steps 2--3 are one `O(nL)` pass; step 4 is at most 37 passes
of `O(nL)`; computing `Lambda(g)` and all `N_p(g)` from `g` is `O(L)` (at most
four singleton positions, each a cyclic scan); the imported `ANCHOR` is
`O(nL)`. Total worst-case `O(nL)` word-RAM for `n >= 1`, length-blind.
**PASS.**

## 4. Concentration, union factor and budgets: PASS with repair R-O4

**McDiarmid constants (PASS).** The lag-`p` pair count is a sum over `nL`
read positions. Changing one read coordinate changes at most the two pair
indicators starting at `i-p` and `i`, so the bounded difference is `2` and
`sum c_i^2 = 4nL`. At deviation `t = tau_L n L`, McDiarmid gives
`2 exp(-2t^2/(4nL)) = 2 exp(-tau_L^2 nL/2)`. Correct.

**Repair R-O4 (conditioning).** The read coordinates are not independent as
written: the `L` positions of a read share its rotation. The correct argument
conditions on the vector of the `n` rotations, after which the `nL` channel
coordinates are independent; the bounded-difference bound is uniform in the
rotation vector, so it also holds unconditionally. The lag set `Lambda(g)` is
also data-dependent; the bound `1184 exp(-...)` is uniform over every set of
at most 37 lags, so conditioning on the value of `g` gives the same bound.
This is a one-sentence rigor repair; the lemma is true.

**Union count `1184` (PASS).** `2 * 37 * 16 = 1184` (McDiarmid's two-sided
factor, at most 37 lags, 16 letter pairs).

**Pair budget (PASS).** At `n = 200L(u+2)`,
`tau_L^2 nL/2 = (196/675)^2 * 100 (u+2) = (153664/18225)(u+2)`, whose slope
`153664/18225 = 8.431...` exceeds `7/10`; at `u = 3` it is `42.15...`, far
above `(7/10)*5 + 8 = 11.5`. The exact constants used are proved in my [E]
block with rational arithmetic: `e > 27/10` and `e < 14/5` (partial sums with
a geometric tail), `e^7 > 1024` (hence `ln 2 <= 7/10`), and `(27/10)^8 > 1184`
(hence `ln 1184 < 8`). The note's `u = 3..59` range is redundant: the
difference is linear with positive slope, so `u = 3` already covers all
`u >= 3`.

**Counts budget (PASS).** `n = 200L(u+2)` gives the imported Bernstein
exponent `3n/(32L) = 75(u+2)/4`, and `75/4 > 7/10`; at `u = 3` it is
`93.75`, against `(7/10)*5 + 21/10 = 5.6` (`ln 8 <= 21/10`). The imported
Lemma 4.2 of [`x10-pe16-506.md`](x10-pe16-506.md) is audited with repair R-B1
(the exponent `3n/(32L)`, not `3n/(8L)`) in
[`x10-pe16-reaudit-506.md`](x10-pe16-reaudit-506.md), and the note uses the
repaired exponent.

## 5. Theorem COMP and the merged `ANCHOR` theorems: PASS with repairs R-O7 and R-O3

**The merged objects.** In the merged notes: `H^(k) = {S in H_10 : the L
cyclic k-windows are pairwise distinct}` and `k*(S) = min{k >= 9 : S in
H^(k)}` ([`x10-anchor-506.md`](x10-anchor-506.md) §0); `SING = {S : some
letter has multiplicity 1}`; `H_SING16 = SING ∩ H^(16)`; `E_k` is the
order-`k` Eulerian class ([`x10-t16-506.md`](x10-t16-506.md) §2);
`U = {k* >= 16} ∩ (SUPERLIN \ [NP1-home ∪ A])`; at `B = L`, `C_506(L) =
H_10(L)` is the primitive length-`L` words. So `H_SING16 ⊆ H_10 = C_506(L)`
is the right home class, and `E_16` enters only through the nonempty witness
`U ∩ H_SING16 ∩ E_16^c`.

**`ANCHOR` at the used scope (R-O7).** [`x10-anchor-506.md`](x10-anchor-506.md)
Theorem A states `(P-complete)` on `H_SING16` for `L >= 17` with `N_q =
4L(u+2) <= 6 x 10^8 N*`, `O(nL)`, error `2^-u`. Its audit
([`x10-anchor-audit-506.md`](x10-anchor-audit-506.md) §2) certifies the repaired
statement on the gap-map slice `L >= 400` (`N_q = 4L(u+2)` and the
located-tail Chernoff); the range `16 <= L < 400` is not established by the
recorded bounds. The orient note's Theorem COMP is stated for `L >= 400`, so
the import is used exactly at its audited scope; the import table's `L >= 17`
was the source note's wording. Repair R-O7 records the audited range (the
table).

**The internal exponent and the error composition (PASS).** The wrapper runs
`ANCHOR` at `u' = u+2`. Its `N_q = 4L(u+4)` is below `200L(u+2)` for
`u >= 3` (`200(u+2) >= 4(u+4)`), and its error is `2^-(u+2)`. The wrapper's
counts event (`8 exp(-3n/(32L))`) and pairs event (`1184 exp(-...)`) are each
at most `2^-(u+2)` at `n = 200L(u+2)` by Section 4. The counts event covers
both step 2 and step 3, so the total is
`2^-(u+2) + 2^-(u+2) + 2^-(u+2) = (3/4) 2^-u < 2^-u`. Correct.

**The constant `C = 2 x 10^10` (PASS for `(P-complete)`).** `[I-YARD]` is
`10^-8 L(t+ln L) <= N*(L,L,delta)` (`X5(3)`, audited). With `t = u`,
`ln L > 2` for `L >= 400` (from `e < 14/5` and `(14/5)^2 = 196/25 < 400`, both
exact in my [F] block), so
`200L(u+2) <= 200L(u+ln L) = 2 x 10^10 * 10^-8 L(u+ln L) <= 2 x 10^10 N*`.
Uniformity in `B >= L` follows from `X5(1)` monotonicity of `N*` in `B`. So
the `(P-complete)` clause holds with `c_q = 2 x 10^10` at the slice.

**Repair R-O3 (the full `N_A <= C N*` statement).** Definition P also needs
`(P-sound)`, whose read scale for the wrapper is the imported `C_0 N*` of
Theorem A' with `C_0` absolutely bounded but **undisplayed**. The comparison
`200L(u+2) <= 2 x 10^10 N*` above is against the *lower* yardstick; it does
not show `200L(u+2) >= C_0 N*`. The note's phrase that the `(P-sound)` gap is
"exactly" `SING \ H^(16)` therefore holds at the import's read scale, not
demonstrably at the branch's `n`, unless `C_0 <= 2 x 10^10` is displayed. The
repair makes the qualification explicit in Theorem SOUND-PART. This does not
affect `(P-complete)` or the honest statement that full `(P-sound)` is open.

**Nonemptiness (audited import).** `U ∩ H_SING16 ∩ E_16^c` is nonempty at
`L = 435, 441` by [`x10-big-e16-506.md`](x10-big-e16-506.md) Theorem 2, whose
independent audit is PASS ([`x10-big-e16-audit-506.md`](x10-big-e16-audit-506.md)).

## 6. Theorem REV, `Gamma`, and the witnesses: PASS with repair R-O1

`Gamma(S) = max_{p in Lambda(S)} max_{a,c} |N_p(S)(a,c) - N_p(S)(c,a)|` is a
well-defined rotation invariant once `Lambda` is the repaired set. The proof
of Theorem REV is correct after R-O1: for `S in SING`, a witnessing lag
`p0 in Lambda(S)` maps to `L-p0 in Lambda(rev S)` (Lemma 2.3), the asymmetry
is unchanged (reindexing), so the centre gap is `beta^2/L = 3 tau_L`; on the
pairs event `|F_p - mu_p(S)| <= tau_L` the triangle inequality gives
`>= 2 tau_L > tau_L`, and the pairs event fails with probability at most
`2^-(u+2)`. For `S notin SING`, step 2 rejects.

**Witnesses (verified finite).** With the repaired lag set my [G] block
recomputes: `W33` at lag 16 has asymmetry `1` (`N_16(A,C) = 1`,
`N_16(C,A) = 0`) and `Gamma = 1`; `S_U` at lag 100 has asymmetry `1` and
`Gamma = 1`; `W435` and `W441` at lag 1 have `(A,C): 22 vs 30` and `23 vs 31`,
`Gamma = 8`; each witness is primitive and has `[S] != [rev S]`. The mean gaps
`196/7425` at `L = 33` and `49/112500` at `L = 2000` are `beta^2/L`, i.e.
`3 tau_L`. (`S_U'` also has `Gamma = 1`, at lag 1600; the note does not claim
it.) The `L = 435`/`441` literals are the audited big-e16 witness literals
(checked with `ast` against [`verify_506_x10_big_e16.py`](verify_506_x10_big_e16.py)).

**A sharpness witness for Theorem REV (new, verified finite).** The condition
`Gamma(S) >= 1` is not automatic even on `SING`. At `L = 400`,
`S = AACACGC A^393` is primitive and `SING` (one `G`), with `[S] != [rev S]`,
yet `Lambda(S) = {1,2,398,399}` and `Gamma(S) = 0`: the pair matrices are
symmetric at every candidate lag, and since `Lambda(rev S) = -Lambda(S)` the
centres `mu_p(S)` and `mu_p(rev S)` coincide there. So the reversal rival is
accepted with the completeness probability on this truth, and Theorem REV
alone cannot cover the reversal sub-case of `SING \ H^(16)`. This is a method
obstruction, not a refutation of Theorem REV (which is conditional). Block
[K] of the audit verifier.

**The all-lag question is decidable.** The note asks whether a `SING`
all-lag-symmetric word with distinct reversal exists. It does not: if `b` is
the singleton at `x`, symmetry at lag `p` for the pair `(b, S_{x+p})` gives
`S_{x+p} = S_{x-p}`, so `S` is invariant under the reflection about `x`,
i.e. `[S] = [rev S]`. The repair R-O2 records this in Obstruction B; the
`Lambda`-restricted version above is the one that actually occurs.

## 7. Force-`SING`: PASS

On the counts event `|C_b/n - mhat_b(S)| <= 1/4` for all `b`, step 2's
acceptance `|C_b/n - (14/15 + L/60)| <= 1/4` gives
`(14/15)|m_b(S) - 1| <= 1/2`, hence `m_b(S) = 1` (`m_b = 0` and `m_b >= 2`
both give `14/15 > 1/2`). So a non-`SING` truth rejects every candidate except
on the counts event, of probability at most `2^-(u+2)` (Section 4). The
threshold `1/4` and the centre are exactly the imported letter-count
concentration. **PASS.**

## 8. Obstruction pairs and census (`[F]`, `[G]`, `[J]`): PASS with R-O2, R-O5, R-O9

**`[F]` (`S_U`/`S_U'`): PASS with repair R-O9.** Equal full lag-100 pair
matrices, `400 in Lambda(S_U')`, and `N_400(C,G)` is `1` for `S_U'` and `0`
for `S_U` all reproduce. But the gap-map sentence "separated only at candidate
lag 400" is false: the candidate lag set also separates the pair at
`500, 1500, 1600`. Repair R-O9 corrects the gap-map wording; the method claim
(the candidate-derived lag set strictly extends the single-lag-100 method)
survives.

**`[G]` (census and `CW`): PASS with repair R-O2.** My independent exhaustive
census over `{A,C,G}` words of length `8..10` gives `288` primitive
all-lag-symmetric words using all three letters and `3132` hits in total
(including two-letter words), matching the note. `CW = GACAGAAAAAGAAAGAACAA`
is primitive with a distinct reversal class and symmetric pair matrices at
every lag, and is not `SING` (so step 2 rejects it). R-O2 removes the
unrecorded "seeded search over 264921 marker words" (it is not in the
companion verifier and cannot be reproduced from the note) and replaces the
`SING` open question by the short proof of Section 6.

**`[J]` (Obstruction A): PASS with repair R-O5.** `S*` and `g*` have length
33, are primitive, have equal counts `A^28 G^4 T^1`, are distinct classes,
`Lambda(g*) = [1,5,26,32]`, equal pair matrices at those lags, and identical
centres; `S*` is `SING` but not `H^(16)` (31 distinct 16-windows); ordered
triples at `(1,5)` separate the pair. The only defect is the justification of
the acceptance probability: "whenever it accepts it under truth `g*`" is not
a valid coupling between the two read distributions. The conclusion is true
directly: the centres are identical under both truths, so the same counts and
pairs concentration bounds apply under `S*`, giving acceptance probability at
least `1 - 2^-(u+2) - 2^-(u+2)`. Repair R-O5 rewords it.

## 9. Monte Carlo: PASS (evidence only)

Block `[I]` is the last block of the companion verifier, uses floating point
only there, and no decision anywhere depends on it: all preceding checks are
exact `Fraction`/integer computations. The note labels it evidence only in
Sections 0, 8 and 9. Its recorded comparison (empirical `F_16(C,G) = 0.027644`
against the exact mean `0.027618`, within six empirical standard deviations)
reproduces. My own checker has a separate seeded Monte Carlo block `[L]`,
also labelled evidence only. **PASS.**

## 10. Scope, honesty and the gap map: PASS with repair R-O8

The note claims no milestone completion, no general lower bound, and keeps
`O4`/`O5` OPEN; the gap-map update in Section 7 of the note and the merged
paragraphs do the same. The honesty table separates proved, finite, Monte
Carlo and open material. The only wording defect I found is R-O8: "the read
law is reversal-symmetric" is false as a statement about `q_S`
(`q_{ACG} != q_{CGA}` as distributions on oriented reads); what is true is
`q_{rev S}(y) = q_S(rev y)` and the ordered-pair mean transpose. The repaired
sentence says exactly that. The note's `C = 2 x 10^10` in the header and ledger
is the completeness constant; see R-O3 for the soundness constant.

## 11. Repairs applied on this branch

| Repair | Where | What |
|---|---|---|
| R-O1 | `x10-orient-506.md` §0, Lemma 2.3 | `Lambda` formula changed to the nearest next/prev forward lags `{d(x,b), -e(x,b)}` that the verifier already computes; Lemma 2.3 restricted to `SING` and its proof completed (`AAA` counterexample recorded) |
| R-O2 | `x10-orient-506.md` §6 | all-lag `SING` question answered negatively by proof; unrecorded 264921-word search removed; `Lambda`-restricted `L = 400` witness added |
| R-O3 | `x10-orient-506.md` §5 | `(P-sound)` gap statement qualified by the undisplayed `C_0 N*` read scale; `C = 2 x 10^10` identified as the completeness constant |
| R-O4 | `x10-orient-506.md` Lemma 4.1 | condition on the read rotations and on the candidate lag set before applying McDiarmid |
| R-O5 | `x10-orient-506.md` §6 | Obstruction A acceptance probability justified by concentration under `S*`, not by a coupling |
| R-O6 | `verify_506_x10_orient.py` `[C]` | vacuous `u + 2 <= u + 2` loop replaced by the reduction to the checked `ln L > 2`; still 58 checks |
| R-O7 | `x10-orient-506.md` §1 table | `(I-ANCHOR-C)` scope recorded as the audited `L >= 400` |
| R-O8 | `x10-orient-506.md` §0 | read-law reversal wording corrected |
| R-O9 | `m2-gap-map-506.md` O4 | "separated only at lag 400" corrected to list `400, 500, 1500, 1600` |

The repairs are a signed commit on this branch (`62bb3d63`), followed by the
audit-note commit.

## 12. Recorded output

`python3 docs/research/verify_506_x10_orient_audit.py` (88 recorded checks;
the full `[ok]` list is printed by the script). Summary lines:

```
[B] literal-q_S enumeration equals mu_p and the letter mean, all DNA L=2,3 (2304 cases)
[B] same for all binary truths L=2..5 (784 cases)
[B] same for six quaternary L=4 truths (288 cases)
[C] N_p(rev S)(a,c)=N_p(S)(c,a) and the mu identity, all DNA L=2..5
[D] note's literal Lambda formula on W435 is [1, 6, 9, 426, 429, 434] (recorded note value is [1,6,9,429,432,434])
[D] the literal formula is itself symmetric (it adds d and -d), so its negation is itself
[D] but Lambda(rev W435) under the literal formula is [1,3,6,429,432,434] != Lambda(W435): Lemma 2.3 fails for it
[D] the verifier's Lambda on W435 is [1,6,9,429,432,434], matching the note's recorded [E] value
[D] Lambda(rev W435) IS the negation of Lambda(W435) for the verifier's set (Lemma 2.3 holds for it)
[D] |Lambda| <= 37 on every DNA word L=2..7 (max seen 6); Lambda rotation-invariant
[D] for non-SING AAA (L=3): Lambda={1} but -Lambda={2}, so Lemma 2.3 needs SING (with a singleton x, the predecessor of x is a different letter, so L-1 in Lambda)
[E] pairs: E=(196/675)^2*100*(u+2) >= (7/10)(u+2)+8 for u=3..59; slope 153664/18225 > 7/10
[E] counts: 75(u+2)/4 >= (7/10)(u+2)+21/10 for u=3..59
[F] (14/5)^2 < 400 and e < 14/5, so ln L > 2 for L >= 400
[F] 200 = 2*10^10 * 10^-8, i.e. C = 2*10^10
[H] S_U and S_U' have EQUAL full lag-100 pair matrices
[H] the candidate lag set separates S_U/S_U' at several lags, not only 400: [1600, 400, 500, 1500]
[J] ternary census L=8..10: 288 three-letter hits, 3132 hits total
[K] every SING all-lag-symmetric word L=2..7 is a rotation of its reversal
[K] S=AACACGC A^393 is a primitive SING truth at L=400
[K] [S] != [rev S] for S=AACACGC A^393
[K] Gamma(S)=0 on Lambda(S)={1, 2, 398, 399}: the pair test cannot reject the reversal rival
[K] pair matrices at Lambda(rev S) coincide for S and rev S, so their centres are equal
all checks passed (88 recorded checks)
```

The note's own verifier still reports `all checks passed (58 recorded
checks)` after R-O6, and `python3 scripts/check-research-docs.py` passes.

## 13. What remains open

* **`SING \ H^(16)` residual `(P-sound)`.** Still open, and now known to be
  nonempty even for reversal rivals: `AACACGC A^393` at `L = 400` has
  `Gamma = 0` with a distinct reversal class. The general wrong-candidate
  case is unchanged.
* **Ordered triples.** The obstruction pair `S*`/`g*` is separated by ordered
  triples at `(1,5)`; deriving the exact triple mean, gap and concentration at
  candidate-derived lags is the natural next packet, and the `L = 400`
  witness is a second test case.
* **`B > L`.** Untouched by the note; the slice is `B = L`.
* **A decoder on `U ∩ (H^(16))^c`.** The note proves a verifier, not an
  estimator; no decoder is known.
* **The `(P-sound)` constant `C_0`.** Displaying `C_0 <= 2 x 10^10` (or a
  direct soundness bound at `n = 200L(u+2)`) would upgrade R-O3 from a
  qualification to the claimed exact gap.
* **Composition into the `X10'` selector** and `O4`/`O5`: still OPEN.

## Ledger

- **Question.** Is the orient packet
  [`x10-orient-506.md`](x10-orient-506.md) at `f85a5fd0` correct at exactly
  `eps = 1/20`, slice `B = L`, `L >= 400`: the ordered-pair mean law from the
  literal read law, the reversal-transpose law, the McDiarmid budget (union
  1184), the candidate-derived 37-lag verifier at worst-case `O(nL)`,
  `(P-complete)` of the wrapped `ANCHOR` branch on `H_SING16` with
  `C = 2 x 10^10`, reversal rejection under `Gamma >= 1` on the named
  witnesses, force-`SING` rejection, and the exact obstructions, with
  `O4`/`O5` correctly left OPEN?
- **Result.** **PASS with repairs R-O1--R-O9.** The mean law, letter mean,
  reversal transpose for `N_p`, bounded-difference constants, union count,
  both budgets, work bound, `(P-complete)` error composition and constant,
  force-`SING`, witnesses and `[J]` obstruction are correct. Substantive
  repairs: R-O1 (the printed `Lambda` formula is not the verifier's set and
  Lemma 2.3 is false for it; fixed to nearest next/prev and restricted to
  `SING`) and R-O3 (the `(P-sound)` gap statement relies on the undisplayed
  `C_0`). Small repairs R-O2, R-O4--R-O9 as in Section 11. No theorem is
  refuted; `O4`/`O5` stay OPEN.
- **Epistemic class.** Independent audit: analytic re-derivation plus exact
  finite computation (integer and `Fraction`), with one labelled seeded Monte
  Carlo block. The repairs are definition/scope/wording and one verifier
  cleanup, not new algorithms or constants.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `X10'`
  slice `h = L` (`B = L`); `L >= 400`; the audited imports of the note's
  Section 1 at their audited scopes (with R-O7); `SING` for Lemma 2.3.
- **Evidence.** This note Sections 2--10;
  [`verify_506_x10_orient_audit.py`](verify_506_x10_orient_audit.py)
  (88 exact checks, block [L] evidence only); the note's verifier (58
  checks); `python3 scripts/check-research-docs.py`.
- **Failed approaches.** Searching for a counterexample to the mean law
  (none: 3376 exact cases of the note plus my independent selections);
  searching for a `SING` all-lag-symmetric word with distinct reversal (none
  exists, by proof); trying to use the printed `Lambda` formula for
  Lemma 2.3 (the identity fails on `W435`); trying to
  reproduce the 264921-word search (not recorded anywhere).
- **Recommended next packet.** Ordered-triple statistic at candidate-derived
  lags for the `SING \ H^(16)` residual (exact mean, gap and concentration;
  test on `S*`/`g*` and on `AACACGC A^393`), or displaying the `(P-sound)`
  constant `C_0`; a decoder meeting `U ∩ (H^(16))^c` remains the harder
  direction.
- **Branch and commit.** Branch `research/506-s50-x10orientaudit-20261215`,
  based on `origin/research/506-s50-x10orient-20261215` at `f85a5fd0` with
  `origin/optimal-noisy` at `30b9ad89` merged in (merge commit `3d44c038`);
  repairs `62bb3d63` and the audit-note commit, signed per `AGENTS.md`, pushed
  to `origin` by the ssh URL. No merge into `main`, no GitHub post.
