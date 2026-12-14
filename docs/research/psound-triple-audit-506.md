# Independent audit of the triple-marginal note: exact cell algebra, the `N*`-scaled constants, the explicit sound class and the order-4 obstruction (#506, milestone 2, leaf O7)

Status: **independent audit note, PASS with repairs R1-R7, no Lean, no
milestone completion**. Session 50, 2026-12-14, branch
`research/506-s50-psound7audit-20261214`, based on
`origin/research/506-s50-psound7-20261214` at `de8e0c07` with
`origin/optimal-noisy` at `780d3273` merged. Audited note:
[psound-triple-506.md](psound-triple-506.md) (at `de8e0c07`) and its
verifier [`verify_506_psound_triple.py`](verify_506_psound_triple.py).
Independent exact verifier:
[`verify_506_psound_triple_audit.py`](verify_506_psound_triple_audit.py)
(13531 exact checks in the default run, 13535 with `--extended`; standard
library only; integers and `Fraction`; no randomness; no floating point;
no shared code with the audited verifier).

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

This audit re-derives the mathematics from the definitions and the merged
notes; it does not trust the audited note's own verifier for any decision.
It proves no benchmark lower bound and does not close milestone 2.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Cell probabilities `q_S`, `q_g`, gap at the top triple `(0,1,L-1)`, cell `(C,A,C)` (§2) | **PASS**. Re-derived exactly for `L = 10..300`; the closed forms, the gap and the bounds are correct |
| 2 | Rejection constants `2^15`, `2^17`, `2^23`, `2^35`, `2^60` against the merged `N*` bounds (§3) | **PASS with repairs R2-R4**. `2^15`, `2^17`, `2^23` (`B > L`) and `2^60` are correct; the `B = L` half of Corollary TriClass has an invalid proof (the statement is true by the header) and the `mx L` step is false; `2^17`/`2^23` need `|T| = 1` |
| 3 | Theorem Tri-c / Corollary TriClass: class definition, non-vacuity, `(P-sound)` for every truth in it, `B = L` / `B > L` split (§4) | **PASS with repairs R2-R4, R7**. Non-vacuous for every `L >= 10` (the family); the `B > L` budget is correct; the `B = L` budget is correct but for a different reason; the split is unnecessary |
| 4 | The TriObs pair and the scope of Theorem TriObs (§5) | **PASS**. Membership, primitivity, distinct rotation classes, singleton fibre, equality of every triple marginal and the order-4 difference verified exactly at `L = 6,7`; independently extended here to `L = 8..12`. The theorem is stated no broader than proved |
| 5 | Theorem Tri-a / Tri-b quantifiers and the `O(nL)` count (§6) | **PASS with repair R5** (and R6). As written, §2.1 defines `q_g` as the *clean* marginal, which makes Theorem Tri-a false; every formula and the note's own verifier use the *noisy* `q_g`. The quantifiers and the runtime count are otherwise correct |
| 6 | Contradiction with a merged statement (§7) | **None found**. The `q_g` definition defect is shared with the merged psound-lag note, not contradicted by it; no merged theorem is broken |
| 7 | Independent search (§8) | The full census `L = 3..8` is reproduced exactly; a brute-force membership oracle agrees on samples; an extra `L = 9, h <= 12` census finds no cross-length triple collision |

The honest summary: the note's substantive claims are correct. The exact
cell algebra, the `2^15` and `2^17` constants, the `B > L` half of
TriClass, the `2^60` completeness argument and the order-4 obstruction
all survive an independent exact check. The repairs are: the `q_g`
definition (R5, the only one that makes a theorem false as written), the
`mx L` arithmetic in TriClass (R2), the invalid `B = L` proof (R3, the
statement survives through the header), the missing `|T| = 1` hypothesis
(R4), the `L = 2` degeneracy (R6), the missing `|S| <= B` (R7), and the
`q_S`-difference numerator (R1).

## 1. Conventions and the exact channel

A truth `S` is a primitive circular word of length `h >= L`; a read is a
uniform-start oriented length-`L` window with each coordinate
independently substituted:

```
K(a,a) = 19/20,   K(a,b) = 1/60 (a != b),   K = (14/15) I + (1/60) J.
```

For a coordinate set `J` with `0 in J` and `max J <= L-1`,
`p_W(J,x) = N_W(J,x)/|W|` is the clean marginal and
`q_W(J,x) = sum_{x'} (prod_{j in J} K(x'_j,x_j)) p_W(J,x')` the noisy one.
`K` is invertible (`K K^{-1} = I` for `K^{-1} = (15/14)I - (1/56)J`,
verified exactly), so `q_W = q_{W'}` at every coordinate set iff
`p_W = p_{W'}`. This is the fact used by Theorem TriObs.

**Read model.** The triple statistic `X(J,x)` is the average over the
`L-b` within-read positions of the indicator that the read matches `x` at
`J`. Because the read start is uniform on `Z_h` and the word is circular,
every offset has the same mean, `E X = q_S(J,x)`; `X in [0,1]`, so
`sigma^2 = Var(X) <= E X^2 <= E X = q_S`. At the top triple
`b = L-1` the average has one term, so `X` is a single indicator and
`sigma^2 = q(1-q) = Theta(q)`: the note records exactly this in its
failed-approach (ii); no `Theta(1/L)` variance is claimed anywhere.

## 2. The cell probabilities (re-derived, PASS)

For `S_L = A^(L+5) C` (`h = L+6`) and `g_L = A^(L+12) C A^(L-2) C`
(`m = 2L+12`) at `J = (0,1,L-1)`, the clean cyclic counts are

```
N_S: (A,A,A) = L+3, (C,A,A) = 1, (A,C,A) = 1, (A,A,C) = 1, (C,A,C) = 0,
N_g: (A,A,A) = 2L+7, (C,A,C) = 1, (C,A,A) = 1, (A,C,A) = 2, (A,A,C) = 1,
```

which I recomputed from the words (the five distinguished starts of `g_L`
are distinct for `L >= 10`). Applying `K` at the observed cell `(C,A,C)`:

```
q_S = [(L+3)(19/72000) + 2(361/24000) + 1/216000] / (L+6)
    = (57L+6670)/(216000(L+6)),
q_g = [(2L+7)(19/72000) + 6859/8000 + (361/24000) + 2/216000 + (361/24000)] / (2L+12)
    = (57L+96046)/(216000(L+6)),
q_g - q_S = 931/(2250(L+6)).
```

At `L = 10`: `q_S = 181/86400`, `q_g = 12077/432000`,
`gap = 931/36000`. `q_S` is decreasing: the exact numerator of
`q_S(L) - q_S(L+1)` is the constant `6328` (the note writes `330L+6328`;
repair R1). Hence `q_S <= q_S(10) = 181/86400 <= 1/400`, and
`gap >= 931/(4500L)` is `2L >= L+6`, i.e. `L >= 6`. The family therefore
lies in the TriClass for every `L >= 10` (non-vacuity).

## 3. The rejection constants

### 3.1 `2^15` (Theorem TriLag) -- PASS

Theorem Tri-c is applied at the `(C,A,C)` cell with
`q <= 181/86400`, `b = 931/(4500L)`, so
`n_0 = max(441 q z/gap^2, 27 z/gap)`. Exactly,

```
441 q/gap^2 = L^2 * R(L),   R(L) = 441 * (57L+6670)(L+6) * 2250^2 / (216000 * 931^2 * L^2),
27/gap      = (60750/931)(L+6).
```

`R` is decreasing in `L` (both `(57 + 6670/L)` and `(1 + 6/L)` are), and
`R(10) < 24`; `(60750/931)(L+6) <= 131 L` for `L >= 6`. Hence
`n_0 <= 24 L^2 z <= 24 L^2 (13/5) u = (312/5) L^2 u`. On the other hand
`(X5-2)` at `B = 2L+12 > L` gives
`N* >= B^4 u/(52500 L) >= 16 L^3 u/52500`, so
`2^15 N* >= (524288/52500) L^3 u >= (312/5) L^2 u` for `L >= 10`
(the ratio is increasing in `L`; equality of the two sides would need
`L < 7`, so the margin is strict). The finitely checked monotone
inequalities are the only finite inputs, and they are exact.

### 3.2 `2^17` (Theorem TriPairs) -- PASS with R4

For the four pairs of psound-lag §5.1 at `J = (0,1,3)`, the exact cell
`(A,A,C)` values are

```
q_S = 6527/648000,
q_g = 50431/648000 (cross-length) or 6289/43200 (same length),
gap = 686/10125 (cross-length) or 1372/10125 (same length),
n_0/z = 594772875/614656 (cross-length) or 594772875/2458624 (same length).
```

I recomputed all 64 cells (including the `G`/`T` patterns) for each pair:
`(A,A,C)` is the minimiser of `n_0` in every case, and the displayed values
are exact. With `z <= (13/5)u = 39/5` and
`N* >= B^4 u/(52500 L)` (`B = max(h,m) > L`), `n_0 <= 2^17 N*` holds with
margin. The hypothesis `|T| = 1` is missing in the note (R4): for `|T| >= 2`
the bound `z <= (13/5)u` fails already at `u = 3`, and the constant would
grow with `ln |T|`.

### 3.3 `2^23` and `2^35` (Corollary TriClass) -- PASS with R2, R3

Theorem Tri-c gives

```
n_0 <= L z max(441 Q_0 L/b_0^2, 27/b_0).          (*)
```

The note's step `n_0 <= mx L z` with `mx = max(441 Q_0/b_0^2, 27/b_0)`
is false: the first term in `(*)` carries `L^2`, not `L`. At `L = 10`,
`n_0/z = 45562500/17689` while `mx L = 1215000/931` (R2).

* `B > L`. Dividing `(*)` by `N* >= L^3 u/52500` and by `z <= (13/5)u`,

  ```
  n_0/N* <= (13/5) * 52500 * max(441 Q_0 L/b_0^2, 27/b_0) / L^2.
  ```

  The right side is decreasing in `L` and equals `33169500000/7448 < 2^23`
  at `L = 2`. So `C = 2^23` is correct.

* `B = L`. The note's route through `(X5-3)`, `N* >= 10^{-8} L u`, gives
  `n_0/N* <= (13/5) 10^8 max(441 Q_0 L^2/b_0^2, 27 L/b_0)`, which exceeds
  `2^35` already at `L = 2` (about `6.8 * 10^10`). So the displayed proof of
  the `B = L` half does not work (R3). The statement is nevertheless true:
  if `U < L` the header `L <= m <= U` rejects every candidate; if `U >= L`
  then `G' L^4 u <= n L`, i.e. `n >= G' L^3 u = 2^23 L^3 u`, and
  `n_0 <= (3393/10) L^2 u <= 2^23 L^3 u`. So the `B = L` claim holds for
  every `n >= 1`, in particular at `2^35 N*`. The split `B = L` /
  `B > L` is therefore unnecessary.

### 3.4 `2^60` (Theorem TriLag(b)) -- PASS

At `n >= 2^60 N*` with `B = 2L+12`, `(X5-2)` gives
`n >= 2^60 * 16 L^3 u/52500 >= 2^23 L^3 u`, hence `U >= L`. Then
`(U-disp)` (the audited psound-nonspread import of composition3 `X1'(3)`)
gives `B <= U`. Since `h = L+6 <= B`, Theorem Tri-a applies. The step
`2^23 <= 2^60 * 16/52500` is exact.

### 3.5 The `N*` upper bound

Lemma Upoly of psound-wide (`N*(B,L,2^-u) <= 4 B^4 (B+u)`) is **not used**
by the note, and no claim of the note depends on it: every constant here is
compared against a *lower* bound on `N*`. The upper bound is only relevant
to finiteness of `N*`, which is not in question (the merged `X5` notes give
both sides at `B = L`). No mismatch was found.

## 4. Theorem Tri-c and the class (PASS with R2-R4, R7)

* **Quantifier over `T`.** Theorem Tri-c and Corollary TriClass must
  require the separating coordinate `J` to belong to `T` and `|T| = 1`;
  otherwise the check never tests the separating cell and `z` is larger.
  The proof silently uses `z = (8+u) ln 2`. Repaired in the note (R4).
* **`|S| <= B`.** The corollary compares against `N*(B,L,2^-u)`, which is
  the benchmark's `N*` for truths of length at most `B`; the hypothesis was
  missing and is added (R7).
* **Non-vacuity.** The family gives a member for every `L >= 10`. For
  `L < 10` no member is exhibited; the corollary is conditional, so this
  is not a gap, but the `B = L` branch is not known to be non-vacuous.
* **`(P-sound)` for every truth in the class.** For a fixed pair in the
  class, `q_S <= Q_0` and `gap >= b_0/L` give `n_0` as above; the
  `B > L` case follows from `(X5-2)`, the `B = L` case from the header.
  Both are uniform in the pair because only `Q_0` and `b_0` enter.
* **`h = m = L`.** The note's `B = L` sentence is wrong: `B = L` forces
  `h = L` but says nothing about the candidate length `m` (the header is
  the only candidate-length restriction). Repaired (R3).

## 5. The TriObs pair (PASS)

I verified exactly, with my own code:

* both words are primitive and in distinct rotation classes;
* both are in `C_506(L)` for `L = 6` and `L = 7` (singleton width-`L`
  fibres, checked by complete Euler enumeration; a separate brute-force
  oracle over all words with the same letter multiset agrees with the
  Euler enumeration on samples at `L = 3..6`);
* every clean marginal at every coordinate set of size `<= 3` with span
  `<= L` agrees, and so does every noisy marginal (by invertibility of `K`,
  checked directly);
* at `J = (0,1,2,4)`, pattern `(C,C,A,C)`: `1/12` for `S`, `1/6` for `g`;
  the full order-4 profiles differ.

This is exactly what Proposition Quad claims. As an extra finite check
(not claimed by the note) the same facts hold for `L = 8,9,10,11,12`:
both words stay in `C_506(L)`, their triple profiles agree, and their
order-4 profiles differ. This strengthens, and does not contradict, the
note.

Theorem TriObs is stated no broader than proved: it is confined to checks
whose acceptance depends on the reads only through the triple counts and
on the candidate only through `m <= U` and the predicted triple marginals
(with a gate that accepts both). It does not rule out order-4 marginals,
growing-order checks, or every `O(nL)` method, and the note says so. The
argument is correct: with equal candidate marginals the acceptance events
for `g` and for `S` coincide on every read tuple, so `(P-complete)` forces
`Pr_S[accept g] >= 1 - 2^-u`, violating `(P-sound)`. At
`n >= 2^60 N*` the header `h <= U` is available by §3.4. The repair R5
does not affect this argument (the clean and the noisy candidate marginals
both coincide for the pair).

## 6. Theorem Tri-a / Tri-b and the `O(nL)` count (PASS with R5, R6)

* **`q_g` definition (R5).** §2.1 defines
  `q_g(J,x) = (1/m) # {i : g_i = x_0, g_{i+a} = x_1, g_{i+b} = x_2}`,
  which is the clean marginal `p_g`. But Theorem Tri-a asserts
  `g in [S] => q_g = q_S`, where `E qhat = q_S` is the *noisy* marginal;
  this is false with the clean `q_g`. Exact witness: the family at `L = 10`,
  cell `(C,A,C)`, has `q_S = 181/86400` and clean `q_g = 0`; at
  `n = 10^6`, `tau >= (sqrt(48)+3) z/n > 7.5 * 10^{-5}` is below the gap,
  so the truth is rejected with probability tending to one. Every closed
  form in §§3-5 and the note's own verifier (`block_B` calls
  `noisy_marginal` on both `S` and `g`) use the *noisy* `q_g`; the
  definition must say `q_g = K^{tensor 3} p_g`. Repaired.
* **Tri-a quantifiers.** After R5, the statement (for `h <= U`, every
  `n >= 1`, every rotation of `S`) is correctly quantified; `B` is unused
  beyond `h <= B`. The proof of the two cases of `sigma^2` is correct,
  including the lower empirical-variance bound of Lemma Z1.
* **Tri-b quantifiers.** Correct: every truth, every candidate with
  `m <= U`, every coordinate satisfying the explicit noncentrality
  condition. The constant comparison is exact
  (`sqrt(2)+sqrt(48) <= 17/2 < 21/2`, `2/3+sqrt(96)+3 <= 202/15 < 27/2`).
* **`O(nL)`.** For `|T| = O(1)`: one `O(L)` pass per read per triple for
  the 64 cells and their second moments; `q_g` is `O(m)` per triple, only
  after `m <= U`, and `m <= U <= (nL/(G'u))^{1/4} <= nL`; `U` is a binary
  search in `O(log n)` comparisons. The counters and rational comparisons
  fit `O(log n + log L)`-bit words. The `O(nL^3)` remark for all triples is
  correct.
  *Word-RAM observation (shared with psound-lag/psound-wide, not
  repaired):* `z = ln(4M/eps)` is not rational. An implementation fixes a
  dyadic `zt` with `z <= zt <= z + 2^-10`, computable to `O(log n)` bits in
  `O(log n)` word operations; the acceptance test is then the exact
  rational comparison
  `(|qhat-q_g| - 3zt/n)_+^2 <= 24(s^2+2zt/n)zt/n`. The proofs still go
  through with `zt` in place of `z`: `zt <= (13/5)u` holds with room (at
  `u = 3`, `zt < 7.64 < 7.8`), and the strict constant comparisons
  (`17/2 < 21/2`, `202/15 < 27/2`) absorb the `2^-10` change. The note
  states the exact-real convention and does not spell this out.
* **`L = 2` (R6).** For `L = 2` no triple `(0,a,b)`, `1 <= a < b <= L-1`,
  exists, so `T` is empty, `M = 0` and `z = ln(0)` is undefined. The
  theorems should say `L >= 3` (or define the empty-`T` check as the bare
  header test); all applications have `L >= 4`. Repaired.

## 7. Cross-check against merged statements

I read the merged notes and audits: psound-lag, psound-lag-audit,
psound-wide, psound-wide-audit, psound-nonspread, psound-nonspread-audit,
composition3-promise and composition3-audit, and the O7 section of
m2-gap-map-506.md. No merged statement is contradicted:

* psound-lag's Lemma Blind and its span-form Corollary are cited, not
  contradicted (the triple note's failed-approach (i)).
* psound-lag's Theorem TopLag (`2^43 N*` for the top lag pair) and the
  triple note's Theorem TriLag (`2^15 N*` for the top triple) concern
  different statistics; both can hold. The pair cell has
  `q = (L+118)/(3600(L+6))`, gap `98/(225(L+6))`; at `L = 10` that is
  `1/450`, `49/1800`, matching the lag audit.
* psound-wide's Proposition 4.1 (the same two-run family is primitive and
  in the class) is used as (Fam), and psound-wide's Theorem Obstruction
  concerns `Psi_W`/`Psi_N`, not `Psi_tri`. No conflict.
* psound-wide's Lemma Upoly is not used (§3.5).
* psound-nonspread's Theorem N (an identical-read-law cross-length pair at
  `L = 9`) is about a different pair and does not touch the triple note's
  census range `L <= 8`; the cross-length pair-marginal question remains
  open in both.
* psound-noncentral's Theorem R is consistent with the census's zero
  cross-length pair collisions.
* The lag-pair census columns reproduce psound-lag §6 on its range
  (`L = 3..6`), as the triple note claims.

**Shared defect, not a contradiction.** Merged psound-lag §2.1 has the
same clean-`q_g` definition; its §5.2 obstruction proof and its audit's
acceptance-event argument both use `q_g = q_S`. The obstruction's
conclusion is not affected at the level of the acceptance predicate (for
that pair the candidate-side data of `S` and `g` agree under either
reading), but the definition should be repaired there in a future packet.
I did not edit that branch.

## 8. Independent verifier and search

[`verify_506_psound_triple_audit.py`](verify_506_psound_triple_audit.py)
(no shared code with the audited verifier) checks:

* `[A]` `K K^{-1} = I` exactly over the four letters.
* `[B]` the Lemma TriCell clean tables and closed forms for `L = 10..300`,
  `q_S <= 181/86400`, gap `>= 931/(4500L)`, primitivity, and the exact
  difference numerator `6328`.
* `[C]` monotonicity of `441 q/(gap^2 L^2)` (hence the `24 L^2` bound for
  every `L >= 10`), `27/gap <= 131 L`, `z <= (13/5)u` for `u = 3..1000`
  from exact `ln 2` brackets, and the `2^15` comparison for every
  `L >= 10`.
* `[D]` the corrected TriClass arithmetic, the R2 witness, the corrected
  `B > L` ratio at `L = 2`, the failure of the `B = L` route, the header
  implication, and non-vacuity of the class on `L = 10..300`.
* `[E]` the four TriPairs: both memberships (when same length), all lag-pair
  marginal equalities, the best of all 64 triple cells, the exact values,
  and the `2^17` comparison.
* `[F]` Proposition Quad: primitivity, rotation classes, membership and
  triple/order-4 profile equality at `L = 6..12`, every clean and noisy
  triple marginal with span `<= L` at `L = 6,7`, and the order-4 values
  `1/12` vs `1/6` at `(0,1,2,4)`.
* `[G]` the `q_g`-definition witness and the same defect at the top pair
  cell of psound-lag.
* `[H]` the census table of the note for `L = 3..6` (and `L = 7,8` with
  `--extended`), reproduced by an independent Euler-circuit enumeration
  and an independent exact profile grouping; all eight columns match,
  including the `L = 8` row `128818, 4343, 3330, 0, 8659, 8, 0, 8`.
* `[I]` a brute-force membership oracle (all words with the same letter
  multiset and the same `L`-spectrum) agreeing with the Euler enumeration
  on samples at `L = 3..6`; the optional `--brute` mode additionally
  reproduces the class-word counts `680, 1416, 1788` at `L = 3,4,5` by
  exhaustive enumeration (13534 checks in that mode).

Extra search beyond the note's range: the census at `L = 9`, `h <= 12`
gives `7560` class words, `417` pair groups (`229` multi-rotation, `0`
cross-length), `675` triple groups (`1` multi-rotation, `0` cross-length,
and that group is order-4 separated). This is evidence only, but it
extends the no-cross-length-collision evidence to `L = 9`.

## 9. Repairs applied to the note

* **R1.** Lemma TriCell: the `q_S(L)-q_S(L+1)` numerator is `6328`, not
  `330L+6328`.
* **R2.** Corollary TriClass: the step `n_0 <= mx L z` is replaced by the
  exact `n_0 <= L z max(441 Q_0 L/b_0^2, 27/b_0)`, and the `B > L` ratio is
  recomputed (`33169500000/7448 < 2^23` at `L = 2`).
* **R3.** Corollary TriClass, `B = L`: the invalid `(X5-3)` proof is
  replaced by the header argument (`U < L` rejects; `U >= L` forces
  `n >= G' L^3 u >= n_0`), and the wrong sentence `h = m = L` is corrected.
* **R4.** `|T| = 1` and `J in T` are added to Theorem Tri-c, Corollary
  TriClass and Theorem TriPairs (the proof uses `z = (8+u) ln 2`).
* **R5.** §2.1: `q_g` is defined as the noisy marginal `K^{tensor 3} p_g`,
  with the exact witness showing that the clean reading breaks Theorem
  Tri-a.
* **R6.** `L >= 3` (nonempty `T`) in §2.1 and Theorems Tri-a/Tri-b/Tri-c.
* **R7.** `|S| <= B` added to Corollary TriClass.
* The note's verifier block `[H]` is updated to check the corrected `B > L`
  ratio and the header implication instead of the false `mx` intermediate
  (the number of checks is unchanged).
* The status line now points to this audit.

## 10. Ledger

**Question.** Is the unmerged triple-marginal result at
`de8e0c07` (leaf O7) correct: the exact top-triple cell and gap, the
`N*`-scaled constants, the explicit sound class, the order-3 pairs, the
order-4 obstruction, and the completeness/runtime statements?

**Result.** PASS with repairs R1-R7. The cell algebra is exact
(`q_S = (57L+6670)/(216000(L+6))`, `q_g = (57L+96046)/(216000(L+6))`,
gap `931/(2250(L+6))`), the `2^15`, `2^17`, `2^23` (`B > L`) and `2^60`
constants are correct, the `B = L` constant is correct by the header
(not by the displayed proof), TriObs is correct and correctly scoped, and
the census is reproduced exactly through `L = 8`. The only theorem that is
false as written is Theorem Tri-a, because of the clean-`q_g` definition
(R5); the intended noisy definition is what all formulas and the note's
verifier use.

**Epistemic class.** Independent audit (exact finite computation plus a
proof check); no Lean; the repaired note remains a research note, not a
milestone completion.

**Assumptions.** The #506 benchmark and scope lock; `epsilon = 1/20`;
the merged audited imports `(Z1)`, `(U-disp)`, `(X5-2)`, `(X5-3)`,
`(Fam)` at their stated scopes, with `c_B = 1/52500`.

**Evidence.** This note; `verify_506_psound_triple_audit.py` (13531 default
/ 13535 extended exact checks); the repaired `psound-triple-506.md` and
`verify_506_psound_triple.py`; the merged notes listed in §7.

**Failed approaches.** (i) Trying to make the `B = L` half of TriClass work
through `(X5-3)`: the ratio grows like `L`; the header is the right route.
(ii) Trusting the `mx L` intermediate: it is off by `L` in the first term.
(iii) Reading `q_g` as the clean marginal: the note's own verifier and every
closed form contradict it, and the truth fails at the family cell.
(iv) Searching for a cross-length triple collision at `L = 9`, `h <= 12`:
none found (evidence, not a proof).

**Recommended next packet.** (i) Order-4 marginals: the first order above
the TriObs obstruction, with a census for an order-5 obstruction pair.
(ii) Cross-length pair-marginal separation: a proof or a counterexample
beyond the census range. (iii) Propagate the `q_g` definition repair to
psound-lag. (iv) Sharpen the `N*` lower bound / `X5(5)` to remove the `L`
factor in uniform-constant comparisons. (v) An `O(mL)` decision for
`Phi_L`.

**Branch and commit.**
`research/506-s50-psound7audit-20261214`, based on
`origin/research/506-s50-psound7-20261214` at `de8e0c07` with
`origin/optimal-noisy` at `780d3273` merged; this audit note, the repaired
note and the two verifiers are committed there (signed; see branch
history).
