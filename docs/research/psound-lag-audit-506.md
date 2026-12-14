# Independent audit of psound-lag-506.md (#506, milestone 2, leaf O7): PASS with repairs R-L1..R-L4

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-psound6audit-20261213`. The auditor wrote neither the
audited note nor its verifier. Audited source,
`origin/research/506-s50-psound6-20261213` at `1c1588d7` (its stated base is
`origin/optimal-noisy` at `d6733275`); this branch is based on that commit
and merged `origin/optimal-noisy` (at `17617c73` when this audit started)
into it first. Files audited:
[psound-lag-506.md](psound-lag-506.md) and
[verify_506_psound_lag.py](verify_506_psound_lag.py).

Companion independent verifier (auditor's code; it imports neither the
audited verifier nor any other branch verifier):

    python3 docs/research/verify_506_psound_lag_audit.py

It uses only the standard library, integers and `Fraction`, no randomness
and no floating point in any decision; it runs 19082 exact checks. No Lean,
no milestone completion, no benchmark lower bound is claimed or found here.
Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is
considered.

Context read first: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); on
`origin/optimal-noisy`, [m2-gap-map-506.md](m2-gap-map-506.md) §O7, the
self-check, cross-length (with audit and re-audit), non-spread,
noncentrality and wide notes with their audits; and the imports at their
sources: [composition3-promise-506.md](composition3-promise-506.md) §1.2,
§X1', §X5 with [composition3-audit-506.md](composition3-audit-506.md).

## 0. Verdict summary

Notation as in the audited note: `K(a,a) = 19/20`, `K(a,b) = 1/60`
(`a != b`), `lambda = 14/15`, `D_k(W)` the cyclic `k`-mer count vector,
`P_W^{(k)} = D_k(W)/|W|`, `p_W = P_W^{(L)}`, `q_W = K^{tensor L} p_W`,
`N*` the `B`-knowing minimax requirement, `U` the dispatch ceiling
`max{v in [0,n+L+1] : 2^23 v^4 u <= nL}`. "Pair at lag `k`" means the
2-coordinate marginal at `{j, j+k}`, which is a projection of `D_{k+1}`.

| # | Item | Verdict |
| --- | --- | --- |
| 1 | Lemma Blind: `D_k(g_L) = 2 D_k(S_L)` for every `1 <= k <= L-1`, and the `m`-normalisation behind "identical marginals" | **PASS**. Independently enumerated at `L in {10,11,12,13,17,20,25,30,40}` for every `k <= L-1` (no extra `k`-mers either), and at `L = 10..60` in the break search. `|g_L| = 2L+12 = 2(L+6) = 2|S_L|`, so `P_g^{(k)} = D_k(g_L)/|g_L| = D_k(S_L)/|S_L| = P_S^{(k)}` exactly; the hand proof by number of `C`s in a window is correct in all three cases |
| 2 | Corollary Blind: "normalised marginals of order `r` agree for `1 <= r <= L-1`; minimal order exactly `L`" | **PASS with repair R-L1**. False for "order" = number of coordinates: at `L = 4`, `J = {0,3}` is an order-2 marginal with noisy `(C,C)` values `61/18000` (`S_L`) vs `169/3600` (`g_L`); the minimal subset-size order is `2`, not `L`. It is true for "order" = span: every `J` with span `<= L-1` agrees (checked for all pairs and triples at `L = 4..10`), and span `L` differs. The application to lags `k <= L-2` and widths `<= L-1` is unaffected. Repaired in §3.2 and verdict item 2 |
| 3 | Top-lag cell: clean pair tables, `q_S(CC) = (L+118)/(3600(L+6))`, `q_g(CC) = (L+1686)/(3600(L+6))`, gap `98/(225(L+6))`, noise-floor variance | **PASS**. Re-derived exactly at `L = 10..40, 100, 200, 1000, 10^6` and for the audited pair (`1/450`, `53/1800`, `49/1800`). At the top lag `L-k = 1`, so the per-read variable is one Bernoulli indicator and its variance is `q(1-q) -> 3599/12960000`, i.e. `Theta(1)`: verified `var >= 1/4000` throughout and `var * L > 250` at `L = 10^6`. The note's correction of the merged heuristic remark is right (§3 below) |
| 4 | The `2^43` / `2^60` constants against the merged `N*` upper bound lemma | **PASS**. Exact rational re-derivation for `u in {3,4,10}` and `L = 10..300`: `441 q z/gap^2 <= 28uL^2`, `27z/gap <= 209uL`, `2^31 L^3 u <= 2^43 N*`, `2^23 L^3 u <= 2^60 N*` (using `N* >= 16L^3u/52500`). The `u`-dependence cancels, so the shipped `u = 3` check is representative. The audited `N*` upper bound `4B^4(B+u)` (Lemma Upoly) is not used and creates no inconsistency (§4) |
| 5 | Obstruction pairs: identical lag-pair marginals at every lag; membership in `C_506(L)`; primitivity; singleton fibres; scope of "no lag-pair check can be sound" | **PASS with repair R-L2**. All structural facts independently rechecked for `(AACACC, AACAACCACACC)` at `L = 4`, `(AACACC, AACACCAACCAC)` at `L = 5` and `(AACACC, AACCAC)` at `L = 4,5` (the last two both in class, same length 6, distinct rotation classes, `AACCAC` a rotation of the reversal, minimal subset-size order 3, triple counts exact). The §5.2 proof sentence "every pair-count statistic has the same value on every read tuple for both window laws" is **wrong** (the read laws differ at order 3 and pair counts are not functions of pair marginals), but the conclusion is correct by a different argument: under the truth `S`, the acceptance events for candidates `g` and `S` coincide when `q_g = q_S` and both headers pass. Repaired in §5.2. The corollary is correctly confined to lag-pair checks: it does not rule out triple marginals or every `O(nL)` method |
| 6 | Theorems Lag-a/Lag-b: quantifiers, and the `O(nL)` count | **PASS with repair R-L3**. Lag-a (truth `S`, `h <= U`, every `g in [S]`, every `n`) and Lag-b (every truth, every `m <= U` candidate, explicit noncentrality) are quantified correctly. The proof of Lag-a uses the empirical-variance **lower** bound `s^2 >= sigma^2/4 - 4z/n` from Lemma Z1, which Lemma Lag1 did not display; R-L3 adds it. The constants `21/2`, `27/2` are verified sufficient. Runtime `O(nL)` for `|K| = O(1)` is correct: `O(L)` per read per lag, `q_g` costs `O(m)` only after `m <= U`, and `m <= U <= nL`; the all-lags `O(nL^2)` remark is correct (the FFT aside is informal) |
| 7 | Consistency with merged statements | **PASS**. Proposition 4.1(iii) of [psound-wide-506.md](psound-wide-506.md) is strengthened (`k = 9` to every width `< L`), not contradicted; Theorem R of [psound-noncentral-506.md](psound-noncentral-506.md) is consistent (these read laws differ, `D_L` differs). One merged **heuristic** remark is contradicted and corrected: the "per-read variance `O(1/L)`" for the lag-`(L-1)` both-`C` marginal (psound-wide §4.3, gap map O7) is wrong; the variance is `Theta(1)`. The psound-wide audit had already labelled that remark heuristic (R-W7), so no proved merged statement is broken |
| 8 | Break search | **PASS**. No counterexample to Lemma Blind / span-`L` minimality was found (exhaustive over `L = 10..60` for the proportionality, `L = 4..10` for all pair and triple span-`<= L-1` marginals). The only break found is the subset-size reading of "order" (item 2) |

No item is a FAIL. The note's load-bearing new statements (Lemma Blind,
Lemma Cell, Theorems Lag-a/Lag-b/TopLag/AuditedPair) are correct. The two
substantive defects are the ambiguous/false "order" statement of Corollary
Blind and the wrong proof sentence in §5.2; both have exact repairs and
neither changes a proved theorem.

## 1. Lemma Blind and the `m`-normalisation

### 1.1 Independent enumeration

The audit verifier [A] recomputes, from the definitions,
`D_k(S_L)` and `D_k(g_L)` as cyclic `k`-mer multiplicities for
`L in {10,11,12,13,17,20,25,30,40}` and every `k = 1..L-1`, and checks

```
D_k(g_L)(w) = 2 D_k(S_L)(w)  for every k-mer w,  and no extra k-mer;
|g_L| = 2L+12 = 2 (L+6) = 2 |S_L|.
```

Hence `P_g^{(k)} = D_k(g_L)/|g_L| = D_k(S_L)/|S_L| = P_S^{(k)}` for every
`k <= L-1`. This is exactly the normalisation by `m` behind "identical
marginals": the identity is at the level of raw counts and the lengths
stand in ratio `2`, so the normalised marginals agree. The verifier also
rechecks `D_L(S_L)(A^L) = 6`, `D_L(g_L)(A^L) = 13` and `D_L(g_L) != 2
D_L(S_L)`.

### 1.2 Hand proof

The note's case analysis by the number of `C`s in a length-`k` window is
correct. For zero `C`s the `A`-run counts give `L+6-k` versus
`(L+13-k)+(L-1-k) = 2(L+6-k)` (using `k <= L-1`). For exactly one `C`, the
`A`-run of `S_L` has length `L+5 >= k-1` and each `A^j C A^{k-1-j}` occurs
once, while at each of the two `C`s of `g_L` both adjacent runs have length
`>= k-1` (the short run is `L-2`), so each pattern occurs twice. For at
least two `C`s, the two `C`s of `g_L` are at cyclic distance `L-1`, so a
length-`k` window contains both only if `k >= L`; `S_L` has one `C`.

### 1.3 Why the top lag is not blind

`D_{L-1}(g_L) = 2D_{L-1}(S_L)` holds, but the pair at lag `L-1` is a
projection of `D_L`, not of `D_{L-1}`: a pair `(i, i+L-1)` is exactly a
length-`L` window. At `k = L` the counts are not proportional, so the top
lag is not blind; this is consistent with Lemma Blind and with §4.

## 2. Corollary Blind: "order" must mean span (R-L1)

The statement as shipped says "the normalised marginals of order `r` ...
agree for every `1 <= r <= L-1`; the minimal order `r` at which they differ
is exactly `L`", and its proof says an order-`r` marginal "is determined by
`D_r`". That last claim is false for a coordinate set `J` of size `r` whose
span exceeds `r`: the window marginal at `J` is a sum of `D_span(J)` over
the extending patterns.

Explicit counterexample (audit verifier [B]). Let `L = 4`,
`S = A^9 C`, `g = A^16 C A^2 C`, and `J = {0,3}` (order 2, span 4). The
noisy `(C,C)` marginal is

```
S:  61/18000  = (L+118)/(3600(L+6)) at L = 4,
g: 169/3600   = (L+1686)/(3600(L+6)) at L = 4,
```

so the order-2 marginals at `J` do **not** agree; the minimal subset-size
order is `2`. At the same time every coordinate set of span `<= L-1`
agrees (checked exhaustively for all pairs and all triples at `L = 4..10`,
in the clean and noisy laws). The span-`L` difference is exactly the
top-lag `(C,C)` cell of Lemma Cell.

So the correct statement is the span one: the minimal span is exactly `L`.
The applications in the note -- lags `k <= L-2` (span `k+1 <= L-1`) and
short patterns of width `<= L-1` -- are unaffected. The repair R-L1 was
applied to §3.2 and to verdict item 2.

## 3. The top-lag cell, the gap and the variance

Lemma Cell was re-derived independently ([C]): for `L = 10..40, 100, 200,
1000, 10^6`,

```
P_S: AA = (L+4)/(L+6), AC = CA = 1/(L+6), CC = 0,
P_g: AA = (2L+9)/(2L+12), AC = CA = CC = 1/(2L+12),
q_S(CC) = (L+118)/(3600(L+6)),  q_g(CC) = (L+1686)/(3600(L+6)),
gap = 1568/(3600(L+6)) = 98/(225(L+6)).
```

Both `q`'s tend to `1/3600`; the gap is `Theta(1/L)`. At the top lag
`k = L-1` there is exactly one position in the read, so the per-read
variable is the single indicator and its variance is
`q(1-q) -> (1/3600)(3599/3600) = 3599/12960000`, which is `Theta(1)`. The
verifier checks `q(1-q) >= 1/4000` at every tested `L` and
`q(1-q) L > 250` at `L = 10^6`, so the variance is not `O(1/L)`.

This contradicts the merged remark of [psound-wide-506.md](psound-wide-506.md)
§4.3 (and the same remark in gap map O7) that the lag-`(L-1)` both-`C`
marginal has "per-read variance `O(1/L)`". That remark was explicitly
labelled heuristic in [psound-wide-audit-506.md](psound-wide-audit-506.md)
(R-W7: "should be labelled heuristic, not a proved separation"), so no
audited theorem is affected; the audited note's `Theta(1)` is the correct
value, and the gap map entry is corrected in the same commit as this audit.

The audited `L = 10` pair (`S = A^15 C`, `g = A^22 C A^8 C`) gives
`q_S = 1/450`, `q_g = 53/1800`, gap `49/1800`, also recomputed exactly.

## 4. The `2^43` / `2^60` constants and `N*`

Theorem TopLag's proof needs, at the separating cell, each term at most
`gap/2`:

```
n >= 441 q z / gap^2     and     n >= 27 z / gap,
```

and the header `2^23 (2L+12)^4 u <= nL`, which follows from
`n >= 2^31 L^3 u`. The verifier [D] checks, with exact `Fraction`s, for
`u in {3,4,10}` and `L = 10..300`:

```
441 q z/gap^2 <= 28 u L^2,   27 z/gap <= 209 u L,
28 u L^2 <= 2^43 N*_lb,      209 u L <= 2^43 N*_lb,
2^31 L^3 u <= 2^43 N*_lb,    2^23 L^3 u <= 2^60 N*_lb,
```

where `N*_lb = 16 L^3 u/52500 <= N*` is (X5-2) at `B = 2L+12 > L`. Every
inequality is linear in `u` on both sides, so `u = 3` is representative and
the shipped verifier's `u = 3` grid is not a restriction. `N*` is an
infimum; (X5-2) is a lower bound on it, which is the direction used.

The merged `N*` **upper** bound (Lemma Upoly, `N* <= 4B^4(B+u)`, audited
PASS with R-W4) is not used by this argument and creates no inconsistency:
it only says `2^43 N*` may be larger than `2^43 N*_lb`, while the rejection
is proved for every `n` above a threshold that `2^43 N*_lb` already
exceeds. The upper bound is used by the psound-wide obstruction at
`n ~ C N*` for the *other* checks (`Psi_W`, `Psi_N`); those are different
statistics, so there is no conflict with rejection of `Psi_lag` at
`2^43 N*`.

## 5. The obstruction pairs (R-L2)

### 5.1 Independent checks

The audit verifier [E] recomputes, without shared code:

* for `(S, g) = (AACACC, AACAACCACACC)` at `L = 4` and
  `(AACACC, AACACCAACCAC)` at `L = 5`: all 16 noisy pair-cell marginals
  agree at every lag `k < L` (the clean pair marginals agree, and `K` is
  applied cellwise); `g` is primitive; `S` has a singleton width-`L` fibre;
  `g`'s fibre has `4` classes at `L = 4` and `2` at `L = 5` (so `g` is not a
  class candidate); the minimal subset-size order is `3`; the differing
  triple at `(0,1,3)` has counts `1,0,1,1,0,2` for `S` and `1,1,3,1,1,3`
  for `g`; `D_L` differs;
* for `(S, g) = (AACACC, AACCAC)` at `L = 4,5`: both are in `C_506(L)`
  with singleton fibres, same length `6`, distinct rotation classes,
  `AACCAC` is a rotation of `reverse(AACACC)`, all lag-`k` pair marginals
  agree for `k < L`, the minimal subset-size order is `3`, and the triple
  counts are `1,0,1,1,0,2` vs `0,1,2,0,1,1`;
* the reversal-transpose identity of Lemma Rev on all binary words of
  length `2..9` for `k <= 5`.

### 5.2 The proof sentence

The shipped proof says: "The pair marginals agree, hence every pair-count
statistic has the same value on every read tuple for both window laws".
This is false: a within-read pair count at lag `k` is an average of
indicators whose *joint* law depends on higher-order marginals (the very
point of the obstruction is that the read laws differ at order 3), and the
pair counts are not determined by the pair marginals.

The conclusion nevertheless holds, by a simpler argument that does not
involve the window law of `g` at all. `(P-sound)` is a statement about
reads drawn from the truth `S`. A lag-pair check's decision is a function
of the reads and of `(m, q_g)`. If `q_g = q_S` coordinatewise and both
headers pass (`L <= m` and `h <= U`), then for every read tuple the
acceptance event with candidate `g` is the acceptance event with candidate
`S`. Hence `Pr_S[accept g] = Pr_S[accept S] >= 1 - 2^-u` by Theorem Lag-a,
so `(P-sound)` fails. R-L2 replaced the sentence; the conclusion is
unchanged.

### 5.3 Scope

The §5.2 corollary is confined to checks "whose acceptance event depends on
the reads only through the lag-`k` pair counts (`k < L`) and on the
candidate only through `m <= U` and the predicted pair marginals". It does
not rule out triple or higher marginals, nor every `O(nL)` method; the
note's §0 summary and its next-packet suggestions say so explicitly, and
the `L = 10` top-lag result in §4 is itself an example of a lag-pair check
that separates a different pair. This is stated no broader than proved.

## 6. Theorems Lag-a/Lag-b and runtime (R-L3)

**Lemma Lag1.** The statement's `s^2 <= 2 sigma^2 + 2z/n` and the mean
bound are Lemma Z1 at `b = 1` ([psound-nonspread-506.md](psound-nonspread-506.md)
§2.3, audited). Theorem Lag-a also uses the lower bound
`s^2 >= sigma^2/4 - 4z/n` (in Lemma Z1's conclusion, with the split
`n >= 16z` / `n < 16z` in its proof); it was missing from the display. R-L3
added it. With it, the two cases of Theorem Lag-a are correct: for
`sigma^2 >= 16z/n`, `24(s^2+2z/n) >= 6sigma^2 - 48z/n >= 3sigma^2 >=
2sigma^2`; for `sigma^2 < 16z/n`, the mean bound is
`< sqrt(32)z/n + (2/3)z/n < 7z/n <= tau` because `tau >= sqrt(48)z/n +
3z/n > 9z/n`.

**Theorem Lag-b.** The quantifiers (every truth, every candidate with
`m <= U`, every coordinate with the displayed gap) are correct; for
`m < L` the header rejects, so the bound is trivial. The constants are
sufficient: `sqrt(2)+sqrt(48) <= 3/2+7 = 17/2 < 21/2` and
`2/3+sqrt(96)+3 <= 2/3+49/5+3 = 202/15 < 27/2` (both exact rational
comparisons in [A]).

**Runtime.** For `|K| = O(1)`, per read per lag the `L-k` positions are
scanned once for the 16 cells and their second moments: `O(L)`. The
candidate side costs `O(m)` per lag only after `m <= U`, and
`U <= (nL/(2^23 u))^{1/4} <= nL`. `U` is found by binary search in
`O(log n)` exact comparisons. Hence worst-case `O(nL)` word-RAM for
`n >= 1`, including undersampled inputs (header rejects early). The
all-lags `O(nL^2)` remark is correct; the `O(nL log L)` FFT aside is
informal and not used.

## 7. Merged statements

* [psound-wide-506.md](psound-wide-506.md) Proposition 4.1(iii)
  (`D_9(g_L) = 2D_9(S_L)`) is **strengthened** by Lemma Blind to every
  `k <= L-1` (and `9 <= L-1` for `L >= 10`), not contradicted.
* [psound-noncentral-506.md](psound-noncentral-506.md) Theorem R
  (identical read laws force `D(g) = b D(S)`) is consistent: here
  `D_k` is proportional only for `k <= L-1` and `D_L` differs, so the read
  laws differ.
* The merged **heuristic** remark on the lag-`(L-1)` variance (psound-wide
  §4.3, gap map O7) is contradicted and corrected: variance `Theta(1)`,
  not `O(1/L)`. It was already labelled heuristic (R-W7). No proved merged
  statement is broken.

## 8. Break search

The verifier [G] and the other blocks search for a counterexample to the
main claims:

* `D_k(g_L) = 2D_k(S_L)` for every `k <= L-1` at every `L = 10..60` (none
  fails);
* normalised `k`-mer marginals at every width `<= L-1` (none fails);
* every pair and triple marginal of span `<= L-1` at `L = 4..10` (none
  fails); the span-`L` pair fails (this is the R-L1 finding, not a break of
  the intended span statement);
* every lag-pair marginal of the three obstruction pairs (all equal);
* the census at `L = 3..6` reproduced independently:
  `(680, 0, 85, 1)`, `(1416, 0, 135, 28)`, `(1788, 0, 153, 45)`,
  `(7648, 0, 451, 226)` as `(class words, cross-length profile groups,
  same-length groups, multi-rotation-class groups)`.

Trying to falsify the top-lag variance by exact computation fails: it is
exactly `q(1-q)`. Trying to read "minimal order" as subset size fails at
`r = 2` (the break above). No other claim was broken.

## 9. Repairs applied

On this branch, in `docs/research/psound-lag-506.md`:

* **R-L1** (§3.2, verdict item 2): Corollary Blind restated in terms of
  span; the subset-size counterexample at `{0,L-1}` is recorded.
* **R-L2** (§5.2): the false "same value on every read tuple" sentence is
  replaced by the acceptance-event argument.
* **R-L3** (§2.2): Lemma Lag1 displays the empirical-variance lower bound
  `sigma^2/4 - 4z/n <= s^2` used by Theorem Lag-a.
* **R-L4** (verdict item 3): the all-lags requirement is named as a
  sub-requirement, not as the whole of goal (1) of psound-wide.

The audited verifier `verify_506_psound_lag.py` was rerun unchanged: 27174
checks pass. The census tables and all finite values in the note are
reproduced independently.

## 10. Ledger

**Question.** Independent audit, before merge, of the #506 milestone-2
lag-marginal result (leaf O7) at exactly `epsilon = 1/20`: Lemma Blind and
its normalisation, the top-lag cell and gap, the `2^43`/`2^60 N*`
constants against the audited `N*` upper bound, the order-3 obstruction
pairs and their scope, the quantifiers of Theorems Lag-a/Lag-b, the
`O(nL)` count, and consistency with the merged notes.

**Result.** PASS with repairs R-L1..R-L4. Lemma Blind, the `m`
normalisation, Lemma Cell, Theorems Lag-a/Lag-b/TopLag/AuditedPair and the
obstruction pairs are correct. Corollary Blind as shipped is false for
"order" = subset size and correct for span (R-L1); the §5.2 proof sentence
is wrong though its conclusion holds (R-L2); Lemma Lag1 omitted the
variance lower bound it uses (R-L3); verdict item 3 mislabels a
sub-requirement as goal (1) (R-L4). No FAIL. The merged heuristic
"variance `O(1/L)`" is contradicted and corrected to `Theta(1)`.

**Epistemic class.** Independent audit of research-note proofs plus an
independent exact finite verifier; no Lean, no milestone completion, no
benchmark lower bound, no new theorem about the benchmark.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; the imports (X5-2), (U-disp),
(Fam) at their audited scopes; `u >= 3` (delta `= 2^-u`; the general
`delta` conversion is open, as recorded in O7).

**Evidence.** This note; `verify_506_psound_lag_audit.py` (19082 exact
checks); the shipped `verify_506_psound_lag.py` (27174 exact checks); the
merged notes and audits cited above; exact hand re-derivations of Lemma
Blind, Lemma Cell and the two threshold-term inequalities.

**Failed approaches.** (i) Reading "order" as the number of coordinates:
the order-2 marginal at `{0,L-1}` differs, so the literal statement fails.
(ii) Believing the §5.2 sentence that pair marginals determine pair-count
statistics on every read tuple: the read laws differ at order 3; the
correct argument only uses that candidate `g` and candidate `S` are
compared against the same reads. (iii) Treating the merged "variance
`O(1/L)`" remark as a proved fact: it is heuristic and wrong; the exact
variance is `Theta(1)`. (iv) Trying to find a span-`<= L-1` marginal that
differs for the family: none exists, exactly as Lemma Blind predicts.

**Recommended next packet.** (i) A triple-marginal (or higher) aggregated
check with a `B`-scaled separation at `C N*`, or an exact obstruction for
it; the pair obstruction here is at order 3, and the family's first
differing marginal is at span `L`. (ii) Decide whether pair marginals
separate every cross-length pair of class truths (the census has no
counterexample; there is no proof). (iii) An `O(mL)` decision for `Phi_L`.
(iv) A general-`delta` conversion for the `2^-u` statements.

**Branch and commit.** `research/506-s50-psound6audit-20261213`, based on
`origin/research/506-s50-psound6-20261213` at `1c1588d7` with
`origin/optimal-noisy` (`17617c73`) merged in. This note and
`verify_506_psound_lag_audit.py` are committed on it (signed; see branch
history); the repairs R-L1..R-L4 are in the preceding signed commit.
