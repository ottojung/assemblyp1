# Independent audit of the ordered whole-read decoder note (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, PASS with repairs overall** (verdicts per item in
Section 1). Session 50, 2026-12-13, branch `research/506-s50-asymaudit-20261213`,
based on `origin/research/506-s50-x10asym-20261213` at `b671d9dc`. The audited
note [x10-asym-decoder-506.md](x10-asym-decoder-506.md) (its verifier
[`verify_506_x10_asym_decoder.py`](verify_506_x10_asym_decoder.py)) was written
by another worker; this auditor wrote none of it. Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion, no general lower bound.

Companion verifier of this audit:
[`verify_506_x10_asym_decoder_audit.py`](verify_506_x10_asym_decoder_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision; about eight
seconds). Recorded output is in Section 4.

The scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Definitions are those of
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (Definition P, Definition V, `C_506`, `N*`), audited in
[composition3-audit-506.md](composition3-audit-506.md). The piece decomposition
`(I-PIECE)` and the classes `A_dag`, `SUPERLIN`, `RES`, `COVER_anchor`, `H_R1`,
`NP1-home` are from [x10-decoder-506.md](x10-decoder-506.md) Section 2 and
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2. The
wholeread context is the **repaired and audited**
`docs/research/x10-wholeread-decoder-506.md` at `origin/optimal-noisy` =
`1cb7e820` (audit `docs/research/x10-wholeread-decoder-audit-506.md` on
`research/506-s50-wholeaudit-20261213`, PASS with repairs R-1 to R-14; neither
file is in its repaired form on this branch).

## 1. Verdicts per item

| # | Item checked | Verdict |
|---|---|---|
| 1 | Every statement and proof (Lemmas 2.1-2.3, 3.1, 3.2, 4.1, 4.2, 5.1, 5.2, 7.1, Corollary 4.3, Theorems 6.1, 7.2, Proposition 8.1) | **PASS with repairs** (F-1, F-2, F-3, F-11) |
| 2 | Exact means, variance and Bernstein constants | **PASS with repairs** (F-4; means and Bernstein arithmetic exact) |
| 3 | Slice `(P-sound)` covers every length-`L` truth, including truths outside `H_q`, against Definition P/V | **PASS** (minor exposition repair F-11) |
| 4 | Worst-case `O(nL)` including preprocessing, anchoring, output | **PASS with repairs** (F-9, F-10) |
| 5 | Only audited imports at audited scopes; `x10-wholeread-decoder-506.md` cited in its repaired form (literal words, corrected Theorem O scope) | **PASS with repairs** (F-5, F-6, F-7; the citation sub-item fails as written) |
| 6 | `N_q <= 10^13 N*` from the audited `N*` lower bound | **PASS** |
| 7 | Status lines do not overstate | **PASS with repairs** (F-8, and F-1's "every m") |

Verdicts for the specific constants named in the packet:

| Claim | Verdict |
|---|---|
| `E[Z] = +-2744/3375` | **PASS** exact |
| `E[F_{g'}] = L y0^3 + 9 y0^2 d + 4 y0 d^2` (`269/4320` at `L = 402`) | **PASS** exact |
| `Var(F) <= 2.2 L` (packet/commit-message paraphrase) | **FAIL as a strict constant**: the exact value is `2143527953/972000000 = 2.205275... > 2.2`. The note's own `<= 500 L` is valid |
| Bernstein exponent `n/(44500 L)` | **PASS** (valid, very loose: the exact coefficient is `9/400060` per `n/L`) |

## 2. Findings and exact repairs

### F-1 (`m >= 3` must be `m >= 9`)

Lemma 2.2, last sentence (line 178): "For `m >= 3` every gap is `>= 9`."
Lemma 2.3 (line 189): "For every `m >= 3` the cyclic `9`-mer spectra agree"
with the closed form `D_3(L)`. Section 0 consequence 2 (line 89): "equal exact
`9`-mer spectra for every `m`".

The smallest gap is `m`, so isolated `C`'s need `m >= 9`, and `D_3(L)` contains
`L - 27` copies of `A^9`, which is negative for `m = 3` (`L = 18`). The audit
verifier [B] checks `m = 3, 4, 8`: the minimum gap is `m < 9` and
`D(S_m) != D_3(L)`; at `m = 9` the identity
`D(S_m) = D(T_m) = D_3(L)` holds. (The equality `D(S_m) = D(T_m)` itself
happens to hold at the checked small `m`, but it is not proved there.)

**Repair.** Lemma 2.2: "For `m >= 9` every gap is `>= 9`." Lemma 2.3:
"For every `m >= 9`". Section 0: "for every `m >= 9`". Nothing downstream
changes: `H_q` uses `m >= 67`.

### F-2 (Lemma 5.1 needs a bound on the number of `C`'s)

Lemma 5.1 (lines 321-328) is stated "For every word `S` of length `L` and every
`g` with distinct positive offsets", but its proof uses
`sum_r 1_{S_{r+i}=C for all i in T} <= |C_S| = 3`, i.e. exactly three `C`'s.
The statement is false without that hypothesis. For a constant truth
`S = a^L` the read law factorizes, `q(y) = prod_i K(a,y_i)`, and
`E[F_g^2] = L sum_d x0^{|{0,u,v} u {d,d+u,d+v}|}` exactly. With `L = 402`,
`g = (0,1,2)` this is `3806012890917/32000000`, while the note's sharp bound
`L^2/60^6 + 3(x0^6-y0^6)L` is only `1148930987297/1296000000`; with `L = 3000`
it is `84696351813/12800`, while even the weakened `L^2/60^6 + 500 L` is
`7776000001/5184`. Audit verifier [F].

**Repair.** Add to Lemma 5.1 (and to the standing hypothesis of Lemma 5.2):
"with at most three `C`'s" (or `|C_S| = 3`). Every application has exactly three
`C`'s: the family words in Theorem 6.1 and `S = A^{L-3}C^3` in Theorem 7.2 (after
Lemma 7.1). Under that hypothesis the proof is correct, including the
multiset bookkeeping `binom(6,j)` for the six points counted with multiplicity.

### F-3 (Lemma 7.1 is ill-posed as stated)

Lemma 7.1 (lines 410-422): "Let `g` be `A^{L-3}C^3` with all gaps `>= 9` ... Then
`S = A^{L-3}C^3` and all its gaps are `>= 9`." As a literal word,
`A^{L-3}C^3` has the three `C`'s consecutive, i.e. gaps `(1, 1, L-2)`, which are
not all `>= 9` for `L >= 3` (audit verifier [G]); the hypothesis is
unsatisfiable and the conclusion is self-contradictory. The proof actually
uses only that `D(g)`'s support is `A^9` plus the nine single-`C` junction
types, which holds for every word with exactly three `C`'s and all gaps
`>= 9` - in particular for every family word `S_m`, `T_m` with `m >= 9`.

**Repair.** Restate: "Let `g` be a circular word of length `L` with exactly
three `C`'s and all cyclic gaps `>= 9`, and let `S` be a circular word of
length `L` with `D(S) = D(g)`. Then `S` has exactly three `C`'s and all its
cyclic gaps are `>= 9` (so `S` is a rotation of `A^{L-3}C^3` read as `L-3`
copies of `A` and three of `C`)." The proof is unchanged. Theorem 7.2 applies
the lemma to a family word, so the repaired statement is the one used. Audit
verifier [G] checks at `L = 30` that a three-`C` word `S` satisfies
`D(S) = D(g)` iff all its gaps are `>= 9` (100 words, no others).

### F-4 (the variance constant is not `2.2`)

`3((19/20)^6 - (1/60)^6) = 2143527953/972000000 = 2.2052756718... > 2.2 = 11/5`
(audit verifier [D]). The note itself states only `<= 500 L`, which is valid;
the commit message `b671d9dc` ("`Var(F) <= 2.2 L`") and the packet summary
repeat an invalid strict constant.

**Repair.** Quote the exact fraction, or `<= 2.21 L`. No proof changes: the
Bernstein input `Var(phi) <= 2000 L` uses `500 L`.

### F-5 (`C3neq` is an interpretation, not an audited definition)

Proposition 8.1's proof (line 463) derives `SUPERLIN` from
"`C3neq` (count-3 non-equilateral ...)". The repaired wholeread note records
this reading as `(I-C3)`: **context, interpretation** - "`SUPERLIN`'s component
definitions are not spelled out in the audited sources" - and states piece
membership independently of it. The pairlist note
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) Section 4 and its
audit do define and analyse the count-3 non-equilateral pair class, and the
[superlin audit](x10-superlin-audit-506.md) accepts `C3neq = ` count-3
non-equilateral, so the reading is well supported - but it is a reading.

**Repair.** Label the step "(under the reading `(I-C3)`, as in
`x10-wholeread-decoder-506.md`)". Without the reading the pair is still in
`H_10 \ (COVER_anchor u A_dag u H_R1)` and hence in one of the two open pieces
`(RES \ H_R1)` or the middle one; the specific middle-piece claim needs it.

### F-6 (`D_p >= 4` for all `m` is only verified at two instances)

Proposition 8.1 (line 463) asserts
`D_p(S) = 6 - 2N_pair(p) >= 4` for every divisor `p` with `5p^2 < L`,
citing verifier [I] - which only checks `m = 67, 100`.

**Repair.** Add the general one-line argument: for `m >= 2`,
`5p^2 < 6m` and `p >= m` would give `5m^2 <= 5p^2 < 6m`, i.e. `5m < 6`,
false; so `p < m`, hence `p` is not a multiple of `m` mod `6m`, hence
`N_pair(p) = 0` and `D_p(S) = 6`. Audit verifier [H] checks `p < m` and
`N_pair(p) = 0` for every divisor case with `5p^2 < L` at all `m = 67..300`
(1501 cases) and the inequality for `m = 2..10000`. The step
"one defect gives `D_p <= 2`" is also correct (a single defect changes at most
the two period constraints at `x = j` and `x = j - p`).

### F-7 (stale citation of the wholeread note; `Theorem O` scope)

`(I-WR)` (line 121), Section 8 (line 471) and Section 9 (lines 503-508) cite
[x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md) at `c7d88ec3` as
**unaudited**. That note has since been audited, repaired and merged
(`1cb7e820`): the mirror depth is now Theorem B item 3 (not "Theorem B2"),
and `Corollary B3`/`Theorem A` are the audited statements. Separately,
`Theorem O` of [x10-superlin-506.md](x10-superlin-506.md) is an `L = 402`
statement (the pair with gaps `(67,201,134)`); it cannot be cited for the whole
family.

**Repair.** Replace the citation by the repaired note (audited at `1cb7e820`),
"Theorem B item 3" for the mirror depth and "Theorem A" for the reversal
identity; scope `Theorem O` to `L = 402` (`m = 67`). Also `(I-WR)`'s phrase
"every fact used here is re-proved from scratch in Sections 2-8" should say
"every fact used in a proof", since the `L/2` mirror depth is quoted as context
only.

### F-8 (Section 0 consequence 1 overstates the interface)

"the two clauses above are the two `X10'` obligations of composition3 Section 4
on that subfamily, with constants `c_q = C_0 = 10^13`" (lines 83-88). The
`(P-sound)` clause proved here is the **slice** `B = L` only, and the `X10'`
`(P-complete)` obligation is on the full `H_10`, not on a subfamily.

**Repair.** "the `(P-complete)` obligation on the subfamily `H_q` and the
`(P-sound)` obligation on the slice `B = L`, with `c_q = C_0 = 10^13`".

### F-9 (the `ln L` gate is not specified exactly)

Branch step 1 tests `n < 10^5 L (u + ln L)`. `ln L` is irrational for most `L`;
the note does not say how the gate is evaluated in the word-RAM model, and a
wrong rounding could run the branch below the proved threshold.

**Repair.** Specify an exact integer comparison, e.g. abstain unless
`n >= 10^5 L u + ceil(10^5 L ln L)`, evaluated with a certified rational upper
bound for `ln L` (the `atanh` series bound used elsewhere in this project).

### F-10 (verifier payload cap)

`check_A` step 1 (Section 3.3) scans the certificate payload. To be
`O(nL)` on *every* input as Definition V requires, it must reject an
oversized payload in `O(1)` (a length test) before scanning; the branch's own
payloads are `O(L)`, so this is a specification detail.

**Repair.** Add "first reject if the payload has more than `L` entries".

### F-11 (minor exposition repairs in the two main proofs)

* Theorem 7.2: the case `|C_S| != 3` is not spelled out. If `S` has not three
  `C`'s, the event "`G` holds and a verified wrong `(g,payload)` is emitted" is
  empty (Lemma 7.1), so only `Pr[G^c]` is paid; if `S` has three `C`'s, Lemma 5.2
  applies. As written the proof applies Lemma 5.2 (hence Lemma 5.1, F-2)
  without saying which case it is in.
* Theorem 6.1: "the branch emits the family word `g = S`" - for `S` an
  arbitrary rotation in `H_q`, the branch emits the literal representative
  `S_m` (resp. `T_m`), which is a rotation of `S`, not `S` literally. The
  probability estimate is right (the means are rotation-invariant), but the
  wording should be "`g` is a rotation of `S` (the literal representative)".
* Theorem 7.2: the case `L < 402` is trivial (`out_A` abstains at step 1) but
  not mentioned.
* `(I-FE)` is used at `n >= 14000 L(v+lnL)`, while Theorem A1 is stated at
  `n = ceil(14000 L(t+ln L))`; the extension to larger `n` is the monotone
  form of the same Bernstein bound and should be said in one line.

## 3. The load-bearing part: why the two theorems stand

Independently re-derived by this auditor; exact finite checks in the audit
verifier.

* **Means (Lemma 4.1).** With a uniform start the `x`-sum is trivial:
  `E[F_g] = sum_{y in Z_L} prod_{i in (0,u,v)} K(S_{y+i},C)`, which is a
  different summation order from the note's. Expanding gives
  `L y0^3 + 9 y0^2 d + y0 d^2 P(g) + d^3 N_3(g)`; the verifier checks this
  identity exactly and finds the same value at `m = 67, 100` for both truths
  and both candidates.
* **Separation (Corollary 4.3).** `P(g) = P(g')` always: the two orders have
  the same three pairwise differences up to sign and `N_pair(w) = N_pair(-w)`.
  Hence `E[Z] = d^3 (N_3(g) - N_3(g')) = d^3 = 2744/3375` on `H_q`; when
  `N_3(g) = 0` one gets `E[Z] <= 0 <= 6 y0 d^2 = 196/2250 <= 1/10`.
  `E[F_{g'}] = L y0^3 + 9 y0^2 d + 4 y0 d^2` (`269/4320` at `L = 402`).
* **Variance (Lemma 5.1).** For three-`C` truths the six-point expansion gives
  `E[F^2] <= L^2 y0^6 + 3(x0^6 - y0^6)L` and hence
  `Var(F) <= 3(x0^6 - y0^6)L = 2.205275... L <= 500 L`.
* **Bernstein (Lemma 5.2).** `Var(phi) <= 2 Var(F_g) + 2 Var(F_{g'}) <= 2000 L`,
  `|phi - E phi| <= 2f + 3 <= 3L`, `delta = 3/10`, so the exponent per `n` is
  `delta^2/(2(2000 L + 3L delta/3)) = (9/400060)/L >= (1/44500)/L`.
* **Exponent conversion.** `(400/178)(u+5) >= (u+2) ln 2` for every `u >= 3`
  (checked exactly with `ln 2 <= 7/10` for `u` up to 1999, and it is linear),
  and `ln L >= 5` at `L >= 402` (`e^5 < 402`). Hence
  `2 exp(-(400/178)(u+lnL)) <= 2^{-(u+1)}`.
* **Scale.** `X5(3)` gives `N*(L,L,2^-u) >= 10^-8 L(u+lnL)` and `X5(1)` gives
  `N*(B,L,2^-u) >= N*(L,L,2^-u)`; `10^13 * 10^-8 = 10^5`, so
  `N_q = 10^5 L(u+lnL) <= 10^13 N*(B,L,2^-u)` for every `B >= L`. The
  `(P-complete)` constant is `c_q = 10^13` and the `(P-sound)` constant is
  `C_0 = 10^13`.
* **Slice `(P-sound)` coverage.** Theorem 7.2 quantifies over every `S` in
  `C_506` with `|S| = L`, not only `S` in `H_q`: the proof uses only
  `D(S) = Dhat` on the front-end good event, the verifier's checks
  `g in {S_m,T_m}`, `D(g) = expand(payload) = Dhat`, and Lemma 7.1, which forces
  three isolated `C`'s in `S` before the mean bound is applied. This is the
  correct slice `B = L` of Definition P's `(P-sound)`, since `C_506` has
  `|S| >= L`.
* **Work.** Branch: gate `O(1)`, one `(I-FE)` run `O(nL)`, the two anchored
  counts `O(L)` per read, `O(L)` comparison and output. Verifier: `O(L)` caps,
  one `(I-FE)` run, `O(L)` spectrum of `g`, `O(L)` per read for the statistic.

## 4. Finite verifier

`python3 docs/research/verify_506_x10_asym_decoder_audit.py` (standard
library and `fractions.Fraction` only; exact arithmetic; no randomness; no
floating point in any decision; about eight seconds). It independently checks:
[A] the channel algebra; [B] the mirror family at `m = 67, 68, 100, 200` and
the `m >= 9` threshold (F-1); [C] the mean formula by a different summation
order, `2744/3375` and `269/4320`; [D] the exact variance constant, that it
exceeds `11/5` (F-4), the Bernstein coefficient and the exponent inequality;
[E] every gap triple at `L = 30, 60, 120` with all six orders for the
`(P-sound)` mean bounds and `P(g) = P(g')`; [F] the counterexample to Lemma 5.1
(F-2) and a three-`C` sanity check; [G] the literal gaps of `A^{L-3}C^3` and
the Lemma 7.1 content at `L = 30` (F-3); [H] the `NP1-home` defect step for all
divisor cases at `m = 67..300` and the general inequality (F-6); [I] the
`L/2` mirror depth; [J] the scale and front-end arithmetic.

Recorded output 2026-12-13:

```
[ok] [A] K rows sum to 1
[ok] [A] K symmetric
[ok] [A] K M = I, M = 59/56 diag, -1/56 off
[ok] [A] lambda = 14/15
[ok] [B] m=67: L = 6m = 402
[ok] [B] m=67: S_m, T_m primitive
[ok] [B] m=67: [S_m] != [T_m]
[ok] [B] m=67: three C's, common gap multiset {m,2m,3m}
[ok] [B] m=67: distinct gaps, different gap cycles
[ok] [B] m=67: every gap >= 9
[ok] [B] m=67: T_m is a rotation of rev S_m
[ok] [B] m=67: D(S_m) = D(T_m) = D_3(L)
[ok] [B] m=68: L = 6m = 408
[ok] [B] m=68: S_m, T_m primitive
[ok] [B] m=68: [S_m] != [T_m]
[ok] [B] m=68: three C's, common gap multiset {m,2m,3m}
[ok] [B] m=68: distinct gaps, different gap cycles
[ok] [B] m=68: every gap >= 9
[ok] [B] m=68: T_m is a rotation of rev S_m
[ok] [B] m=68: D(S_m) = D(T_m) = D_3(L)
[ok] [B] m=100: L = 6m = 600
[ok] [B] m=100: S_m, T_m primitive
[ok] [B] m=100: [S_m] != [T_m]
[ok] [B] m=100: three C's, common gap multiset {m,2m,3m}
[ok] [B] m=100: distinct gaps, different gap cycles
[ok] [B] m=100: every gap >= 9
[ok] [B] m=100: T_m is a rotation of rev S_m
[ok] [B] m=100: D(S_m) = D(T_m) = D_3(L)
[ok] [B] m=200: L = 6m = 1200
[ok] [B] m=200: S_m, T_m primitive
[ok] [B] m=200: [S_m] != [T_m]
[ok] [B] m=200: three C's, common gap multiset {m,2m,3m}
[ok] [B] m=200: distinct gaps, different gap cycles
[ok] [B] m=200: every gap >= 9
[ok] [B] m=200: T_m is a rotation of rev S_m
[ok] [B] m=200: D(S_m) = D(T_m) = D_3(L)
[ok] [B] m=3: min gap = m = 3 < 9 and D(S_m) != D_3(L) (m >= 3 is not enough)
[ok] [B] m=4: min gap = m = 4 < 9 and D(S_m) != D_3(L) (m >= 3 is not enough)
[ok] [B] m=8: min gap = m = 8 < 9 and D(S_m) != D_3(L) (m >= 3 is not enough)
[ok] [B] m=9: D(S_m) = D(T_m) = D_3(L) (the correct threshold)
[ok] [C] m=67 truth S: y-sum mean = closed form for E[F_S]
[ok] [C] m=67 truth S: y-sum mean = closed form for E[F_T]
[ok] [C] m=67 truth T: y-sum mean = closed form for E[F_S]
[ok] [C] m=67 truth T: y-sum mean = closed form for E[F_T]
[ok] [C] m=67 truth S: E[F_S] - E[F_T] = 2744/3375 = 2744/3375
[ok] [C] m=67 truth S: E[F_T] = 269/4320 <= 1/10
[ok] [C] m=67 truth T: E[F_T] - E[F_S] = 2744/3375
[ok] [C] m=100 truth S: y-sum mean = closed form for E[F_S]
[ok] [C] m=100 truth S: y-sum mean = closed form for E[F_T]
[ok] [C] m=100 truth T: y-sum mean = closed form for E[F_S]
[ok] [C] m=100 truth T: y-sum mean = closed form for E[F_T]
[ok] [C] m=100 truth S: E[F_S] - E[F_T] = 2744/3375 = 2744/3375
[ok] [C] m=100 truth S: E[F_T] = 853/13500 <= 1/10
[ok] [C] m=100 truth T: E[F_T] - E[F_S] = 2744/3375
[ok] [C] m=67: E[F_{g'}] = 269/4320
[ok] [D] the sharp variance constant is 2143527953/972000000 = 2.205276 > 11/5 = 2.2
[ok] [D] 3((19/20)^6 - (1/60)^6) <= 500
[ok] [D] Bernstein exponent coefficient = 9/400060 = 9/400060
[ok] [D] 1/44500 <= 9/400060 (the note's rounded exponent form)
[ok] [D] 400/178 >= ln 2 (slope)
[ok] [D] (400/178)(u+5) >= (u+2) ln 2 for every u in 3..1999
[ok] [E] L=30: 10 triples x 6 orders: 18 noise (mean <= 1/10), 18 signalled (mean >= 7/10), 24 doubly anchored (|mean| <= 1/10)
[ok] [E] L=60: 595 triples x 6 orders: 1638 noise (mean <= 1/10), 1638 signalled (mean >= 7/10), 294 doubly anchored (|mean| <= 1/10)
[ok] [E] L=120: 4465 triples x 6 orders: 12978 noise (mean <= 1/10), 12978 signalled (mean >= 7/10), 834 doubly anchored (|mean| <= 1/10)
[ok] [F] L=402, S=C^L: E[F^2] = 3806012890917/32000000 > L^2/60^6 + 3(x0^6-y0^6)L = 1148930987297/1296000000
[ok] [F] L=3000, S=C^L: E[F^2] = 84696351813/12800 > L^2/60^6 + 500 L = 7776000001/5184
[ok] [F] L=6, a 3-C truth: brute-force E[F^2] = 76399/84375 <= L^2/60^6 + 500 L
[ok] [F] L=6: brute-force E[Z^2] = 766640177/864000000 <= 2000 L
[ok] [G] literal A^{L-3}C^3 at L=30 has gaps 1, 1, L-2 (not all >= 9)
[ok] [G] L=30: D(S) = D(g) iff every gap >= 9 (100 words, no other 3-C word)
[ok] [G] L=27: the equilateral 3-C word has 9 distinct rotations (not primitive)
[ok] [G] L=27: a word with 1 C's has 9*1 C-incidences in its 9-mer multiset
[ok] [G] L=27: a word with 2 C's has 9*2 C-incidences in its 9-mer multiset
[ok] [G] L=27: a word with 3 C's has 9*3 C-incidences in its 9-mer multiset
[ok] [G] L=27: a word with 5 C's has 9*5 C-incidences in its 9-mer multiset
[ok] [H] m=67..300: for all 1501 divisor cases with 5p^2 < L: p < m and N_pair(p) = 0 (D_p = 6)
[ok] [H] 5p^2 < 6m with p >= m is impossible for every m in 2..10000
[ok] [H] L=30, p=5, one defect at 7: D_p = 2 <= 2
[ok] [H] L=36, p=6, one defect at 0: D_p = 2 <= 2
[ok] [H] L=24, p=4, one defect at 23: D_p = 2 <= 2
[ok] [I] m=9: k-window multisets agree for k <= L/2 = 27
[ok] [I] m=9: they differ at k = L/2 + 1 = 28
[ok] [I] m=67: k-window multisets agree for k <= L/2 = 201 (sampled k)
[ok] [I] m=67: they differ at k = L/2 + 1 = 202
[ok] [J] 1e13 * 1e-8 = 1e5 (N_q <= 1e13 N*)
[ok] [J] 1e5 (u+lnL) >= 14000 (u+1+lnL) for u >= 3, ln L >= 5
[ok] [J] ln L >= 5 is available at L >= 402 (e^5 < 402)
OK: all audit checks passed (87 checks)
```

The audited note's own verifier also reruns clean here and its recorded output
matches byte for byte (130 checks, about ten seconds); its coverage is what
F-1 (no `m < 9` instance) and F-6 (only `m = 67, 100`) expose as finite
evidence where the note's text claims all `m`.

## Ledger

- **Question.** Independent audit of `x10-asym-decoder-506.md` (#506
  milestone 2, exactly `eps = 1/20`): every statement and proof, the exact
  means/variance/Bernstein constants, slice `(P-sound)` coverage of every
  length-`L` truth, worst-case `O(nL)`, audited imports and citations, the
  scale `N_q <= 10^13 N*`, and whether the status lines overstate.
- **Result.** **PASS with repairs** overall. The two main theorems stand:
  `(P-complete)` on `H_q = union_{m >= 67}([S_m] u [T_m])` at
  `N_q = 10^5 L(u+lnL) <= 10^13 N*`, and slice `(P-sound)` at `C_0 = 10^13`
  for every length-`L` truth. The exact constants are confirmed:
  `E[Z] = +-2744/3375`, `E[F_{g'}] = 269/4320` at `L = 402`,
  `Var(F) <= 3((19/20)^6-(1/60)^6)L = 2.205275... L` (not `2.2 L`),
  Bernstein coefficient `9/400060 >= 1/44500`. Repairs needed: F-1
  (`m >= 9`), F-2 (Lemma 5.1 needs `<= 3` `C`'s), F-3 (Lemma 7.1 restatement),
  F-4 (constant), F-5 (`C3neq` reading), F-6 (`D_p` general argument), F-7
  (repaired wholeread citation, `Theorem O` scope), F-8 (Section 0 wording),
  F-9 (`ln L` gate), F-10 (payload cap), F-11 (minor exposition).
- **Epistemic class.** Independent analytical audit with exact finite
  verification. The audit verifier is finite evidence for the listed
  instances; the counterexamples it contains (F-1, F-2, F-3) are exact and
  general (a counterexample at one instance refutes an all-parameter
  statement). The judgement that the repaired statements and proofs of
  Theorems 6.1 and 7.2 are correct is an analytical audit, not a kernel check.
  No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `B = L`
  slice for `(P-sound)`; primitive circular singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*`, Definition P and V as in composition3;
  audited imports at their audited scopes; the reading `(I-C3)` where noted.
- **Evidence.** Proofs re-derived by hand in Section 3; audit verifier output
  in Section 4 (87 exact checks); the audited note's own verifier rerun
  (130 checks, recorded output matches).
- **Failed approaches.** Treating the note's "for every word `S`" and
  "for `m >= 3`" as literally true (refuted by the exact counterexamples);
  treating `A^{L-3}C^3` as a literal word in Lemma 7.1 (the hypothesis is
  unsatisfiable); reading the packet's `Var(F) <= 2.2 L` as the sharp constant
  (it is `2.205275...`).
- **Recommended next packet.** The author of the note applies F-1 to F-11
  on its branch; then a re-audit of the two repaired statements (Lemma 5.1
  with the `<= 3` hypothesis, Lemma 7.1 restated) and of the updated
  citations. The scientific remainder is unchanged and is the note's own
  Section 9: `O(nL)` candidate generation for all of `A^{L-3}C^3` (or a whole
  piece), full `(P-sound)` at `B > L`, and the `NP1-home \ VC` piece.
- **Branch and commit.** Branch `research/506-s50-asymaudit-20261213`, based
  on `origin/research/506-s50-x10asym-20261213` at `b671d9dc`. This note and
  `verify_506_x10_asym_decoder_audit.py` are the only files added.
