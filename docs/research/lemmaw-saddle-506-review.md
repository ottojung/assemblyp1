# Independent audit of `lemmaw-saddle-506.md` (#506, milestone 2, O7): PASS with repairs R-SAD-1--R-SAD-8

Status: **audit review.** Session 50, 2026-12-17, branch
`research/506-s50-o7saddleaudit-20261217`, based on
`origin/research/506-s50-o7saddle-20261217` (tip `b83549b2`) with
`origin/optimal-noisy` merged in. It audits the note
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) and its finite verifier
[verify_506_lemmaw_saddle.py](verify_506_lemmaw_saddle.py), re-derives
every claim independently, and repairs the statements that are wrong in
the note (listed in §9; applied inline with dated markers).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`). Nothing
here changes the goal, claims milestone completion or claims a general
lower bound.

Independent audit verifier:
[`verify_506_lemmaw_saddle_audit.py`](verify_506_lemmaw_saddle_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier or
any other 506 verifier; `OK (2278 exact checks)` in about 8 s).

## 0. Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | Exact saddle evaluation (Lemma 1, Theorem S1) | **PASS** |
| 2 | `E[Q2(K)^2] = 722 L(L-1)` (Lemma 2) | **PASS** |
| 3 | Two-sided bounds (Theorem S2) | **PASS** |
| 4 | Per-read Hellinger rate and constants (Lemma 3, 4, Theorem S3) | **PASS with repairs** (R-SAD-1--R-SAD-4) |
| 5 | `n_L h^2 >= 27 L` and certificate closure (Corollary S4) | **PASS** |
| 6 | `(6.1*)` narrowing | **PASS with repairs** (R-SAD-6, R-SAD-7) |
| 7 | Scope, imports, no contradiction of merged theorems | **PASS** (R-SAD-8) |
| 8 | The packet verifier (1752 checks) | **PASS with repairs** |

AUDIT-STATUS: <<item 1 **PASS** (Lemma 1 and Theorem S1 re-derived by hand and recomputed exactly from the genome profile, L = 2..30); item 2 **PASS** (binomial central moments interpolated exactly and checked beyond the interpolation range, E[Q2^2] = 722L(L-1) as an exact polynomial identity); item 3 **PASS** (both two-sided bounds and the derived Theta(L^-2) estimates checked exactly, L = 2..50); item 4 **PASS with repairs** (R-SAD-1: `0.214/L^4` is not implied by `K1/179520 = 0.213575...`, the decimal must round down; R-SAD-2: the displayed chain gives only `2K1/L^4`, the stated `K1/(2L^4)` follows from the sharp upper bound; R-SAD-3: the `2e^{-80}` step only holds for `L <= 2.8*10^8`, monotonicity covers all `L >= 10^5`; R-SAD-4: the interior minimum `Q2 >= -19L-81` is needed and the rational factor is `9930.666...`, not `9930.55...`); item 5 **PASS** (`n_L = ceil(4 C0 B_L^4 (B_L+3))` from the audited (JNEAR) with `B_L = 2L+12`, `C0 >= 1` gives `n_L >= 128 C0 L^5` and `n_L h^2 >= 27 L`; the closure covers exactly the Hellinger and KL certificates for this pair, single coordinate and vector); item 6 **PASS with repairs** (the necessary direction `(6.1) => sup Gap >= 1/2` is correct; R-SAD-6: `sup Gap >= 3/4` does NOT imply (6.1) - LLT-1(ii) needs a `(7/8,1/8)` witness; R-SAD-7: the Gaussian comparison is false for product laws, `H_n -> 1` forces `TV_n -> 1` via `min(x,1) <= sqrt(x)`, and the float `L^2 S = 9826` is `673.0` at `L = 10^5`); item 7 **PASS** (O7 stays OPEN, E27 unchanged, no earlier audited theorem contradicted, imports at audited scopes; R-SAD-8: M5 is verified finite, not proved); item 8 **PASS with repairs** (1752 checks rerun OK, block counts [A] 630, [B] 27, [C] 236, [D] 12, [E] 507, [F] 18, [G] 322; 14 mutations tried, 10 killed; the exact `K1` is pinned by no check, the [E] `h2 <= Hk2` check is only the necessary direction, and the [E] pushforward check is repaired from `hiF >= lo-(a+b)` to the rigorous `loF >= hi-(a+b)`, count unchanged). Independent audit verifier 2278 exact checks, no shared code.>>

No item is a FAIL. Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. Item 1 - the exact saddle evaluation (Lemma 1, Theorem S1)

**Statement checked.** For the two-run pair at `w = A^L`, with
`R = P_0 - 2P_1 + P_2`, `Q = P_S` and `Q2(k) = 400(k-L/20)^2 - 360k - L`:
`Q/P_0 = (L+1120k+342)/(57(L+6))`,
`R/P_0 = (3136/3249) Q2/(L(L-1))`, hence
`S = sum_k R^2/Q = C_L E_{K~Bin(L,1/20)}[Q2(K)^2/(L+1120K+342)]`.

**Derivation checked by hand.**
- `P_1/P_0`: `[z^k] (19+z)^{L-1}(1+59z) = 19^{L-1-k} C(L-1,k) + 59 19^{L-k} C(L-1,k-1)`;
  dividing by `3 19^{L-k} C(L,k)` gives
  `(1/3)[(L-k)/(19L) + 59k/L] = (L + 1120k)/(57L)`.  (The note's displayed
  intermediate `(1/3)[19^{-1}(L-k)/L + 59k/L]` is right.)
- `Q/P_0 = (6 + L P_1/P_0)/(L+6) = (L+1120k+342)/(57(L+6))`.
- `R/P_0`: expanding `[z^k] (19+z)^{L-2}(1-z)^2` and dividing by
  `19^{L-k}C(L,k)` gives `(3136/3249)[A-38B+361C]` with
  `A = (L-k)(L-k-1)/(L(L-1))`, `B = k(L-k)/(L(L-1))`,
  `C = k(k-1)/(L(L-1))`, whose numerator is
  `L(L-1) + 400k^2 - 40Lk - 360k = Q2(k)`.
- `S1`: `R^2/Q = P_0 [(3136/3249)Q2/(L(L-1))]^2 57(L+6)/(L+1120k+342)`
  and `P_0(k) = C(L,k)(1/20)^k(19/20)^{L-k}`; `C_L` is the constant.

A subtlety I checked: `R(k)/P_0(k)` is a ratio of coefficients of two
*different* series (`[z^k] (P_0(z)(1-R(z))^2)` against `[z^k] P_0(z)`), so
the identity is not an evaluation of `(1-R)^2` at `k`; the binomial-ratio
computation above is the proof, and it is correct.

**Independent exact recomputation.** My verifier builds `P_d(k)` by its own
explicit integer polynomial convolution, builds `P_S(k)` from a direct
scan of the circular truth `S_L = A^{L+5}C`, and checks both ratios for
every `k` at `L = 2..24` (the packet checks `L = 4..24`), and checks
Theorem S1 against the direct rational sum `sum_k R(k)^2/Q(k)` for
`L = 2..30`. All pass. `Q` is the truth-`S` mismatch law, not the
candidate-`g` law, as stated.

## 2. Item 2 - `E[Q2^2] = 722 L(L-1)`

**Statement checked.** With `K ~ Bin(L,1/20)`, `W = K-L/20`:
`E W = 0`, `E W^2 = 19L/400`, `E W^3 = 171L/4000`,
`E W^4 = 19L/400 + 1083L(L-2)/160000`, and `E[Q2^2] = 722L(L-1)`.

**Proof checked by hand.** `Q2 = 400W^2 - 360W - 19L` (expand
`400(k-L/20)^2 - 360k - L`).  Squaring,
`Q2^2 = 160000W^4 - 288000W^3 + (129600-15200L)W^2 + 13680LW + 361L^2`,
and `E W = 0` drops the linear term.  Substituting the moments:
`160000(19L/400 + 1083L(L-2)/160000) = 7600L + 1083L^2 - 2166L`;
`-288000(171L/4000) = -12312L`;
`(129600-15200L)(19L/400) = 6156L - 722L^2`; plus `361L^2`.  Total
`(1083-722+361)L^2 + (7600-2166-12312+6156)L = 722L^2 - 722L`.  Correct.

**Independent check.** My verifier computes the four central moments exactly
at `L = 2..6`, interpolates them as degree-`<= 4` polynomials (a binomial
moment is a polynomial in `L` of degree at most `j`), verifies them at
`L = 7..60`, checks the standard closed forms, forms `E[Q2^2]` by exact
polynomial arithmetic and checks it equals `722L(L-1)`; it also sums
`E[Q2^2]` exactly at `L = 2..60`. The packet checks `L = 2..200`; both
agree. The note's remark "three values already prove the identity" is
valid only together with the degree-`2` bound, which holds because the
moments are polynomials in `L`.

## 3. Item 3 - the two-sided bounds (Theorem S2)

**Statement checked.**
`K1(L+6)/(L(L-1)(1121L+342)) <= S(L) <= K1(L+6)/(L(L-1)(L+342))`,
`K1 = 57*722*(3136/3249)^2 = 19668992/513 = 38341.115...`.

**Proof checked.** `0 <= K <= L` gives
`L+342 <= L+1120K+342 <= 1121L+342`; applying Lemma 2 to Theorem S1 gives
both bounds. The derived estimates:
`S >= K1/(1122L^2)` for `L >= 342` (uses `(L+6)/(L-1) >= 1` and
`1121L+342 <= 1122L`), and `S <= 8K1/L^2` for `L >= 2` (uses
`(L+6)/(L-1) <= 8`). Both are correct. `K1`'s two forms are equal
(`K1/1122 = 34.17...`, `8K1 = 306728.9...`).

**Independent check.** Exact `S` for `L = 2..50` satisfies both bounds (the
packet checks `L = 4..40`); the two derived estimates are checked at the
boundary and further instances. The bounds are loose (at `L = 24`,
`S = 1.7393` lies in `[0.0765, 5.693]`) but valid.

## 4. Item 4 - the Hellinger rate and the explicit constants

**Statements checked.** Lemma 3 (`P_g/Q <= 3/2` for `L >= 20000`),
Lemma 4 (pushforward correction `h^2 >= H_k^2 - (a+b)`,
`a+b <= 2e^{-L/1250}`), Theorem S3
(`K1/(89760L^4) <= H_k^2 <= K1/(2L^4)` for `L >= 20000`,
`K1/(179520L^4) <= h^2 <= K1/(2L^4)` for `L >= 10^5`).

**Proof checked.** `P_g/Q = 1 + u_L(R/P_0)/(Q/P_0)`; with Lemma 1 the
correction is
`(3136/3249) 57 (L+6) Q2/(L(L-1)(2L+12)(L+1120k+342))`. With
`|Q2| <= 361L(L-1)` and `L+1120k+342 >= L+342`, this is at most
`(3136/3249) 361 57/2/(L+342) < 9931/(L+342) <= 1/2` for
`L >= 19520`. Correct (the note's `9930.55...` is `9930.666...`; see
R-SAD-4).

Lemma 4: `F` is injective on `{k > K_L}`, so
`h^2 = sum_{k>K_L}(sqrt(P_g)-sqrt(Q))^2 + (sqrt a - sqrt b)^2` and both
correction terms are at most `a+b`; `a+b <= 2e^{-L/1250}` is the audited
(J10) per-read near bound, twice. Correct.

`H_k^2 <= chi^2` from `(sqrt p - sqrt q)^2 <= (p-q)^2/q` and data
processing; the lower sandwich from
`(sqrt p - sqrt q)^2 >= (p-q)^2/(2(p+q))` and `p+q <= (5/2)q`, giving
`H_k^2 >= chi^2/5`; then `u_L^2 >= 1/(16L^2)` (`L >= 6`) and
`S >= K1/(1122L^2)` (`L >= 342`) give `H_k^2 >= K1/(89760L^4)`. Correct.

**Repairs.**
- **R-SAD-1.** `K1/179520 = 0.213575...` does not imply `0.214/L^4`: the
  decimal was rounded up for a lower bound. The note now reads
  `0.2135/L^4`.
- **R-SAD-2.** The displayed chain `u_L^2 <= 1/(4L^2)`, `S <= 8K1/L^2`
  proves only `H_k^2 <= 2K1/L^4`, not the stated `K1/(2L^4)`. The stated
  bound is true: from the sharp `S` upper bound,
  `u_L^2 S <= K1/(4(L+6)L(L-1)(L+342)) <= K1/(2L^4)` because
  `2(L+6)(L-1)(L+342) = L^3 + 694L^2 + 3408L - 4104 >= L^3` for `L >= 2`.
  The proof text now uses this chain.
- **R-SAD-3.** `2e^{-80} < K1/(179520L^4)` fails for `L > 2.8*10^8`. The
  conclusion `2e^{-L/1250} <= K1/(179520L^4)` holds for every `L >= 10^5`
  because `e^{-L/1250}L^4` is decreasing for `L >= 5000` and the
  inequality holds at `L = 10^5`.
- **R-SAD-4.** `|Q2| <= 361L(L-1)` needs the interior minimum: the vertex
  value is `-19L-81 >= -361L(L-1)` for `L >= 2`. (The packet verifier only
  tests `L >= 20000`; my verifier checks all `L = 2..100`.)

**Independent check.** My verifier computes exact Hellinger brackets with
its own 40-digit `isqrt` bracketing at `L = 4..30`: `hi <= chi^2`,
`TV^2 <= lo`, `5 lo >= chi`, the rigorous pushforward bound
`loF >= hi - (a+b)`, and `L^4 H_k^2 in [1,100]` for `L = 10..30`. The
packet verifier covers `L = 4..60` with weaker (necessary-only) forms of
two of these; see item 8.

Note on the exactness of `H_k^2/chi^2 = Theta(1)`: at `L = 60` the
computed value is `L^4 H_k^2 = 92.93` while the asymptotic constant is
about `168` (`H_k^2/chi^2 -> 1/4`); the range `[1,100]` is a finite-range
statement, correctly verified only for `L <= 60`.

## 5. Item 5 - `n_L` and the closure of the certificate

**Statement checked.** With `B_L = 2L+12`,
`n_L = ceil(4C0B_L^4(B_L+3))`, `C0 >= 1`, `L >= 10^5`:
`n_L h^2 >= 27L`, hence `n_L H^2 > 9/16` for the single coordinate and the
vector, so the criterion `n H^2 < 9/16 => (6.1) false` of LLT-2 can never
be met.

**Proof checked.** `n_L >= 4C0(2L)^4(2L) = 128C0L^5 >= 128L^5`; with
`h^2 >= K1/(179520L^4)`,
`n_L h^2 >= 128K1L/179520 = (39337984/1438965)L = 27.338...L > 27L`. For
the vector, Hellinger distance is monotone under marginalisation and
`T(g_L)` contains `w = A^L` (verified). The KL variant: `KL >= H^2` and the
LLT note's KL criterion is `n KL < 9/32`, also impossible. Correct.

For `0 < C0 < 1` the same chain gives `27C0L`, as the ledger says.

**Independent check.** My verifier recomputes `n_L` with exact `ceil` for
`C0 in {1, 1/4, 7}` and `L` up to `20000` (`n_L >= 128 C0 L^5`), for
`C0 in {1, 10^6, 1/4}` (`n_L <= 5121 max(C0,1) L^5`), the constant
`128K1/179520 >= 27`, and `n_L h^2 >= 27L` at `L = 10^5`.

**Scope.** The closure is exactly "the Hellinger and KL certificates cannot
refute (6.1) for this pair". The note says so ("not a resolution of (6.1)
and not a general lower bound"), and it does not upgrade any leaf.

## 6. Item 6 - the `(6.1*)` narrowing

**Necessary direction: correct.** LLT-1(i) gives from a box (6.1) a vector
`ell` with `Pr_g[A >= ell] >= 3/4`, `Pr_S[A >= ell] <= 1/4`, hence
`sup_ell Gap(ell) >= 1/2`. So `sup Gap < 1/2` would refute (6.1).

**Sufficient direction: repaired (R-SAD-6).** The note claimed
`sup Gap >= 3/4 => (6.1)`. LLT-1(ii) needs a witness with
`Pr_g[A >= ell] >= 7/8` and `Pr_S[A >= ell] <= 1/8`. From
`Gap(ell) >= 3/4` one gets only `Pr_g[A >= ell] >= 3/4` and
`Pr_S[A >= ell] <= 1/4`. These are not equivalent, and the implication is
false for general survival functions: with `Pr_g[A = 1] = 4/5`,
`Pr_g[A = 0] = 1/5` and `Pr_S[A = 1] = 1/20`, `Pr_S[A = 0] = 19/20`, the
gap is `3/4` at every `t in (0,1]`, while at `t <= 0` both tails equal `1`
and at `t > 1` both are `0`: no `(7/8, 1/8)` witness exists (checked
exactly in the audit verifier). Whether the specific `A` admits such a
configuration is open and unproved. The note now states the sufficient
condition as the `(7/8, 1/8)` witness (Section 0, Section 5, Section 6
item 1).

**Evidence labelling: repaired (R-SAD-7).** The Gaussian parenthetical
("`n`-fold Hellinger tends to `1` while total variation stays bounded")
is false for product laws: `min(x,1) <= sqrt(x)` with
`E_Q[sqrt(dP/dQ)] = 1 - H^2/2` gives
`1 - TV_n <= prod_i (1 - H_i^2/2) <= exp(-n h^2/2) -> 0`, so `TV_n -> 1`
too. What is genuinely uninformative is the step to the scalar statistic
`A`, not the total variation of the product law. The float evidence
`L^2 S(L) = 9826` is also wrong (R-SAD-5): my recomputation gives
`405.4` at `L = 10`, `1579.5` at `L = 100`, exact `713.642` at
`L = 1000`, exact `692.515` at `L = 2000`, `676.5` at `L = 10^4`,
`673.0` at `L = 10^5`, `672.7` at `L = 10^6`, consistent with
`722(3136/3249)^2 = 672.66...`. All float/Gaussian statements are labelled
evidence and enter no proof; after the repairs this is accurate.

## 7. Item 7 - scope, imports and consistency with merged notes

- **O7 stays OPEN; no leaf upgraded.** The note's Status, Sections 0, 5, 6
  and the gap-map entry all say O7 stays **OPEN** and E27 keeps its label.
  No Theorem of the note claims Lemma W, a lower bound or milestone
  completion.
- **No earlier merged theorem contradicted.** In particular
  [lemmaw-llt-506.md](lemmaw-llt-506.md) LLT-1--LLT-4 (as audited in
  [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md) §0 with
  R-LLT-1--R-LLT-7) are consistent: the saddle uses (SD) of LLT-3, LLT-2's
  criterion (which it shows cannot be met here - no contradiction, since
  LLT-2 is an implication), and leaves LLT-4's `(H-cov)` open. The `(6.1*)`
  error of item 6 is a misapplication of LLT-1, not a contradiction of it:
  LLT-1(i) gives `(3/4, 1/4)` and LLT-1(ii) needs `(7/8, 1/8)`.
- **Imports at audited scopes.** (JS) LLT-1, LLT-2 and LLT-3/SD; (JMULTI)
  M1--M5 (M3 at `L >= 10^5` and `m' <= 2L+12`, M5 finite `L = 4..10`);
  (JNEAR) `B_L`, `n_L` and the (J10) near bound. All are used as stated.
  Minor: the four-word form is cited to the multi note's Section 0 but
  appears in its verifier block [B]; I verified it directly
  (`p_S = (6P_0+LP_1)/(L+6)`,
  `p_g - p_S = u_L(P_0-2P_1+P_2)` at `L = 4..6`).
- **R-SAD-8.** M5 is a finite exact table, not a proof; the bullet is
  relabelled.
- **Failed approaches.** The four listed are consistent with the record:
  the exponential route is replaced by the exact polynomial saddle; the
  Hellinger/TV certificate is closed by Corollary S4; mean-variance tests
  were already excluded (R-AUD3); the Gaussian box route is uncontrolled.

## 8. Item 8 - the packet verifier

`python3 docs/research/verify_506_lemmaw_saddle.py` reruns in about one
second with `OK (1752 exact checks)`. Instrumenting the count per block
gives [A] 630, [B] 27, [C] 236, [D] 12, [E] 507, [F] 18, [G] 322, which
sums to 1752 and matches the note's block list.

**Mutation testing** (copies outside the repository, each a one-line
change of a claimed constant):

| mutation | result |
|---|---|
| `722 -> 723` in `E[Q2^2]` | killed ([C]) |
| `3136/3249 -> 3137/3249` in `R/P_0` | killed ([A]) |
| `K1 = 19668992/513 -> 19668993/513` | **survived** |
| ratio bound `<= 1/2 -> <= 1/3` | killed ([D]) |
| `5 lo >= chi -> 4 lo >= chi` | killed ([E]) |
| `n_L >= 128 L^5 -> 129 L^5` | killed ([F]) |
| vector `20 lo >= chi -> 21 lo >= chi` | **survived** |
| vector `20 lo >= chi -> 100 lo >= chi` | **survived** |
| `S_formula == S_direct -> +1` | killed ([B]) |
| `L^4 hi <= 200 -> 20` | killed ([G]) |
| `hiF >= lo-(a+b) -> hiF >= lo` | killed ([E]) |
| `tv*tv <= lo -> tv <= lo` | killed ([E]) |
| `1120 -> 1121` in `Q/P_0` | killed ([A]) |
| `hi <= chi -> hi <= chi/2` | **survived** |

Ten of fourteen mutations are killed. The survivors are not vacuous checks
but slack ones: the exact value of `K1` is pinned by no check (the
two-sided bounds hold with slack), and the `[E]`/`[G]` Hellinger inequalities
hold with margin. The `[E]` check `loF <= hi` for `h^2 <= H_k^2` is only the
necessary direction (a sufficient check would be
`hiF <= lo`, which fails at `L = 4..24` with these 40-digit brackets); the
`[E]` pushforward check `hiF >= lo-(a+b)` was also only necessary, and is
repaired to the rigorous form `loF >= hi-(a+b)` (true at all
`L = 4..60`, also the form my verifier uses), with the check count
unchanged at 1752. The
verifier is substantive and not vacuous; the `K1` gap is a genuine (if
minor) weakness, and my audit verifier pins
`K1 = 57*722*(3136/3249)^2` exactly.

## 9. Repairs applied

- **R-SAD-1** (Theorem S3): `0.214/L^4` -> `0.2135/L^4`.
- **R-SAD-2** (proof of S3): corrected upper-constant chain.
- **R-SAD-3** (proof of S3): monotonicity argument for the
  `2e^{-L/1250}` correction.
- **R-SAD-4** (Lemma 3): interior-minimum line; `9930.55...` ->
  `9930.666...`.
- **R-SAD-5** (Section 3): float evidence `9826` -> the recomputed values
  (limit `672.66...`).
- **R-SAD-6** (Sections 0, 5, 6): sufficient condition is the
  `(7/8, 1/8)` witness, not `Gap >= 3/4`.
- **R-SAD-7** (Section 5): the Gaussian/product-TV parenthetical.
- **R-SAD-8** (Section 5): M5 labelled verified finite.
- **Verifier repair** (`verify_506_lemmaw_saddle.py` block [E]): the
  pushforward check `hiF >= lo-(a+b)` is replaced by the rigorous
  `loF >= hi-(a+b)`; the count is unchanged (`OK (1752 exact checks)`).

The note's Status line now records this audit. No O7 status, label or
imported theorem changed.

## 10. Ledger

**Question.** Is the coefficient-saddle note `lemmaw-saddle-506.md` (exact
saddle evaluation, `E[Q2^2] = 722L(L-1)`, `S = Theta(L^-2)`,
`H^2 = Theta(L^-4)`, closure of the Hellinger certificate) correct, in
scope and adequately verified?

**Result.** Yes, with eight repairs. Items 1, 2, 3, 5, 7 PASS; items 4, 6,
8 PASS with repairs (R-SAD-1--R-SAD-8). The main mathematical content is
correct: the exact saddle identity, the second moment, both bounds, the
`Theta(L^-4)` Hellinger rate and the impossibility of the LLT-2
certificate. The repaired errors are a rounded-up decimal, one defective
constant chain, a misapplied LLT-1 threshold, a false Gaussian analogy and
a wrong float value; none affects the closure conclusion, and none
changes O7's status.

**Epistemic class.** Independent audit (third-party recomputation, exact
where exact); verdicts proved-by-recomputation or proof-read for the
mathematical items, evidence-class for the float lines.

**Assumptions.** Scope lock; exactly `epsilon = 1/20`; the two-run pair at
`w = A^L`; `n_L`, `B_L` from the audited (JNEAR); the audited imports
(JS), (JMULTI) at their scopes.

**Evidence.** The packet verifier (1752 checks, mutated as tabulated);
the independent audit verifier (2278 exact checks, no shared code); the
per-item proof checks of Sections 1--6.

**Failed approaches.** None of the audit's own attempts failed; the
packet's failed approaches are correctly recorded (Section 7).

**Recommended next packet.** The joint-law comparison for `(6.1*)` at the
two-run pair (an exact lower-orthant/anti-concentration bound for `A`, or
an explicit `(7/8,1/8)` box), and `(H-cov)` via the middle-block formula.

**Branch and commit.** `research/506-s50-o7saddleaudit-20261217`, based on
`origin/research/506-s50-o7saddle-20261217` with `origin/optimal-noisy`
merged; this review, the audit verifier, the repairs and the gap-map
AUDIT-STATUS are committed there (signed; see branch history).

Overall for merge into `optimal-noisy`: **PASS with repairs**
