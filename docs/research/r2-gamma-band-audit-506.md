# Independent audit of the `gamma = 7/20` R2 band note (`r2-gamma-band-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-c7audit-20261211`, based on `origin/optimal-noisy` at
`0e88b67`. The auditor wrote neither the audited note nor its verifier. The
audited objects are `docs/research/r2-gamma-band-506.md` and
`docs/research/verify_506_r2_gamma_band.py`, fetched from
`origin/research/506-s49-clust735-20261211` at `f48e85d` (the note; the
verifier was added in `5db0e9b` on the same branch). The audited branch was
not edited.

Context read on `origin/optimal-noisy`: [r2-length-composite-506.md](r2-length-composite-506.md)
with [r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`B*`, `W_band`, Sec. 6 repairs); [r2-residual-band-506.md](r2-residual-band-506.md)
with [r2-residual-band-audit-506.md](r2-residual-band-audit-506.md)
(the `gamma = 7/20` gap lemma, the TV exponent repair, the `|S| >= 130`
repair, the `61/240` method boundary, the `F_L` family);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`,
`t0 = 3`, `nb = u+1`, A.2.1-A.2.8);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X8'`, `X5(2)` with `c_B = 1/52500`, `X5(3)`, `X2'(c)`);
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`LenCert`).

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2; exactly `epsilon = 1/20`; primitive circular
singleton own-length `L`-spectrum fibre truths, unknown `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; `N_A <= C N*` uniformly in `B >= L`,
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`). This audit settles no
milestone, supplies no estimator, proves no general lower bound and makes no
Lean claim.

Companion finite verifier:
[`verify_506_r2_gamma_band_audit.py`](verify_506_r2_gamma_band_audit.py)
(standard library only; independent re-implementation importing neither the
audited verifier nor any shipped verifier; exact integer/`Fraction`
arithmetic with series brackets for `e` and `ln 2`; 96 checks, ends
`r2-gamma-band audit checks passed`).

## 0. Verdicts

| # | Packet claim | Verdict |
|---|---|---|
| 1 | `Clust_gamma` capture uses the two-binomial law, not `Bin(L,p_avg)` | **PASS** (Sec. 2.1) |
| 2 | `q1 <= 2^{-211L/800+7}` for all `L >= 400` | **PASS** (Sec. 2.1), re-derived |
| 3 | `q2 <= 2^{-7L/50}` | **PASS** (Sec. 2.2), re-derived |
| 4 | Misassignment `p_ma <= 2^{-9L/25+8/5}` at `s = -3/2` | **PASS** (Sec. 2.3), exact three-point law re-enumerated |
| 5 | The strong `h q1 <= e^{-0.17L}` form is not needed at `t0 = 3` | **PASS with a qualification** (Sec. 2.4): the two displayed uses are correctly identified; the early-capture line also uses `q1`, but only needs the weaker form |
| 6 | Seed lemma, pruning and majority at `t0 = 3` | **PASS with stated repairs** (Sec. 2.5): the first-pass `M` bound should use the capture tail `q1`, not `p_ma`; the majority step needs the second-pass no-misassignment event (`M2 = 0`); the `R_j <= 2jh` concentration budget is not charged. All conclusions survive. |
| 7 | Guard `1000` with `Bcap` constant `1000` is infeasible at every scale | **PASS** (Sec. 3), with the finite-`u` ratio correction `384 C^3 (u/(u+1))^3` |
| 8 | `Bcap` constant `4000` is feasible and `N_q <= c_q N*` | **PASS** (Sec. 3): `N_q <= 860160000 N*` |
| 9 | `B_gamma` (P-complete) on `W_band^(7/20)` | **PASS** (Sec. 4.1) |
| 10 | `B_gamma` (P-sound) for every truth `|S| <= B`, in or out of the band | **PASS** (Sec. 4.2): the gap lemma is candidate-only, so Definition P's quantifiers are exactly covered |
| 11 | Branch work `O(nL)` | **PASS** (Sec. 4.3) |
| 12 | Newly covered set is exactly `{L >= 400, (7/20)L - 1 <= dmin < 2L/5 - 1}` | **PASS** (Sec. 5.1), set algebra |
| 13 | `61/240` route boundary | **PASS only as "the route fails below 61/240"** (Sec. 5.2); the wording "for `dmin/L <= 61/240` the `B*` gap route closes" is inverted/ambiguous and must be repaired |
| 14 | Remaining list (`L < 400`, `dmin < (7/20)L - 1` incl. `F_L`, `(C1)`-word) is complete | **PASS** (Sec. 5.3), with the wording repair of item 13 |
| 15 | The audited verifier's 286 checks test the claims they name | **PASS as a finite checker with partial checks** (Sec. 6): it runs and passes; several checks are weaker than their labels (full list in Sec. 6) |

Headline: **the `gamma = 7/20` band result stands after the repairs above.**
The two-binomial capture law, the three tail bounds, the misassignment mgf,
the `Bcap = 4000` repair and the Definition-P branch on `W_band^(7/20)` are
correct. The new proof of `Clust` at `t0 = 3` is sound, but two budget
lines use the wrong witness quantity (the first-pass `M` tail and the
majority cluster size) and one inherited budget (`R_j <= 2jh`) is not
charged; each repair stays inside the same `1/1000` allowances. The coverage
set identity is exact; the `61/240` sentence must be reworded. Full `X8'`
and milestone 2 remain open, as the audited note says.

## 1. Method

I re-derived the new mathematics from the definitions and the cited audited
statements before reading the audited verifier, then compared. The finite
constants were recomputed independently (my verifier blocks: A basics,
B capture, C duplicates, D misassignment, E seed product, F majority,
G branch constants, H gap constants, I coverage). I ran the audited verifier
separately: `python3 verify_506_r2_gamma_band.py` prints
`r2-gamma-band checks passed (286 checks)`. No claim below rests on agreement
between agents; each verdict is either a re-derivation in this note or an
exact finite computation in my verifier.

## 2. (Q1) `Clust_gamma` at threshold `ceil(L/4)`

### 2.1 The two-binomial capture law and `q1`

For a read `R_x` of window `x` and a read `R'_y` of window `y` at clean
distance `d = Hamming(W_x,W_y)`, Fact 3.3 gives mismatch probability
`29/300` on the `L-d` agreeing positions and `871/900` on the `d` differing
ones. So the Hamming distance is the sum of two independent binomials,
`Bin(d,871/900) + Bin(L-d,29/300)`, not `Bin(L,p_avg)`. This is audit A.2.1
of the `Clust` note, correctly applied.

With `k_L = ceil(L/4) <= L/4 + 1`, `r = 1/13` and Markov
`P(S <= k_L) <= r^{-k_L} E[r^S]`:

```
Ms = 1 - p0 + p0/13 = 296/325,   Md = 1 - pd + pd/13 = 104/975,
Md < Ms,  13^4 <= 2^15,  Ms <= 2^{-1/8},  Md <= 2^{-16/5}.
```

`Md < Ms` makes the bound decreasing in `d`, so the worst case is
`d = (7/20)L - 1`:

```
q1 <= 13^{L/4+1} Ms^{(13/20)L+1} Md^{(7/20)L-1}
   <= 2^{-211L/800 + 7}.
```

The exponent arithmetic is `-(13/20)(1/8) - (7/20)(16/5) + 15/16 = -211/800`
and the constant is `-1/8 + 16/5 + 15/4 = 273/40 <= 7`. **PASS.**

### 2.2 The duplicate-seed tail `q2`

`q2 = P(Bin(L,29/300) > k_L)`; with `r = 3`,
`q2 <= 3^{-k_L}(179/150)^L`, and `k_L >= L/4` gives
`q2 <= (3^{-1/4} 179/150)^L`. The integer form
`179^200 2^28 <= 3^50 150^200` proves the base at `L = 200`, hence for every
`L`; so `q2 <= 2^{-7L/50}`. **PASS.**

### 2.3 Misassignment

I re-enumerated the exact three-point law of
`D = dist(R,seed_y) - dist(R,seed_x)` from `q_a(a) = 19/20`,
`q_a(b) = 1/60` (all `4^3` triples, exact `Fraction`), for agreeing and
differing positions. The audited coefficient tuples are the law of `-D`
(the audited verifier's `coeffs` computes `[R != seed_x] - [R != seed_y]`),
so there is no sign error: at `s = -3/2`,
`P(D <= 0) <= E[e^{-3D/2}]`, and the per-coefficient upper bounds are
`e^{-3/2} <= 10/44` (from `e^{3/2} >= 44/10`) and `e^{3/2} <= 47/10`
(from `e <= 28/10`). The resulting mgfs are `Ue = 1.13449... <= 2^{1/5}`
and `Ud = 0.37636... <= 2^{-7/5}`, giving

```
p_ma <= Ue^{(13/20)L+1} Ud^{(7/20)L-1}
     <= 2^{-9L/25 + 8/5},
```

and `ln(mh p_ma) <= (299/4000 + 189/4000)L - (9/25)(2/3)L + (8/5)(7/10)
= -(59/500)L + 28/25 <= -46` at `L = 400`. **PASS.**

### 2.4 Is the strong form needed?

The audited `Clust` proof uses `h q1 <= e^{-0.17L}` in exactly two displayed
places in Lemma 3.4(a): to drop `min(1,2jhq1)` for `j <= 10Lt`, and to close
`(10Lt)! (2hq1)^{10Lt} <= e^{-L^2 t}`. At `t0 = 3` (so `10Lt = 30L`) the
proof here needs only `2jhq1 < 1` for `j <= 30L` and
`30L(ln(30L) + ln(2hq1)) <= -2L^2`, both implied by

```
ln(2hq1) + ln(30L) <= -(1243/12000)L + 28/5 <= -35  (L >= 400).
```

The exact tails confirm the strong form is genuinely false at the chosen
threshold `(L,k) = (400,100)`: `h q1 = 6.208e-29 > e^{-68}`; it holds at
`k = 98`. So the strong form cannot be imported at `L = 400`, and the weaker
form is enough. **PASS with a qualification:** the early-capture line
(audit A.2.5) and the "captured reads of `x`" expectation also use `q1`, but
only polynomially many times, and the weaker bound also suffices there; the
"exactly two places" is exact for the displayed uses of the strong form, not
for every use of `q1`.

A finite refinement (my verifier block B): under the correct two-binomial
law the strong form holds through `k = 98`, while `m q2 <= 1/48` first holds
at `k = 89`, so the strong form and the duplicate budget do overlap for
`k = 89..98` under the correct law. The residual audit's statement "with the
strong form there is indeed no overlap" was a single-binomial artefact. This
does not affect the audited note, which fixes `k_L = ceil(L/4) = 100` at
`L = 400`.

### 2.5 Seed lemma, pruning and majority: stated repairs

1. **First-pass misassignment bound.** The pruning paragraph bounds the
   total first-pass misassignments/duplicates by
   `E M <= m(h p_ma + q2)`. The first pass captures a read when it is within
   `k_L` of a seed, whose probability is the capture tail `q1`, not the
   nearest-seed comparison `p_ma` (`q1` is far larger; at `L = 400`,
   `q1(100) = 3.8e-36` while the `p_ma` mgf bound is `~2e-45`). With `q1`:
   `ln(m h q1) <= 0.07475L + 0.04725L - 0.17583L + 4.9 = -0.05383L + 4.9`,
   so at `L = 400`, `E M <= e^{-16.6} + m q2 <= 2e^{-7.43}` (the `q2` term
   dominates) and `P(M >= 15L) <= 1/1000` still holds.
2. **Majority cluster size.** "A surviving cluster has `>= 30L` reads on the
   good events" is justified only if the second pass has *no*
   misassignment: with `E M2 <= e^{-46}`, Markov gives `P(M2 >= 1) <= 1/1000`,
   and then every cluster is exactly its `J_x >= 30L` own reads. If one
   instead uses only the first-pass event `M <= 15L`, the cluster has
   `>= 15L` reads, and the majority exponent is `(81/200)(15L) = 6.075L`,
   which still beats the union over `hL` positions (`<= 0.06475L`) by more
   than `6L` (my verifier block F). The note should say which event it uses;
   the conclusion holds either way.
3. **The `R_j <= 2jh` concentration.** The audited Lemma 3.4 absorbs the
   event that the `j`-th read of `x` is processed after more than `2jh`
   total reads. The six `1/1000` budgets of the audited note do not charge
   it. It is `e^{-Omega(L)}` (a Chernoff bound over `j <= 30L` geometric
   sums), so it changes nothing, but it should be listed.

With these, the six budgets are `< 1/48`. **PASS with the stated repairs.**

## 3. (Q2) The length guard: `Bcap` constant `4000`

The branch's `m'` guard is `m' L >= 1000 Bcap^3`, and `Bcap` is the
maximiser `max{b : C b^4 u <= nL}` at constant `C`. At a completeness scale
`n = Theta(B^4(u+1)/L)`, `N_A = n_b/2 + O(1)` and `m' ~ 2N_A/U`, so

```
m'/(Bcap^3/L) -> 2*192^{1/4} (C u/(2(u+1)))^{3/4},
ratio^4 = 384 C^3 (u/(u+1))^3.
```

The note displays the `u -> infinity` form `384 C^3`. The finite-`u` factor
`(u/(u+1))^3` is at least `(3/4)^3` (the worst case is `u = 3`):

* `C = 1000`: `ratio^4 <= 384*1000^3 < 1000^4` for every `u >= 3`, so the
  guard fails eventually at every scale constant. **The infeasibility claim
  is PASS.**
* `C = 4000`: `ratio^4 >= 384*4000^3*(3/4)^3 = 1.0368e13 >= 1000^4`, so the
  guard is satisfiable. The exact chain in the note,
  `1000^4 101^3 <= 6^4 150000^3`, is an independent proof at the
  completeness scale and it passes (my verifier block G).

Read count: `N_q = ceil(6144 B^4(u+1)/L) <= 16384 B^4 u/L`, and `X5(2)`
gives `N* >= B^4 u/(52500 L)` on `B > L`; hence
`N_q <= 16384*52500 N* = 860160000 N*`. **PASS.** The note's check
`384*4000^3 >= 1000^4` is the `u -> infinity` form; it should be replaced by
the exact `u = 3` form above, which still passes.

## 4. (Q3) The branch `B_gamma` under Definition P

### 4.1 (P-complete)

Home class `W_band^(7/20)`: `L >= 400`, `dmin >= (7/20)L - 1`, `6L/5 <= h < K`.
Per block `n_b >= 6144 B^4/L - 1`, `N_A >= 192 B^4/L`, so `U >= B >= h`,
`E J_x = m/h >= 60L`, and `Clust_gamma` recovers the exact windows with
failure `<= 6/1000`. The deterministic guards pass: `h <= B <= Bcap`
(`N_q` has `6144 >= 4000`), `h < K <= Kguard`, and the `m'` chain
`m' >= 6X' >= 1000 Bcap^3/L` is exactly the `(101/150000)` computation in the
note, which I re-derived (`n < nb(n_b+1)`, `nb <= 4u/3`,
`n_b+1 <= (101/50)N_A` for `N_A >= 100`). Purity and majority follow as in
`B*`; `nb = u+1` blocks give `(2 sqrt(1/48))^{u+1} <= 2^-u`. **PASS.**

### 4.2 (P-sound): does it cover every truth that can reach the branch?

Definition P requires, for every `L >= 2`, `B >= L`, `S in C_506` with
`|S| <= B` and `n >= C0 N*(B,L,2^-u)`, that a *verified* wrong return has
probability `<= 2^-u`. The audited Lemma 3.2 assumes only: guards pass,
`g_b` is `Sep_{7/20}` and simple, `g_b` is not a rotation of `S`, and
`|S| <= B`. The imported gap lemma is candidate-only (candidate `g` simple,
`J <= Kguard`, `dmin(g) >= (7/20)L - 1`; rival `S` any `C_506` truth not a
rotation, any `|S| >= L`), so it applies to every truth, in or out of
`W_band^(7/20)`. Under the promise `B <= Bcap` (Sec. 3), hence
`m' >= 1000 Bcap^3/L >= 1000|S|^3/L`, and `|S| >= L >= 400 >= 130` gives the
margin. The per-block bound `1/22 + 1/256 <= 1/20` and the majority
amplification `D(1/2||1/20) >= ln 2` are as checked. For `L < 400` the
branch abstains. **PASS: soundness is proved for every benchmark truth in
the Definition P scope, including truths outside the band.** The note makes
no claim for `|S| > B`, which is outside Definition P (and false in general
by the audited all-input obstruction).

### 4.3 Work

`O(mUL) = O(nL)` for `Clust`; distances `O(m'JL) <= O(n_bL)`; final
`Sep_{7/20}` is `O(J^2L) <= O(nL)` by the `B*` Sec. 7.3 argument
(`Bcap^2 <= n`, reachable only when `J >= 6L/5 > L` so `Bcap` is the
maximiser term). **PASS.**

## 5. (Q4) Coverage

### 5.1 The exact new set

`W_band = {L >= 400, dmin >= 2L/5 - 1}` and
`W_band^(7/20) = {L >= 400, dmin >= (7/20)L - 1}`, so

```
W_band^(7/20) \ W_band = {S in R2 : L >= 400, (7/20)L - 1 <= dmin(S) < 2L/5 - 1}
```

and `R2 \ W_band^(7/20) = A_{<400} ⊔ {L >= 400, dmin < (7/20)L - 1}`. This is
exact set algebra, checked on finite instances in my verifier block I. The
note's qualification that `B*` was (P-sound) but not (P-complete) on the new
set is correct: `B*`'s final `WinSep` check rejects correct words there.

### 5.2 The `61/240` sentence: wording repair

The residual note's Sec. 5.4 proves `gamma > 61/240` is *necessary* for the
`B*` gap route (with `theta > 1/10` and margin `M(gamma,theta) > 0`). The
audited note writes:

> for `61/240 < dmin/L < 7/20` the gap route is not closed ...; for
> `dmin/L <= 61/240` the `B*` gap route closes

On the residual note's own usage ("closes only down to"), "closes" means
"succeeds", and the second clause is the opposite of the source fact: below
`61/240` the route's inequalities fail. Only the reading "is closed off"
makes it consistent, and that reading is easily missed (the header's
"boundary below which the route closes" has the same ambiguity).
**Corrected statement:** for
`dmin/L <= 61/240` the `B*` nearest-distance gap route does not close
(necessary condition violated); for `61/240 < dmin/L < 7/20` the asymptotic
route conditions can be met, but the decoder half and the `L = 400` endpoint
are not proved here. This is a method boundary, not an impossibility theorem.
My verifier checks `M(61/240,1/10) = 0` and the implication.

### 5.3 The remaining list

Within `R2 \ W_band^(7/20)` the list is complete: `A_{<400}` (all `L < 400`;
`(G<400)` open, including the unexhibited-word range `9 <= L <= 26`) and
`{L >= 400, dmin < (7/20)L - 1}`, which contains the explicit `F_L` family
(`dmin = 2`) and the audited `(C1)` family (`dmin <= L/5`), both below
`61/240 L`. The `(C1)`-word bullet is a separate axis (length is certified,
the word is not) and is stated as such: `(C1)` truths with
`dmin >= (7/20)L - 1` are in `W_band^(7/20)`, and the open word item concerns
the low-separation family. The `2L/5` vs `7L/20` split and the `L = 400`
boundary are exact. **PASS** with the wording repair of Sec. 5.2.

## 6. (Q5) The audited verifier: 286 checks

`python3 verify_506_r2_gamma_band.py` runs and ends
`r2-gamma-band checks passed (286 checks)`. I inspected every block against
the claim it names:

* **A (basics):** the `e`, `ln 2` and log endpoint checks are valid finite
  forms of the analytic bounds. The `ln Kguard <= 189L/4000` check is the
  coefficient identity only; the `+ln 2` term makes it exactly tight at
  `L = 400` (my verifier checks the endpoint margin is zero), so the claim
  is correct but the check does not test the endpoint.
* **B (capture):** the `Ms`, `Md`, `13^4 <= 2^15` and net-bit checks are the
  claimed quantities. The exact `q1` at `L = 400` is the correct
  two-binomial convolution. The monotonicity `Md < Ms` used for "worst at
  `d = (7/20)L - 1`" is not checked (it is exact and holds).
* **C (duplicates):** the integer Chernoff check and the exact `m q2` check
  are the claimed quantities.
* **D (seed product):** the slope/intercept checks are the claimed algebra;
  the `30L B(L) <= -2L^2` step is checked at `L = 400` plus a linear argument
  (`rhs400 < 0`), which is valid.
* **E (misassignment):** the coefficient enumeration is the law of `-D`; the
  `t` bracket and mgf bit bounds are the claimed ones. This block is correct.
* **F (majority):** `81/200*30 >= 12` tests `c >= 30L`; that input is
  justified only by the second-pass `M2 = 0` event (Sec. 2.5). With the
  first-pass event alone the size is `15L` and the exponent is `6.075L`;
  the verifier does not record which event it assumes.
* **G (branch constants):** the `Bcap` ratio check is the `u -> infinity`
  form; the exact worst case at `u = 3` is checked in my verifier. The
  `m'` guard, `C0 c_B/4000`, `c_q`, Bernstein/Hoeffding/margin/majority
  checks are valid. The `u+1 <= 4u/3` loop stops at `u = 199`; the
  `192^{1/4}` and `e^{10/3}` checks are finite forms of elementary
  inequalities.
* **H (gap recap):** the `177/2000` margin, `eps_L` and range endpoints, the
  corrected TV coefficient `(19/75)` with its `<= 1/1000` check, the
  monotone ratio, the `989/11000 >= 1/12` gap and the `61/240` ordering are
  the audited constants. The TV coefficient check is weak but implies the
  claimed bound (it checks the cube against `2^298`).
* **I (amplification):** only `u in {3,4,10,100}` are checked; the
  elementary inequality holds for all `u >= 3` (my verifier checks
  `u = 3..199`).

No check is inverted or vacuous in a way that would hide a false claim, but
blocks F and G test weaker statements than their labels suggest, and the
`u`-ranges are partial. The universal statements are analytic in the note,
as its header says.

## 7. What remains open

Nothing in this audit changes the audited note's own status: `B_gamma` is a
promise-certified branch on the subclass `W_band^(7/20)` of `X8'`. Full
`X8'` on `R2`, the `61/240 < gamma < 7/20` sub-band, `(G<400)`, `(C1)`-word
recovery, and the uncoupled `(COMP)/(O3)` items remain open. Milestone 2 is
not complete.

## Ledger

* **Question.** Audit independently the R2 `gamma = 7/20` band note: the
  retuned `Clust` capture law and tails, the misassignment bound, the
  strong-form claim at `t0 = 3`, the `Bcap` guard repair, the Definition-P
  branch `B_gamma`, the coverage statement, and the 286-check verifier.
* **Result.** All five packet items hold after the repairs: three budget-line
  repairs in `Clust_gamma` (first-pass `M` tail `q1` not `p_ma`; majority
  needs `M2 = 0`; `R_j` concentration uncharged), a wording repair of the
  `61/240` sentence, and the finite-`u` correction of the `Bcap` ratio. The
  tails `q1 <= 2^{-211L/800+7}`, `q2 <= 2^{-7L/50}`,
  `p_ma <= 2^{-9L/25+8/5}`, the `Bcap = 4000` feasibility,
  `N_q <= 860160000 N*`, and Definition-P soundness for every truth
  `|S| <= B` are confirmed.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their repaired scopes; exact finite
  computations (my 96-check verifier and the audited 286-check verifier);
  explicit open items. No Lean, no lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; Definition P/V
  of composition3 (audited); `B*` at audited scope with Sec. 6 repairs;
  the residual gap lemma at `theta = 11/100` with the TV and `|S| >= 130`
  repairs; `Clust` at its repaired scope (`t0 = 3`, `nb = u+1`,
  two-binomial capture).
* **Evidence.** This note's re-derivations; `verify_506_r2_gamma_band_audit.py`
  (96 exact checks); the audited `verify_506_r2_gamma_band.py`
  (286 checks, run separately).
* **Failed approaches.** Importing the strong `h q1 <= e^{-0.17L}` form at
  `k = ceil(L/4) = 100`, `L = 400` (false under the correct law). Using the
  first-pass `M <= 15L` event to justify a `30L` cluster. Using `p_ma` to
  bound first-pass captures. Using the `u -> infinity` Bcap ratio as the
  worst case at `u = 3`. Reading "`dmin/L <= 61/240` the route closes" as
  success.
* **Recommended next packet.** (i) Integrate this audit with the
  note's status line and apply the three `Clust` budget-line repairs;
  (ii) the `61/240 < gamma < 7/20` sub-band: gamma-specific `theta` and
  capture-rate check at the fixed threshold; (iii) `(G<400)` certificate
  statistic; (iv) `(C1)`-word recovery at `L >= 2^40`, `h <= L^2`.
* **Branch and commit.** `research/506-s49-c7audit-20261211`; this note and
  `verify_506_r2_gamma_band_audit.py` are committed on it (signed commits).
  Not merged.
