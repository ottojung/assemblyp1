# Independent re-audit-2 of the second repair of the `h >= 2L` length-guard note guard2 (#506 milestone 2)

Status: **independent re-audit-2, not the author's note.** Session 50,
2026-12-12, branch `research/506-s49-g2reaudit2-20261212`, based on the newest
`origin/optimal-noisy` at `5c8fc132` (pulled first). Audited packet: the second
repair of `full-read-bl-guard2-506.md` and
`verify_506_full_read_bl_guard2.py` at `87f1363` of
`origin/research/506-s49-g2fix2-20261212` (commits `9510483` verifier grid,
`1b50813` note repairs, `87f1363` exact union-bound constant `16 e^{-14u}`),
based on the first repair at `f040a206`, itself based on the original guard2
note at `2b72b616`. I wrote none of these. The re-audit at `b68bf2b`
(branch `research/506-s49-g2reaudit-20261212`) found N1 (completeness needs
`sqrt(u)` scaling in the threshold), N2 (`tau'' >= L/28` is false; correct
coefficient `(13019/180000)(L/h)` for the then `u`-free threshold), N3
(centring split and `h`-monotonicity gaps) and the minor F9 further repair
(state Theorem A's hypothesis as `q_S != q_T`). Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate is considered. No Lean, no
manuscript or slide change, no merge, no GitHub post. This re-audit does not
complete milestone 2, does not discharge `X10'`, and claims no general lower
bound. This packet adds only this note and its verifier; it does not edit the
guard2 note itself (the one proof-text repair needed is stated exactly in
Section 2.3 for a follow-up packet).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used at their accepted statements:
[composition3-promise-506.md](composition3-promise-506.md) (Definition P,
Definition V, `C_506`, `N*`, `X5` items 1-4, `X10'`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) (the
shared `VERIFY_u`, tags 0-11);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (the `(GUARD)`
statement for integer `u >= 3`);
[full-read-bl-guard-506.md](full-read-bl-guard-506.md) (`(GUARD)` OPEN);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`, `C = 2^4149`);
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) on
`origin/optimal-noisy` (its guard2 imports, Section 3 below).
The guard2 note, its audit note and its re-audit note are on the side branches
named in the status line (`full-read-bl-guard2-506.md`,
`full-read-bl-guard2-audit-506.md`, `full-read-bl-guard2-reaudit-506.md`);
they are cited here by branch and commit, not by local link, because they are
not yet on `origin/optimal-noisy`. The guard4 note is likewise on
`origin/research/506-s49-guard4-20261212` (`ff0e24e`).

Companion finite verifier:
[`verify_506_full_read_bl_guard2_reaudit2.py`](verify_506_full_read_bl_guard2_reaudit2.py)
(standard library only; exact `Fraction`/integer arithmetic for every
load-bearing decision; binary floating point only on lines labelled NUMERIC
for KL displays, whose supports, normalisations and distinctness are exact;
it imports nothing from the shipped verifier). Recorded output is in Section 4.

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only),
**finding** (re-audit observation), **open**, **conjecture** (labelled,
unproved).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. N1, N2, F9 and re-derivation of Theorem A / Proposition 3.2 | **PASS with repair** (repair is proof text only; see below) |
| 2. Breakage in the note, its verifier, or in guard3/guard4 imports; tag/composition constants | **PASS with repair** (minor scope wording only; no imported statement falls) |
| 3. Shipped verifier outputs reproduce; sequential mergeability; no merge commits | **PASS** |

Item 1 in detail:

| # | Finding in the repair at `87f1363` | Verdict |
|---|---|---|
| N1 | Threshold is now `tau_{n,u} = 6L sqrt(0.05 L u/n)`; `n tau^2 = 1.8 L^3 u`; completeness exponent `>= 14u`; union bound `16 e^{-14u} <= 2^-u` | **PASS** (Section 2.2) |
| N2 | Deviation is now `tau'' >= (3077/45000)(L/h)` for the `u`-dependent threshold (`tau'' >= L/28` removed and refuted at `L=10, h=20`); the re-audit's `(13019/180000)(L/h)` is correctly quoted for the old `u`-free threshold | **PASS** (Section 2.3) |
| F9 | Theorem A and Lemma 2.1 now hypothesise `q_S != q_T` (equivalently `rho < 1`) | **PASS** (Section 1.3) |
| Theorem A | `C_s(1/8) = 4 ln2/ln(16/7) = 3.3539...`, `C_ML(1/8) = 6 ln2/ln(16/7) = 5.0308...`; per-`delta` ratios, and uniformly `C_ML < 6` on `0 < delta <= 1/8` | **PASS** (Section 1) |
| Proposition 3.2 statement | Both `(GUARD)` clauses (strong soundness) for `h >= 2L` at `C_G = C_0 = 2^28`, in `O(nL)`, uniformly in `B >= L` and integer `u >= 3` | **PASS as a statement** (Sections 2.2-2.4) |
| Proposition 3.2 proof text | The paragraph at fix2 lines 459-470 asserts a "valid" split with deviation `3tau''/2` on `S_2` and calls the `tau''/2` split invalid. Both assertions are backwards (exact counterexample in Section 2.3). The correct `tau''/2` split gives exponent `>= 4u/3` and still closes the proof. The shipped verifier's label "valid split (deviation 3tau''/2)" and the ledger sentence repeat the error. | **PASS with repair** (replace that paragraph/label/ledger sentence; no constant or statement changes) |

Headline: **the second repair's statements and constants are correct:
Theorem A with `q_S != q_T`, and Proposition 3.2 for `h >= 2L` at
`C_G = C_0 = 2^28` with `tau_{n,u}`, deviation `(3077/45000)(L/h)`,
completeness failure `<= 16 e^{-14u}`, and soundness by the `tau''/2` split
with exponents `>= 4u/3` (centred quantity) and `>= 8320u` (mean term).
`(GUARD)` for `L < h < 2L` remains OPEN, `U_aud'''` and `C = 2^4149` are
unchanged, guard3/guard4 import only the qualitative statements above, the
shipped verifier reruns byte-identically (119 `[ok]`), and the five-branch
sequence merges cleanly into the newest `origin/optimal-noisy` with no merge
commits in any range. Nothing open is called proved.**

## 1. Theorem A and F9 (item 1, information half)

### 1.1 Re-derivation

Let `P = q_S`, `Q = q_T`, `rho = sum_y sqrt(P(y)Q(y)) < 1`, `D_B = -ln rho`.
For any test with both errors `<= delta` on `P^n, Q^n`:

```
max(err_P, err_Q) >= (1 - TV(P^n,Q^n))/2,
TV(P^n,Q^n) <= sqrt(1 - rho^{2n}),
```

the second by Cauchy-Schwarz:
`TV = (1/2) sum |sqrt p - sqrt q|(sqrt p + sqrt q)
<= (1/2) sqrt(sum (sqrt p - sqrt q)^2) sqrt(sum (sqrt p + sqrt q)^2)
= sqrt((1-rho)(1+rho))`,
and `rho(P^n,Q^n) = rho^n`. Hence for `0 < delta < 1/2`,
`(1-2delta)^2 <= 1 - rho^{2n}`, i.e.
`n >= ln(1/(1-(1-2delta)^2))/(2 D_B)`.

Upper side, both routes in Lemma 2.1:

- ML test: error under `P` is `P(q >= p) <= sum_{q>=p} sqrt(pq) <= rho`,
  symmetrically under `Q`. So `rho^n <= delta`, i.e.
  `n >= ln(1/delta)/D_B`, suffices.
- Sharper: pointwise
  `(sqrt p - sqrt q)^2 = |p-q| |sqrt p - sqrt q|/(sqrt p + sqrt q) <= |p-q|`
  (with the `p=q=0` term read as `0`), so
  `1 - rho = (1/2) sum (sqrt p - sqrt q)^2 <= (1/2) sum |p-q| = TV`
  for any two laws. Applied to the products,
  `TV(P^n,Q^n) >= 1 - rho^n`. If `rho^n <= 2delta` then
  `TV >= 1-2delta` and the optimal test has max error `(1-TV)/2 <= delta`:
  `n >= ln(1/(2delta))/D_B` suffices.

Dividing by the lower bound gives exactly the repaired displays

```
C_s(delta)  = 2 ln(1/(2delta)) / ln(1/(1-(1-2delta)^2)),
C_ML(delta) = 2 ln(1/delta)    / ln(1/(1-(1-2delta)^2)).
```

At `delta = 1/8`: `1-(1-2delta)^2 = 7/16` exactly, so
`C_s = 4 ln2/ln(16/7)` and `C_ML = 6 ln2/ln(16/7)`. My verifier brackets
`ln(16/7) = ln2 + 2 atanh(1/15)` by the exact `atanh` series and gets
`C_s in (3.353, 3.354)`, `C_ML in (5.030, 5.032)` (block [B]).

Uniformity on the scope domain: for `0 < delta <= 1/8` put
`A = ln(1/delta) >= 3 ln2`. Since
`1-(1-2delta)^2 = 4delta(1-delta) < 4delta`,
`ln(1/(1-(1-2delta)^2)) > A - 2 ln2 > 0`, so
`C_ML(delta) < 2A/(A-2ln2)`. The right side is decreasing in `A`
(derivative `-4 ln2/(A-2ln2)^2 < 0`), hence at most its value at
`A = 3 ln2`, namely `6`. So `C_ML < 6` and `C_s < C_ML` uniformly for
`delta <= 1/8`, with the sharper exact values at `1/8` above. (Outside the
scope domain, as `delta -> 1/2-`, both ratios blow up; the repair's formal
statement is per-`delta` for `0 < delta < 1/2`, which is correct, and the
uniform constant is only needed and only claimed here on `delta <= 1/8`.)

### 1.2 Comparator `B`

Both words are in the finite class `C_506(B)` over which `N*` is defined
(comparator knows `B`, not `h`), so `N*` is at least the two-point
requirement of the pair at that same `B >= max(|S|,|T|)`. No monotonicity in
`B` is needed. This is exactly the repaired proof.

### 1.3 F9: PASS

Theorem A and Lemma 2.1 now hypothesise `q_S != q_T`, with the explicit note
that distinct words alone do not imply it and that `S = T` gives `D_B = 0`.
`q_S != q_T` iff `rho < 1` (equality in Cauchy-Schwarz for the nonnegative
vectors `sqrt p, sqrt q`; here all `q` entries are positive anyway). For the
dominant-run pairs of Proposition 2.2 the hypothesis holds because
`p_S != p_T` (checked exactly in Section 3.2 below) and `K^{tensor L}` is
invertible. **F9 is fixed exactly.**

Minor residual wording (not a break; see Section 3.3): a few consequence
sentences in the guard2 note still say "every/no pair" without repeating
`q_S != q_T`. The formal statements carry the hypothesis, and this
re-audit reads the consequences under it. Whether distinct `C_506` truths
can have `q_S = q_T` is not proved either way in guard2; the scoped theorem
needs no such claim.

### 1.4 Exact KL numbers (unchanged by the second repair; rechecked)

Independent exact integer weights `q_S(y) = A_y/(h 60^L)`,
`A_y = sum_w 57^{m_w(y)}` over clean windows `w`, normalisation
`sum_y A_y = h 60^L` checked exactly for `L = 4..8`; KL values are NUMERIC
(float logs of exact grouped weights in my verifier; the shipped verifier's
80-digit Decimal output is byte-identical, Section 4):

| `L` | `KL(q_S||q_T)` | `KL(q_T||q_S)` | `KL(count_A)` | `L^2 KL(q_S||q_T)` |
|---|---|---|---|---|
| 4 | 1.008913 | 0.882285 | 0.407213 | 16.143 |
| 5 | 0.838722 | 0.708337 | 0.292504 | 20.968 |
| 6 | 0.716454 | 0.591366 | 0.220294 | 25.792 |
| 7 | 0.624429 | 0.507340 | 0.171717 | 30.597 |
| 8 | 0.552694 | 0.444053 | 0.137410 | 35.372 |

At `L = 400` (`S = A^9 C^392`, `T = A^9 C^391`): clean A-counts are
`{8: 9, 9: 392}` under `S` and `{9: 400}` under `T` (exact), so the noisy
count laws have full support `0..400` and distinct exact means
(`L/60 + (14/15) E[c]` with `E[c] = 3600/401` vs `9`), hence
`KL_A > 0` exactly. NUMERIC `KL_A = 4.15953136e-05`,
`L^2 KL_A = 6.6553`, and `(u+ln2)/KL_A` per unit `u` at `u=3` is
`2.9596e4` (NUMERIC), so the repaired display `<= 2.96e4 u` holds at `u=3`
(and the old `2.4e4 u` display is false there, since
`(u+ln2)/(u KL_A) > 2.4e4`). Data processing gives
`KL(count) <= KL(full)`, checked numerically at `L = 4..8`. Proposition 2.2's
window decomposition and Lemma 2.3's cyclic-spectrum blindness recheck
exactly in my verifier block [D] (all `a` at `L = 5..8`; all words
`L <= 5` for rotation invariance). None of this was changed by the second
repair except the `q_S != q_T` phrasing, and none of it breaks.

## 2. Proposition 3.2 and N1/N2 (item 1, guard half)

Setting as repaired: `Psi` accepts `g` iff
`Var_hat_a <= V_a(g) + tau(n,u)` for every letter `a`, where
`V_a(g) = 19 c_a(g)/400 + 59(L-c_a(g))/3600` is the exact noisy variance
under the length-`L` truth `g`, and `tau(n,u) = 6L sqrt(0.05 L u/n)`.
`C_G = C_0 = 2^28`, `c_B = 1/52500`, integer `u >= 3`. Under a truth `S` of
length `h`, `p_a = c_a(S)/h`, `X_a` the noisy count, `C_a` the clean count:

```
E[X_a|C_a] = L/60 + (14/15) C_a,
Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var(C_a),
Var(C_a) = L p_a (1-p_a) (h-L)/(h-1)      (hypergeometric, h >= L).
```

### 2.1 Lemma 3.1(2)/(4): PASS (unchanged, rechecked)

For a letter with `p_a >= 1/4` (some letter, since `sum p_a = 1`) and
`h >= 2L`: primitivity gives `c_a(S) <= h-1`, so `1-p_a >= 1/h`, and

```
Var(X_a) - 19L/400 = L(1-p_a)[-112/3600 + (196/225) p_a (h-L)/(h-1)]
                  >= L(1-p_a)(7/90) >= (7/90) L/h,
```

because the bracket is increasing in `p_a` and in `(h-L)/(h-1) >= 1/2`
(equivalent to `h >= 2L-1`) and equals
`-112/3600 + (196/225)(1/4)(1/2) = 7/90` at the corner. For (4):
`mu_4 <= 8(3(19L/400)^2 + 19L/400 + L^3/4) <= 2.2 L^3` for all `L >= 2`,
since the difference is `L((1/5)L^2 - (1083/20000)L - 19/50)`, whose inner
quadratic is `> 0` at `L=2` with positive derivative
`(2/5)L - 1083/20000` there and after (exact checks, block [E]). And
`Var(X_a) <= 19L/400 + 49L/225 = 191L/720 <= 0.27L`. PASS.

### 2.2 Completeness: N1 PASS, exponent `>= 14u`, union bound `16 e^{-14u}`

Fix a letter `a` under the length-`L` truth `g`. Write
`W_i = (X_{i,a}-mu_a)^2 - V_a`, so `E W_i = 0`,
`Var(W_i) <= 3V_a^2 + V_a` (Poisson-binomial fourth moment minus `V_a^2`,
weakened), `|W_i| <= L^2 + V_a`, and

```
Var_hat_a - V_a = (1/n) sum_i W_i - (bar X_a - mu_a)^2 <= (1/n) sum_i W_i.
```

Hence `{Var_hat_a - V_a >= tau}` is contained in `{(1/n) sum W_i >= tau}`,
and standard Bernstein (denominator `2 sigma_W^2 + (2/3) M tau`) implies
the repair's weaker display with prefactor `2` and denominator
`8(3V_a^2 + V_a + (L^2+V_a) tau/6)`, since that denominator is termwise
`>=` the standard one. (The note additionally unions in the centring event
`{|bar X_a - mu_a| >= sqrt(tau/2)}`; that is a valid overcount of a set
already contained in the first event, and its exponent is checked below.
It is redundant but harmless, and it is exactly where the factor `16`
comes from: 4 letters times 2 terms times prefactor `2`.)

Now `n tau^2 = 36 * 0.05 L^3 u = 1.8 L^3 u` — this is N1: with the
`sqrt(u)` in `tau_{n,u}` the exponent grows with `u`, unlike the old
`u`-free threshold where `n tau^2 = 1.8 L^3` is constant in `n`.
At `n >= C_G L(u + ln L)`,
`tau^2 <= 1.8 L^2 u/(C_G(u+lnL)) <= 1.8 L^2/C_G` (using
`u/(u+lnL) <= 1`), so `tau/L <= sqrt(1.8/2^28) <= 8.2e-5`
(exact: `(82/10^6)^2 >= (9/5)/2^28`). With `V_a <= 19L/400`, the exponent
denominator satisfies

```
3V_a^2 + V_a + (L^2+V_a)tau/6 <= L (C L^2 + D L + E),
C = 8.2e-5/6, D = 3(19/400)^2 + (19/400)(8.2e-5)/6, E = 19/400,
```

(all terms increasing in `V_a, tau`; coefficients checked exactly), so the
exponent is at least `1.8 L^2 u/(8(C L^2 + D L + E))`. The factor
`C + D/L + E/L^2` is decreasing in real `L >= 2` (`C,D,E > 0`), so the
ratio is increasing in `L` and its minimum at `L=2` is `14.732u >= 14u`
(exact Fraction check). The centring term: `n tau/2 >= 10989 L^2 u`
(because `n >= C_G L u` gives
`n tau >= 6 L^2 u sqrt(0.05 C_G) >= 6*3663 L^2 u`), and
`sqrt(tau/2) <= sqrt(4.1e-5 L) <= 0.00641 sqrt(L) <= 0.00641 L`, so its
Bernstein exponent is at least
`10989 L u/(19/200 + (641/150000)L)`, increasing in `L` (positive constant
term in the denominator) and `>= 10^4 u` already at `L=2` with large slack
(exact check at `L=2`: coefficient `> 2e5`). Minor shipped-verifier gaps,
both filled here: the shipped block [F] evaluates the centring coefficient
only at `L=2` (the monotonicity just stated is the missing one-line step),
and its old-threshold asymptote check uses the maximal `V = 19L/400`
(giving `14.745`); the specific refuting letter below has asymptote
`23.64 < 24`, also checked exactly in my verifier.

Union: failure probability
`<= 4 * (2 e^{-14u} + 2 e^{-10^4 u}) <= 16 e^{-14u} <= 2^-u`
for `u >= 3`, where the last step uses only `e > 2`:
`16 e^{-14u} <= 16 * 2^{-14u} = 2^{4-14u} <= 2^-u` iff `13u >= 4`.
This is the exact union-bound constant of commit `87f1363`: 4 letters,
2 terms, prefactor 2 — `16`, not the earlier `8`. **N1 is fixed exactly,
at the same `C_G = 2^28`.**

For completeness of the record, the old `u`-free clause is indeed false:
at `L=2, S=g=AC`, letter `A`, `X = Bern(19/20) + Bern(1/60)` (independent),
`V_A = 23/360`, and exact enumeration gives
`sigma_W^2 = Var((X-mu)^2) = 0.056903...` in `[56903/10^6, 56904/10^6]`,
with `(tau_old sqrt(n))^2 = 14.4` for every `n`. By CLT + Slutsky,
`Pr[Var_hat_A - V_A >= tau_old(n)] -> 1 - Phi(sqrt(14.4)/sigma_W) =: p0 > 0`
(NUMERIC `sqrt(14.4/sigma_W^2) = 15.91`, from the exact bracket
`14.4/sigma_W^2 in [253,254]`), which exceeds `2^-u` for large `u` along
`n_u >= C_G * 2 * (u + ln 2)`. So the `sqrt(u)` factor is necessary for
this test, as the re-audit said.

### 2.3 Soundness: N2 PASS as a constant; proof paragraph needs the split repair

Let `a` maximise `p_a` (`p_a >= 1/4`). By Lemma 3.1(2),
`sigma^2 = Var(X_a) >= 19L/400 + (7/90)L/h`, while every candidate
threshold is `V_a(g) + tau <= 19L/400 + tau`. At `n >= C_0 N*` with
`B >= h > L`, imported `X5(2)` gives `N* >= c_B B^4 u/L >= c_B h^4 u/L`
(`delta = 2^-u`, so `t = u`). Hence, with the new threshold,

```
tau^2 = 1.8 L^3 u/n <= 1.8 L^4/(C_0 c_B h^4)     (u cancels),
tau <= 0.0188 L^2/h^2 <= 0.0094 L/h,
tau'' := (7/90)L/h - tau >= (7/90 - 0.0094) L/h = (3077/45000) L/h =: k' L/h.
```

Exact checks: `(9/5)/(2^28 * (1/52500)) <= (188/10000)^2` and
`7/90 - 94/10000 = 3077/45000` (block [G]). The old `tau'' >= L/28` is
false, as the repair now states: at `L=10, h=20`, `S = A^19 C` is in
`C_506` (its length-10 spectrum has 20 windows, exactly 10 containing a
`C` with total C-incidence 10, forcing `c_C = 1` for any word with that
spectrum, and `A^10` multiplicity 10; `S` is primitive — all exact in
block [E]) and its exact margin is
`Var(X_A) - 19L/400 = 91/450 = 0.2022... < 10/28 = L/28`.
Note the two deviation coefficients in play, both correct in their own
threshold regime: `(13019/180000)(L/h)` for the old `u`-free threshold
(`7/90 - 0.00545`, quoted in the repair for reference) and
`(3077/45000)(L/h)` for the threshold actually used. **N2 is fixed
exactly at the new constant.**

Bernstein data for `Z_i = (X_i-mu)^2` under `S`: `E Z_i = sigma^2`,
`Var(Z_i) <= mu_4 <= 2.2 L^3`, `|Z_i - sigma^2| <= L^2 + sigma^2`.
With deviation `t = k'L/h` and the repair's Bernstein form (weaker than
standard by a factor 4 in the denominator, prefactor 2 retained), the
denominator is at most `8L^3(2.2 + 1.135 k'/12)`: indeed
`L^2 + sigma^2 <= L^2 + 0.27L <= 1.135 L^2` for `L >= 2`, and
`t <= k'/2`, so `(L^2+sigma^2) t/6 <= 1.135 L^2 k'/12 <= 1.135 L^3 k'/12`.
Using `n >= C_0 c_B h^4 u/L`,

```
exponent(t) >= coef_c * u * (h/L)^2,
coef_c = C_0 c_B k'^2 / (8(2.2 + 1.135 k'/12)) = 1.3543... >= 4/3
```

(exact Fraction check; `h >= 2L` gives `(h/L)^2 >= 4` — the
`(h/L)^2` factor is kept, so no unproved "minimum at `h=2L`" is needed;
this part of N3 is correctly repaired). The mean term
`Pr[(bar X_a - mu)^2 > t/2]` has, by the same chain with
`sqrt(t/2) <= sqrt(7/180) <= 0.198`, exponent
`>= 260 u h^3/L >= 8320 u` (coefficient `>= 260` exact;
`h^3/L >= 8L^2 >= 32`).

**The flawed paragraph.** The repair then claims (fix2 lines 464-467) that
the "valid two-term split" is
`S_2 > sigma^2 - 3tau''/2` together with `(bar X_a-mu)^2 <= tau''/2`,
and that the re-audit's `tau''/2` split "is not a valid implication".
This is backwards, and the preceding sentence ("`Var_hat <= S_2`, so a
one-sided Bernstein bound on `S_2` bounds the bad event") is by itself
the wrong direction: lower-bounding `Var_hat` needs both `S_2` not too
small **and** the centring term not too large.

Exact counterexample to the `3tau''/2` implication: take
`sigma^2 = 10`, `tau'' = 2`, `S_2 = 15/2`, `(bar X-mu)^2 = 1/2`. Then
`S_2 = 7.5 > 7 = sigma^2 - 3tau''/2` and `(bar X-mu)^2 = 0.5 <= 1 = tau''/2`,
both "good" conditions hold, yet
`Var_hat = S_2 - (bar X-mu)^2 = 7 <= 8 = sigma^2 - tau''`,
i.e. the bad event (acceptance at threshold `sigma^2 - tau''`) occurs.
(Checked exactly in block [G].) The `3tau''/2` split would only prove
`Var_hat > sigma^2 - 2tau''`, which does not beat a threshold whose exact
gap may be only `tau''`.

The correct split is the re-audit's: the bad event
`{Var_hat <= sigma^2 - tau''}` (using `tau''` for the lower-bound
deviation `k'L/h`, and threshold `<= sigma^2 - tau''`) is contained in
`{S_2 <= sigma^2 - tau''/2} union {(bar X_a-mu)^2 > tau''/2}`, because
if `S_2 > sigma^2 - tau''/2` and `(bar X-mu)^2 <= tau''/2` then
`Var_hat = S_2 - (bar X-mu)^2 > sigma^2 - tau''`.
Its exponents are: `S_2` term `>= (coef_c/4) u (h/L)^2 >= (1/3)(h/L)^2 u >= 4u/3`
(the denominator for deviation `tau''/2` is no larger than for `tau''`),
and mean term `>= 8320u` as above. With prefactor 2 on each Bernstein
term (weaker than the one-sided form),

```
Pr[bad] <= 2 e^{-4u/3} + 2 e^{-8320u} <= 4 e^{-4u/3} <= 2^-u   (u >= 3),
```

where the last step is exact by cubing: it is equivalent to
`64 <= (e^4/8)^u`, and `e >= 27/10` gives
`e^4/8 >= (27/10)^4/8 > 6` with cube `>= 64`, while `u >= 3` and base `> 1`
give monotonicity (block [G]). So **Proposition 3.2's soundness statement
is true at the same `C_0 = 2^28`; only the proof paragraph (and the
shipped verifier's "valid split (deviation 3tau''/2)" label and the
ledger sentence repeating it) must be replaced by the `tau''/2` split
above, with exponent `>= 4u/3` in place of the claimed `>= 12u`.**
Consumers should note the ledger of the guard2 note itself already cites
the correct `>= 4u/3` split exponent; the proof paragraph contradicts it.

### 2.4 Runtime, uniformity, strong form

`Psi` scans each read once, maintaining per-letter sums and sums of
squares (`O(L)` per read, 4 letters), computes `V_a(g)` in `O(L)`, and
compares `Var_hat_a <= V_a(g) + tau(n,u)`; the square-root comparison is
one exact rational squaring in the word-RAM model (with `n=0` excluded,
as in the `(GUARD)` quantification `n>=1` for runtime). So `O(nL)` for
`n >= 1`, including undersampled inputs (the test is still defined and
still costs one pass). Uniformity: completeness uses only
`n >= C_G L(u+lnL)`; soundness uses only `B >= h >= 2L` through
`B^4 >= h^4` and `u >= 3`; no other dependence on `B` or `delta`
(`delta = 2^-u`). Strong form: the maximising letter `a` violates every
candidate simultaneously because `V_a(g) <= 19L/400` for all length-`L`
`g`, so the probability bound is for the existential event directly, with
no enumeration over `g` in either the test (per-`g` by definition) or the
proof. PASS.

## 3. Did the second repair break anything else? (item 2)

### 3.1 Scope of the diff

`git diff f040a206 87f1363` touches only the two guard2 files. In the
note: status line, Theorem A/Lemma 2.1 hypothesis (`q_S != q_T`),
Proposition C/tau definition, the Proposition 3.2 proof paragraph,
Section 6 summary, recorded verifier output, and the ledger. Sections 1,
2.1-2.2 (Proposition B, Lemma 2.3), 3.2 (open regime), 4 (`(GUARD)` OPEN),
5 (tags/composition) and 7 (limitations) are unchanged in substance. The
only new mathematical error introduced is the split paragraph of
Section 2.3 above (plus its echoes in the shipped verifier label, the
ledger "failed approaches" sentence, and the status claim that block [F]
"checks the corrected constants" — block [F] does check the correct
`tau''/2` coefficient `>= 1/3` at its lines 324-326, but mislabels the
`3tau''/2` arithmetic as the valid split at line 327-328). Minor
pre-existing exposition gaps in the shipped verifier (centring
monotonicity not coded; old-threshold asymptote at maximal `V`) are noted
in Section 2.2; none affects any statement, and my verifier fills them.

### 3.2 Guard3 imports: PASS with repair (minor wording)

The guard3 note on `origin/optimal-noisy` (repaired/integrated version)
imports guard2 in exactly these places: the source list (its lines 59-67:
Theorem A "no pair forces abstention", Proposition 3.2 "variance guard
for `h>=2L`", with the explicit self-limitation "this note uses guard2
Proposition 3.2 only in the Section 6.1 combination remark, so no
conclusion here rests on the repaired lemmas"); the scope paragraph
(lines 199-203: Theorem A at `C(delta) N*` with `C(1/8) = 5.0308...`,
Proposition 3.2 as a `(GUARD)`-type test for `h>=2L` at `C_G=C_0=2^28`);
and Section 6.1 (lines 672-677: combining `Psi_9` with Proposition 3.2
gives `(GUARD)`-type tests off `E_9` conditional on MI, explicitly **not**
`(GUARD)`). It nowhere quotes guard2's `tau` formula, deviation, or
Lemma 3.1 constants.

Effect of the second repair: none on guard3's theorems. Theorem A's
`C_ML(1/8) = 5.0308...` used by guard3 is unchanged (Section 1.1);
Proposition 3.2's external statement (`h>=2L`, both clauses strong,
`2^28`) is unchanged and now true via the corrected split; the internal
change `tau(n) -> tau(n,u)` is transparent to every guard3 import (but
any literal implementation must use `tau_{n,u}`). The Section 6.1
combination remark is, at statement level, now justified for the
`h>=2L` half. The one wording repair guard3 itself needs is the scope
qualifier `q_S != q_T` on its "every pair" phrasing for Theorem A
(lines 60, 143, 199, 672); guard3's ledger already records the import as
"at their audited scopes", and no guard3 theorem rests on the unscoped
slogan.

### 3.3 Guard4 imports: PASS with repair (minor wording)

The guard4 note on `origin/research/506-s49-guard4-20261212` (`ff0e24e`)
imports guard2 at: source list (line 14), summary (line 50: combined
with Proposition 3.2 strong form, the weak form for all `h != L` would
follow from its own conditional `Psi_2` result), Section 1.3 (lines
66-67: Theorem A qualitatively; Proposition 3.2 both clauses strong for
`|S|>=2L` at `2^28`), Section 8.1 (lines 222-224: conditional combination
statements, neither claimed), and its ledger (lines 330, 333). As with
guard3, no `tau`/deviation constant is quoted, all combinations are
labelled conditional, and the external Proposition 3.2 statement it
needs is exactly what the second repair proves (statement-level).
Same minor wording repair: "every pair" for Theorem A (lines 14, 66,
222) should carry `q_S != q_T`. No guard4 conclusion falls.

Related minor wording in guard2 itself: the consequence sentences after
Theorem A and in Section 0 still read as unqualified "no pair" statements.
Formally they are rescued by Theorem A's hypothesis; a follow-up repair
of guard2 should repeat `q_S != q_T` there (or prove that distinct
`C_506` truths are always `q`-distinct, which guard2 does not). This
predates the second repair (the first repair already required a distinct
pair) and is not introduced by it.

### 3.4 Tags and composition: PASS (unchanged)

Section 5 of guard2 is untouched by the second repair: conditional tag
table (tag 7: `5 max(2.4e12, C_0^g)`; tag 8:
`5 max(max(c_8, C_0^{slice}), C_0^g)` with `C_0^{slice} >= 1.4e12`,
`c_8 ~ 2.4e12`; tag 11: `5 max(3e13, C_0^g)`), home classes
`H_ACAG^bal`, `R1`, `A_dag`, `U_aud'''` and `C = 2^4149` unchanged, `X10'`
still not discharged. Guard3 (Section 7) and guard4 (Section 8) restate
the same conditional constants; nothing in the second repair moves them.
The generic missing-step display in guard2 Section 4 still writes a
threshold `theta(n)` without the `u` argument; read in context it is the
generic `(GUARD)` form (whose test does receive `u`), and Proposition
3.2's test itself uses `tau(n,u)` correctly. Noted as borderline stale
notation only.

## 4. Verifiers and merge safety (item 3)

Shipped verifier at `87f1363`: rerun in this session
(`python3 verify_506_full_read_bl_guard2.py` on the file extracted from
`87f1363`): exit 0, `119 [ok]`, no `[FAIL]`, and output **byte-identical**
to the recorded output in guard2 Section 6 (7463 bytes; verified by exact
string equality, not eyeballed). Its checks pass, with the two minor
gaps already noted: block [F] evaluates the centring coefficient only at
`L=2` (monotonicity is a one-line derivative step, Section 2.2), its
old-threshold asymptote uses maximal `V` (the specific `AC` letter gives
`23.64 < 24`, checked in my verifier), and line 327-328 mislabels the
`3tau''/2` arithmetic as the valid split (refuted in Section 2.3; the
correct `tau''/2` coefficient check is present at lines 324-326).

Independent verifier
([`verify_506_full_read_bl_guard2_reaudit2.py`](verify_506_full_read_bl_guard2_reaudit2.py)):
`96 [ok]`, no `[FAIL]`, exit 0. Key output:

```
== [B] Theorem A constants and uniform bound ingredients ==
[ok] C_s(1/8) = 4 ln2/ln(16/7) in (3.353, 3.354)
[ok] C_ML(1/8) = 6 ln2/ln(16/7) in (5.030, 5.032)
== [C] exact read-law weights and KL (NUMERIC display), two-run pairs ==
[ok] L=8: exact normalisation sum_y A_y = h 60^L for both laws
[ok] L=8: q_S != q_T exactly (integer weights differ)
    NUMERIC L=8 KL(S||T)=0.552694 KL(T||S)=0.444053 KL(countA)=0.137410 L^2KL=35.372
== [C2] L=400 anchor pair exact letter-count facts (NUMERIC KL_A) ==
[ok] L=400: clean A-counts are {8:9, 9:392} under S and {9:400} under T
    NUMERIC L=400 KL_A=4.15953136e-05 L^2 KL_A=6.6553 per-u coefficient=29595.9
== [F] N1 completeness with tau_{n,u}; union bound 16 e^{-14u}; old threshold ==
[ok] completeness exponent coefficient at L=2 is >= 14 (value below)
    NUMERIC completeness coefficient at L=2 = 14.732
[ok] union: 16e^{-14u} <= 16*2^{-14u} = 2^{4-14u} <= 2^-u (e>=2.7>2, 13u>=4 for u>=3)
[ok] old u-free completeness exponent asymptote at L=2,S=AC is < 24 (no u scaling)
== [G] N2 soundness deviation, corrected split, and the 3tau''/2 refutation ==
[ok] k' = 7/90 - 0.0094 = 3077/45000
[ok] centred coefficient C_0 c_B k'^2/den >= 4/3
    NUMERIC centred coefficient = 1.3543
[ok] split (deviation tau''/2) coefficient >= 1/3
[ok] counterexample: S2=15/2 > 7 and D=1/2 <= 1, yet Var_hat=7 <= sigma^2-tau''=8
[ok] soundness sum <=2^{-u}: (e^4/8) >= (27/10)^4/8 > 6 and its cube >= 64 (u>=3, cubing)
OK: all independent guard2 second-repair re-audit checks passed
```

Merge safety. Merge commits in each range
`origin/optimal-noisy..branch` (`git rev-list --merges --count`, newest
`origin/optimal-noisy = 5c8fc132`): guard2 `0` (3 commits), g2audit `0`
(3), g2fix `0` (5, including the 3 guard2 commits), g2reaudit `0` (2),
g2fix2 `0` (8, including guard2+g2fix). Sequential
`git merge-tree --write-tree` in the packet order
guard2 -> g2audit -> g2fix -> g2reaudit -> g2fix2 into the newest
`origin/optimal-noisy`: clean at every step (exit 0, no conflict info),
resulting trees `8aca85cf` (guard2), `b853388b` (+g2audit), `818ec36f`
(+g2fix), `8ca4aeb4` (+g2reaudit), `260f8e89` (+g2fix2). The final tree's
guard2 note and verifier blobs equal the `87f1363` blobs
(`d38fcc40...`, `4e96b345...`), and the audit/reaudit notes and
verifiers from the side branches are present alongside. Ancestry note:
g2audit is based on an older optimal-noisy (`e3a58c03`) and g2reaudit on
`2943c0b7`, neither contains the guard2 chain — they merge as side
branches adding their own files, which is why the sequential order above
is the right test. **Item 3: PASS.**

## 5. Limitations

- The exact KL values in my verifier are NUMERIC (float logs of exact
  grouped integer weights); supports, normalisations, distinctness and
  the `L=400` mean/support facts are exact. The shipped verifier's
  80-digit Decimal KL output, byte-identical to its recorded output, is
  the stronger finite evidence for the table.
- The analytic chains (completeness ratio monotonicity, centring
  monotonicity, denominator bound) are proved in prose here; the
  verifier checks their exact coefficients and endpoint values. The
  shipped verifier's centring check alone (value at `L=2`) does not by
  itself prove all `L`, but the monotonicity step closes it with slack.
- The `u`-free completeness refutation is asymptotic in `u` (CLT limit
  `p0 > 0` at `L=2`); it refutes the old clause as quantified over all
  `u >= 3`, which is the `(GUARD)` statement. At `u=3` the old display's
  bound happens to hold.
- The `3tau''/2` flaw is in guard2's proof text, verifier label and
  ledger sentence. This packet does not edit those files (scope: only
  this note and its verifier are added); the exact replacement text is
  Section 2.3 above. Proposition 3.2's statement needs no change.
- Whether distinct `C_506` truths can have `q_S = q_T` is not decided
  here; Theorem A is used throughout only under its stated
  `q_S != q_T` hypothesis.
- No Lean, no milestone claim, no general lower bound. `(GUARD)` for
  `L < h < 2L` remains OPEN and is not addressed beyond confirming that
  nothing in the second repair closes or obstructs it.

## Ledger

- **Question.** Independent re-audit of the second repair of guard2 at
  `87f1363`: (1) are N1 (`sqrt(u)` threshold), N2 (deviation
  `(3077/45000)(L/h)`, refuting `L/28`), and F9 (`q_S != q_T`) fixed
  correctly with exact constants — re-derive Theorem A (union constant
  aside) and Proposition 3.2 including `16 e^{-14u}`, both clauses,
  uniformity in `B >= L`, `0 < delta <= 1/8`, `O(nL)`; (2) did the repair
  break anything else in the note, its verifier, or guard3/guard4
  imports; (3) do shipped outputs reproduce and do the five branches
  merge cleanly into newest `origin/optimal-noisy` with no merge commits?
- **Result.** Item 1 **PASS with repair**: N1 PASS (`tau_{n,u}`,
  exponent `>=14u`, `16 e^{-14u} <= 2^-u`), N2 PASS
  (`k' = 3077/45000`; `(13019/180000)(L/h)` correctly quoted for the old
  threshold; `A^19C` margin `91/450 < L/28` exact), F9 PASS, Theorem A
  PASS (`C_s(1/8)=3.3539`, `C_ML(1/8)=5.0308`, uniform `C_ML<6` on
  `delta<=1/8`), Proposition 3.2 **statement** PASS at `C_G=C_0=2^28` —
  but its proof paragraph's `3tau''/2` split is false (exact
  counterexample `sigma^2=10, tau''=2, S_2=15/2, D=1/2`), the correct
  split is `tau''/2` with exponent `>=4u/3` and mean term `>=8320u`,
  sum `<=2^-u` for `u>=3` (proof-text repair only). Item 2 **PASS with
  repair**: diff touches only the two guard2 files; guard3 and guard4
  import only Theorem A's qualitative content (with the `C_ML(1/8)`
  value, unchanged) and Proposition 3.2's external statement (unchanged,
  `2^28`, strong form), so no downstream theorem falls; the only fixes
  needed downstream are repeating `q_S != q_T` in "every pair" phrasing.
  Tag constants, `U_aud'''`, `C=2^4149` unchanged. Item 3 **PASS**:
  shipped verifier rerun `119 [ok]` byte-identical to recorded output;
  own verifier `96 [ok]`; sequential merge-tree clean
  (`8aca85cf -> b853388b -> 818ec36f -> 8ca4aeb4 -> 260f8e89`), final
  guard2 blobs equal `87f1363`; merge commits per range
  0/0/0/0/0 (3/3/5/2/8 commits). `(GUARD)` for `L < h < 2L` still OPEN.
- **Epistemic class.** Independent re-audit: re-derived proofs, exact
  counterexamples (to `tau''>=L/28` as inherited, and to the repair's
  `3tau''/2` implication), corrected analytic chains with exact rational
  coefficient checks, exact finite computations (own verifier), shipped
  verifier byte-reproduction, and merge tests. No new theorem about the
  problem is claimed; the corrected split is a proved repair of the
  variance test's proof only.
- **Assumptions.** The `#506` scope lock; exactly `eps=1/20`;
  single-strand oriented uniform-start common-length reads; `N*`
  comparator knows `B` not `h`; Definition P with Definition V; audited
  `X5` items 1-4 imported (in particular `N* >= c_B B^4 u/L`, `c_B =
  1/52500`, for `B > L`); `(GUARD)` quantified over integer `u >= 3`;
  word-RAM unit-cost exact rational arithmetic for `O(nL)` runtime.
- **Evidence.** Sections 1-4;
  [`verify_506_full_read_bl_guard2_reaudit2.py`](verify_506_full_read_bl_guard2_reaudit2.py)
  (`96 [ok]`, exit 0); shipped verifier rerun at `87f1363` (`119 [ok]`,
  byte-identical recorded output); `git diff f040a206 87f1363` scope;
  guard3/guard4 import line checks on their branches;
  `git merge-tree --write-tree` sequential trees and
  `git rev-list --merges` counts.
- **Failed approaches.** Taking the repair's "valid split" at face value
  (the `3tau''/2` implication fails on the exact counterexample above);
  reading the centred-sum Bernstein bound alone as a bound on the
  empirical variance (wrong direction; the centring term must be split
  off with deviation `tau''/2`); accepting the shipped verifier's
  centring check at `L=2` as an all-`L` proof without the monotonicity
  step; reading Theorem A's consequences without the `q_S != q_T`
  hypothesis.
- **Recommended next packet.** (i) Apply the Section 2.3 proof-text
  repair to the guard2 note at `87f1363`: replace the soundness split
  paragraph with the `tau''/2` split (exponents `>=4u/3` and `>=8320u`,
  sum `<=2^-u` by the cubing check), fix the shipped verifier's
  "valid split (3tau''/2)" label and the ledger sentence, and repeat
  `q_S != q_T` in the consequence prose (and in guard3/guard4's "every
  pair" phrasing when those branches are next touched). No statement or
  constant changes. (ii) `(GUARD)` for `L < h < 2L`: an `O(nL)` composite
  test with uniform separation over the `4^L` candidates, a word-RAM
  lower bound, or a branch-specific abstention proof. (iii) Merge the
  guard2 chain (guard2, g2audit, g2fix, g2reaudit, g2fix2, in that
  order) into `origin/optimal-noisy`; merge-tree is clean.
- **Branch and commit.** `research/506-s49-g2reaudit2-20261212`, based on
  `origin/optimal-noisy` at `5c8fc132`; this note and
  `verify_506_full_read_bl_guard2_reaudit2.py` are committed on the branch
  (signed) and pushed to origin. Not merged.
