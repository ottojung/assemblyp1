# Independent re-audit of the repaired `B = L` length-guard note guard2 (#506 milestone 2)

Status: **independent re-audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-g2reaudit-20261212`, based on the newest
`origin/optimal-noisy` at `2943c0b` (pulled first). Audited packet: the repaired
`full-read-bl-guard2-506.md` and `verify_506_full_read_bl_guard2.py` at
`f040a20` of `origin/research/506-s49-g2fix-20261212` (commits `b61492e`
verifier and `f040a20` note), based on the original guard2 note at `2b72b616`
of `origin/research/506-s49-guard2-20261212`, whose independent audit at
`11209b18` of `origin/research/506-s49-g2audit-20261212` recorded findings
F1-F9. I wrote none of these. Exactly `epsilon = 1/20` symmetric substitution;
no other noise rate is considered. No Lean, no manuscript or slide change, no
merge, no GitHub post. This re-audit does not complete milestone 2, does not
discharge `X10'`, and claims no general lower bound.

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
statement for every integer `u >= 3`);
[full-read-bl-guard-506.md](full-read-bl-guard-506.md) (the repaired guard,
`(GUARD)` OPEN, `U_aud'''`, `C = 2^4149`);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`).

Companion finite verifier:
[`verify_506_full_read_bl_guard2_reaudit.py`](verify_506_full_read_bl_guard2_reaudit.py)
(standard library only; exact `Fraction`/integer arithmetic for every
decision; decimal logarithms only for displayed KL values, labelled NUMERIC;
it imports nothing from the shipped verifier). Recorded output is in Section 5.

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only),
**finding** (re-audit observation), **open**, **conjecture** (labelled,
unproved).

## 0. Verdicts

| # | Audit finding | Repair verdict |
|---|---|---|
| F1 | Theorem A displayed constant vs stated value | **PASS** (both constants now stated and correct) |
| F2 | Lemma 2.1 upper bound needs the `TV >= 1 - rho^n` step | **PASS** (step added; re-derived in Section 1) |
| F3 | `2.4e4 u` count-test display false | **PASS** (`2.96e4 u`; Section 1.4) |
| F4 | Lemma 3.1(2) `max p(1-p) >= 3/16` false | **PASS** (restated margin `(7/90)L/h`; Section 2.1) |
| F5 | Lemma 3.1(4) `Var(X) >= Var(clean)`, `mu4 <= 2L^3` false | **PASS** (restated `mu4 <= 2.2L^3`, `Var <= 0.27L`; Section 2.1) |
| F6 | Completeness Bernstein omits range term `L^2 tau/6` | **PASS for the term; further repair needed below** (the range term is now displayed and the `u = 3` exponent survives, but the exponent-to-`2^-u` scaling is still wrong: finding N1) |
| F7 | Tag 8 constant uses `c_8` not the slice constant | **PASS** (`max(c_8, C_0^{slice})`, `C_0^{slice} >= 1.4e12`; Section 4) |
| F8 | Dominant-run summary omits `n >= n0` | **PASS** (concentration hypothesis now stated) |
| F9 | Theorem A should exclude `S = T` | **PASS with a minor further repair** (distinct pair required; the note should say `q_S != q_T`, i.e. `rho < 1`, not only distinct words; Section 1.3) |

New findings in the repaired Proposition 3.2, not in F1-F9:

| # | Finding | Severity |
|---|---|---|
| N1 | Completeness exponent does not grow with `u`: `n tau(n)^2 = 1.8L^3` is constant in `n`, so the displayed `8 e^{-14u/3}` does not follow, and the clause as stated is **false** for large `u` at `L = 2` (CLT counterexample, Section 2.3). Repair: use `tau_{n,u} = 6L sqrt(0.05 L u/n)`; the same `C_G = C_0 = 2^28` then works for both clauses. | **FAIL as stated; one-line repair** |
| N2 | `tau'' >= L/28` is false: the margin bound `(7/90)L/h` is a constant at `h = 2L`, so the correct deviation bound is `tau'' >= (13019/180000)(L/h)`, i.e. `>= 1/28` at `h = 2L`. The stated soundness exponent `>= 70` (and the shipped verifier's grid using `tau'' = L/28`) overstate the deviation; the correct bound-based exponents are `>= 18` centred / `>= 4.5` split at `u = 3`, still sufficient. | repair (constants); statement survives |
| N3 | The soundness proof applies a one-sided Bernstein bound to the centred sum but concludes for the empirical variance, and asserts the minimum is at `h = 2L` without the monotonicity step. Both gaps are filled in Section 2.2 (split `tau''/2` + mean term; exponent increasing in `h`). | repair (proof); statement survives |

Headline: **Theorem A and the `h >= 2L` soundness half of Proposition 3.2 are
correct after the repairs above; the completeness half is false as stated
(N1) but is repaired by the `sqrt(u)` factor in `tau`, with `C_G = C_0 =
2^28` unchanged. `(GUARD)` for `L < h < 2L` remains OPEN, `U_aud'''` and
`C = 2^4149` are unchanged, and nothing open is called proved.**

## 1. Theorem A (item 2)

### 1.1 Re-derivation

Let `P = q_S`, `Q = q_T` with `rho = sum_y sqrt(P(y)Q(y)) < 1` and
`D_B = -ln rho`. For `n` reads and any test with errors at most `delta` under
both `P^{⊗n}` and `Q^{⊗n}`:

```
max(err_P, err_Q) >= (1 - TV(P^n,Q^n))/2,
TV(P^n,Q^n) <= sqrt(1 - rho^{2n}),
```

the second by Cauchy-Schwarz on `(sqrt p - sqrt q)(sqrt p + sqrt q)` with
`sum (sqrt p - sqrt q)^2 = 2(1-rho)` and `sum (sqrt p + sqrt q)^2 = 2(1+rho)`,
and `rho(P^{⊗n}, Q^{⊗n}) = rho^n`. Hence `(1-2delta)^2 <= 1 - rho^{2n}`, i.e.

```
n >= ln(1/(1-(1-2delta)^2)) / (2 D_B).                  (lower bound)
```

Upper side, both routes now in the repaired Lemma 2.1:

- ML test: error at most `rho^n` under each hypothesis
  (`P(q >= p) <= sum_{q >= p} sqrt(pq)`), so `n >= ln(1/delta)/D_B` suffices.
- Sharper: `1 - rho = (1/2) sum (sqrt p - sqrt q)^2 <= (1/2) sum |p-q| = TV`,
  pointwise since `(sqrt p - sqrt q)^2 = |p-q| |sqrt p - sqrt q|/(sqrt p + sqrt q)`
  and `|sqrt p - sqrt q| <= sqrt p + sqrt q`. Applied to the products,
  `TV(P^n,Q^n) >= 1 - rho^n`. So `rho^n <= 2delta` gives `TV >= 1-2delta` and
  the optimal test has max error `(1-TV)/2 <= delta`: `n >= ln(1/(2delta))/D_B`
  suffices.

Dividing by the lower bound gives, for every pair at the same `B`,

```
C_s(delta)  = 2 ln(1/(2delta)) / ln(1/(1-(1-2delta)^2)),
C_ML(delta) = 2 ln(1/delta)    / ln(1/(1-(1-2delta)^2)),
```

and at `delta = 1/8`, `1-(1-2delta)^2 = 7/16` exactly, so
`C_s = 4 ln 2 / ln(16/7) = 3.3539...` and `C_ML = 6 ln 2 / ln(16/7) =
5.0308...`. My verifier brackets both rigorously (Section 5, block [B]).
F1 and F2 are fixed exactly.

### 1.2 The comparator `B` is at the right place

Theorem A quantifies over `B >= L` and pairs with `|S|, |T| <= B`. Both words
lie in the finite class `C_506(B)` over which `N*(B,L,delta)` is the minimax
requirement (comparator knows `B`, not `h`), so `N*` is at least the
two-point requirement of the pair at that same `B`; no monotonicity in `B` is
needed or used. For the dominant-run pairs this means `B = L+1` (table at
`L = 4..8`) and `B = 401` at `L = 400`, which is what the note uses. The
statement proved is information-theoretic (an unrestricted optimal pairwise
test); the note itself restricts the consequence to "no pair obstruction",
with any `(GUARD)` obstruction composite or computational. Correctly scoped.

### 1.3 Distinctness (F9, minor further repair)

The repaired theorem requires the pair to be distinct and asserts
"(distinct, so `q_S != q_T` and `D_B > 0`)". Lemma 2.1 hypothesises
`rho < 1`. The implication "distinct rotation classes in `C_506` give
`q_S != q_T`" is not proved in the note. It is true for the pairs in the note
(Proposition 2.2 proves `p_S != p_T` for the dominant-run pairs, and
`K^{⊗L}` is invertible), but as a blanket step it needs an argument (e.g.
the de Bruijn-cycle argument when one word has length `L`). Further repair:
state the hypothesis as `q_S != q_T` (equivalently `rho < 1`), which is what
Lemma 2.1 uses. With that reading Theorem A is correct; `S = T` is excluded.

### 1.4 Exact KL numbers (F3)

I recomputed the exact read-law KL independently (exact integer weights
`q_S(y) = A_y/(h 60^L)`, `A_y = sum_w 57^{m_w(y)}`, normalisation
`sum_y A_y = h 60^L` checked exactly; decimal logs NUMERIC):

| `L` | `KL(q_S||q_T)` | `KL(q_T||q_S)` | `KL(count_A)` |
|---|---|---|---|
| 4 | 1.008913 | 0.882285 | 0.407213 |
| 5 | 0.838722 | 0.708337 | 0.292504 |
| 6 | 0.716454 | 0.591366 | 0.220294 |
| 7 | 0.624429 | 0.507340 | 0.171717 |
| 8 | 0.552694 | 0.444053 | 0.137410 |

and at `L = 400` the exact letter-count marginals
`KL_A = 4.15953136e-05` (`L^2 KL_A = 6.6553`) and
`KL_C = 1.29464952e-05`, with data processing `KL(count) <= KL(full)`.
The repaired count-test display `(u+ln2)/KL_A <= 2.96e4 u` at `u = 3`
(`8.8788e4` reads, `<= 25 N*` at `B = 401` since
`N* >= c_B B^4 u/L >= 3690`) reproduces, and the old `2.4e4 u` display is
checked false. F3 is fixed exactly. The rotation-offset decomposition
(Proposition 2.2) checks exactly for every `a` at `L = 5..8`, including
`a = 1`, and cyclic `k`-spectrum rotation invariance checks exhaustively.

## 2. Proposition 3.2 as repaired (item 3)

Setting: `Psi` accepts `g` iff `Var_hat_a <= V_a(g) + tau(n)` for every
letter `a`, `tau(n) = 6L sqrt(0.05L/n)`, `C_G = C_0 = 2^28`,
`c_B = 1/52500`. Under a truth `S` of length `h` with `p_a = c_a(S)/h`,
`X_a` is the noisy count of `a`, `C_a` the clean count, and exactly

```
E[X_a|C_a] = L/60 + (14/15)C_a,
Var(X_a) = 59L/3600 + (112/3600)L p_a + (196/225) Var(C_a),
Var(C_a) = L p_a(1-p_a)(h-L)/(h-1).
```

### 2.1 Lemma 3.1(2)/(4): PASS (F4, F5)

The restated claims are correct. For a max-count letter `p_a >= 1/4`,
primitivity gives `1-p_a >= 1/h`, and

```
Var(X_a) - 19L/400 = L(1-p_a)[-112/3600 + (196/225) p_a (h-L)/(h-1)]
                  >= L(1-p_a)(7/90) >= (7/90) L/h    (h >= 2L),
```

since the bracket is increasing in `p_a` and in `(h-L)/(h-1)` and equals
`7/90` at `(1/4, 1/2)`. The former `max p(1-p) >= 3/16` (false for
`A^{h-1}C`) is explicitly disavowed and unused. For (4),
`mu_4 <= 8(3(19L/400)^2 + 19L/400 + L^3/4) <= 2.2L^3` for all `L >= 2`:
the difference is `L(0.2L^2 - 0.05415L - 0.38)`, positive at `L = 2`
(`16.9766 <= 17.6`) with positive derivative thereafter (checked exactly);
the former `mu_4 <= 2L^3` indeed fails at `L = 2`. And
`Var(X_a) <= 19L/400 + 49L/225 = 191L/720 <= 0.27L`. F4 and F5 are fixed
exactly.

### 2.2 Soundness for `h >= 2L`: statement PASS, proof needs N2+N3 repairs

At `n >= C_0 N*(B,L,2^-u)` with `B >= h > L`, `N* >= c_B h^4 u/L` (X5(2),
`t = u`), so `tau^2 = 1.8L^3/n <= 1.8L^4/(C_0 c_B u h^4)` and at `u >= 3`,
`tau <= 0.0109 L^2/h^2 <= 0.00545 L/h`. Hence the deviation of the true
variance above every threshold `19L/400 + tau` is

```
tau'' >= (7/90)L/h - tau >= (13019/180000)(L/h) =: k L/h,   k = 13019/180000.
```

**N2.** The note then claims `tau'' >= L/28`. That is false: `(7/90)L/h` is
a *constant* at `h = 2L` (`0.0389`), so the bound is `>= k/2 = 0.03616`,
i.e. `>= 1/28`, not `>= L/28`. Explicit refutation: at `L = 10, h = 20`
the truth `S = A^19 C` is in `C_506` (any word with its own-length
spectrum has exactly one `C`: the spectrum has exactly `L` windows
containing a `C`, forcing `c_C = 1`, hence a rotation of `S`), its exact
margin is `Var(X_A) - 19L/400 = 91/450 = 0.2022 < L/28 = 0.3571`
(verifier block [G]). The shipped verifier's grid uses deviation `L/28`,
so its exponents `>= 70` do not check the stated proof. With the correct
deviation `kL/h` the centred Bernstein exponent is, for all `L, h` (using
`n >= C_0 c_B h^4 u/L`, `mu_4 <= 2.2L^3`, `Var <= 0.27L`):

```
E_centred >= (C_0 c_B k^2 u L h^2) / (8(2.2L^3 + (L^2+0.27L)kL/(6h)))
          >= (3/2) u (h/L)^2 >= 6u,
```

(the coefficient `C_0 c_B k^2/(8·2.207) = 1.515… >= 3/2`, checked exactly;
the numerator grows like `h^2` while the denominator is bounded by
`O(L^3)`, which also fills the note's unproved "minimum at `h = 2L`").
At `u = 3` this is `>= 18`, against the `ln 8` needed.

**N3.** `Var_hat = S_2 - (Xbar-mu)^2` with
`S_2 = (1/n) sum (X_i-mu)^2`. The note's one-sided Bernstein bound controls
`S_2`; since `Var_hat <= S_2`, that alone does not lower-bound `Var_hat`.
Split the deviation: `Var_hat > 19L/400 + tau` unless
`S_2 <= sigma^2 - tau''/2` or `(Xbar-mu)^2 > tau''/2`. The first has
exponent `>= (3/8)u(h/L)^2 >= 3u/2` by the same chain with deviation
`tau''/2` (coefficient `0.379… >= 3/8`, checked exactly; `>= 4.56` at
`u = 3`), and `2e^{-3u/2} <= 2^-u` for `u >= 1`. The second, Bernstein on
`Xbar` with deviation `sqrt(tau''/2)`, has exponent `>= 2.9e2 · u (h/L)^3 L^2`,
huge at every `L >= 2, u >= 3` (at `L = 2` it is `> 10^4`). So no length-`L`
candidate is accepted above probability `2^-u`: **the soundness clause
statement is correct with `C_0 = 2^28`, with corrected exponents
`>= 6u` centred / `>= 3u/2` split in place of the displayed `70`/`23u`.**

No `C_506` truth with `h >= 2L` mishandled by the test at `n >= C_0 N*` was
found. Exhaustively (verifier block [H], exact margins over every
rotation-class representative with singleton fibre): `L = 2, h = 4,5,6`
(60, 180, 374 truths), `L = 3, h = 6,7,8` (658, 2244, 7242), `L = 4, h = 8,9`
(8136, 28880) — every truth has margin `>= (7/90)L/h`, every threshold is
separated, and the minimum (exact-margin) soundness exponents are
`>= 392` centred / `>= 98` split on that grid. The bound-based worst case
above (exponent `>= 6u`) covers all `L, h` analytically.

### 2.3 Completeness: FAIL as stated (N1); repair with `sqrt(u)` in `tau`

The repaired display correctly includes the range term
`(L^2+V_a)tau/6` (F6's term), and at `u = 3` the exponent `>= 14` is
correct. But the next step — "using `n >= (u/3)C_G L·3`, failure at most
`8e^{-14u/3}`" — is unjustified, and the clause is false for large `u`.
Indeed `n tau(n)^2 = 36·0.05L^3` is independent of `n`, so the Bernstein
exponent `n tau^2/(8(3V_a^2+V_a+(L^2+V_a)tau/6))` is bounded by its
range-free asymptote `1.8L^3/(8(3V_a^2+V_a))` for every `n` and `u`
(at `L = 2` this is `< 24`; verifier block [J]).

Counterexample. Take `L = 2`, `S = g = AC` (primitive; its circular
2-spectrum `{AC,CA}` is realised only by `[AC]`), letter `A`.
`X ~ Bern(19/20) + Bern(1/60)`, `V_A = 23/360`,
`sigma_W^2 = Var((X-mu)^2) = 0.056903… > 0` (exact fractions in the
verifier). By CLT and Slutsky (`sqrt(n)(Xbar-mu)^2 ->p 0`),

```
sqrt(n)(Var_hat_A - V_A) -> Normal(0, sigma_W^2),
Pr[Var_hat_A - V_A >= tau(n)] -> 1 - Phi(sqrt(14.4)/sigma_W) =: p0 > 0
```

(`tau(n)sqrt(n) = sqrt(14.4)` for every `n`; ratio `sqrt(14.4)/sigma_W =
15.91`). Along `n_u = ceil(C_G·2·(u+ln2))` the threshold hypothesis holds
but the rejection probability tends to `p0`, which exceeds `2^-u` for all
large `u`. So `Pr[Psi accepts] >= 1-2^-u` for all `u >= 3` is false for
`Psi` as defined. (The Bernstein bound being `<= 24` already shows the
displayed proof cannot work; the CLT limit shows the statement itself
fails, not only its proof.)

Repair (same constants). Put the `u`-dependence in the threshold:
`tau_{n,u} = 6L sqrt(0.05Lu/n)` (the test receives `u` by definition).
Completeness: `n tau_{n,u}^2 = 1.8L^3 u`, and at
`n >= C_G L(u+lnL)`, `tau_{n,u}/L <= sqrt(1.8/C_G) = 8.19e-5`, giving
exponent `>= 7Lu >= 14u`, failure `<= 8e^{-14u} <= 2^-u`. Soundness:
`tau_{n,u}^2 = 1.8L^3 u/n <= 1.8L^4/(C_0 c_B h^4)` at
`n >= C_0 c_B h^4 u/L` — the `u` cancels, but the coefficient is now
`tau_{n,u} <= 0.0188 L^2/h^2 <= 0.0094 L/h` (not `0.0109`/`0.00545`), so
the deviation coefficient becomes `k' = 7/90 - 47/5000 = 3077/45000` and
the Section 2.2 coefficients become centred `>= 4/3` (exponent
`>= 16u/3`) and split `>= 1/3` (exponent `>= 4u/3`), both still
`>> u ln 2` (verifier block [J]). With this one-line change
Proposition 3.2 holds as a statement (both clauses, `h >= 2L` soundness,
`C_G = C_0 = 2^28`); as repaired in the note under audit it does not.
The work remains `O(nL)` (one pass of letter counts; `V_a(g)` in `O(L)`),
and the strong-form existential needs no enumeration over `g`.

## 3. What remains open (item 4, first half)

`(GUARD)` for `L < h < 2L` is still **OPEN**, stated as such in the
repaired note (its Section 3.2/4): the clean-count variance there is
`O(g)` against noise variance `Theta(L)`, so the variance test has no
margin at `g = O(1)`. The imported obstructions (exact-match, order-`L`
law, fixed-span, cyclic spectrum, linear window law at `h = 2L`) are
correctly imported, and by Theorem A no pairwise-statistical obstruction
can exist. With the Section 2.3 repair, the partial guard is: soundness
for `h >= 2L` and completeness at `h = L`, both at `C_G = C_0 = 2^28` —
a proved `(GUARD)`-type test on the `h >= 2L` half only. Nothing open is
called proved in the repaired note apart from Proposition 3.2's
"proved" label, which N1/N2 qualify as above.

## 4. Tags, composition (item 4, second half)

- **Tag 8 (F7): PASS.** The conditional constant is now
  `C_0 = 5 max(max(c_8, C_0^{slice}), C_0^g)` with
  `C_0^{slice} >= 1.4e12 = 14000/10^{-8}` (the dispatch table entry of the
  shared-verify composition) and `c_8 ~ 2.4e12` the Euler scale constant.
  Tags 7 (`2.4e12`) and 11 (`3e13`) conditional constants match their
  sources. All three rows are labelled conditional ("not claimed") and
  keep their `(P-complete)` home classes (`H_ACAG^bal`, `R1`, `A_dag`);
  their full `(P-sound)` stays refuted without `(GUARD)` (imported).
- **Composition: unchanged.** `U_aud''' = {L<400} ∪ R4 ∪ W_R1 ∪ H_gamma3 ∪
  W_band ∪ H7^2` and `C = 2^4149` match the audited composition; the
  bookkeeping `125·3e13 < 2^4148` etc. checks. Even with a full guard,
  `X10'` needs the home classes to cover `R0 = {h = L}` at every
  `B >= |S|`, which they do not; `X10'` remains open and is not claimed
  discharged.
- **Definition P/V use:** correct. Soundness is never inferred from
  `VERIFY_u` acceptance; the guard is composed as an additional
  `(P-sound)`-side test at the imported factor-5 shift (`X2'(c)`).

## 5. Verifiers and merge safety

Shipped verifier (repaired, from `f040a20`): rerun here — `99 [ok]`, no
`[FAIL]`, output byte-identical to the note's recorded output. Its
checks pass, but its block [F] soundness grid uses the false deviation
`tau'' = L/28` (N2) and no `u`-scaling check (N1), so passing it does not
validate those two displays.

Independent verifier
([`verify_506_full_read_bl_guard2_reaudit.py`](verify_506_full_read_bl_guard2_reaudit.py)):
`198 [ok]`, no `[FAIL]`, exit 0, in about 26 s. Key output:

```
== [B] two-point information constants ==
[ok] 1-(1-2 delta)^2 = 7/16 at delta = 1/8
[ok] rigorous ln 2 bracket inside (0.693147, 0.693148)
[ok] C_s(1/8) = 4 ln2 / ln(16/7) in (3.353, 3.354)
    NUMERIC C_s(1/8) in [3.353890, 3.353890]
[ok] C_ML(1/8) = 6 ln2 / ln(16/7) in (5.030, 5.032)
    NUMERIC C_ML(1/8) in [5.030834, 5.030834]
== [C] exact full read-law KL of the two-run pairs, L = 4..8 ==
[ok] L=4: KL(q_S||q_T) reproduces 1.008913
    NUMERIC L=4 KL(S||T) = 1.008913  KL(T||S) = 0.882285  L^2 KL = 16.143
[ok] L=8: KL(q_T||q_S) reproduces 0.444053
    NUMERIC L=8 KL(S||T) = 0.552694  KL(T||S) = 0.444053  L^2 KL = 35.372
== [D] L = 400 anchor pair: exact letter-count marginal ==
[ok] KL_A reproduces 4.15953136e-05
    NUMERIC L=400 KL_A = 4.15953136e-05   L^2 KL_A = 6.6553
[ok] the old 2.4e4 display is false at u = 3
== [G] Proposition 3.2 constants ==
[ok] correct deviation at h=2L: tau'' >= 13019/360000 >= 1/28 (constant)
[ok] the note's 'tau'' >= L/28' is FALSE at L=2 (0.0362 < 1/14)
[ok] exact margin of A^19C at L=10,h=20 is 91/450 = 0.2022
[ok] exact margin 0.2022 < L/28 = 0.3571: 'tau'' >= L/28' refuted
[ok] L=2: centred soundness exponent at u=3 = 18.21 >= 17
[ok] L=2: split soundness exponent = 4.56 >= 4
[ok] centred all-L/h exponent coefficient >= 3/2 (hence >= 6u)
[ok] split all-L/h exponent coefficient >= 3/8 (hence >= 3u/2)
== [H] exhaustive small-L check over C_506, h >= 2L ==
[ok] L=4 h=9: 28880 C_506 truths, all have margin >= (7/90)L/h
[ok] L=4 h=9: min split exponent 220.97 >= 17.5
== [J] completeness does not scale with u (new finding) ==
[ok] completeness Bernstein exponent <= 23.64 for all n,u (asymptote)
[ok] at u=30 the claimed exponent 14u/3 = 140 exceeds the asymptote
    NUMERIC sigma_W^2 = 0.056903, (tau sqrt(n)/sigma_W)^2 = 253.06, ratio = 15.91
[ok] repair: tau_{n,u} <= 0.0188 L^2/h^2 at C_0 = 2^28 (u cancels)
[ok] repair centred coefficient >= 4/3 (exponent >= 16u/3)
== [I] composition bookkeeping ==
[ok] C_0^slice = 14000/10^-8 = 1.4e12 (dispatch table entry)

OK: all independent guard2 re-audit checks passed
```

Merge safety (`git merge-tree --write-tree`, newest
`origin/optimal-noisy` = `2943c0b`, sequential order guard2 + g2audit +
g2fix): optimal-noisy+guard2 clean (tree
`a65bd50153ffb8e1c374a2f75801cb92cde512d2`), then +g2audit clean
(`620231dca5240791548eaf89be93106d86fd436c`), then +g2fix clean against
the newest optimal-noisy (`31aa77d6b9ab07e4903787d35d40a98e2a3e2d25`); no
conflicts at any step. Merge commits in each research range
(`origin/optimal-noisy..branch`): guard2 `0` (3 commits), g2audit `0`
(3 commits), g2fix `0` (5 commits, including the 3 guard2 commits it is
based on).

## 6. Limitations

- The exact KL values are NUMERIC (90-digit decimal logarithms); weights,
  supports and normalisations are exact.
- The exhaustive check is finite (`L <= 4`, `h <= 9`); the all-`L,h`
  soundness conclusion rests on the analytic chains of Section 2.2, whose
  coefficients are checked exactly but whose monotonicity steps are prose.
- The completeness refutation (N1) is asymptotic in `u` (it needs
  `2^-u < p0`, i.e. very large `u` at `L = 2`); at `u = 3` the displayed
  test does satisfy the bound. It refutes the clause as quantified over
  all `u >= 3`, which is the `(GUARD)` statement.
- No Lean, no milestone claim, no general lower bound. The `sqrt(u)`
  repair in Section 2.3 is proved here for the variance test only; it
  does not prove `(GUARD)` for `L < h < 2L`.

## Ledger

- **Question.** Independent re-audit of the repaired guard2 note at
  `f040a20`: for each finding F1-F9 of the audit at `11209b18`, does the
  repair fix it exactly; re-derive Theorem A's constants and comparator
  `B`; check Proposition 3.2's repaired constants and both `(GUARD)`
  clauses for `h >= 2L` at `C_G = C_0 = 2^28`, hunting for a `C_506`
  truth with `h >= 2L` mishandled at `n >= C N*`; check the tag-8
  constant, the open regime, `U_aud'''`/`C = 2^4149`; run the shipped
  verifier, write an independent exact verifier, and test merge safety.
- **Result.** F1-F5, F7, F8 **PASS**; F9 **PASS with a minor further
  repair** (state `q_S != q_T`); F6 **PASS for the range term, with a
  further repair needed** (N1). Theorem A: `C_s(1/8) = 4ln2/ln(16/7) =
  3.3539`, `C_ML(1/8) = 6ln2/ln(16/7) = 5.0308`, comparator `B` at the
  pair's ceiling, exact KL table reproduced. Proposition 3.2:
  **soundness statement correct** (deviation `>= (13019/180000)(L/h)`,
  exponents `>= 6u` centred / `>= 3u/2` split; the displayed
  `tau'' >= L/28` and exponent `70` are false — N2 — and the proof needs
  the centring split and the `h`-monotonicity step — N3); **completeness
  statement false as stated** for large `u` (N1, CLT counterexample at
  `L = 2, S = AC`), repaired by `tau_{n,u} = 6L sqrt(0.05Lu/n)` at the
  same constants. No `h >= 2L` truth mishandled on the exhaustive grid
  (`L <= 4, h <= 9`) or by the bound-based chains. `(GUARD)` for
  `L < h < 2L` still OPEN; tags 7/8/11 conditional constants correct
  (tag 8: `max(c_8, C_0^{slice})`, `C_0^{slice} >= 1.4e12`);
  `U_aud'''`, `C = 2^4149` unchanged; shipped verifier `99 [ok]`
  (byte-identical output), independent verifier `198 [ok]`, merge-tree
  clean in guard2+g2audit+g2fix order, `0` merge commits per range.
- **Epistemic class.** Independent re-audit: re-derived proofs, exact
  counterexamples to two displayed constants (N1 asymptotic, N2 at
  `L = 10`), corrected analytic chains, exact finite computations (own
  verifier), merge tests. No new theorem about the problem is claimed;
  the `sqrt(u)` repair is a proved fix for the variance test only.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*`
  comparator knows `B` not `h`; Definition P with Definition V; audited
  `X5` items 1-4 imported; `(GUARD)` quantified over all integers
  `u >= 3` as in the length-guard note.
- **Evidence.** Sections 1-5;
  [`verify_506_full_read_bl_guard2_reaudit.py`](verify_506_full_read_bl_guard2_reaudit.py)
  (`198 [ok]`, exit 0); shipped verifier rerun (`99 [ok]`);
  `git merge-tree --write-tree` sequential merges and
  `git rev-list --merges` counts.
- **Failed approaches.** Taking the shipped verifier's exponent grid at
  face value (it uses the false deviation `L/28`); accepting the
  `8e^{-14u/3}` scaling (the exponent is `O(1)` in `u` at fixed `L`);
  reading the centred-sum Bernstein bound as a bound on the empirical
  variance (it is an upper bound on it); treating "distinct words" as
  `q_S != q_T` without stating it.
- **Recommended next packet.** (i) Apply the two repairs to the guard2
  note: `tau_{n,u}` with the `sqrt(u)` factor, and the corrected
  deviation/exponents (`>= 1/28` at `h = 2L`, `>= 6u`/`>= 3u/2`) with the
  centring split — then the `h >= 2L` partial guard is proved at
  `C_G = C_0 = 2^28`. (ii) `(GUARD)` for `L < h < 2L`: an `O(nL)`
  composite test with uniform separation over the `4^L` candidates, a
  word-RAM lower bound, or a branch-specific abstention proof.
  (iii) Decide tag 9 (unchanged).
- **Branch and commit.** `research/506-s49-g2reaudit-20261212`, based on
  `origin/optimal-noisy` at `2943c0b`; this note and
  `verify_506_full_read_bl_guard2_reaudit.py` are committed on the branch
  (signed) and pushed to origin. Not merged.
