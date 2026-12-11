# Independent audit of the R2 composite-check note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-ccaudit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited source is
`docs/research/r2-composite-check-506.md` with
`docs/research/verify_506_r2_composite.py`, fetched from
`origin/research/506-s49-compchk-20261211` at `1a092f3`; the audited branch
was not edited. Context was read on `origin/optimal-noisy` at `e5df7d2`:
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) with
[regime-r2-promise-check-audit-506.md](regime-r2-promise-check-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with
[nstar7-audit-506.md](nstar7-audit-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md),
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Sec. 7
(`X5(2)`) and
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (`X5(3)`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This audit settles no milestone, supplies no estimator, proves no general
lower bound and makes no Lean claim.

Companion finite verifier:
[verify_506_r2_composite_audit.py](verify_506_r2_composite_audit.py)
(standard library only; independent re-implementation, importing neither the
audited verifier nor any other shipped verifier; exact `Fraction`/integer
arithmetic, logarithms only through a rigorous rational bracket for `ln`).

## 0. Verdicts

Sub-verdicts are given where one packet claim mixes a proved statement with an
assumed one.

| # | Packet claim | Verdict |
|---|---|---|
| 1 | Theorem 2.6: `N* D(q_S,q_T) >= ((u-2) ln 2)/2` for every class pair `<= B`; pair Bayes at `6 N*`, `C0 = 6`, `u >= 3`; min-KL form; Prop. 2.8 | **PASS with stated repairs** (Sec. 2): the two-point argument, every inequality direction and the constants are correct. Lemma 2.2's test is stated with `P`/`Q` interchanged (the proof is correct); the displayed lower bound `C0 >= 2u/(u-2)` is not the sharp one (the sharp threshold at `u = 3` is `~5.03`, so `C0 = 6` is the minimal integer but the formula is not proved); Prop. 2.8's proof sketch calls a `Theta(p)` term `o(p)` (the conclusion is correct). |
| 2 | Proposition 3.1: class membership (simple spectrum, singleton fibre) of a returned `g` is checkable deterministically in `O(nL)`, including the output-length charge | **PASS** (Sec. 3). |
| 3 | Lemma 3.2: no length-only cap can certify `|g| <= B` (m-sequence construction with `X5(3)`) | **PASS** (Sec. 4); the statement and its use are correct, and it refutes length-only caps only, as the note says. |
| 4a | Theorem 4.1: composite with `B` known, `C0 = 1`, unrestricted work | **PASS** (Sec. 5.1). |
| 4b | Theorem 4.2: list/Euler version, `M = O(1)`, conditional on `(O3)` | **PASS** (Sec. 5.2). |
| 4c | GLR cost bound | **PASS as an upper bound** (Sec. 5.3); no lower bound is claimed. |
| 4d | Score-only test refuted at `L = 2` | **PASS** at the stated scope (Sec. 5.4); it is not an `L >= 400` refutation, and the note says so. |
| 4e | Exact-window-count test refuted at the R2 scale | **FAIL as stated** (Sec. 5.5): the argument is correct at the decoder completeness scale `n_q`, but it is not shown that `n_q >= C0 N*(B,L,2^-u)`, which is needed for `(P-sound)` to apply there. The conclusion follows conditionally on an `X5(5)`-type upper bound. |
| 5 | Proposition 4.3: `(LEN) + (COMP)` give `(P-sound)` for R2 under Definition P | **PASS with stated repairs** (Sec. 6): the split and the union bound are correct, but the `u -> u+1` shift costs a factor `5` in `N*` (not `2`), the branch's internal exponent has to be reconciled with the `VERIFY_u` interface, and `L < 400` is not covered by `(LEN)`/`(COMP)`. |
| 6 | Definition P for R2 outright / `O(nL)` length-blind composite test | **NOT PROVED** is correct as a status (Sec. 6); the note does not overclaim it. |

## 1. What is re-derived and what is imported

* **Source facts** (read, not re-proved here): Theorem 6.1 of
  [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
  (audited with repairs in its audit); Definition P and Definition V of
  [composition3-promise-506.md](composition3-promise-506.md),
  [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md);
  `X1'`-`X5'` of composition3, in particular `X2'(c)`, `X5(2)` and `X5(3)`;
  Proposition 4.1 of
  [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) (audited
  PASS).
* **Proofs re-derived in this audit**: the two-point bound and its dyadic
  algebra (Sec. 2), the membership certificate (Sec. 3), the m-sequence cap
  obstruction (Sec. 4), Theorems 4.1-4.2 and the GLR count (Sec. 5), the
  `(LEN) + (COMP) => (P-sound)` step (Sec. 6).
* **Finite computations** (evidence only, in
  [verify_506_r2_composite_audit.py](verify_506_r2_composite_audit.py)): the
  exact `L = 2` score-blind pair, the exact fibre checks, the abstract
  min-`KL`/`D` identity, the constant arithmetic.
* **Hypotheses / heuristics**: `(O3)`; the uniform `B > L` upper bound
  `X5(5)` (open, and only needed by one refutation); the m-sequence family's
  band membership at `L >= 400` (imported from the audited middle-band3
  Lemma 1.3).

## 2. Claim 1: Theorem 2.6 and its constants

### 2.1 The two-point argument is correct

Fix `S, T in C_506` with `|S|, |T| <= B`, `T` not a rotation of `S`, and
`n0 = N*(B,L,2^-u)`. By the definition of `N*` (and Lemma 2.5, which shows
that the infimum is attained) an estimator `A*` that may depend on `B`
satisfies `sup_{|R| <= B} Pr[A* is not a rotation of R] <= 2^-u`. Inducing
from `A*` the test "declare `S` iff `A*` outputs a rotation of `S`" gives both
errors `<= 2^-u`: under `S` the error event is `A*` not a rotation of `S`;
under `T` it is `A*` outputting the `S`-class, which is an error because `S`
is not a rotation of `T`.

For any randomized test with errors `e_P, e_Q`,
`1 - TV <= e_P + e_Q <= 2 max(e_P, e_Q)`: a randomized test is a function
`phi in [0,1]`, `e_P + e_Q = 1 - integral phi (p - q) >= 1 - TV`. Then
`e <= 2^-u` gives `TV >= 1 - 2^{1-u}`. Bretagnolle-Huber
`TV <= sqrt(1 - rho^{2n})` (`rho = e^{-D}`) gives

```
rho^{2n} <= 1 - (1 - 2^{1-u})^2 = 2^{2-u} (1 - 2^{-u}),
2 n D >= (u-2) ln 2 - ln(1 - 2^{-u}) >= (u-2) ln 2.
```

Every inequality is in the valid direction: the test error bounds `TV` from
below, `TV` bounds `rho^{2n}` from above, and the dyadic identity is exact
(`1-(1-d)^2 = 2d - d^2` with `d = 2^{1-u}`). The constant `C0 = 6` is
`6 (u-2)/2 >= u`, i.e. `3(u-2) >= u`, true exactly for `u >= 3`.
Corollary 2.7's error bound is then `e^{-nD} <= 2^{-u}` by Lemma 2.2.

### 2.2 `delta` versus `u`

The theorem is stated at `delta = 2^-u` with integer `u >= 3`, which is the
form used by Definition P. The benchmark allows real `0 < delta <= 1/8`, and
the same derivation runs verbatim with real `t = log2(1/delta) >= 3`:
`e_n <= 2^-t` gives `TV >= 1 - 2^{1-t}`, hence
`2 N* D >= (t-2) ln 2 - ln(1-2^-t)`. The integer `u` is a rounding of `t`
used by Definition P, and `N*(B,L,delta) <= N*(B,L,2^-u)` for `u >= t`
(monotonicity: a smaller error requirement is harder), so the integer form
is the stronger-error form and the real form follows by using `t` directly,
not by monotonicity. No error in the note, which only states the integer
form.

### 2.3 Constants: `C0 = 6` is sufficient and is the minimal integer

The note says `C0 = 6` "is best possible for this argument at `u = 3`
(`C0 >= 2u/(u-2)`, maximized at `u = 3`)". The integer conclusion is right,
but the displayed lower bound is not the sharp one. Using the sharper bound
already proved in Lemma 2.3, the requirement at `u = 3` is

```
C0 * (ln 2 - ln(7/8))/2 >= 3 ln 2,
C0 >= 6 ln 2 / (ln 2 + ln(8/7)) ~= 5.03.
```

So `C0 = 5` fails at `u = 3` and `C0 = 6` is the minimal integer, while
`C0 >= 2u/(u-2) = 6` as a *real* lower bound is not proved (5.5 would do).
For `u >= 4`, `C0 = 4` already works (`2(u-2) >= u`). The uniform integer
constant is `6`, driven by `u = 3`; this is checked with the rigorous `ln`
bracket in verifier block A. The wording should be "the minimal integer for
this argument is 6", not "`C0 >= 2u/(u-2)`".

### 2.4 Repair: Lemma 2.2's test is stated in the wrong direction

The statement says: the test "declare `P` iff `q >= p`, else `Q`" has both
errors `<= rho^n`. The proof then says "Let `A = {q >= p}` be the set
declared `Q`". These cannot both hold. The proof is the correct one: on
`A = {q >= p}` declare `Q` (evidence favors `Q`), and
`P(A) <= sum_A sqrt(pq) <= rho^n`, symmetrically `Q(A^c) <= rho^n`. The
statement should read "declare `Q` iff `q >= p`, else `P`" (equivalently,
"declare `P` iff `p > q`"). On the exact rational pair
`P = (1/2,1/2)`, `Q = (1/4,3/4)` the stated test has errors
`(1/2, 3/4)`, the proved test `(1/2, 1/4)` (verifier block B). This is a
statement typo, not a mathematical gap, but the direction matters because
Corollary 2.7 invokes "the Bayes test of Lemma 2.2".

### 2.5 The min-`KL` form and the comparison with mbcheck `(2.1)`

Lemma 2.4 is correct: `rho = E_P sqrt(Q/P) >= exp(-KL(P||Q)/2)` by Jensen, so
`D <= KL/2` in both directions, and `n0 minKL >= (u-2) ln 2`. The comparison
with `(2.1)` of
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md)
(`KL >= 2(1-2^{1-u})^2/n` from Pinsker) is also correct: `(2.1)` is larger at
`u = 3, 4` and the min-`KL` form is larger from `u = 5` on
(`(u-2) ln 2 >= 3 ln 2 > 1.758`). Verifier block I decides the three signs
with the rational `ln 2` bracket. Note `(2.1)` is stated for one direction
while `minKL` is the smaller of the two, so the comparison is favorable to
Lemma 2.4.

### 2.6 Proposition 2.8

The construction is right but the proof sketch is imprecise. Keeping
`s = e^{-M/2}` symbolic, `eta = p s^2`, the laws are
`P = (1-p-eta, p, eta)` and `Q = (1-p-eta, p s^2, p(1-s^2)+eta)`, and

```
rho = (1-p-eta) + p s + sqrt(eta (p(1-s^2)+eta))
    = (1-p-eta) + p s + p s = 1 - p (1-s)^2.
```

The middle term `p e^{-M/2}` is `Theta(p)`, not `o(p)` as the sketch says;
the exact identity gives `D = -ln(1 - p(1-e^{-M/2})^2) ~ p = 1/M`, and
`KL(P||Q) = pM + o(1) -> 1`, `KL(Q||P) -> 1`. So `minKL/D -> infinity`, as
claimed. Verifier block C checks the identity for rational surrogates of
`s` (it is algebraic in `s`) and the float ratio for the five `M` values.

## 3. Claim 2: Proposition 3.1

Re-derived. If `(V1)-(V3)` pass, the order-`(L-1)` spectrum multigraph has
in-degree = out-degree = 1 at every vertex and all multiplicities 1, so it is
a disjoint union of directed cycles; `(V2)` connectedness makes it one cycle;
the Euler circuit of a simple directed cycle is unique up to rotation; the
cycle spelling is a rotation of `g`. Hence the `L`-spectrum of `g` has the
unique Euler circuit `g`, so the own-length fibre is a singleton. All
`(L-1)`-mers are distinct, hence all `L`-windows are distinct (an `L`-window
is determined by its first `(L-1)`-mer plus its last letter); a period
`0 < q < h_g` would repeat windows, so `g` is primitive. `h_g >= L` is
`(V1)`.

Work: the dictionary of `h_g` `(L-1)`-mers costs `O(h_g L)`; the cycle walk
and spelling comparison `O(h_g L)`; writing the output `(g,M)` costs
`O(h_g L)`. Under the guard `n >= L` and `h_g <= U`, the ceiling
`U = max{u' : G u'^4 u <= nL}` satisfies `U <= n + L + 1` because
`u'^4 <= nL/(Gu)`, `G >= 1`, `u >= 3` and `n >= L >= 2`; hence
`h_g L = O(nL)`. The note's `(V2)` is redundant once `(V3)` holds, which is
harmless. **PASS.**

## 4. Claim 3: Lemma 3.2

Re-derived. Take the m-sequence family of the audited middle-band3 Lemma 1.3:
`h_q = 2^q - 1`, `L_q = floor(5h_q/6)`, `g_q in W_band(L_q)`, so `h_q` is a
home length and `6L_q/5 <= h_q <= 2L_q` (verifier block G). Fix `u = 3` and
`n_q = 192 h_q^4 * 3 / L_q`. Completeness of the R2 branch at the home truth
`g_q` forces any length sub-check `phi(|g|,n,L,u)` that gates the return to
pass `(h_q, n_q, L_q, 3)`. In the `B = L_q` scenario, `X5(3)` gives
`N*(L_q,L_q,2^-3) <= 15000 L_q (3 + ln L_q)`, and the quadratic argument
shows `n_q >= C0 * 15000 L_q (3 + ln L_q)` for large `q` and every fixed
`C0` (for `C0 = 6` at `L >= 400`; the verifier checks the exact integer
inequality for the actual instances `q = 9..12`, where `L_q >= 400`). So the
same tuple is a promise-scale tuple with `B = L_q`, and soundness by length
alone would require `phi` to reject `h_q > L_q` there: contradiction with
completeness.

The statement and its use are correct, including the limitation recorded in
the note's remarks: `(V1)`'s ceiling points the wrong way (`U >= B` under the
promise), the `Bcap(n)` route needs the open `X5(5)`, and the audited
obstruction family `S_k` has a branching spectrum, so `(V3)` rejects it. The
lemma does not refute a data-dependent length test, and the note does not
claim it does. **PASS.**

## 5. Claim 4: composite step, GLR and refutations

### 5.1 Theorem 4.1 (PASS)

The test `Psi_B` that accepts iff the optimal `B`-knowing estimator `A*`
outputs a rotation of `g` is correct: if `S` is a rotation of `g`, rejection
is an `A*` error; if not, acceptance is an `A*` error under `S`. Both are
`<= 2^-u` at `n >= N*`, so `C0 = 1`. The two naive length-blind variants fail
for the stated reasons (no guarantee at the larger ceiling `|g|`, and no
`X5(5)`).

### 5.2 Theorem 4.2 (PASS, conditional)

For a list of `M` rotation classes containing `S` and `g`, at exponent
`u' = u + ceil(log2 M)`, `M 2^{-u'} <= 2^{-u}`. At `n >= 6 N*(B,L,2^-u')`,
Corollary 2.7 bounds each pairwise error by `2^{-u'}`; the argmax errs only
if some `R != S` in the list beats `S`, so the union bound gives `2^-u`.
`X2'(c)` gives `N*(2^-u') <= 5^{ceil((u'-u)/2)} N*(2^-u)`, so
`C0 = 6 * 5^{ceil(ceil(log2 M)/2)}` suffices; for `M = O(1)` this is
absolute and the work is `O(MnL) = O(nL)` under `(O3)`. The Euler
specialisation and its three caveats (spectrum recovery off `W_band` open,
different-spectrum rivals not listed, branching spectra can give a
super-constant list) are correctly stated.

### 5.3 GLR cost (PASS as an upper bound)

Under the promise `B <= Bcap(n) = (nL/(C0 c_B u))^{1/4} + L` (`X5(2)`, plus
the trivial `B = L` case), the number of rival words of length `<= Bcap` is
`sum_{h<=Bcap} 4^h <= (4/3) 4^{Bcap}` (verifier block H). One likelihood is
`O(nL)` under `(O3)` and `O(n Bcap L)` naively
(`q_R(y) = 60^{-L}|R|^{-1} sum_x 57^{matches}`); hence
`O(4^{Bcap} nL)` with `(O3)` and `O(4^{Bcap} n Bcap L)` without. This is an
upper bound on the fastest known exact method; `Bcap = Theta((nL/u)^{1/4})`
and no lower bound is proved. The note is explicit that "no `O(nL)` test
exists" is not proved, which is correct.

### 5.4 Score-only refutation (PASS at its stated scope)

The identity
`E_{q_S} s_g - E_{q_g} s_g = -KL(q_S||q_g) - (H(q_S)-H(q_g))` is a one-line
consequence of `E_{q_S} log q_g = -H(q_S) - KL(q_S||q_g)`. At `L = 2`,
`g = 0011` and `S = 01` are both primitive singleton-fibre words (exhaustive
check), `q_g != q_S`, and `T_g = sum_{w in W_g} 57^{matches}` has identical
grouped laws under the two truths (`{4: 1/900, 116: 29/450, 3364: 841/900}`,
exact). Therefore every test that sees only `s_g` has zero power on this
pair. The scope caveat (no such pair at `L >= 400` is exhibited; this
refutes the uniform-in-`L` principle and any proof from `KL` alone) is
honest and correct. Verifier block D rechecks the fibre claims, the
normalisation and the identical grouped laws.

### 5.5 Exact-window-count refutation: FAIL as stated

The mechanism is correct. Let `g_L` be the m-sequence, `h = |g_L|`,
`L = floor(5h/6)`, `B = h`, `u = 3`, `n = n_q = 192 h^4 * 3/L`, and
`N_hit = #{i : Y_i in W_{g_L}}`. For any truth law,
`p = Pr[Y in W_{g_L}] <= h (19/20)^L`, since each window likelihood is at
most `(19/20)^L`. Coupling the `n` Bernoulli coordinates maximally,

```
TV(law(N_hit | q_{g_L}), law(N_hit | any rival)) <= n |p - p'| <= 2 n h (19/20)^L.
```

With `h <= 2L` and `n <= 192 * 16 * 3 L^3 = 9216 L^3` this is at most
`2 b_L` with `b_L = 18432 L^4 (19/20)^L` (verifier block F), and
`b_{L+1}/b_L = ((L+1)/L)^4 (19/20) < 24/25` for `L >= 400`, so `b_L -> 0`.
A count-only test that accepts `g_L` with probability `>= 7/8` therefore
accepts the rival `S_L = A^{h-1}C` (which is in `C_506`: any word with its
spectrum has one `C` and `h-1` `A`s, hence is a rotation; verifier block E)
with probability at least `7/8 - 2b_L -> 7/8`, not `<= 1/8`.

What is missing is the scale premise. `(P-sound)` is required at
`n >= C0 N*(B,L,2^-u)`, but `n_q` is only the decoder's completeness scale.
`Definition P` requires completeness at *every* `n >= N_q`, so a count-only
test complete at `n_q` is also complete at `n' = max(n_q, C0 N*)`; the TV
bound, however, is only small at `n_q`-scale (it grows with `n`), and no
upper bound `N*(B,L,2^-u) = O(B^4 u/L)` is available at `B = h > L` (`X5(5)`
is open). So the argument does not establish that `n_q` is a scale where
soundness is required.

Corrected statement: *At the completeness scale `n_q`, a count-only test
that is complete there is not `(P-sound)` there. Hence count-only tests do
not satisfy `(P-sound)` at `n_q` provided `n_q >= C0 N*(B,L,2^-u)`
(equivalently, provided an `X5(5)`-type upper bound holds at `B = h`).*
The finite arithmetic of the note is right; the promise-scale step is
conditional and should be labelled so.

## 6. Claim 5: `(LEN) + (COMP) => (P-sound)`

### 6.1 What is correct

Assume the branch skeleton: run the decoder `E`, check `(V1)-(V3)`, run the
data test `Psi`, return only if `Psi` accepts. On the bad event (a verified
`g` that is not a rotation of `S`), split on `|g| > B` and `|g| <= B`:

* `|g| > B`: a verified return implies `E` returned `g` with `|g| > B`, so
  `(LEN)` bounds it;
* `|g| <= B`: `(V3)` makes `g` a simple-spectrum member of `C_506`, and
  `(COMP)`-soundness bounds the acceptance probability.

The two-event union bound is correct, and the completeness argument is
correct: Theorem 6.1 at exponent `u+1` needs `n >= 192 B^4 (u+1)/L`, and
`192(u+1) <= 256 u` for `u >= 3`, so `n >= (256/c_B) N*(B,L,2^-u)` suffices
(on `R2`, `h > L`, so `X5(2)` applies); `(V1)-(V3)` pass on the `W_band`
success event, and `(COMP)`-completeness at `u+1` gives the final
`1 - 2^-u` by intersection.

### 6.2 Three repairs

1. **Exponent/interface.** The note's skeleton runs `Psi(Y,g,u)` and returns
   a `VERIFY_u`-accepted certificate, but the proof uses `(LEN)` and
   `(COMP)` at exponent `u+1`. `(LEN)` at `u+1` bounds the decoder run at
   `u+1`, and `(COMP)`-soundness at `u+1` bounds `Psi_{u+1}`, not
   `Psi_u`. As written the proof establishes the soundness of a *different*
   branch. Repair: define the R2 branch to run `E` and `Psi` at confidence
   `u+1` while the interface exponent is `u`, and let the branch's fixed
   verifier be `VERIFY_u := (V1)-(V3) and Psi_{u+1}` (Definition V allows any
   fixed deterministic predicate), or prove the monotonicity
   `Psi_{u+1} accepts => Psi_u accepts` and the analogous decoder
   monotonicity. This should be stated, not implicit.
2. **Constant.** One exponent step costs `5` in `N*`, not `2`: `X2'(c)` with
   `s' = 1` gives `N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)` (verifier block H).
   The factor `2` in the proof is only the union bound
   `2 * 2^-(u+1) = 2^-u`. Corrected constant:
   `C0' = 5 * max(C0^{LEN}, C0^{COMP})` (plus the `2^-t` conversion if
   `delta` is real).
3. **`L < 400`.** `(LEN)` and `(COMP)` are stated for `L >= 400`, while
   `(P-sound)` in Definition P quantifies over all `L >= 2`. Add
   "if `L < 400`: `ABSTAIN`" to the R2 branch; `H_q = W_band` already
   requires `L >= 400`, so `(P-complete)` is unaffected, and `(P-sound)` is
   then trivial below 400. Without this guard the reduction is incomplete.

### 6.3 The pairwise-bound wording

The note's ledger says the missing statements "together with the proved
pairwise bound give `(P-sound)` (Proposition 4.3)". Proposition 4.3 uses
`(COMP)`, not the pairwise bound. The pairwise bound (Theorem 2.6 /
Corollary 2.7) gives the pairwise oracle test at `6 N*`; it does not control
the composite over the exponentially many rivals, which is exactly what
`(COMP)` asserts. The sentence should say that `(LEN) + (COMP)` give
`(P-sound)`, and that the pairwise bound is the `M = O(1)` shadow of
`(COMP)`. With the three repairs above, **the implication is correct** and
nothing else is missing: `(COMP)` is sufficient, not necessary, as the note
says.

## 7. Finite verifier of this audit

`python3 docs/research/verify_506_r2_composite_audit.py` (5989 checks, ends
`all checks passed`) checks independently:

* **A.** BH dyadic identity and `C0` arithmetic: `C0 = 6` from `(2.A)`;
  `C0 = 4` for `u >= 4`; at `u = 3` the sharp threshold is `~5.03` (`C0 = 5`
  fails, `C0 = 6` works) using a rigorous rational `ln` bracket.
* **B.** Lemma 2.2's direction on the exact pair `(1/2,1/2)`, `(1/4,3/4)`:
  the stated test has errors `(1/2,3/4)`, the proved test `(1/2,1/4)`.
* **C.** Proposition 2.8: the exact identity `1 - rho = p(1-s)^2` for
  rational surrogates `s` of `e^{-M/2}`, and the labelled-float ratio `> M/4`.
* **D.** The `L = 2` score-blind pair: exhaustive singleton-fibre checks for
  `0011` and `01`, normalisation, `q_g != q_S`, and the identical grouped
  `T_g` law with its exact values.
* **E.** `A^{h-1}C` has singleton `L`-spectrum fibre: exhaustive over binary
  rivals for `3 <= h <= 14`, all `2 <= L <= h`.
* **F.** Exact-window arithmetic: the TV coefficient
  `2*9216*2 = 2*18432`, the geometric ratio for `L = 400..2000`, and
  `b_1000 < 1`.
* **G.** m-sequence relations (`6L <= 5h`, `h <= 2L`) and the quadratic, plus
  the exact integer inequality for the actual `q = 9..12` instances.
* **H.** Exponent arithmetic: the one-step cost `5`, `M <= 2^ceil(log2 M)`,
  the selector union bound and the rival count.
* **I.** Pinsker `(2.1)` versus the min-`KL` form at `u = 3, 4, 5`, decided
  with the `ln 2` bracket.

The audited companion verifier
`verify_506_r2_composite.py` was re-run unchanged from the audited branch
and passes with its claimed `4098` checks; this audit's verifier is separate
and imports nothing from it.

## Ledger

* **Question.** Audit, with independent re-derivation, the R2
  composite-check note: the two-point Bhattacharyya bound at `N*` and its
  constants (Q1), the `O(nL)` membership check (Q2), the length-cap
  obstruction (Q3), the composite/list/GLR statements and the two
  refutations (Q4), and whether `(LEN) + (COMP)` give `(P-sound)` for R2
  under Definition P (Q5).
* **Result.** Q1 PASS with repairs: the two-point bound, all inequality
  directions and the constants are correct; Lemma 2.2's test direction is a
  typo; `C0 = 6` is the minimal integer but the displayed lower bound is not
  sharp; Prop. 2.8's sketch misstates a `Theta(p)` term. Q2 PASS. Q3 PASS.
  Q4: Theorems 4.1/4.2, the GLR upper bound and the score-only refutation
  PASS at their scopes; the exact-window refutation is correct at the
  completeness scale but is not proved at a `(P-sound)` scale without an
  `X5(5)`-type upper bound. Q5 PASS with repairs: the implication holds if
  the branch runs at `u+1` with a matching `VERIFY_u`, `C0'` absorbs the
  `X2'(c)` factor `5`, and the `L < 400` guard is added.
* **Epistemic class.** Independent audit: re-derived proofs and exact finite
  checks; imported source facts at their audited scopes; one open
  `X5(5)`-type premise identified. No new theorem about the benchmark, no
  estimator, no lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; `epsilon = 1/20`; Definition P/V of
  composition3 (audited); Theorem 6.1 on `W_band` (audited with repairs);
  `X2'(c)`, `X5(2)`, `X5(3)` (audited); nstar8 Proposition 4.1 (audited);
  `(O3)` only where the audited note assumes it.
* **Evidence.** Sections 2-6 of this note;
  [verify_506_r2_composite_audit.py](verify_506_r2_composite_audit.py)
  (5989 checks); the audited verifier re-run (4098 checks, unchanged).
* **Failed approaches.** Closing the exact-window refutation without an
  upper bound on `N*` at `B = h > L`; treating the `u -> u+1` exponent shift
  as a factor `2` in `N*`; assuming the stated direction of Lemma 2.2;
  treating `2u/(u-2)` as the sharp `C0` threshold.
* **Recommended next packet.** Prove an `X5(5)`-type upper bound
  `N*(B,L,delta) <= C B^4 t/L` at least for `B = O(L)` (this would make the
  count-only refutation unconditional), or restate it conditionally; settle
  the R2 branch's internal-exponent convention so that Proposition 4.3
  matches `VERIFY_u` exactly; and prove `(LEN)` for the R2 decoder, which is
  the remaining length obstacle.
* **Branch and commit.** `research/506-s49-ccaudit-20261211`; this note and
  its verifier are committed there (signed commits, no merge into `main`, no
  edit of the audited branch).
