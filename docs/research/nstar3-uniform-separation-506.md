# Separation at 5% noise: the transposition scale, the k*-marginal theorem, and the uniform-survivor question (#506)

Status: **correction (nstar5-audit-506.md): the `k* = 2` bound
`2 lambda^4/h'^2` holds only when `h` divides `h'`; for other cross-length
pairs it is false (S = 000111, T = 00001111, L = 2) and the proved form is
`8 lambda^4 g^2/(h^2 h'^2)` with `g = gcd(h, h')`.** Earlier status: **partial
analytical result, independently audited** in
`nstar3-audit-506.md` (transposition scale and `c_L = (L-1)(v5^2 - beta^2)`
for every `L` pass; the `k* = 2` constant is `2 lambda^4 = 1.5177`; the
corrected all-`k*` bound is not proved (its `l1` step is false) and stays
open; the defect-window count must read `L+1` windows, `L-1` containing
both), session 49, branch
`research/506-s49-nstar3-20261211`. It builds on notes that are not on
`main` and were fetched for this packet: `nstar-scale-506.md`
(`847c9bd`), `nstar2-separation-506.md` (`ceeb21a`), and
`three-stage-middle-band-506.md` (`98b4829`), all on their own research
branches and not on `main`. Their claims are re-derived where relied on, and the
finite ones are re-checked in the companion verifier. No
Lean formalization, no manuscript claim, and no claim that milestone 2 is
complete.

## 1. Question

At exactly `eps = 1/20` symmetric substitution noise, in the benchmark of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), consider
primitive circular singleton-fibre truths `S, S'` of lengths
`L <= h, h' <= B`, and the frequency pre-filter of `nstar-scale-506.md`
Sec. 4.4, which leaves exactly the pairs with **proportional
compositions** (`c'/h' = c/h`). Is the per-read divergence of such a pair
uniformly bounded below,
`KL(q_S || q_S') >= c L / B^4` with `c` independent of `L, B` and the pair
(call this **(US)**)? If yes, a uniform `N* = O(B^4 t / L)` is plausible;
if no, the uniform `B^4 t / L` target is false for unrestricted
estimators.

Related question: the pair `A^{h-2}BC` / `A^{h-2}CB` (the *transposition
pair*) has equal composition and first differing window order `k* = 2`; the
question is the true scaling of its `KL` in `h` at fixed `L`.

## 2. Inputs re-checked

* **Pre-filter (Lemma P of the `nstar2` note).** At `O(B^4 t/L)` reads the
  read-letter law `K pi` is known to `l_inf` error `O(sqrt(t/(nL)))`, which
  is `<= 1/(100 B^2)` once the sample constant is large; then any surviving
  length has `c' h = c h'` for its composition `c'`. The integer step is
  reproduced in the verifier for `B <= 10`. Two same-length survivors
  therefore have equal compositions; two different-length survivors have
  exactly proportional ones. I use this as an imported lemma.
* **Theorem B of the `nstar2` note.** `KL >= 2 lambda^{2k*}/h'^2`,
  `lambda = 14/15`, for proportional survivors. The statement is not
  established for `k* >= 3`: its proof uses `K^{tensor k*} D = lambda^{k*} D`,
  which fails when some partial sum of `D` over a non-contiguous subset of
  coordinates is nonzero, and `k*` controls only contiguous marginals
  (Sec. 4, explicit counterexample). For `k* = 2` the proof is correct.
  A corrected bound with a slightly weaker constant is proved in Sec. 4.3.
* **Transposition table of the `nstar2` note.** Its reading "consistent
  with `(log h)^2/h^2`" is based on `h*KL` decreasing, which is
  pre-asymptotic; Sec. 3 shows the exact limit is `c_L/h^2`.

## 3. The transposition pair is Theta_L(1/h^2)

Fix `L >= 2`, `h >= L+1`, and

    S = A^{h-2} B C,     T = A^{h-2} C B,

with distinct `A, B, C`. Both are primitive and singleton-fibre (checked
exhaustively for small `h`; the argument of the `nstar2` note applies).
Their compositions are equal.

Write `q_S = f_S/h` and `q_T = f_T/h`, where

    f_W(y) = sum_{x in Z_h} prod_{i=0}^{L-1} K(y_i | W_{x+i}),

and `q_A(y) = prod_i K_A(y_i)` for the all-`A` read law. Every window of `S`
or `T` is `A^L` except the `2L-2` windows that contain `B` or `C` (exactly two
of them contain both, for `h >= L+1`). Hence

    f_W = h q_A + b_W,        b_W = sum_{defect windows} (prod_i K(y_i | w_i) - q_A),

and `b_W` does **not** depend on `h` once `h >= L+1`: the defect windows are
the local patterns `A^j B A^{L-1-j}`, `A^j C A^{L-1-j}`, `B C A^{L-2}` and
`C A^{L-2} B` (resp. with `B, C` exchanged), which do not see the circle.
Also `sum_y b_W(y) = 0`, and `|b_W| <= 2L 57^L`.

**Theorem 1 (transposition scale).** For every fixed `L` and `h -> infinity`,

    KL(q_S || q_T) = c_L / h^2 + O_L(h^{-3}),
    c_L = (1/2) sum_y (b_S(y) - b_T(y))^2 / q_A(y),

and, for `L = 2..5`, `c_L = (L-1)(v5^2 - beta^2)` with `v5 = 45472/855`
and `beta = 784/855`. In particular the pair is `Theta_L(1/h^2)`: not
`Theta(1/h)` and not `Theta((log h)^2/h^2)`.

**Proof.** `KL = sum_y (f_S/h) log(f_S/f_T) = (1/h) sum_y (h a + b_S) log((h a + b_S)/(h a + b_T))`
with `a = q_A`. For each read `y`, `a(y) >= (1/60)^L` and
`|b_S|, |b_T| <= 2L 57^L`, so for `h >= h0(L) := 4L 57^L 60^L` the ratios
`|b|/(h a)` are at most `1/2` and the Taylor expansion of
`(1+z) log((1+z)/(1+z'))` to second order has an explicit remainder
`O_L(h^{-3})` per read. Summing the `4^L` reads, the constant term cancels
because `sum_y (b_S - b_T) = 0`, and the `1/h` term is
`sum_y (b_S - b_T)^2/(2 a)`: the displayed `c_L`. The identity
`c_L = (L-1)(v5^2 - beta^2)` is verified exactly for `L = 2..5` in the
companion verifier; it is asserted here only for those `L`. `[]`

**Remark 3.1.** The exact values of the `nstar2` table (`h^2 KL` =
589.7, 1275.0, 2082.3, 2579.7 at `h = 256, 1024, 4096, 16384`, `L = 2`)
approach `c_2 = 2827.657` from below; the convergence is slow because the
second-order coefficients of the expansion are large. So `h*KL` decreasing
is not evidence for `(log h)^2/h^2`; it is the lower-order behaviour of an
`1/h^2` law.

## 4. The k*-marginal bound: what survives

Let `S, T` be distinct truths with `h < h' = m h` and `c_T = m c_S`. Let
`P_S^{(k)}, P_T^{(k)}` be the `k`-window distributions and
`k* = min{k <= L : P_S^{(k)} != P_T^{(k)}}`. Such a `k*` exists: `k* = L`
would give `P_T = P_S`, so the `L`-spectrum of `T` equals that of `S`, the
rotation class of `S^m` lies in `T`'s fibre, and `T` is not singleton-fibre.
Put `D = P_T^{(k*)} - P_S^{(k*)}`; its entries are integer multiples of
`1/(m h)`, it has total mass zero, and `||D||_1 >= 2/h'`.

### 4.1 `k* = 2` is proved

For a matrix `D` with zero row and column sums, `K D K^T = lambda^2 D`: in
`K = lambda I + (1-lambda) Pi` every term with a `Pi` factor is a row or
column sum. The one-coordinate marginals of `D` are exactly its rows and
columns, and they vanish because the compositions are proportional.
Pinsker then gives `KL >= 2 lambda^4/h'^2` (Corollary B1 of the `nstar2`
note, re-proved).

### 4.2 The identity fails for `k* >= 3`

The proof of the general Theorem B needs `K^{tensor k*} D = lambda^{k*} D`.
That requires the partial sums of `D` over **every** subset of coordinates
to vanish: a term with `Pi` on `J` is `(1/4)^{|J|}` times the partial sum
over `J`. `k*` controls only contiguous marginals.

Explicit counterexample: `S = 0000101`, `T = 0001001`, `h = h' = 7`,
`L = 3`. Their contiguous 2-window distributions are equal, so `k* = 3`,
but with `D = P_T - P_S` the partial sum over the middle coordinate at
`(w_0, w_2) = (0, 0)` is `-1/7`, and `(K^{tensor 3} D)(0,1,0)` differs from
`lambda^3 D(0,1,0)`. For this pair the exact `KL` is `0.347`, still above
`2 lambda^6/h^2 = 0.027`, but the proof does not establish the general
statement. The `nstar2` Theorem B should therefore be cited only for
`k* = 2` until repaired.

### 4.3 A corrected bound, uniform in `k*`

For every signed measure `D` with sum zero and every `k`,

    ||K^{tensor k} D||_1 >= (2 lambda^k - (19/20)^k) ||D||_1.

**Proof.** Expand `K^{tensor k} = lambda^k I + R`,
`R = sum_{nonempty J} lambda^{k-|J|} (1-lambda)^{|J|} (1/4)^{|J|} Pi_J`.
Each `Pi_J` is an averaging projection, hence an `l1` contraction, so
`||R D||_1 <= ((lambda + (1-lambda)/4)^k - lambda^k) ||D||_1`, and
`lambda + (1-lambda)/4 = 19/20`. []

Applied at `k = L` to `D_L = P_T - P_S` (which has `||D_L||_1 >= 2/h'`),
Pinsker gives the rigorous survivor bound

    KL(q_S || q_T) >= 2 (2 lambda^L - (19/20)^L)^2 / h'^2.      (4.1)

For `k* = 2` it is weaker than `2 lambda^4/h'^2`; its value is that it
holds for every `k*` without any identity. Numerically the constant is
`1.68, 1.41, 1.18, 0.97, 0.80, ...` for `L = 1, 2, 3, 4, 5, ...`, i.e.
`2 lambda^{2L}` up to a factor `(2 - (19/(20 lambda))^L)^2 -> 4`.

### 4.4 The loss is real for the method

When `k* = L` the only differing marginal is the full one. Any bound that
uses only `P_T^{(L)}` must bound `KL(K^{tensor L} P_S || K^{tensor L} P_T)`,
and `(4.1)` at `k = L` is the best the `l1` route gives: `K^{tensor L}` has
smallest singular value `lambda^L` on the top subspace, and no `l1` bound
below `2 lambda^L - (19/20)^L` times `||D||_1` is available.

## 5. The uniform-survivor question

### 5.1 What the marginal bounds settle

* If `k* = 2` (in particular for every pair whose 2-window distributions
  differ), `KL >= 2 lambda^4/h'^2 >= 2 lambda^4 L/B^4`, because
  `h' <= B` and `L <= B` imply `B^2 >= L`. So **(US) holds with
  `c = 2 lambda^4 = 1.417` on that class**.
* In general (4.1) gives `KL >= 2 (2 lambda^L - (19/20)^L)^2 L/B^4`
  because `B^2 >= L`. This is an absolute constant for `L <= 30`
  (`>= 0.002`) and decays like `8 lambda^{2L}`; it proves (US) with an
  `L`-dependent constant for every `L`, not with one constant.
* `c/h^2`-type statements are not available: at `k* = L` the marginal
  route cannot go below `lambda^L` (Sec. 4.4).

### 5.2 The hard regime `k* = Theta(L)`

For `k* = L` (equal `(L-1)`-spectra, differing `L`-spectra) the best
rigorous marginal bound is (4.1), `~2 lambda^{2L}/h'^2` up to the factor
`(2 - (19/(20 lambda))^L)^2 -> 4`, which is below `L/B^4` once
`2 lambda^{2L} B^2 < L`, i.e. roughly `L > 15 log B`. In this regime any
proof of (US) must bound the full `KL` directly. The available exact form
is

    KL(q_S||q_T) = sum_y q_S(y) log( q_S(y)/q_T(y) ),

and for `k* = L` we have `q_T - q_S = lambda^L D` **only if** all partial
sums of `D` vanish; otherwise `q_T - q_S = lambda^L D + R` with the `R` of
Sec. 4.3. Making the divergence small requires `q_S` to be small on the
support of `D` or `D` to be spread over rare reads. Both are properties of
explicit words and are not controlled here.

### 5.3 What the finite census shows

For binary words with `h <= 8` and `L <= 6` I enumerated all primitive
singleton-fibre truths and all same-composition pairs, and computed their
read laws (the displayed cases are re-checked exactly in the verifier). The smallest ratio `KL/(L/h^4)` observed is 154 (at `h = 5, L = 2`,
pair `00011`/`00101`), and the smallest `h^2 KL` is 12.3. At `h = 8, L = 5`
the closest survivor pair with `k* = L` (`00010011`/`00011001`) has
`KL = 1.27`, ratio `1.0e3`. The proportional cross-length examples of the
`nstar2` note have ratios 234-412. So every promised pair checked is far
above the target; but this is finite evidence, not a proof.

### 5.4 Verdict

**(US) is not decided in this packet.** Neither (a) nor (b) of the packet is
established:

* No counterexample: no promised pair with `KL = o(L/B^4)` was found, and
  the families that could plausibly produce one (near-powers with a defect,
  equal `(L-1)`-spectrum switch pairs) were only checked at small
  parameters, where their ratios are 400-1400.
* No proof: `(US)` is proved with an absolute constant when `k* = 2`
  (`c = 1.417`) and with the `L`-dependent constant of (4.1) in general;
  for `k* = Theta(L)` no direct bound was obtained. The `nstar2`
  Theorem B for `k* >= 3` is not proved (Sec. 4.2), so it cannot be used
  as if it were. Proving `(US)` would need a stability statement for the
  singleton-fibre condition, which is not available.

The finite evidence is consistent with the stronger conjecture
`KL >= c/h^2` for an absolute `c > 0` on survivor pairs, which would imply
(US) because `c/h^2 >= c L/B^4` for `L <= B^2`. The transposition pair has
`c_L = (L-1)(v5^2-beta^2)`, growing with `L`, so it is not a threat to that
conjecture.

## 6. Evidence

Run `python3 docs/research/verify_506_nstar3.py`. It checks, exactly where
possible:

* the `k* = 2` matrix identity `K D K^T = lambda^2 D` on an explicit
  transposition difference;
* the failure of the general identity: the pair `0000101`/`0001001` at
  `L = 3` has equal 2-window marginals but `K^{tensor 3} D != lambda^3 D`;
* the corrected `l1` bound `||K^{tensor 3} D||_1 >= (2 lambda^3 - (19/20)^3) ||D||_1`
  on that pair and on a random signed measure;
* the transposition exact `KL` at `h = 256, 1024, 4096, 16384` (`L = 2`)
  against `c_2 = v5^2 - beta^2`, with a relative tolerance at the largest
  `h`;
* the identity `c_L = (L-1)(v5^2-beta^2)` exactly for `L = 2..5`;
* the pre-filter integer step for `B <= 10`;
* the finite census minima of Sec. 5.3 for `h <= 8`, `L <= 6`, exactly for
  the displayed cases;
* the `k* = L = 4` example `AAAB`/`AAAABAAB` with exact `KL = 0.402` and
  ratio above 400 to `L/h'^4`.

## 7. Failed approaches and limitations

* **`c/h` same-length separation.** Refuted by the one-C pair
  (`L alpha/h^2`), as recorded by the `nstar2` note.
* **`(log h)^2/h^2` for the transposition.** The finite table is
  pre-asymptotic; the exact expansion gives `c_L/h^2`.
* **Improving the `k*`-marginal.** The `l1` route is exhausted at
  `k* = L` (Sec. 4.4).
* **Second-moment bounds at `k* = L`.** They reproduce `2 lambda^{2L}/h'^2`
  and cannot reach `L/B^4`.
* **A counterexample family.** The switch construction gives promised
  pairs with `k* = L` at small parameters, but no family with a proof of
  singleton-fibre and `KL = o(L/B^4)`.
* Exact `KL` for large `L` is out of computational reach: `4^L` reads, and
  the exact asymptotic constants are finite sums over them.

## Ledger

* **Question.** Is `KL >= c L/B^4` uniform over frequency pre-filter
  survivors, and what is the true scaling of the transposition pair?
* **Result.** The transposition pair is `Theta_L(1/h^2)` with exact limit
  constant `c_L = (L-1)(v5^2-beta^2)` (Theorem 1), not `c/h` and not
  `(log h)^2/h^2`. The `nstar2` `k*`-marginal theorem is confirmed for
  `k* = 2`, its proof is shown to fail for `k* >= 3` (explicit
  counterexample to the tensor identity), and a corrected bound
  `KL >= 2(2 lambda^L - (19/20)^L)^2/h'^2` is proved for all proportional
  survivors. The uniform-survivor question is **open**: no proof, no
  counterexample.
* **Epistemic class.** Analytical partial results plus exact finite
  computations; the uniform question is explicitly open.
* **Assumptions.** The #506 benchmark; `eps = 1/20`; primitive circular
  singleton-fibre truths; `L <= h, h' <= B`; proportional compositions
  (pre-filter survivors).
* **Evidence.** `verify_506_nstar3.py`; exact read laws and the finite
  census; the `nstar2` and `three-stage` verifiers for the imported steps.
* **Failed approaches.** `c/h`; `(log h)^2/h^2`; improving the
  `k*`-marginal; second-moment bounds at `k* = L`; finding a
  counterexample family with a proved singleton fibre.
* **Recommended next packet.** Settle the stability question: for `k* = L`
  pairs, is `q_S` on the support of `D` always at least a constant times
  `(19/20)^L/h` (which would give `KL >= c lambda^{2L}(20/19)^L/h` and,
  with a spread bound, possibly (US))? Or construct a switch family with
  proved singleton-fibre and compute its exact `KL` limit.
* **Branch and commit.** `research/506-s49-nstar3-20261211`, commit
  recorded in the branch history.
