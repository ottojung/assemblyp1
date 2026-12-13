# Independent audit of the R2 no-nearest-neighbour route note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit note.** Session 50, 2026-12-13, branch
`research/506-s50-r2routeaudit-20261213`, based on the packet base
`origin/research/506-s50-r2route-20261213` (`f973fd49`), which is based on
`origin/optimal-noisy` (`fb7ca8f7`). The accepted notes and audits were read
at `origin/optimal-noisy` (`214a96ce`) as merged. Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain
open.** I wrote none of the audited note `r2-route2-506.md`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`
for `n >= 1`, including preprocessing and output).

Companion finite check:
[verify_506_r2_route2_audit.py](verify_506_r2_route2_audit.py) (standard
library and `fractions.Fraction` only; exact `int`/`Fraction` decisions; no
randomness). It encodes the finite and arithmetic checks labelled [A]-[E]
below. The audited note's verifier
`verify_506_r2_route2.py` also passes (794654 exact checks); it checks the
arithmetic encodings of the note's displays, not the probabilistic steps.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Overlapping-block defect, success bound and mass consequence | **PASS with repairs.** The defect is real and applies to sup5 exactly as merged; the success bound is exact. The mass consequence is not proved as stated: `A_GG <= a` contradicts sup5's `D_jj >= 1-p0`, the `8/3` upper bound is invalid, but the claimed `1-eta` error lower bound (and the factor `>1000`) does not follow from an operator-norm bound. |
| 2 | Separation-certificate barrier | **PASS with repairs.** The union bound is correct for a fixed (non-adaptive) certificate family. The class definition does not state non-adaptivity, and an adaptive agreement-set scheme violates the display; add the hypothesis or restrict the class. |
| 3 | Exact-read counting | **PASS with repairs.** The kernel, the bias `18(1/57)^tau` and the variance bound are correct on `R2_small` (diameter `<= 2`). The constant `144` is a sufficient sd condition for a `3/4` guarantee, not a proved lower-bound constant; the rigorous two-point constant is `2`. The word size and the support-recovery hypothesis must be stated. |
| 4 | Bounded-support scan on `R2_lin(c,d)` | **PASS with repairs.** The distance formula, the `O(L)` scan and the mass interface with radius `D1` are correct. `R2_d2 subset R2_lin(6,2)` is off by one (`|A_S| <= 6L+1`, so use `c = 7`), and the imported `6L+1` lemma's proof is not correct as written (it is false at `L = 2`; the `L >= 3` case needs the corrected count). |

## 1. Setting and method

I read the audited note and its verifier, then the merged sources it claims:
sup5 [r2-sup5-506.md](r2-sup5-506.md), repaired sup6
[r2-sup6-506.md](r2-sup6-506.md), the sup5/sup6 audit
[r2-sup56-audit-506.md](r2-sup56-audit-506.md), the repaired assignment note
[r2-assign-506.md](r2-assign-506.md) and its audit
[r2-assign-audit-506.md](r2-assign-audit-506.md), and
[composition3-promise-506.md](composition3-promise-506.md). I re-derived the
block geometry, the binomial constants, the matrix bounds and the sample
constants exactly. No floating-point comparison decides anything below.

## 2. Item 1: the overlapping-block defect

### 2.1 The blocks in sup5 exactly as written

Sup5 Sec. 5, step 2, is explicit: for `j = 0..D1` and every representative
`w0`, the stored block is `w0[j, j + L - D1)`, of length `L - D1`. These are
**overlapping sliding blocks**, not a disjoint partition. This is the same
family as the audited route note's `b_j = [j, j + L - D1)`.

**Fact 2.1.** `D1` lies in every `b_j`: `j <= D1 < j + L - D1` because
`L - D1 > D1` (`2D1 + 1 <= tau < L`).

**Fact 2.2 (counterexample).** Let `w0 = A^L` and `Y` differ from `w0` only
at position `D1`. Then `d(Y,w0) = 1`, yet every block `Y[j, j+L-D1)` differs
from `w0[j, j+L-D1)` because every block contains the mismatched position.
This is checked for `L = 400, 401, 1000` in verifier [A].

### 2.2 Does the defect apply to sup5 as written?

Yes. Sup5 Lemma 5.2(1) says: "If `s <= D3`, then `d(Y, w0(G)) <= D1`; over
the `D1 + 1` blocks the pigeonhole principle gives one exact block, so `Y`
is assigned to `G`." The pigeonhole step is exactly the false step: with
`D1 + 1` overlapping blocks and a mismatch set of size at most `D1`, a
mismatch at the common position `D1` hits every block. The audited note is
therefore not misreading sup5: it refutes the statement as merged.

The merged sup5/sup6 audit did **not** catch this. Its Sec. 2.3 says
"Lemma 5.2 (correctness and the misassignment threshold). Part 1 is
correct", and its recorded repairs `R-1..R-19` concern the misassignment
threshold, `q`, `rho`, the proportion contamination and the probability
budget, not the pigeonhole step. So sup5 as merged still carries the false
Part 1 despite being labelled audited and repaired.

The same defect **was** caught in sup4: the merged assignment note
[r2-assign-506.md](r2-assign-506.md) Sec. 2.2 says "the audit found ... that
(1) is false (one mismatch at position `D1` lies in every block, `[A1]`)",
and the merged [r2-assign-audit-506.md](r2-assign-audit-506.md) says "its
Lemma 2.2(1) is false, as `[A1]` shows: a read with `s = 1 <= D3` can be
unassigned". The route note's citation of the `[A1]` counterexample is
accurate (the `[A1]` label lives in the sup4 audit, which is not merged; the
merged assign note records the re-derivation).

### 2.3 The success bound and the numbers

Let `a_1 = (D1+1)(19/20)^{L-D1}`. For a read from a window `w` of `G` with
`d(w,w0(G)) <= 2`, a block of `w0(G)` is clean with probability at most
`(19/20)^{L-D1}`: at an agreeing position the read keeps the letter with
probability `19/20`, at a differing one it produces the other letter with
probability `1/60 = (19/20)(1/57) < 19/20`. The union bound over the `D1+1`
blocks gives

```
P(Y assigned to G) <= P(some block of w0(G) is clean) <= a_1.
```

This is the route note's Lemma 2.3 applied to `w0(G)` (the note states the
`w` case) and Sec. 3.3. The numbers are
exact (verifier [A]): at `L = 400`, `a_1 = 1.9908335745620225... x 10^{-6}`
and `3a_1 = 5.972500723686067... x 10^{-6}`. Also `a_1 < 2 x 10^{-6}` and
`(19/20)^{L-D1} < 2^{-L/20}` are exact integer comparisons. The simpler
bound `P(Y assigned to G) <= P(Y[D1] = w0(G)[D1]) <= 19/20` is even weaker
but already shows that sup5's failure probability is not `p0`.

Sup5's `p0 = P(Bin(L,1/20) > D3)` is `4.094167145720555990... x 10^{-15}`
at `L = 400` (the note's displayed prefix `4.094167145720555...` is correct),
which is about `2 x 10^{-9}` times `a_1`. Verifier [A] checks `p0 < a_1`
exactly.

### 2.4 The mass consequence: what is proved and what is not

Sup5 Lemma 6.1(1) claims `D_{jj} >= 1-p0`, where `D_{jj}` is the probability
that a read from component `j` is assigned to `j`. This is the negation of
the defect: the defect gives `D_{jj} <= a_1` (and `<= a = 3a_1` if all
windows of a component are stored). Verifier [C] checks `a < 1-p0`, so the
two diagonal bounds are inconsistent. Lemma 6.1(3), `||A^{-1}||_inf <= 8/3`,
rests on the false `D_{jj} >= 1-p0` and is invalid.

What is true: `A = D + O`, `O_{ji} <= q` for `i != j`, `D_{jj} <= a`, so
every row sum of `A` is at most `a + hq`, hence
`||A^{-1}||_inf >= 1/(a+hq)`. At `L = 400`, `a+hq <= a + 2^{-20}` and
`1/(a+hq) > 10^5`, so the `8/3` bound is off by more than four orders of
magnitude (verifier [C]). Note also that the argument in
[r2-assign-506.md](r2-assign-506.md) Corollary 3.3 goes from
`||A e_G||_inf <= max(a,q)` to `||A^{-1}|| >= 1/max(a,q)`; a column bound on
`A` gives a lower bound on `||A||`, not an upper one. The conclusion is
right only via the row-sum bound `||A||_inf <= a + hq`, with `a + hq` in
place of `a`.

The audited note's further step "hence, with probability `>= 1-eta`, a mass
error of at least `(1/a) sqrt(ln(2h/eta)/(2n))`" is not a consequence of an
operator-norm lower bound. An operator norm does not lower-bound
`A^{-1} Z` for the realised centred vector `Z = J/n - A theta`. What can be
proved from `D_{jj} <= a` is a variance lower bound. At the tested point
`(L,h,u,eta) = (400,480,3,1/8)`, `n = 30000 h^4 u/L`, `D_min >= (19/20)^L`
and `hq/D_min < 1/3`, so `(A^{-1})_{GG} >= 1/(2 D_{GG})` and

```
Var(theta_hat_G) >= theta_G/(4 a n),   hence   sd >= (1/2) sqrt(theta_G/(a n)).
```

At `theta_G = 1/h` and `Delta = 1/(2hB)`, `(sd/Delta)^2 >= h B^2/(a n)`,
which is `1.55...` at the point: the sd exceeds `Delta`, but it is about
`1.2 Delta`, or `2.5 Delta` with the sharper factor, nowhere near
`1000 Delta`. Verifier [C] checks `4hB^2/(a n) = 6.201...` (so
`sd > Delta` even with a factor `1/4`) and that it is far below `1000^2`.
A `1-eta` error lower bound needs an anti-concentration theorem for the
weighted read sum, which the note does not supply. The `>1000` display is
therefore arithmetic on an unproved formula, not a proved mass error.

### 2.5 What in the merged chain depends on the false step

* **sup5:** Lemma 5.2(1); the paragraph "a read from `G` is correctly
  assigned except with probability at most `p0`"; Lemma 6.1(1)
  (`D_{jj} >= 1-p0`), (2) only through `p0`, and (3) (`8/3`);
  Lemma 6.2's tail; `(I_5)` and Theorem 9.1's mass term `E_mass`.
* **sup6:** Sec. 2 assumes `D_{jj} >= 1-p0` and "column-stochasticity
  `sum_j A_{ji} = 1` holds by definition". The latter is false when reads
  can be unassigned (the defect makes most reads unassigned), and
  Lemma 2.1's proof uses both. The leftover `q = P(Bin >= ceil(tau/2))`
  at sup6 Sec. 2 also predates repair `R-1`.
* **assign as repaired:** does not depend on sup5's false step; it
  records the sup4 version and treats the exact-agreement mass matrix
  conditionally. Its Corollary 3.3 carries the separate operator-norm gap
  noted above.
* **composition3:** does not cite sup5; its `X8'` middle-band branch is a
  different branch and is separately listed REFUTED at `L >= 400`. No
  statement of composition3 depends on the false step.

### 2.6 Exact repair

Withdraw or weaken the following merged statements.

1. **sup5 Lemma 5.2(1):** replace "so `Y` is assigned to `G`" by
   "hence `d(Y,w0(G)) <= D1`; if `Y` is assigned, it is assigned to `G`.
   The probability that `Y` is assigned to `G` is at most
   `(D1+1)(19/20)^{L-D1}` (at most three times that if every window of a
   component is stored)". Part 2 (misassignment threshold
   `tau-2-D1`) stands.
2. **sup5 Sec. 5 after Lemma 5.2:** withdraw "a read from `G` is correctly
   assigned except with probability at most `p0`"; use `a` in place of
   `p0` where a failure probability for correct assignment is needed.
3. **sup5 Lemma 6.1(1):** withdraw `D_{jj} >= 1-p0`; what holds is
   `D_{jj} <= a` (and `D_{jj} >= (19/20)^L`).
4. **sup5 Lemma 6.1(3):** withdraw `||A^{-1}||_inf <= 8/3`; what holds is
   `||A^{-1}||_inf >= 1/(a+hq)`. The matrix is ill-conditioned, so the
   `E_mass` mass term of `(I_5)` is not a valid upper bound and
   Theorem 9.1's mass conclusion is not proved.
5. **sup6 Sec. 2:** withdraw `D_{jj} >= 1-p0` and column stochasticity;
   re-derive Lemma 2.1 with `D_{jj} <= a` and `sum_j A_{ji} <= a+hq < 1`,
   or state it conditionally on a correct assignment.
6. **The audited note's Sec. 3.3 mass sentence:** weaken to the proved
   operator-norm statement `||A^{-1}||_inf >= 1/(a+hq)` (or the variance
   bound of Sec. 2.4); withdraw "with probability `>= 1-eta`" and the
   `>1000` factor until an anti-concentration argument is supplied.
7. **Status:** sup5's "audited, repaired" label should record that the
   sup5/sup6 audit's Part 1 verdict is wrong.

The defect itself, the success bound and the refutation of the assignment
as a correct assignment survive all repairs.

## 3. Item 2: the separation-certificate barrier

### 3.1 The proof

For a fixed certificate set `S` and stored window `w'`, the note's bound
`P(Y|_S = w'|_S) <= (19/20)^{|S|}` is correct: at a position where
`w' = w` the read agrees with probability `19/20`; where `w' != w` it agrees
with probability `(1/20)(1/3) = 1/60 <= 19/20`. The union bound over
`c_G <= 3` stored windows and `t` sets, and
`(19/20)^{|S|} <= (19/20)^{L-tau}` for `|S| > L-tau`, are correct. The
exponent comparison `(19/20)^{L-tau} < 2^{-L/20}` is exact (verifier [B]);
at `L = 400`, `L-tau = 273`.

### 3.2 The gap: adaptivity

The proof says "there are at most `c_G` choices of `w'` and `t` choices of
`S`", which is a union bound over a **fixed** family of `t` sets. The class
in Sec. 3.1 is defined only by "uses at most `t` certificates per read" and
"every certificate ... satisfies `|S| > L-tau`". If `S` may depend on `Y`,
the bound `P(Y|_S = w'|_S) <= (19/20)^{|S|}` does not apply to the chosen
`S`.

A concrete counterexample: with one stored window `w'`, choose
`S = {p : Y[p] = w'[p]}`. Then `Y|_S = w'|_S` always, `|S| = L - d(Y,w')`,
and `|S| > L - tau` whenever `d(Y,w') < tau`. For a truth `w = w'` this
scheme succeeds with probability `>= 1 - P(Bin(L,1/20) >= tau)`, vastly
more than `c_G t (19/20)^{L-tau}`. Verifier [B] checks a finite instance
(`L = 10`, `tau = 4`, `d = 3`). The scheme computes the agreement set, i.e.
per-position match information, which the note's prose intends to exclude,
but the formal class does not exclude it.

**Repair:** define the class as non-adaptive: the `t` certificate sets (and
the stored windows they are tested against) are fixed before the read, or
restrict to a fixed family of size `t`. With that hypothesis the theorem is
correct. The application to the sup4/sup5 blocks is non-adaptive, so the
barrier applies there.

### 3.3 Constants and status

At `t = D1+1 = 64`, `c_G = 3`, the barrier is
`3*64*(19/20)^273 = 1.591... x 10^{-4}` at `L = 400`, much weaker than the
direct block bound `5.97 x 10^{-6}`; the audited note uses the direct bound
for the mass consequence and the barrier for the class statement. The
conclusion "with `t = O(L)` the success is `2^{-Omega(L)}`" is correct.
The note labels this a barrier for the stated class, not a general lower
bound; that is honest.

## 4. Item 3: exact-read counting

### 4.1 What is correct

* **Kernel (Lemma 4.1).** `P(Y=w) = (19/20)^{L-d}(1/60)^d = a(1/57)^d`,
  `a = (19/20)^L`. Checked exactly for `L <= 29` and all `d` in [D].
* **Channel normalisation.** Summed exhaustively on small alphabets in
  [D].
* **Matrix constants.** On `R2_small` the component diameter is at most
  two, so `M` has entries in `{1,1/57,1/57^2}`. Enumerating all diameter-2
  triples (distances in `{1,2}` with the triangle inequality), the exact
  maxima are `||M^{-1}||_inf = 29/28 < 2` and
  `||1^T M^{-1}||_1 = 9747/3251 < 6` (verifier [D]). The determinant
  denominator divides `57^6`, so all denominators are bounded by a
  constant; the note's "denominator `57^2`" is imprecise but the constant
  claim is right.
* **Bias (Lemma 4.2).** `|R_G| <= 3a(1/57)^tau` and the `l_1` bound give
  `18(1/57)^tau`; the factor `18` is valid (loose by a small constant).
* **Variance (Lemma 4.3).** `Var(n_G) <= n p_G`,
  `p_G <= (11/10)a theta_G + 3a(1/57)^tau`, and `Var <= 5 theta_G/(n a)`
  are correct. The last step uses `20 Kguard (1/57)^tau < 1`; the note's
  verifier checks only `Kguard (1/57)^tau < 1`, a factor `20` short, but the
  exact inequality holds at `L >= 400` (verifier [D]).
* **Sample cost.** `n a >= 144 h B^2` follows exactly from
  `sd < 3 sqrt(theta_G/(n a))` and `sd <= Delta/2`.

### 4.2 The constants and the probability model

* **`144` is not a lower-bound constant.** `sd <= Delta/2` is a
  *sufficient* condition for Chebyshev to give failure at most `1/4`; it is
  not necessary for success, and `sd > Delta/2` does not force failure.
  Even as a sufficient condition it gives `1-eta` only for `eta >= 1/4`:
  Chebyshev gives failure `<= (sd/Delta)^2`, so for `eta = 1/8` one needs
  `sd <= Delta sqrt(eta)`, i.e. the constant `36/eta = 288`, not `144`
  (verifier [D]). The note's phrase "its standard deviation forces
  `n >= 144 h B^2 (20/19)^L`" should read "`n >= 144 h B^2 (20/19)^L`
  suffices for a `3/4` guarantee".
* **The rigorous lower bound has constant 2.** The note's own two-point KL
  argument is the rigorous lower bound: `p >= a theta_G >= a/h`,
  `delta = a Delta`, `1-p >= 1/2` (`a < 1/2`), so
  `KL <= 2n a Delta^2/theta_G <= n a/(2hB^2)`. Indistinguishability therefore
  needs `n <= 2hB^2/a`; success needs `n = Omega(hB^2/a)` with constant
  `2`, not `144`. The exponential comparison with the `X5` lower bound is
  unchanged (verifier [D] checks the `2` version of the integer
  inequality). The note's "`p <= 1/2`" is true because `a = (19/20)^L` is
  tiny, but it is not justified there.
* **Word size and output.** `M^{-1}` is constant, but the estimator divides
  by `a = (19/20)^L`, an `O(L)`-bit rational, and outputs `h` weights with
  `O(L)`-bit denominators. The claim `O(nL)` word-RAM therefore needs
  `O(L + log n)`-bit words (or is `O(nL^2)` bit operations with
  `O(log n)`-bit words). The note does not state the word size. The
  combinatorial part, the `h` small matrix inversions and the counts are
  otherwise `O(nL)`.
* **Support recovery.** Sec. 4.1 assumes the support and component
  partition are recovered (sup3 Theorem 4.1, itself conditional on
  `(DET)`, `(MAR)` and the guard). The theorem statement should repeat this
  hypothesis.

The exact-read route does avoid the sup5 mass-matrix ill-conditioning: its
`M` is a constant-size matrix with constant-denominator entries, not the
`h x h` cross-assignment matrix.

## 5. Item 4: the bounded-support scan

### 5.1 The distance formula

For `w0` fixed, `Dset = {p : Y[p] != w0[p]}`, `d0 = |Dset|` and
`E(w) = {p : w[p] != w0[p]}`, the displayed formula is exact:

```
d(Y,w) = d0 + sum_{p in E(w)} ([p in Dset] ? -1 : +1)
              + #{p in E(w) : p in Dset and Y[p] != w[p]}.
```

Exhaustive check over all binary words at `L = 6` and all ternary words at
`L = 4` in [E]. If `diam(Ahat) <= d`, `|E(w)| <= d`, and the scan is
`O(L + |Ahat| d) = O(L)` for `|Ahat| = O(L)`, `d = O(1)`.

### 5.2 The `R2_d2` inclusion is off by one

`R2_lin(c,d)` requires `|A_S| <= cL`. The imported bound is
`|A_S| <= 6L+1`, which is not `<= 6L`. Verifier [E] checks `6L+1 > 6L` and
`6L+1 <= 7L`. Use `c = 7` (or define `R2_lin` with `cL+1`). The note's own
work-inclusion check uses `H = 6L+1`, which is already the correct bound.

### 5.3 The imported `6L+1` lemma

The nnsearch note's Lemma 4.1 claims `diam(W) <= 2` implies `|W| <= 6L+1`.
It is false at `L = 2`: all `16` words of length two over a four-letter
alphabet are pairwise within distance two, and `16 > 13 = 6*2+1` (verifier
[E]). The proof's counting is not complete for `L >= 3` as written: it does
not handle several words with the same `2`-set `E(w)`, and it adds `3L`
one-set words independently of the two-set constraints. A corrected count
for `L >= 3` is: if the family of `2`-sets is a triangle, at most one word
per `2`-set and no one-set word (a one-set at a position outside a triangle
set is at distance three); if it is a star centred at `p` with at least two
distinct second positions, all words agree at `p`, giving at most
`3(L-1)` two-set words and at most `3` one-set words, total `3L+1`; with a
single `2`-set, at most `9` two-set words and `6` one-set words, total
`16 <= 6L+1` for `L >= 3`; with no two-set, at most `3L+1`. Verifier [E]
checks the `16`-word diameter-two family that the original count missed.
The import is true for the use (`L >= 400`) but the proof needs this
repair, and the note's "the proof is elementary" is not yet a proof.

### 5.4 The mass interface

The scan uses radius `D1`, not `D3`: a read with `s <= D1` has its own window
in `N_{D1}(Y)`, so `D_{jj} >= 1 - P(Bin(L,1/20) > D1) >= 1-p0`. A
misassignment needs `s >= tau - D1` (sharper than `tau-2-D1`), so
`O_{ji} <= q`. Hence `A = D + O`, `D_{jj} >= 1-p0`, `O_{ji} <= q`,
`rho <= 1/4` (from `4hq <= 1-p0`), and `||A^{-1}||_inf <= 8/3` are valid
here. The `O(H^2L + H^3) = O(L^3)` matrix work is `O(nL)` at the `N*` scale.
The bounded-word caveat (R-7) and support recovery remain open, as the note
states.

## 6. Cross-cutting checks

* **Probability model.** The notes use `K(a,a) = 19/20`, `K(a,b) = 1/60`,
  i.e. with probability `1/20` substitute by a uniform other letter,
  independently per position; this is `Bin(L,1/20)` and matches exactly
  `epsilon = 1/20` symmetric substitution with iid positions. Uniform
  starts appear as window weights `theta_w = m_w/h`. No note considers
  reverse-complement orientation: the accepted reading
  ([r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1) is single-strand
  oriented reads, "a read is a uniform-start oriented length-`L` window
  passed through `K`". If "random orientation" were meant as a
  double-strand mixture, every note would need a model change; nothing in
  this audit assumes one. No note considers another noise rate.
* **Literal notation.** The only power notation is `S^infty` for the
  infinite periodic word (Morse-Hedlund argument) and `A^{-1}`, `M^{-1}`
  for matrix inverses. No `A`-power word is asserted non-literally; there
  is nothing to repair under this heading.
* **Status honesty.** The audited note's top status says "nothing here
  depends on their unverified claims" about `r2-nnsearch-506.md` and
  `r2-trie-506.md`, but Sec. 5 uses nnsearch Lemma 4.1 (`6L+1`) and
  Sec. 1.2 uses its Morse-Hedlund floor. The sentence must be weakened:
  the uses are elementary and the `6L+1` proof needs the repair above.
  The note's other status labels (partial result, no milestone completion,
  `X5` item 5 open, nnsearch/trie unaudited) are honest. The displayed
  `p0` decimal prefix is exact.

## 7. What is proved, imported, finite, open

**Proved by this audit.** Facts 2.1-2.2; sup5 Lemma 5.2(1) is false; the
success bound `a_1`; `D_{jj} <= a` and the invalidity of `8/3`; the
operator lower bound `1/(a+hq)`; the variance lower bound at the tested
point; the adaptivity counterexample; the `c = 6` off-by-one; the `L = 2`
failure of the `6L+1` lemma.

**Confirmed correct in the audited note.** The defect location, the
success numbers, the barrier for fixed certificate families, the exact-read
kernel/bias/variance, the scan distance formula and the scan mass
interface.

**Imported at audited scope.** sup5/sup6 as merged (with the withdrawn
statements above), the assignment note (repaired, partial),
`X5(2)` from composition3.

**Finite computations (evidence only).** Verifier blocks [A]-[E] of
`verify_506_r2_route2_audit.py`.

**Open.** A correct `O(nL)` assignment on `R2_small` (all-window `NN(D1)`
or a replacement for the mass stage); the mass-matrix conditioning and the
bounded-word mass stage; `(I_5)` uniformity; support recovery on
`R2_d2`/`R2_lin`; `(SUP')` on all of `R2_open`; `(PSOUND)`; `X8'`;
milestone 2.

## Ledger

* **Question.** Independently audit the R2 no-nearest-neighbour route note
  at exactly `epsilon = 1/20`, in particular its claim that the
  overlapping-block pigeonhole step of sup5 Lemma 5.2(1) is false, and
  check the barrier, exact-read and bounded-support claims.
* **Result.** The defect claim holds: the `D1+1` blocks are overlapping
  with common position `D1`, sup5 Lemma 5.2(1) is false as merged, the
  sup5/sup6 audit missed it ("Part 1 is correct"), the assign audit caught
  the sup4 version, and the success bound is
  `(D1+1)(19/20)^{L-D1} = 1.9908... x 10^{-6}` (`5.9725... x 10^{-6}`
  all-window) at `L = 400`. The mass consequence is only partly repaired:
  `A_GG <= a` contradicts `D_{jj} >= 1-p0`, so `||A^{-1}|| >= 1/(a+hq)`
  and the `8/3` bound is invalid, but the claimed `1-eta` error bound and
  the `>1000` factor are not proved. The barrier is correct for a fixed
  certificate family (adaptivity must be excluded); exact-read counting has
  correct kernel/bias/variance but the constant `144` is a sufficient sd
  condition, the rigorous lower constant is `2`, and the word size must be
  stated; the bounded-support scan is correct but `R2_d2 subset
  R2_lin(6,2)` is off by one and the imported `6L+1` proof needs repair.
* **Epistemic class.** Independent audit: exact finite arithmetic in the
  companion verifier plus analytic arguments in this note. No Lean, no
  general lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; the read model of the scope lock; the merged notes at
  `origin/optimal-noisy` (`214a96ce`) at their stated statuses.
* **Evidence.** Secs. 2-6; `verify_506_r2_route2_audit.py` (794915 exact
  checks); `verify_506_r2_route2.py` (passes, 794654 checks); the merged
  sup5, sup6, sup56 audit, assign, assign audit and composition3 notes.
* **Failed approaches.** Trusting the sup5/sup6 audit's Part 1 verdict;
  reading the `D1+1` blocks as disjoint; deriving an error lower bound from
  `||A^{-1}||` alone; applying the barrier to adaptive certificate sets;
  taking `144` as a lower-bound constant; taking `6L+1 <= 6L`.
* **Recommended next packet.** Replace the sup5 assignment by all-window
  `NN(D1)` (the trie is correct but `V = O(L)` is open) or a
  mass estimator whose matrix is provably well-conditioned; prove or
  locate the anti-concentration needed for a mass-error lower bound;
  decide `NN(D1)` in `O(L)` on `R2_small`; prove support recovery on
  `R2_d2`; restate the barrier with a formal non-adaptive class.
* **Branch and commit.** `research/506-s50-r2routeaudit-20261213`, based
  on `origin/research/506-s50-r2route-20261213` (`f973fd49`); the verifier
  and this note are committed signed on it, not merged.
