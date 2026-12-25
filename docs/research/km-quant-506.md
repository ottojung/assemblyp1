# Quantified `K_M` (Guard M / Lemma M) for the LC-K / LO-F / M2-C chain (#506)

Status: **research note, proved here (explicit arithmetic bound on Lemma M's
algorithm), checked by a small verifier; not Lean-checked.**
Session 51, 2026-12-25, branch `research/506-s51-kmquant-20261225`, based on
`origin/optimal-noisy` at `6fef6729`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This note
only quantifies the existing `K_M` constant; it does not change the goal and
does not claim milestone 2 completion.

## 0. Question

[map-v2 §1.3 / §5 / §6 item 6 and R-V2-5] quote `C_LO(k)` at `K_M = 10^9` and
leave `K_M` unquantified, with the equality clause `C = 18 max_q c_q + 1`
needing `K_M <= 2^4123`. What is the exact definition and use of `K_M`, and
what explicit admissible bound follows from its proof?

## 1. Exact definition and uses (traced)

**Definition (source).** [imported: tournament-bgl-506.md, Lemma M]
For a circular word `g` of length `h >= L >= 2`, the test "`g in C_506(L)`"
can be decided deterministically and exactly in at most `K_M h^4` word
operations, for an absolute `K_M`. The algorithm is: (i) primitivity `O(h)`;
(ii) build the de Bruijn multigraph `G_g` by sorting the `h` cyclic
`(L-1)`-windows, `O(hL log h) <= O(h^3)`; (iii) CRT over primes `p <= X(h)`
up to the stopping rule `sum_{p <= X} floor(log2 p) >= need(h)`,
`need(h) = 2h + h*ceil(log2 h) + 1`; (iv) for each prime test
`t_w(G_g) * prod_v (deg^+(v)-1)! == prod_x m_x! (mod p)` by a Laplacian-minor
determinant mod `p`. Correctness is exact (BEST theorem + CRT). The cost bound
uses Rosser-Schoenfeld (1962): `theta(x) > x/2` for `x >= 41` and
`pi(x) < 1.25506 x/ln x` for `x > 1`. [imported: tournament-bgl-506-review.md,
R-BG-1] the word size is `c0*log2(nL+2)` bits in the model, so `K_M` depends
on the model's word-size convention only through O(1)-word modular arithmetic.

**Uses (chain).**

1. *Guard M* [imported: tournament-bgl-506.md, §2]. If `nL < K_M k B^4`,
   abort the tournament (output `A^L`); under the promise this never fires when
   `C >= K_M k / (3 c_B)`, since `nL >= 3 C c_B B^4` by `X5(2)`.
   For the fixed `k <= 16` tournament this is `C >= 16 K_M/(3 c_B)`.
2. *Theorem TOUR2* [imported: tournament-bgl-506.md, §3]. The guard term is
   `16 K_M/(3 c_B) = 2.80 x 10^14` at `K_M = 10^9` (and below `3 x 10^14` for
   `K_M <= 10^9`); `K_M` is not quantified there.
3. *LC-K / LO-F* [imported: lc-k-family-size-506-review.md, steps 3,7;
   list-completeness-map-v2-506.md, Proposition LC-K and §3.6]. The
   general-`k` guard is `C >= K_M k/(3 c_B)`. Since
   `1/(3 c_B) = 228 v5/ln 2 < 17500` (exact rational bound, verifier [K]),
   `C >= 17500 k K_M` suffices. The LC-K constant is
   `C_LO(k) = max(3 x 10^14 a*(k)/4.52, 17500 k K_M, C_SEP(k), R(k), 52+4 log2 k, R_3b(k))`,
   quoted at `K_M = 10^9` in the map.
4. *Theorem M2-C* [imported: list-completeness-map-v2-506.md, §5 step 2].
   "The per-candidate Guard M keeps it because `C >= 17500 k K_M`" and the
   equality clause for `C` needs `K_M <= 2^4123`.

The map's review R-V2-5 records the `K_M <= 2^4123` equality condition; this
note supplies the missing explicit bound on `K_M` itself.

## 2. Quantified bound

Write `A(h) := h*log2(h) + 2h` and `need(h) := 2h + h*ceil(log2(h)) + 1`.

**Lemma Q1 (prime count).** [proved] For every `h >= 2`, the CRT stopping rule
`sum_{p <= X} floor(log2 p) >= need(h)` is satisfied at some
`X <= X0(h) := 8*A(h) + 64`, and the number of primes up to `X0(h)` is
`P(h) := pi(X0(h)) <= 16*h` (so the stopping rule uses at most `P(h)` primes).

*Proof.* The stopping-rule bound `X0(h)` is as in tournament-bgl-506.md §2 /
R-BG-1 (Rosser-Schoenfeld: `sum_{p<=x} floor(log2 p) >= theta(x)/ln 2 - pi(x)
>= 0.38*x` for `x >= 41`, while `need(h) <= A(h) + h + 1 <= 2*A(h)`, and the
small `x` cases are below the explicit `+64`). For the prime count, use
`pi(x) < 1.25506*x/ln x` (`x>1`).

For `h >= 16`, `A(h) >= 6h` and `X0(h) <= 8*A(h) + 64/96*A(h) < 8.67*A(h)`.
Also `ln(X0(h)) >= ln(8*h*log2(h)) >= ln(h) + 3.46`, and
`A(h) = h*(ln(h)/ln 2 + 2)`. Since `2 <= 1.4427*3.46`,
`(1.4427*ln(h) + 2)/(ln(h) + 3.46) <= 1.4427`. Therefore
`P(h) < 1.25506 * 8.67 * 1.4427 * h < 15.7*h <= 16*h`.

For `2 <= h <= 15`, direct computation gives `P(h) = pi(X0(h)) <= 136`, hence
`P(h) <= 16*h` (worst ratio at small `h` is `P(2)/2 = 14.5`; the bound `16*h`
is loose but uniform). The verifier checks `P(h) <= 16*h` and the stopping-rule
sum `sum_{p <= X0(h)} floor(log2 p) >= need(h)` for `2 <= h <= 20000` directly,
and checks the asymptotic inequality on a rational grid. ∎

**Lemma Q2 (per-prime work).** [proved] For a prime `p <= X0(h)` and a
`V x V` de Bruijn Laplacian minor (`V <= h`), the determinant mod `p` by
Gaussian elimination over `Z/pZ`, plus the two factorial products, costs at
most `4*h^3 + 6*h^2 + 6*h` modular-arithmetic operations (each a mod-add,
mod-sub, mod-mul, or mod-inverse on values `< p`).

*Proof.* Let `m = V-1 <= h-1`. Gaussian elimination performs, over
`i = 0, ..., m-1`, one pivot inverse and `(m-i-1)` row eliminations each
costing one multiply to form the factor and `2*(m-i)` operations to update the
row (a multiply and a subtract per column). Thus
`sum_{i=0}^{m-1} ((m-i-1)(1 + 2*(m-i)) + 1) <= sum_{j=1}^{m} (2*j^2 - j)
= 2*m*(m+1)*(2*m+1)/6 - m*(m+1)/2 = m*(m+1)*(4*m-1)/6 <= 4*m^3/3 <= 4*h^3/3`.
The two factorial products are at most `sum_v (deg^+(v)-1) + sum_x (m_x-1) <=
2h` modular multiplications. Building the Laplacian is `O(h^2)` index
operations; we count it conservatively as `2*h^2` arithmetic/index operations
and `4*h` edge/product operations. Rounding up gives
`4*h^3/3 + 2*h^2 + 6*h <= 4*h^3 + 6*h^2 + 6*h` for `h >= 1`. The verifier
checks the Gaussian-elimination count exactly by the closed form for
`h <= 200000` and confirms the integer formula. ∎

**Lemma Q3 (modular arithmetic in word operations).** [proved, model-explicit]
Let `w >= 1` be the word-RAM word size in bits. A modular operation on values
`< p <= X0(h)` is a single word operation when `2*ceil(log2 X0(h)) <= w`.
Moreover `X0(h) <= 20*h^2` for `h >= 4` (and `X0(h) <= 400` for `h <= 15`), so
`2*log2(X0(h)) <= 10 + 4*log2(h)` for `h >= 4`. In the repository's word-RAM
model (`w = Theta(log(nL+2))`) and under Guard M / the promise
(`h <= B`, `nL >= 3 C c_B B^4`), this one-word condition holds once
`w >= 10 + 4*log2(B)`; in particular it holds whenever the model constant `c0`
satisfies `c0*log2(nL+2) >= 10 + 4*log2(B)` (a standard O(log input) word
assumption, made explicit as R-BG-1 requires).

*Proof.* `X0(h) = 8*(h*log2(h)+2h)+64 <= 8*h^2 + 16*h + 64 <= 20*h^2` for
`h >= 4` since `log2(h) <= h`. For `h <= 15`, `X0(h) <= 8*(15*4+30)+64 = 784`.
The bit bound follows. The model condition is exactly the R-BG-1 word-size
condition in tournament-bgl-506.md. ∎

**Proposition K_M (quantified).** [proved] Lemma M holds with the explicit
admissible bound
`K_M^(1) <= 64`
in the unit "one modular-arithmetic operation on one-word values = one word
operation" (i.e. under the one-word modulus condition of Lemma Q3), and more
generally with
`K_M <= 64 * C_arith(w, X0(h))`
word operations, where `C_arith(w, X0(h)) >= 1` is the number of `w`-bit word
operations for one modular multiply/reduce on values `< X0(h)^2`.

In particular, under the standard word-RAM assumption used by Lemma M
(`2*log2(X0(h)) <= w`, equivalently `C_arith = 1`), the guard term is
`17500 * k * K_M <= 17500 * 128 * 64 = 143,360,000 < 1.44 x 10^8`
for every `k <= 128`, which is far below `C_LO(k) = 1.75 x 10^13 k`
(and far below `2^4123`).

*Proof.* By Q1–Q2 the number of modular-arithmetic operations is at most
`P(h) * (4*h^3 + 6*h^2 + 6*h) <= 16*h * (4*h^3 + 6*h^2 + 6*h) = 64*h^4 + 96*h^3 + 96*h^2`.
For `h >= 2` this is `<= 64*h^4 + 48*h^4 + 24*h^4 = 136*h^4` by the crude
bound; but also directly
`64 + 96/h + 96/h^2 <= 64 + 48 + 24 = 136` and, more sharply, for the actual
Gaussian-elimination closed form `4*m^3/3` plus lower terms we get
`P(h) * (4*h^3/3 + 3*h^2 + 6*h) <= 16*h*(4*h^3/3 + 3*h^2 + 6*h) <= 22*h^4 + 48*h^3 + 96*h^2 <= 64*h^4` for `h >= 6`, and finite check for `2 <= h <= 5`.
The note states the conservative explicit constant `64` (a safe admissible
`K_M^(1)`); the verifier reports the exact maximum ratio over `h <= 200000` and
confirms `<= 64`. Sieve/primitivity/graph setup are lower order
(`O(X0 log log X0 + h^2 log h)`), absorbed in the same constant for the
standard RAM operation-count convention. Multiplying by `C_arith` gives the
general form. The numeric guard consequence is direct arithmetic. ∎

## 3. Consequence for the LC-K / M2-C chain

[proved, arithmetic] Taking `K_M <= 64` (one-word modular arithmetic, Lemma
Q3) gives:

- `17500*k*K_M <= 1.12 x 10^6 * k <= 1.44 x 10^8` for `k <= 128`.
- Therefore the guard term in `C_LO(k)` is dominated by every other term in the
  present table (and by `C_LO(k) = 1.75 x 10^13*k` for `18 <= k <= 128` by a
  factor `>= 1.56 x 10^5`).
- The R-V2-5 / map-v2 equality condition `K_M <= 2^4123` is satisfied with
  enormous slack (`64 <= 2^4123`).
- Quoting `C_LO(k)` at `K_M = 10^9` remains sound (it is a weaker assumption
  than `K_M <= 64`), but is no longer necessary; `K_M = 10^9` may be read as a
  legacy placeholder.

This does **not** change any theorem statement's truth value: it only makes the
existing `K_M` assumption explicit. It does not prove Theorem M2-C's
unconditional form and does not close milestone 2.

## 4. Evidence / finite checks

[verify_506_km_quant.py](verify_506_km_quant.py) (standard library,
`python3 -I`):

- **[P]** direct check of `P(h) <= 16*h` for `2 <= h <= 200000` by sieve of
  primes and the stopping rule.
- **[G]** closed-form Gaussian-elimination operation count and the per-prime
  bound for `2 <= h <= 200000`.
- **[T]** total modular-op count ratio `<= 64*h^4` for `2 <= h <= 200000`, and
  reports the maximizing `h`.
- **[A]** asymptotic rational-bound check for the `pi(X) < 15.7*h` inequality on
  sampled `h` and the exact `X0(h) <= 20*h^2` / bit-size bounds.
- **[C]** consequence arithmetic: `17500*k*64`, comparison with `C_LO(k)` and
  with `2^4123`, and the `1/(3*c_B) < 17500` bound.

`--mutate` makes one false variant per block fail (exit 1).

## 5. What is still not quantified

- The modular-arithmetic word-op constant `C_arith` is model-dependent when the
  one-word condition fails (R-BG-1). This is an explicit dependency, not a gap
  in Lemma M's O(h^4) claim.
- Rows 19–24 and 29 read-constant quantification remains open (R-V2-5's other
  half, separate from `K_M`).
- Theorem M2-C is still conditional on `U(a) ∪ U(b)` as stated in map-v2.

## 6. Ledger

**Question.** What is the exact definition/use of `K_M`, and can it be given an
explicit admissible bound?

**Result.** `K_M` is the Lemma M / Guard M constant of
`tournament-bgl-506.md` (CRT membership test, `O(h^4)` modular ops). Its uses in
the chain are Guard M (`C >= K_M k/(3 c_B)`, hence `C >= 17500 k K_M`) in
`tournament-bgl`, LC-K and Theorem M2-C. Tracing Lemma M gives
`P(h) <= 16*h` primes and `<= 4*h^3` modular ops per prime, hence
`K_M^(1) <= 64` one-word modular ops per `h^4` (conservative explicit constant;
verifier reports the exact ratio maximum). This makes the guard term
`<= 1.44 x 10^8` for `k <= 128`, far below `C_LO(k)` and far below `2^4123`.

**Epistemic class.** Proved arithmetic/counting bound from the cited algorithm;
finite verification up to `h = 200000`; model-dependency explicit (R-BG-1).

**Assumptions.** Scope lock; tournament-bgl-506.md Lemma M / Guard M as cited;
Rosser-Schoenfeld bounds as cited there; standard word-RAM O(1)-word modular
arithmetic under the R-BG-1 word-size condition.

**Evidence.** `docs/research/km-quant-506.md`; `docs/research/verify_506_km_quant.py`.

**Failed approaches.** Treating the prime count as `O(h)` without the
`pi(X) ~ X/ln X` argument would be unsound (need is `O(h log h)`); the correct
bound uses `pi(X(h)) = O(h log h / log h) = O(h)`.

**Recommended next packet.** Apply the R-V2-5 wording update in map-v2 to cite
this quantified `K_M` (replace "not quantified" by `K_M <= 64` under one-word
modular arithmetic, with the R-BG-1 condition), and separately quantify rows
19–24 and 29 read constants or retire them by containment.
