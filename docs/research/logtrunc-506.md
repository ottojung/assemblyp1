# Log-truncated profile-to-contest reduction (TC-compatible, coefficient-scaled fixed point) (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary identities, error bounds, and
word-RAM cost accounting); not independently audited, not Lean-checked.**
Session 51, 2026-12-24, branch `research/506-s51-logtrunc-20261224`, based on
`origin/optimal-noisy` at `90b44028` (`origin/optimal-noisy`, 2026-12-24).
It formalizes the log-truncated profile-to-contest reduction as a small
standalone lemma, including coefficient-scaled fixed-point evaluation and
exact integer/word-RAM cost accounting, independent of near-periodic
structure.  It extracts and tightens the audited R-NPC-2 shape of
[nearpercontest-506.md](nearpercontest-506.md) /
[nearpercontest-506-review.md](nearpercontest-506-review.md) (PASS R-NPC-1..4);
it does not import any near-periodic/coset-profile claim.  No leaf label is
changed and milestone 2 is not claimed.  Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Scope and model

Exactly `epsilon = 1/20`.  Alphabet `Sigma = {A,C,G,T}`.  A candidate is a
circular word `g in Sigma^L`, `L >= 2`; a read is `Y in Sigma^L`.  Under truth
`S`, pick `phi in Z_L` uniformly and apply the substitution channel
`K(a,a)=19/20`, `K(a,b)=1/60` for `a != b`, independently over positions
(`B = L = h`; noisy full-rotation reads).  This is the model of
[x10-fastlr-506.md](x10-fastlr-506.md) Lemma 1 (R-FLR-1..10, PASS) and
[tournament-composition-506.md](tournament-composition-506.md) §1.

For `theta in Z_L` define the match count and profile
`M_theta(Y,g) = |{j in Z_L : Y_j = g_{j+theta}}|`,
`M*(Y,g) = max_theta M_theta(Y,g)`,
`r_k(Y,g) = |{theta : M_theta(Y,g) = M* - k}|` (`k >= 0`).
Then
`P_g(Y) = (1/L)(1/60)^L S_g(Y)`, `S_g(Y) = 57^{M*} T(Y,g)`,
`T(Y,g) = sum_{k>=0} r_k(Y,g) 57^{-k} in [1,L]`,
and `q_g(Y)=P_g(Y)` in this `B=L` notation (same value used by TC §4.4).

Cost model: word-RAM with `w = Theta(log(nL+2))`-bit words, as in TC §4.4(a).
An "O(1)-word integer/fixed-point operation" means an addition/subtraction,
comparison, multiplication, or shift on non-negative integers/fixed-point
values whose bit length is `O(w)`, or a table lookup returning such a value.

## 1. Integer truncation of the profile score

**Lemma 1 (log truncation).** [proved]  Let `m >= 1`, `L >= 2`, and
`K := ceil(log_57(16 m L^2))`.  For any profile `(M_theta)_{theta=0}^{L-1}` in
`{0,...,L}^L`, let `M* := max_theta M_theta`, `r_k := |{theta : M_theta = M*-k}|`,
`T := sum_{k>=0} r_k 57^{-k}` and `T_K := sum_{k=0}^{K} r_k 57^{-k}`.  Then

```
0 <= ln T - ln T_K <= 1/(16 m L).
```

Moreover `N_K := 57^K T_K = sum_{k=0}^{K} r_k 57^{K-k}` is a non-negative
integer with
`57^K <= N_K <= L * 57^K <= 912 * m * L^3`,
so `N_K` has bit length `O(log(mL))` and is representable in `O(1)` words.

*Proof.*  By definition of `K`, `57^K >= 16 m L^2`, hence
`T-T_K = sum_{k>K} r_k 57^{-k} <= L * 57^{-(K+1)} <= L/(57 * 16 m L^2)
= 1/(912 m L) <= 1/(16 m L)`.
Since `T_K >= r_0 >= 1`, `ln T - ln T_K = ln(1+(T-T_K)/T_K) <= (T-T_K)/T_K
<= 1/(16 m L)`.  Also `r_0 >= 1` and `sum_{k<=K} r_k <= L` give the integer
bounds; `K <= 1 + log_57(16 m L^2)` gives
`N_K <= L*57^K <= 57*16*m*L^3 = 912*m*L^3`.  ∎

## 2. Coefficient-scaled fixed-point evaluation

The log-likelihood of one read is
`ln q_g(Y) = -ln L - L ln 60 + M* ln 57 + ln T(Y,g)`.
Lemma 1 replaces `ln T` by `ln N_K - K ln 57`, so define the exact target
`V(Y,g) := -ln L - L ln 60 + (M*-K) ln 57 + ln(N_K)`,
which satisfies `|ln q_g(Y) - V(Y,g)| <= 1/(16 m L)`.

**Lemma 2 (coefficient-scaled fixed-point evaluation).** [proved, conditional
on fixed-point log evaluation]  Assume a deterministic fixed-point evaluator
that, on input an integer coefficient `a` with `|a| <= L+K` (in particular
`a=L` or `a=M*-K in {-K,...,L}`) or a positive integer `b <= 912*m*L^3`,
returns a value within absolute error `delta_term := 1/(64 m L)` for any
prescribed term among `ln L`, `a*ln 60`, `a*ln 57`, `ln b`, using `O(1)`
`w`-bit words and `O(log(mL))` word operations after one-time preprocessing of
at most `o(nL)` word operations shared across all reads/candidates.  Then
`V(Y,g)` can be approximated by a value `l^(g,Y)` with
`|l^(g,Y) - V(Y,g)| <= 1/(16 m L)`, and therefore
`|l^(g,Y) - ln q_g(Y)| <= 1/(8 m L)`.

*Proof.*  Evaluate the four displayed terms directly as term values:
`ln L`, `L*ln 60`, `(M*-K)*ln 57`, and `ln(N_K)`.  The assumption gives each
term within absolute error `<= delta_term`; summing four terms gives
`|l^(g,Y)-V(Y,g)| <= 4*delta_term = 1/(16 m L)`.  Combining with Lemma 1 gives
`|l^(g,Y)-ln q_g(Y)| <= 1/(16 m L) + 1/(16 m L) = 1/(8 m L)`.  ∎

*Coefficient-scaling note (R-NPC-2).*  A weaker evaluator that rounds the
*base* logarithms `ln L, ln 60, ln 57, ln(N_K)` to absolute error
`delta_term` and then multiplies by coefficients can incur error up to
`|M*-K|*delta_term`, which is larger than `1/(8 m L)` when `|M*-K|` is on the
order of `L` (the original nearpercontest draft had this bug; the independent
audit verifier exhibits concrete failing cases).  The correct requirement is
per-term absolute error after coefficient scaling.  This is a representation
requirement, not a new mathematical assumption: fixed-point multiplication of
an `O(log(mL))`-bit coefficient by an `O(log(mL))`-bit approximation of the
base logarithm, rounded once to the target grid, is an `O(1)`-word operation
in this model.

**Lemma 3 (integer/word representation).** [proved]  For `m <= n`,
`K = ceil(log_57(16 m L^2)) <= 1 + 6*(bitlen(m) + 2*bitlen(L) + 4) = O(log(nL))`.
The integer `N_K` satisfies `N_K <= 912*m*L^3 < 2^{O(log(nL))}`.  The
coefficients `1, L, |M*-K|` are integers with bit length `O(log(nL))`.
A fixed-point grid of absolute step `1/(64 m L)` requires
`O(log(mL^2))` fractional bits; together with an `O(log(mL))`-bit integer
part for the magnitudes `L ln 60` and `|M*-K| ln 57`, every term value is
representable in `O(1)` words of `w = Theta(log(nL+2))` bits.

*Proof.*  The bounds are direct from Lemma 1 and the displayed formulas:
`M* <= L`, `K = O(log(mL))`, `N_K <= 912 m L^3`, and the largest term
magnitude is `max(L ln 60, |M*-K| ln 57, ln N_K, ln L) = O(L)`.  ∎

## 3. Profile-to-contest reduction

**Proposition 1 (profile-to-contest reduction).** [proved]  Let `m >= 1`,
`L >= 2`, and let two candidate profiles `(M_theta(Y_r,g))_{theta=0}^{L-1}` and
`(M_theta(Y_r,g'))_{theta=0}^{L-1}` be given for each of `m` reads
`Y_1,...,Y_m`.  Under the fixed-point assumption of Lemma 2:

1. (Per read.)  From one profile one can compute `M*`, `r_0,...,r_K`, `N_K`,
   and `l^(g,Y)` in `O(L + log(nL))` word operations and `O(L)` words of
   workspace, where `K=ceil(log_57(16 m L^2))`.
2. (Per contest.)  `Lambda^(g,g') := sum_{r=1}^{m} (l^(g,Y_r)-l^(g',Y_r))`
   satisfies `|Lambda^(g,g') - Lambda(g,g')| <= 1`, where
   `Lambda(g,g') = sum_{r=1}^{m} ln(q_g(Y_r)/q_{g'}(Y_r))`, and is exactly
   antisymmetric: `Lambda^(g,g') = -Lambda^(g',g)`.
3. (Cost.)  Given both profiles for all `m` reads, the contest value
   `Lambda^(g,g')` is computable in `O(m(L + log(nL)))` word operations, plus
   one-time `o(nL)` preprocessing.  If one profile costs `P(L)` word
   operations to produce, the total is `O(m(P(L) + L + log(nL)))`.
4. (TC compatibility.)  The test `phi(Y^m)=1[Lambda^(g,g')>0]` (tie goes to
   `g'`) satisfies
   `Pr_g[phi=0] + Pr_{g'}[phi=1] <= 2e * sum_y min(P_g^m(y), P_{g'}^m(y))`.
   Therefore it is admissible in Theorem TC / §4.4(a) with absolute constants
   `C' = 2e`, `C'' = 1`, using `m` reads.

*Proof.*  (1) One pass over the `L` profile entries computes `M*` and the
`K+1 = O(log(mL))` counters `r_0,...,r_K`.  Horner/base-57 accumulation gives
`N_K = sum_{k=0}^{K} r_k 57^{K-k}` in `O(K)` `O(1)`-word integer operations
(all intermediate values `<= N_K`).  Lemma 2 gives `l^(g,Y)` in
`O(log(mL))` additional word operations after preprocessing.

(2) By Lemma 2, `|l^(g,Y_r)-ln q_g(Y_r)| <= 1/(8mL)` for every read and
candidate, hence
`|Lambda^-Lambda| <= sum_{r=1}^{m}(1/(8mL)+1/(8mL)) = 1/(4L) <= 1/8 <= 1`.
Antisymmetry holds because the same deterministic `l^` value is used for a
candidate regardless of the opponent.

(3) Immediate from (1)-(2).

(4) `phi=0` means `Lambda^ <= 0`, hence `Lambda <= 1` by (2), hence
`P_g^m(y) <= e * P_{g'}^m(y)`.  Therefore
`Pr_g[phi=0] <= sum_{y: P_g^m(y) <= e P_{g'}^m(y)} P_g^m(y)
 <= e * sum_y min(P_g^m(y), P_{g'}^m(y))`.
Symmetrically `phi=1` means `Lambda^(g',g) < 0` under the antisymmetry of
(2), so `Lambda(g',g) < 1` and
`Pr_{g'}[phi=1] <= e * sum_y min(P_g^m(y), P_{g'}^m(y))`.  This is the same
two-sided calculation as Theorem T of [near-twin-narrow-506.md](near-twin-narrow-506.md)
(R-NT-4, PASS) and Corollary LT-TC of [nearpercontest-506.md](nearpercontest-506.md).  ∎

**Remark (independence from profile computation).**  Proposition 1 uses only
the profile values `(M_theta(Y_r,g))_theta`; it makes no assumption about how
the profile was computed and no assumption about near-periodic structure,
defect sets, cosets, or SEP status.  It therefore applies to the direct
`O(L^2)` profile, the FFT `O(L log L)` profile (x10-fastlr Lemma 2, R-FLR-1),
and any future `O(L)` profile computation.

**Remark (exact sign not claimed).**  The reduction gives a rounded
TC-compatible contest, not the exact sign of `Lambda`.  Exact sign requires
comparing integer/rational products of magnitude up to `57^{mL}` and is a
different target (x10-fastlr Proposition 1, OPEN for O(nL)).

## 4. Finite verifier

[verify_506_logtrunc.py](verify_506_logtrunc.py) (standard library only)
checks:

* **[A] Lemma 1 exact integer/rational bounds:** for pinned `(L,m)` and random
  profiles, `K` is the exact `ceil(log_57(16*m*L^2))`; `r_k >= 0`;
  `sum r_k <= L`; `N_K` is an integer with `57^K <= N_K <= L*57^K`;
  `0 <= T-T_K <= L/57^(K+1) <= 1/(16*m*L)`; and
  `0 <= ln T - ln T_K <= 1/(16*m*L)`.
* **[B] Coefficient-scaled fixed-point error:** for random profiles the
  term-rounded evaluation (four terms, each rounded to absolute grid
  `1/(64*m*L)`) satisfies `|l^ - ln q_g| <= 1/(8*m*L)`; the `N_K` bit-length
  and `K` bounds are checked.
* **[C] R-NPC-2 naive-coefficient failure:** the buggy base-log-then-multiply
  evaluation is shown to violate the `1/(8*m*L)` target on pinned cases.
* **[D] End-to-end antisymmetry and Lambda error:** for sampled small words
  and reads (`L<=5`), `|Lambda^ - Lambda| <= 1` and `Lambda^(g,g') = -Lambda^(g',g)`.
* **[E] Exact TC-compatible two-sided bound on tiny read laws:** for small
  `B=L` pairs (`L=2,3`, `m=2`) the exact product laws are enumerated;
  `Lambda^ <= 0` implies `Lambda <= 1`, `Lambda^ > 0` implies `Lambda >= -1`,
  and `Pr_g[phi=0] + Pr_{g'}[phi=1] <= 2e * sum_y min(P_g^m,P_{g'}^m)`.
* **[F] Word/count bounds:** `K = O(log(mL))`, `N_K` bit length
  `O(log(mL))`, and fixed-point precision fits `O(1)` words of
  `Theta(log(nL+2))` bits on pinned ranges.

The `--mutate` mode catches five semantic mutations (truncation removed,
naive coefficient scaling, antisymmetry broken, `M*` forced to 0, sign-flipped
decision).

## 5. Status and consequences

**What is proved here.**  The profile-to-contest reduction is a clean
standalone lemma: given profiles, top-`O(log(mL))` truncation plus
coefficient-scaled fixed-point evaluation yields a TC-compatible two-sided
contest with `C'=2e`, `C''=1`, in `O(m(L+log(nL)))` word operations after
profiles, with `O(1)`-word arithmetic.  The proof is independent of
near-periodic structure.

**What is not claimed.**  No `O(nL)` profile computation for all `B=L`
candidates, no exact-sign test, no closure of O3/O4/O8, no closure of the
`B=L` near-twin/large-gcd remainder, no leaf upgrade, and no milestone-2
claim.

**Recommended next packet.**  Independent audit of this note/verifier; then
either (a) use Proposition 1 as the fixed contest interface in a near-periodic
profile-computation packet, or (b) attack the remaining `B=L` profile
obstruction (large-gcd/near-square shifted-indicator profile in `O(L)` word
operations, or an obstruction).

## Ledger

**Question:** Can the log-truncated profile-to-contest reduction be formalized
as a small standalone TC-compatible lemma with explicit coefficient-scaled
fixed-point evaluation and exact integer/word-RAM cost accounting,
independent of near-periodic structure?

**Result:** Yes, as Proposition 1 (proved here, not independently audited).
Lemma 1 gives the `57^{-K}` truncation with `K=ceil(log_57(16 m L^2))` and an
`O(log(mL))`-bit integer `N_K`.  Lemma 2 gives coefficient-scaled
per-term fixed-point evaluation with total error `<=1/(8mL)`.  Proposition 1
gives `|Lambda^-Lambda|<=1`, exact antisymmetry, `O(m(L+log(nL)))` word
operations after profiles, and TC §4.4(a) compatibility with `C'=2e`, `C''=1`.

**Epistemic class:** proved elementary identities/error bounds/cost
accounting + exact finite checks.  Imported audited facts are cited only for
context (TC §4.4 form, nearpercontest R-NPC-2 shape, x10-fastlr profile
identity).

**Assumptions:** scope lock; exactly `epsilon = 1/20`; `B=L=h`; noisy
full-rotation reads; word-RAM `Theta(log(nL+2))` bits; existence of the
standard fixed-point log/range-reduction table stated in Lemma 2 (same shape
as tournament-bgl Lemma R, R-BG-2); profiles are given as input.

**Evidence:** this note; [verify_506_logtrunc.py](verify_506_logtrunc.py)
(default `OK`, `--mutate` catches 5 mutations).

**Failed approaches / not claimed:** no `O(nL)` profile for large-gcd
near-periodic candidates; no exact-sign comparison; no leaf closure.

**Branch/commit:** `research/506-s51-logtrunc-20261224` (see git log on this
branch).
