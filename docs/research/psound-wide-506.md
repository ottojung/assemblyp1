# Beyond width 9 at 5% noise: studentised width-L support-restricted checks are complete but their noncentrality fails at `C·N*` on a both-in-class two-run family; a polynomial upper bound on `N*`; the Lemma-A local test does not decide `Phi_L` (#506, milestone 2, leaf O7)

Status: **research note, no Lean, no milestone completion**; independently
audited in [psound-wide-audit-506.md](psound-wide-audit-506.md) (PASS with
repairs R-W1..R-W8, applied below). Session 50, 2026-12-13, branch
`research/506-s50-psound5-20261213`, based on `origin/optimal-noisy` at
`5872bdda` (includes merge 152: [psound-noncentral-506.md](psound-noncentral-506.md)
with audit [psound-noncentral-audit-506.md](psound-noncentral-audit-506.md),
PASS with repairs R-1..R-4). It continues leaf O7 of
[m2-gap-map-506.md](m2-gap-map-506.md) §O7 after the cross-length note
[psound-crosslength-506.md](psound-crosslength-506.md) with its audit and
re-audit (R-8), the non-spread note
[psound-nonspread-506.md](psound-nonspread-506.md) with its audit
(Theorems Z, Z2, N), and the noncentrality note above (Proposition 2.1,
Theorems R and E, the fibre-gate obstruction). It does not repeat the
ruled-out routes (fixed-`tau` without spread, raw-frequency checks,
width-9 statistics of any form, KEY-L positivity at `|g| > L`).

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite verifier:
[`verify_506_psound_wide.py`](verify_506_psound_wide.py)
(standard library only; integers and `Fraction` only; no randomness; no
floating point in any decision; 196 exact checks, under two seconds). It
checks the finite instances and constant arithmetic of §§3-5; it checks no
analytical proof.

Labels: **PROVED here** (argument in this note from the imports of §1.2),
**imported audited** (named note with an independent PASS audit, at that
scope), **VERIFIED FINITE** (exact bounded computation; for a concrete word
an exhaustive finite check is a proof for that instance), **OPEN**,
**REFUTED**, **OBSTRUCTED** (a named statistic or factored check family is
shown not to close, with an exact reason; not a refutation of the goal or
of the benchmark).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Studentised deconvolved width-`L` check restricted to candidate support, `Psi_W` (§2): completeness | **PROVED here** (Theorem W(a)): for every truth `S in C_506` with `h <= U`, every integer `u >= 3`, every `n >= 1`, `Pr[accept a rotation of S] >= 1 - 2^-u`; no spread hypothesis. No `O(nL)` implementation is claimed (naive cost `O(nmL)`; §2.1) |
| 2 | `Psi_W` soundness | **PROVED here under an explicit noncentrality condition** (Theorem W(b), the width-`L` analogue of Theorem Z(b) with `b_L = (31/28)^L`). The noisy support-restricted variant `Psi_N` has the same two halves (Theorems N(a)/(b), `b = 1`) |
| 3 | The audited `L = 10` pair `S = A^15 C`, `g = A^22 C A^8 C` | **REJECTED eventually by both checks** (§3): `Psi_W` rejects with probability `>= 7/8` for all `n >= 13,484,419` and `Psi_N` for all `n >= 3,888,421` (Theorem W(b)/N(b) at the coordinate `A^10`, exact thresholds VERIFIED FINITE). At the target scale this pair alone needs only `C >= 2,250,456` resp. `648,951` (from `N*(32,10,1/8) >= 131072/21875`, import (X5-2); `N*` is an infimum) |
| 4 | Uniform `C·N*` noncentrality of `Psi_W` / `Psi_N` (goal (1)) | **REFUTED for these two checks** (§4, Theorem Obstruction): on the family `S_L = A^(L+5) C`, `g_L = A^(L+12) C A^(L-2) C` (both in `C_506(L)` for `L >= 10`, `S_L` non-spread, spectra identical at width 9 and different at width `L`), for every fixed `C > 0` there are `L`, `B = 2L+12` and `n >= C N*(B,L,1/8)` with `Pr[Psi_W accepts g_L] >= 7/8`, and likewise for `Psi_N` and for `Psi_W ∧ Phi_L`. The proof uses a new polynomial upper bound `N*(B,L,2^-u) <= 4 B^4 (B+u)` (Lemma Upoly, §4.1) |
| 5 | `O(nL)` decision for the fibre predicate `Phi_L` (goal (3)) | **OPEN**. The Lemma-A local branching conditions are necessary on the exact census (binary `h <= 12`, `L = 2..5`: `0` failures of necessity) but **not sufficient**: `AACACC` (at `L = 2,3`), `AAACAACC` (`L = 4`), `AAACAACAC` (`L = 5`; `AAACACAAC` also works) pass them with non-singleton fibres (§5, VERIFIED FINITE). No general `O(nL)` decision is proved |
| 6 | `U < L` completeness (goal (3)) | **Reduction PROVED modulo import** (§5): at the target scale `U < L` forces `B = L = h` (import (X1'-3)), where both width-9 and width-`L` headers reject the truth itself; completeness beyond the rigid `R1` slice at `B = L` is exactly the open slice problem (gap map O5) and is **not** advanced here |

The honest summary: the natural beyond-width-9 candidate suggested for O7 —
studentised full-read-window counts restricted to windows the candidate
predicts with positive mass — is complete for every truth (studentisation
again removes any spread hypothesis on the completeness side), and it does
separate the audited `L = 10` pair at large enough absolute `n`. But its
uniform noncentrality at `C·N*` fails: the same two-run scaling that made
the width-9 spectra agree at every `L >= 10` makes the width-`L` gap at
`A^L` exactly `1/m` while the deconvolved (and the noisy) per-read
variances at frequent coordinates decay/grow exponentially in `L`, and
`N*(B,L,delta)` is at most polynomial in `B` (Lemma Upoly), so at
`n = C·N*` the studentised thresholds still dwarf the gap once `L` is
large relative to the fixed `C`. This obstructs the two named checks (and
`Psi_W ∧ Phi_L`), not the goal: statistics that aggregate low-order
marginals at all lags (for this family the lag-`(L-1)` pair marginal
already separates polynomially) are outside the scope of the obstruction.
O7 stays **OPEN**.

## 1. Setting and imports

### 1.1 Benchmark and the checks (source facts)

As in [psound-nonspread-506.md](psound-nonspread-506.md) §1.1:
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton
rotation class; reads are `n` iid oriented uniform-start length-`L`
windows of `S`, each coordinate independently substituted with probability
`1/20`: `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`;
`q_S(y) = (1/h) sum_p prod_i K(S_{p+i}, y_i)`; `N*(B,L,delta)` is the
minimax requirement with a comparator that knows `B` but not `h`
([composition3-promise-506.md](composition3-promise-506.md) §1.2).
For a word `W` write `D_k(W)` for its cyclic `k`-mer count vector,
`P_W^{(k)} = D_k(W)/|W|`, `p_W = P_W^{(L)}`, so `q_W = K^{⊗L} p_W`; `K` is
invertible with `K^{-1} = (15/14) I - (1/56) J` (import (Kinv) below).

`Psi_Z` ([psound-nonspread-506.md](psound-nonspread-506.md) §2) is the
width-`k = min(9,L)` studentised deconvolved check; Theorem Z(a) there
(completeness for every truth with `h <= U`, no spread) and Z(b)
(soundness under noncentrality) are audited. The noncentrality note
proved that Z(b)'s hypothesis fails identically at width 9 for the
`L = 10` pair `S = A^15 C`, `g = A^22 C A^8 C`: the gap is `0` at every
width-9 coordinate, although the width-10 normalised spectra differ
(`6/16 != 13/32` at `A^10`) and both words are in `C_506(10)`. Goal (1) of
this packet is a beyond-width-9 check with completeness for every truth,
`(P-sound)` noncentrality uniform at `C·N*` for every non-spread truth and
every wrong candidate length, worst-case `O(nL)` time, rejecting that
pair. §2 defines the two width-`L` support-restricted studentised checks
tried first; §4 refutes their uniform noncentrality.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| (Kinv) | `K` invertible; `K^{-1} = (15/14) I - (1/56) J`, entries `59/56` (diag), `-1/56` (off-diag) | [psound-crosslength-506.md](psound-crosslength-506.md) §3.1 as repaired (audit R-1, re-audit R-8) |
| (Z1) | the Bernstein mean/variance bounds and empirical-variance algebra of Lemma Z1 | [psound-nonspread-506.md](psound-nonspread-506.md) §2.3 as repaired R-Z2 (audited PASS) |
| (X5-2) | `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` | [composition3-promise-506.md](composition3-promise-506.md) §X5 item 2 (audited) |
| (X1'-3) | at `n >= C N*(B,L,delta)` with `C c_B >= (4/3) G`, `B > L` forces `U >= B`; hence `U < L` implies `B = L` and `h = L` (for the dispatch ceiling `U` at constant `G`) | ibid. §X1' item 3 (audited) |
| (N8-5.1) | a nonzero signed measure on `Sigma^m` with all marginals of order `< m` zero has support at least `2^m` | [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Lemma 5.1 (audited PASS) |
| (N8-5.2) | if `|J| = m` is minimal with `D_J != 0` then `K^{⊗m} D_J = lambda^m D_J` | ibid. Lemma 5.2 (audited PASS) |
| (N8-4.1) | distinct-length and same-length class pairs have `p_S != p_T` (`D^{(L)} != 0`) | ibid. Proposition 4.1 (audited PASS) |
| (N8-LA) | Lemma-A branching structure of a singleton-fibre truth at level `L` (necessary conditions) | ibid. Lemma A (audited PASS, modulo BEST) |
| (U-disp) | at `n >= C_0 N*` with `U >= L`, `B <= U` (hence `h <= U`) | [psound-nonspread-506.md](psound-nonspread-506.md) §1.2 (audited chain via [composition3-promise-506.md](composition3-promise-506.md) §X1') |

No import is used outside its audited scope. In particular `X5(5)` (the
sharp uniform upper bound `N* <= C B^4 t/L`, gap map O8) and uniform
cross-length `(US)` are not used and not claimed; Lemma Upoly (§4.1) is a
strictly weaker polynomial upper bound with an extra factor `B+u` in place
of `t/L`. No lower bound for the benchmark is claimed.

## 2. The width-L support-restricted checks

### 2.1 Definitions

Fix an integer `u >= 3`, `eps = 2^-u`, `G' = 2^23`,
`U = max {v in [0, n+L+1] : G' v^4 u <= nL}` (as in `Psi_Z`), and a
candidate `g` of length `m >= 1`. Put `z = ln(4m/eps)` (the check knows
`m`), `b_L = (31/28)^L`, `c = (K^{-1})^{⊗L}`. For a clean width-`L` pattern
`x` and a read `Y_i` write `X_i(x) = c(x, Y_i) = prod_j K^{-1}(x_j, Y_{ij})`
(the width-`L` analogue of the deconvolved per-read variable: each read
contributes exactly one width-`L` window, itself), and

```
P_dec(x) = (1/n) sum_i X_i(x),    s_x^2 = (1/n) sum_i (X_i(x) - P_dec(x))^2,
tau_x    = sqrt( 24 (s_x^2 + 2 b_L^2 z/n) z / n ) + 3 b_L z/n.

Psi_W(Y,g,u) accepts  iff  m <= U and |P_dec(x) - p_g(x)| <= tau_x
                           for every x in supp(p_g).
```

The noisy variant uses the empirical exact-match frequencies
`qhat(x) = (1/n) sum_i 1[Y_i = x]` against the candidate's predicted noisy
probabilities `q_g(x) = (K^{⊗L} p_g)(x)`, with per-read variables
`1[Y_i = x]` (range `1`), empirical variances `sN_x^2`, and thresholds
`tauN_x = sqrt(24 (sN_x^2 + 2 z/n) z/n) + 3 z/n`; `Psi_N` accepts iff
`m <= U` and `|qhat(x) - q_g(x)| <= tauN_x` for every `x in supp(p_g)`.

Both checks are deterministic and length-blind (they use only `n, L, u`,
the reads, and `g`). **No `O(nL)` implementation is claimed for either**:
naively, `P_dec(x)` for all `x in supp(p_g)` costs `O(mL)` per read
(`O(nmL)` total), and the predicted values `q_g(x)` cost `O(m^2 L)`
preprocessing (one `O(mL)` sum per support pattern). The checks are tried
as mathematical tests; §4 shows their defining events already fail uniform
noncentrality, which is stronger than a runtime objection to any
implementation of them.

### 2.2 Lemma W1: means, ranges, variances

**Lemma W1 (PROVED here, adapting (Z1)).** *With the notation of §2.1,
`E X_i(x) = p_S(x)`; `|X_i(x) - p_S(x)| <= b_L`; and
`sigma_x^2 := Var(X_i(x)) <= (16549/15680)^L <= ((21/20)^2)^L` for every
`x`. With probability at least `1 - eps`, simultaneously for every
`x in supp(p_g)`,*

```
(sigma_x^2)/4 - 4 b_L^2 z/n <= s_x^2 <= 2 sigma_x^2 + 2 b_L^2 z/n,
|P_dec(x) - p_S(x)| <= sqrt(2 sigma_x^2 z/n) + (2/3) b_L z/n.      (*)
```

*The same statements hold for `Psi_N` with `b_L` replaced by `1`,
`p_S(x)` by `q_S(x)`, and `sigma_x^2 = q_S(x)(1-q_S(x)) <= q_S(x)`.*

*Proof.* `E X_i(x) = sum_y c(x,y) q_S(y) = p_S(x)` since
`c K^{⊗L} = I` by (Kinv). The values of `X_i(x)` are
`prod_j kappa(x_j, y_j)` with `kappa = 59/56` on a match and `-1/56` off
it (`K^{-1} = (15/14) I - (1/56) J` has diagonal `15/14 - 1/56 = 59/56`):
the maximum is `(59/56)^L` (all match), the minimum is
`-(59/56)^{L-1}/56` (exactly one mismatch; more mismatches only shrink the
magnitude), so the range is at most
`(59/56)^L (1 + 1/59) = (59/56)^L * 60/59 <= (31/28)^L = b_L`, because
`(31/28)^L / ((59/56)^L * 60/59) = (62/59)^L * 59/60 >= (62/59)*(59/60) > 1`
(verifier [A9]). Hence `|X_i - p_S| <= b_L` (also `1 + (59/56)^{L-1}/56 <= b_L`
for `p_S <= 1`). For the variance,
`E X^2 = sum_y c(x,y)^2 q_S(y) <= (max_y q_S(y)) * sum_y c(x,y)^2`; each
factor of `q_S(y) = sum_w p_S(w) prod_j K(w_j,y_j)` is at most `19/20`, so
`max_y q_S(y) <= (19/20)^L`; and by factorisation over coordinates
`sum_y c(x,y)^2 = [(59/56)^2 + 3(1/56)^2]^L = (871/784)^L` (verifier
[A4][A5]). The product is `(16549/15680)^L < (441/400)^L = ((21/20)^2)^L`
(verifier [A6]); in particular it is below the looser `(68457/62720)^L`.
The simultaneous bounds (*) are the proof of (Z1)
verbatim with `b_L` in place of `b` (Bernstein for the mean and for
`W_i = (X_i-p_S)^2` with `Var(W) <= b_L^2 sigma^2`; the `n < 16z` case
included), unioned over `|supp(p_g)| <= m` coordinates with
`4m e^{-z} = eps`. The noisy case is the same proof for Bernoulli
variables. `[]`

### 2.3 Theorems W and N

**Theorem W (PROVED here from Lemma W1).** *Let `L >= 2`, `B >= L`,
`S in C_506` with `h <= B`, `u >= 3`, and suppose `h <= U`. Then*

* *(a) completeness, no spread: for every `n >= 1` and every `g in [S]`,
  `Pr[Psi_W accepts g] >= 1 - 2^-u`;*
* *(b) soundness under noncentrality: for every `g` with `m <= U` and every
  `x in supp(p_g)` with
  `|p_S(x) - p_g(x)| > 14 sqrt(sigma_x^2 z/n) + 26 b_L z/n`,
  `Pr[Psi_W accepts g] <= 2^-u`.*

*Proof.* Identical to Theorem Z(a)/(b) of
[psound-nonspread-506.md](psound-nonspread-506.md) §2.4 with `b_L` for
`b` and the union in Lemma W1 for Lemma Z1: on the event (*), if
`sigma^2 >= 16 b_L^2 z/n` then `24(s^2 + 2b_L^2 z/n) >= 6sigma^2 -
48 b_L^2 z/n >= 3 sigma^2 >= 2 sigma^2`; if `sigma^2 < 16 b_L^2 z/n` the
mean bound is `< 7 b_L z/n <= tau_x` (using `s^2 >= 0`, so
`tau_x >= (sqrt(48)+3) b_L z/n`); and acceptance implies
`|p_S - p_g| <= 2 tau_x <= 14 sqrt(sigma^2 z/n) + 26 b_L z/n` on the event
(`2 sqrt(48) <= 14` since `192 <= 196`; `2 sqrt(96) + 6 <= 26` since
`384 <= 400`; verifier [A17][A18]). At `n >= C_0 N*` with `U >= L`,
`h <= U` is supplied by (U-disp). `[]`

Theorem N(a)/(b) (same proof, `b = 1`, means `q_S`, predicted `q_g`) give
the identical completeness for `Psi_N` and soundness under
`|q_S(x) - q_g(x)| > 14 sqrt(sigmaN_x^2 z/n) + 26 z/n`. Unlike Corollary
Z2, no spread hypothesis is available at width `L` to verify the
noncentrality condition in general — and §4 shows it fails.

## 3. The audited pair at L = 10 is rejected for large absolute n

**Proposition 3.1 (PROVED here modulo Theorem W(b)/N(b); thresholds
VERIFIED FINITE).** *At `L = 10` with `S = A^15 C`, `g = A^22 C A^8 C`:*

* `Pr_S[Psi_W accepts g] <= 1/8` *for all `n >= 13,484,419`;*
* `Pr_S[Psi_N accepts g] <= 1/8` *for all `n >= 3,888,421`.*

*Proof.* Apply Theorem W(b) at `x = A^10`, where the clean gap is
`|6/16 - 13/32| = 1/32` (verifier [C2][C3], regression [F1]). Here
`m = 32`, `z = ln(4*32*8) = ln 1024 = 10 ln 2 <= 7` (verifier [A][C9]),
`b_10 = (31/28)^10 < 3` ([C8]), and by Lemma W1
`sigma_x^2 <= (16549/15680)^10 <= (68457/62720)^10` (the exact value is
`0.516031... <= 2.399486...`, [C4]). The condition
`14 sqrt(sigma^2 z/n) + 26 b_10 z/n < 1/32` holds at `z <= 7` whenever
each term is at most `1/64`, i.e. `n > 196*7*4096*sigma_bound^2` and
`n >= 26*b_10*7*64`; the verifier checks both at `n = 13,484,419` ([C10]).
For `n` below `n_hdr = ceil(3*2^23*32^4/10) = 2,638,827,906,663` the length
header `m <= U` fails (`U = 1` at `n = 13,484,419`) and the check rejects
every candidate, so Theorem W(b) is only applied for `n >= n_hdr`, where
the displayed inequalities still hold (they are monotone in `n`).
For `Psi_N` the exact noisy gap at `A^10` is
`832194589009/46080000000000 = 0.018060...` ([C6]), `sigmaN^2 <= q_S(A^10)`
with the exact form in [C7], and the same two-term split with the same
header case gives `n = 3,888,421` ([C11]). `[]`

Since `N*(32,10,1/8) >= 131072/21875 = 5.9918...` by (X5-2) (verifier
[C12]: `32^4*3/(52500*10) = 131072/21875 > 5`; `N*` is an infimum, so this
does not give `N* >= 6`), either check rejects this fixed
pair at scale `C·N*` as soon as `C >= 2,250,456` resp. `648,951` (the
sufficient condition `C * 131072/21875 >= n0`). The
question is uniformity in `L`, and there the family of §4.2 — of which the
audited pair is the `L = 10` member — defeats both.

## 4. Uniform noncentrality fails: a polynomial bound on N* and the two-run family

### 4.1 Lemma Upoly: `N*` is at most polynomial in `B`

**Lemma Upoly (PROVED here modulo (N8-5.1), (N8-5.2), (N8-4.1)).**
*For all `B >= L >= 2` and integers `u >= 3`,*

```
N*(B, L, 2^-u) <= 4 B^4 (B+u).
```

*Proof.* Let `[S] != [T]` be distinct rotation classes in `C_506(L)` with
`|S|, |T| <= B`. Then `p_S != p_T`: at distinct lengths by (N8-4.1), at
equal lengths because `p_S = p_T` would put `T` in the singleton fibre of
`S`, hence `[T] = [S]`. Let `J` be a minimal coordinate
set with `D_J != 0`, `m = |J| >= 1`, all proper sub-marginals zero. By
(N8-5.2) and data processing for total variation,

```
TV(q_S,q_T) >= (1/2)||K^{⊗m} D_J||_1 = (1/2) lambda^m ||D_J||_1.
```

By (N8-5.1) `|supp D_J| >= 2^m`, and every nonzero entry of `D_J` is a
multiple of the unit: `g0/(h h')` with `g0 = gcd(h,h')` at distinct
lengths (`>= 1/(hh') >= 1/B^2`), resp. `1/h >= 1/B^2` at equal lengths.
Hence `||D_J||_1 >= 2^m / B^2` and, since `2 lambda = 28/15 > 1` and
`m >= 1`,

```
TV(q_S,q_T) >= (1/2)(2 lambda)^m / B^2 >= lambda / B^2 = 14/(15 B^2).   (TV)
```

For one read, `Pr_S[q_T(Y) >= q_S(Y)] <= sum_y sqrt(q_S q_T) =: BC` by
Markov applied to `(q_T/q_S)^{1/2}`; over `n` iid reads the same argument
gives `BC^n`. Writing `H^2 = sum_y (sqrt(q_S)-sqrt(q_T))^2 = 2(1-BC)`,
Cauchy-Schwarz gives
`2 TV = sum|q_S-q_T| <= sqrt(H^2) sqrt(sum (sqrt(q_S)+sqrt(q_T))^2)
= sqrt(H^2) sqrt(4-H^2) <= 2 sqrt(H^2)`, so `H^2 >= TV^2` and
`BC = 1 - H^2/2 <= exp(-TV^2/2) <= exp(-98 n/(225 B^4))` over `n` reads
by (TV). The maximum-likelihood estimator over the finitely many classes
with length `<= B` (at most `sum_{h<=B} 4^h < 4^{B+1}` of them) errs with
probability at most `4^{B+1} exp(-98n/(225 B^4))`. This is `<= 2^-u` when
`(B+1) ln 4 + u ln 2 <= 98n/(225 B^4)`. At `n = 4B^4(B+u)` the right side
is `(392/225)(B+u)`; with `ln 2 < 7/10` (verifier [A1][A2]) the left side
is at most `(7/5)(B+1) + (7/10)u`, and

```
(392/225)(B+u) - (7/5)(B+1) - (7/10)u
  = (77/225) B + (469/450) u - 7/5
  >= (77/225)*2 + (469/450)*3 - 7/5 = 1085/450 > 0
```

(verifier [A10][A12]). So the `B`-knowing ML comparator achieves error
`<= 2^-u` at `n = 4B^4(B+u)`, i.e. `N*(B,L,2^-u) <= 4B^4(B+u)`. `[]`

Remark. This is weaker than `X5(5)` (`N* <= C B^4 t/L`, still OPEN): the
union bound over `~4^B` classes costs the extra factor `(B+u)` instead of
`t/L`. It is proved here only because the obstruction needs *some*
polynomial upper bound on `N*`; the sharp form is not claimed.

### 4.2 The family

For `L >= 10` let

```
S_L = A^(L+5) C                    (h = L+6)
g_L = A^(L+12) C A^(L-2) C         (m = 2L+12 = 2h)
```

**Proposition 4.1 (PROVED here; finite instances VERIFIED FINITE).**
*For every `L >= 10`: (i) `S_L, g_L` are primitive with `S_L, g_L in
C_506(L)`; (ii) `S_L` is non-spread at width 9; (iii) the normalised
width-9 spectra agree, `D_9(g_L) = 2 D_9(S_L)`, while the width-`L`
spectra differ at `A^L` by exactly `1/m` (`6/(L+6)` vs `13/(2L+12)`).*

*Proof.* Primitivity of `g_L`: its cyclic run lengths are
`(L+12, 1, L-2, 1)`; a period `r >= 2` with non-monochromatic period word
of `2s` runs would force `2sr = 4`, hence `(s,r) = (1,2)` and repeated A-run
lengths, contradicting `L+12 != L-2`; a monochromatic period is impossible.
(For `S_L` primitivity is immediate from the single `C`.)

Membership of `S_L`: summing letter counts over all cyclic `L`-windows
gives `L` times the word's letter counts, so every word in the width-`L`
fibre has Parikh vector `(L+5, 1, 0, 0)`; every such word is a rotation of
`S_L`. Hence the fibre is `[S_L]`.

Membership of `g_L`: the order-`(L-1)` spectrum graph has vertices
`X = A^(L-1)` and `v_j = A^(L-2-j) C A^j` (`j = 0..L-2`), and edges
`A^L` (loop at `X`, multiplicity `13`), `e_0 = A^(L-1) C` (`X -> v_0`, `1`),
`e_j = A^(L-1-j) C A^j` (`v_{j-1} -> v_j`, `2`, for `1 <= j <= L-2`),
`e_{L-1} = C A^(L-1)` (`v_{L-2} -> X`, `1`), and the both-`C` edge
`b = C A^(L-2) C` (`v_{L-2} -> v_0`, `1`) — a direct count (verifier [B]:
`A^L` count `13 = (L+12)-L+1`; end patterns `1` each; middle patterns `2`
each since both neighbouring A-runs have length `>= L-1-j` resp. `>= j`;
both-`C` pattern `1`; total `13 + 1 + 2(L-2) + 1 + 1 = 2L+12 = m`). An
Eulerian circuit must take the `X -> v_0` edge once, traverse the path
`v_0 -> ... -> v_{L-2}`, take the shortcut `b` back to `v_0` before the
final return `v_{L-2} -> X` (returning earlier strands the second copy of
the path, whose only entries are `X -> v_0` and `b`), and take all `13`
loops at `X` in one block (the path never visits `X`). The edge-type
sequence is therefore forced up to rotation, and it spells `g_L`; the
fibre is `[g_L]`.

Width 9: `S_L` has `A^9` count `L-3` and each single-`C` 9-mer count `1`;
`g_L` has `A^9` count `(L+4) + (L-10) = 2(L-3)` (the short run `L-2 >= 8`
contributes `L-10 >= 0`) and each single-`C` 9-mer count `2` (both A-runs
adjacent to each `C` have length `>= 8`). Hence `D_9(g_L) = 2 D_9(S_L)`
(verifier [B]). Width `L`: `A^L` counts are `6` in `S_L` and `13` in `g_L`,
so the normalised gap is
`13/(2L+12) - 6/(L+6) = (L+6)/((2L+12)(L+6)) = 1/m` ([B]).

Non-spread: `Q_{S_L}(A^9) >= p_{S_L}(A^9) (19/20)^9
= ((L-3)/(L+6)) (19/20)^9 >= (2/5)(63/100) = 0.252 > 1/9 >= 1/L` for
`L >= 9` (verifier [A19][A21][B]). `[]`

Note the family at `L = 10` is exactly the audited pair; Proposition 4.1
extends both class memberships to all `L >= 10` (finite grid
`L in {4..16,18,20,24}` rechecked by Parikh enumeration in [B]).

### 4.3 Theorem Obstruction

**Theorem Obstruction (PROVED here modulo Lemma Upoly).** *For every fixed
real `C > 0` there exist `L >= 10`, `B = 2L+12`, and an integer
`n >= C N*(B,L,1/8)` such that, with `S = S_L`, `g = g_L` and the checks
run at `u = 3`,*

```
Pr_S[Psi_W accepts g] >= 7/8,   Pr_S[Psi_N accepts g] >= 7/8,
Pr_S[Psi_W ∧ Phi_L accepts g] >= 7/8,
```

*where `Phi_L` is the width-`L` fibre gate of
[psound-noncentral-506.md](psound-noncentral-506.md) §4 (accept iff the
candidate is primitive with singleton width-`L` fibre). In particular the
noncentrality conditions of Theorems W(b)/N(b) fail at the scale `C·N*`
for a non-spread truth and a both-in-class wrong candidate of a different
length, for every fixed `C`.*

*Proof.* Take `u = 3` (`eps = 1/8`, `z = ln(32 m_L)` for `Psi_W`/`Psi_N`).
By Lemma Upoly, `N*(B,L,1/8) <= 4B^4(B+3)` with `B = m_L = 2L+12`, so
`n_L := ceil(4 C B^4 (B+3))` satisfies `n_L >= C N*(B,L,1/8)`. We choose
`L` large (depending on `C`) so that the header passes and the Lemma-W1
event itself forces acceptance. First, `B = 2L+12 <= 4L` and
`B+3 = 2L+15 <= 5L` for `L >= 10`, so `n_L <= 5121 max(C,1) L^5 =: K_C L^5`;
also `z_L >= ln 64 > 4` (since `ln 2 > 69/100`, verifier [A3]).

Header: `m_L <= U` needs `3 * 2^23 * m_L^4 <= n_L L`; since `m_L = B` and
`n_L >= 4 C B^4 (B+3)`, this follows from `3*2^23 <= 4 C L (2L+15)`, true
for large `L`; also `B <= n_L + L + 1` for large `L`.

Acceptance on the Lemma-W1 event. For `Psi_W`, on that event every
`x in supp(p_{g_L})` satisfies `|P_dec(x) - p_{S_L}(x)| <=
sqrt(2 sigma_x^2 z/n_L) + (2/3) b_L z/n_L` with `sigma_x^2 <=
(16549/15680)^L <= (21/20)^{2L}` (Lemma W1), `|p_{S_L}(x) - p_{g_L}(x)| <= 1`, and
`tau_x >= 3 b_L z/n_L`. So acceptance follows if

```
sqrt(2 sigma^2 z/n_L) + 1 <= (7/3) b_L z / n_L,
i.e.  sqrt(2) (147/155)^L sqrt(n_L/z_L) + n_L/((31/28)^L z_L) <= 7/3   (W)
```

(using `sqrt(sigma^2) <= (21/20)^L` and `(21/20)/(31/28) = 147/155`,
verifier [A6][A7]). Now `n_L/z_L <= K_C L^5/4`, and exponentials beat
polynomials explicitly: `(155/147)^L = (1+8/147)^L >= binom(L,3)(8/147)^3
>= (L^3/48)(512/3176523)` for `L >= 6` (verifier [A13][A14]), so the first
term of (W) is `O_C(L^{-1/2})`; and `(31/28)^L = (1+3/28)^L >=
binom(L,6)(3/28)^6 >= (L^6/46080)(729/481890304)` for `L >= 10`
(verifier [A15][A16]), so the second term is `O_C(1/L)`. For large `L`
both terms are `< 7/6`, giving (W), hence acceptance of `g_L` on an event
of probability `>= 1 - eps = 7/8`.

For `Psi_N` the same event (Lemma W1, noisy case) plus
`sigmaN_x^2 <= (19/20)^L`, gap `<= 2(19/20)^L`, and `tauN_x >= 3z/n_L`
reduce acceptance to
`sqrt(2)(39/40)^L sqrt(n_L/z_L) + 2(19/20)^L n_L/z_L <= 7/3`, using
`sqrt(19/20) < 39/40` (verifier [A8]); `(40/39)^L >= binom(L,3)(1/39)^3`
(verifier [A20]) and `(20/19)^L >= binom(L,6)(1/19)^6` dominate the
polynomial `n_L/z_L` exactly as above. Finally `Phi_L(g_L)` holds by
Proposition 4.1(i), so `Psi_W ∧ Phi_L` accepts on the same event. `[]`

Verifier [D] exhibits the inequalities of the proof at concrete
`(C, L, n_L)` for `C = 1` (`L = 1770`) and `C = 10^6` (`L = 472` for
`Psi_W`, `L = 1035` for `Psi_N`); these are finite instances of the
existential step, not the proof.

Consequences, stated exactly:

* The universal claim in goal (1) — a check of either tried form with
  completeness for every truth and `(P-sound)` noncentrality uniform at
  `C·N*` for every non-spread truth and wrong candidate length — is
  **false for `Psi_W` and `Psi_N`** (and for `Psi_W ∧ Phi_L`), because
  for each fixed `C` the family above defeats them at `n >= C·N*` with
  `B` depending on `C` and `L`. This is the width-`L` analogue of
  Proposition 2.1 of the noncentrality note (exact negation of
  "`exists C, for all B, L`"), and it does not contradict Theorems
  W(b)/N(b) (implications whose hypotheses fail here) or the width-9
  results.
* It is **not a lower bound for the benchmark** and says nothing about
  other statistics: the read laws of the family differ, pairwise
  `TV >= 14/(15B^2)` by §4.1, and e.g. the lag-`(L-1)` pair marginal
  is a plausible separator (both-`C` window: normalised clean gap `1/m`;
  the exact noisy gap is positive and `Theta(1/L)` at per-read variance
  `O(1/L)`, so polynomially many reads should suffice). That is a
  heuristic supported by exact pair marginals, not a test analysed here.
  What is ruled out is precisely the support-restricted studentised
  width-`L` family (deconvolved and noisy), whose per-coordinate
  variances are exponential in `L` while its gaps are `1/m`.
* The `a >= 16` members of the width-9 scaling family of the
  noncentrality note (identical normalised *10*-spectra at `L = 10`,
  identical read laws) are untouched: there `Phi_L` rejects the longer
  word by Theorem R of that note. The present family is the complementary
  case — both words in `C_506(L)` — where no candidate-side complete gate
  can help either (§4 of that note, applied at width `L`).

## 5. Goal (3): the fibre predicate and the `U < L` branch

**`Phi_L` decision.** `Phi_L(g)` (primitive, `|g| >= L`, width-`L` fibre a
singleton) is complete on truths by definition of `C_506(L)`. A tempting
`O(mL)` decision is the Lemma-A local test (import (N8-LA)): every vertex
of the order-`(L-1)` spectrum graph has simple outdegree `1`, or exactly
two types with multiplicities `(1, outdeg-1)`; likewise indegree. The
exact census (verifier [E]: all 745 binary primitive necklaces of lengths
`<= 12`, `L = 2..5`, singleton fibres by exhaustive Euler enumeration)
gives:

| `L` | `Phi` & local | `Phi` & not local | not `Phi` & local | not `Phi` & not local |
|---|---|---|---|---|
| 2 | 74 | 0 | 14 | 657 |
| 3 | 135 | 0 | 279 | 330 |
| 4 | 349 | 0 | 335 | 58 |
| 5 | 610 | 0 | 127 | 2 |

Necessity has no finite counterexample (consistent with the audited
Lemma A, which is the proof of necessity; the census is evidence only).
Sufficiency is **refuted finitely**: `AACACC` passes the local conditions
at `L = 2` and `L = 3` with non-singleton fibre, `AAACAACC` at `L = 4`,
`AAACAACAC` at `L = 5` (verifier [E], each rechecked directly; `AAACACAAC`
is also a valid `L = 5` witness). Hence the
local conditions alone are not a decision procedure for `Phi_L`, in
`O(nL)` or otherwise. Whether `Phi_L` is decidable in worst-case `O(nL)`
(by the BEST formula with an `O(m)` arborescence-uniqueness test, e.g. via
dominators, combined with the local conditions) is **OPEN**; the
Matrix-Tree determinant evaluation of the BEST count is exact but is not
shown here to run in `O(nL)` (it is a determinant of size up to `m` with
large integer entries), and no dominator-based decision is proved.

**`U < L` branch.** By import (X1'-3) applied with the dispatch constant
`G = G' = 2^23` of §2.1 (and any `C` with `C c_B >= (4/3) G'`): at
`n >= C N*(B,L,delta)`, `U < L` implies `B = L`, hence the truth has
`h = L`. In that branch the headers of `Psi_Z` and `Psi_W` (`m <= U < L`)
reject every rotation of the truth itself, so neither check is complete
there; completeness must come from the `|g| = L` slice checks (`Psi^sharp`
of [psound-selfcheck-506.md](psound-selfcheck-506.md), audited, complete
only on the rigid width-9 `R1` slice at `B = L`). **No `U < L`
completeness beyond the rigid slice is proved here**; by the reduction it
is exactly the open `B = L` slice problem (gap map O5), unchanged.

## 6. What of O7 remains

O7/E27 stays **OPEN**. After this packet the open content is exactly:

1. **A beyond-width-9 check with uniform `C·N*` noncentrality.** The
   support-restricted studentised width-`L` checks (`Psi_W`, `Psi_N`,
   with or without `Phi_L`) are obstructed (§4). Remaining candidates
   named in the packet — aggregated lag/marginal statistics at all lags,
   or a likelihood-ratio test against the best competitor of another
   length — are not analysed here and remain open; any such check must
   also supply an `O(nL)` implementation (none is exhibited for the
   width-`L` statistics above).
2. **An `O(nL)` decision for `Phi_L`** (§5): local Lemma-A conditions are
   insufficient (finite refutation); a BEST/dominator decision in
   `O(mL)` time (hence `O(nL)` under an `m <= n` header) is open.
3. **`U < L` completeness beyond the rigid `R1` slice** (§5): reduced to
   the `B = L` slice, still open.
4. The previously recorded items, unchanged: KEY-L positivity at
   `|g| > L`; the general Chernoff conversion; same-length non-`R1`
   completeness (gap map O4); sharp `X5(5)` and uniform `(US)` (Lemma
   Upoly is strictly weaker and does not settle either).

Goal (2) is discharged for the family tried (Theorem Obstruction, no
broader than `Psi_W`/`Psi_N`/`Psi_W ∧ Phi_L` as defined in §2.1); goal (1)
is refuted for that family and remains open in general.

## 7. Finite verifier

`python3 docs/research/verify_506_psound_wide.py` (standard library
and `Fraction`; exact; no randomness; no floating point in any decision;
under two seconds) checks 196 items:

* **[A]** constants: `69/100 < ln 2 < 7/10` by the `atanh(1/3)` series
  with exact geometric tail; `z_L >= ln 64 > 4`; the variance base
  `(59/56)^2 + 3/56^2 = 871/784`, `(871/784)(19/20) = 16549/15680 <
  (21/20)^2` (hence also below the looser `68457/62720`);
  `(21/20)/(31/28) = 147/155`; range-base domination
  `(62/59)(59/60) > 1`; Lemma Upoly coefficient `(98/225)*4 = 392/225`
  and log-inequality slack `1085/450 > 0` at `(B,u) = (2,3)` plus grid;
  Bernstein constants `192 <= 196`, `384 <= 400`; `(19/20)^9 > 63/100`;
  binomial constants `28^6`, `39^3`, `19^6`;
* **[B]** the family of §4.2 for `L = 4..16, 18, 20, 24`: lengths
  `h = L+6`, `m = 2L+12`; primitivity; `A^L` counts `6`/`13` and gap
  `1/m`; both-`C` and end/middle one-`C` window counts of `g_L`;
  `D_9(g_L) = 2 D_9(S_L)` for `L >= 10`; non-spread
  `Q_{S_L}(A^9) >= ((L-3)/(L+6))(19/20)^9 > 1/L` for `L >= 9`;
  `S_L, g_L in C_506(L)` by Parikh-fibre enumeration;
* **[C]** the audited pair at `L = 10`: identical normalised 9-spectra,
  `6/16 != 13/32` at width 10; exact deconvolved second moment at `A^10`
  by per-coordinate factorisation (`0.516031 <= 2.399486` bound); exact
  noisy gap `832194589009/46080000000000`; thresholds
  `n0 = 13,484,419` (`Psi_W`) and `3,888,421` (`Psi_N`) with both
  sufficient term inequalities checked exactly; (X5-2) bound
  `131072/21875 > 5` (`N*` is an infimum, so this is not `>= 6`);
* **[D]** obstruction samples: for `C = 1` and `C = 10^6`, exhibited
  `L` (1770; 472 resp. 1035) at which the header and both acceptance
  inequalities of Theorem Obstruction hold for
  `n_L = ceil(4 C B^4 (B+3))`, `B = 2L+12` (existence at those instances
  only);
* **[E]** the `Phi_L` census of §5: 745 binary primitive necklaces
  `h <= 12`; `(Phi, local)` counts `(74,0,14,657)`, `(135,0,279,330)`,
  `(349,0,335,58)`, `(610,0,127,2)` at `L = 2,3,4,5`; first
  sufficiency-failure witness per `L` rechecked directly;
* **[F]** regression: audited-pair 10-counts `6` vs `13`.

Recorded output (2026-12-13): `OK: all 196 psound-wide checks passed`.

The computations are evidence for the finite instances listed (and, for
the concrete words of §§3-4.2 on the grid, exhaustive decisions); the
all-parameter statements are Theorems W/N, Lemma Upoly, Proposition 4.1
and Theorem Obstruction above, modulo the audited imports of §1.2.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf
O7, cross-length part): (1) is there a beyond-width-9 self-check (up to
width `L`, e.g. studentised full-read counts restricted to candidate
support windows, or a likelihood-ratio test against a best competitor of
another length) with completeness for every truth, `(P-sound)`
noncentrality uniform at `C·N*` for every non-spread truth and wrong
candidate length, and worst-case `O(nL)` time — in particular rejecting
the audited `L = 10` pair? (2) If not, an exact width-`L` obstruction for
the family tried. (3) `O(nL)` decision for `Phi_L`; `U < L` completeness.

**Result.** (1) For the family tried — studentised width-`L`
support-restricted checks `Psi_W` (deconvolved) and `Psi_N` (noisy) —
completeness for every truth `h <= U` is proved (Theorems W(a)/N(a), no
spread), soundness is proved under the explicit noncentrality conditions
(W(b)/N(b)), and the audited pair is rejected for all large absolute `n`
(explicit `n0 = 13,484,419` resp. `3,888,421`). But uniform noncentrality
at `C·N*` is **refuted** for both checks (and `Psi_W ∧ Phi_L`): on
`S_L = A^(L+5) C` vs `g_L = A^(L+12) C A^(L-2) C` (both in `C_506(L)`,
`L >= 10`, `S_L` non-spread, identical normalised 9-spectra, width-`L`
gap `1/m` at `A^L`), every fixed `C` admits `L` and `n >= C·N*(B,L,1/8)`,
`B = 2L+12`, with acceptance probability `>= 7/8` (Theorem Obstruction,
via `N*(B,L,2^-u) <= 4B^4(B+u)`, Lemma Upoly). No `O(nL)` implementation of
either check is claimed; the obstruction is at the level of the defining
events. (2) The obstruction above is the exact width-`L` statement for
this family, no broader than proved. (3) `Phi_L`: Lemma-A local conditions
are necessary on the census but not sufficient (finite counterexamples
`AACACC` at `L = 2,3` etc.); an `O(nL)` decision remains OPEN. `U < L`
reduces (modulo (X1'-3)) to `B = L = h`, where width-9/width-`L` headers
are vacuous; completeness beyond the rigid slice remains OPEN. O7 stays
OPEN.

**Epistemic class.** New proofs (Theorems W/N(a)/(b) adapting audited
Lemma Z1; Lemma Upoly modulo audited nstar8 Lemmas 5.1/5.2 and
Proposition 4.1; Proposition 4.1; Theorem Obstruction) plus exact finite
constructions, thresholds and census (`VERIFIED FINITE`). Not Lean, no
audit of this note, no benchmark lower bound, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; integer `u >= 3` for the
checks (obstruction at `u = 3`); the imports of §1.2 at their audited
scopes.

**Evidence.** §§2-5; `verify_506_psound_wide.py` (196 exact checks);
the audited notes of §1.2.

**Failed approaches.** Studentised deconvolved width-`L` support counts
(`Psi_W`): complete, but per-coordinate variance `<= (16549/15680)^L` is
exponential in `L` against a `1/m` gap — noncentrality fails at `C·N*`
once `L` is large (Theorem Obstruction). Noisy support counts (`Psi_N`):
variance `<= (19/20)^L` and gap `O((19/20)^L/L)` have the same exponential
SNR collapse. Rescuing with `Phi_L`: both family members are in
`C_506(L)`, so the gate passes the wrong candidate. Deciding `Phi_L` by
Lemma-A local conditions: refuted finitely in §5 (conditions pass on
non-singleton fibres). Hoping the audited `L = 10` pair settles uniformity:
at fixed `L = 10` both checks reject eventually (§3); the obstruction is
the growth in `L` at fixed `C`, with `B` (through `N*`) at most polynomial
by Lemma Upoly. NOTE: lag-aggregated marginal statistics are *not* ruled
out (§4.3) — the both-`C` lag-`(L-1)` marginal is a plausible polynomial
separator (heuristic: exact marginals have gap `Theta(1/L)` at variance
`O(1/L)`; no test is analysed).

**Recommended next packet.** (i) An aggregated-marginals beyond-width-9
check: all lag-pair studentised cells (and, if needed, width-9 cells),
with a `B`-scaled separation proof at `C·N*` that gains the factor `L`
from within-read averaging without a spread hypothesis, or an exact
obstruction for the lag-pair family (pairs with minimal marginal order
`>= 3` are the test case). (ii) An `O(mL)` decision for `Phi_L` via BEST +
arborescence uniqueness (dominators), or proof that the Lemma-A conditions
plus a segment-order condition decide it. (iii) `U < L` / `B = L` slice
completeness beyond the rigid slice (= gap map O5).

**Branch and commit.** `research/506-s50-psound5-20261213`, based on
`origin/optimal-noisy` at `5872bdda`; this note and
`verify_506_psound_wide.py` are committed on it (signed; see branch
history).
