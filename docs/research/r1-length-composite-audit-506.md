# Independent audit of the R1 length-and-composite note (`r1-length-composite-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r1laudit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited objects are
`docs/research/r1-length-composite-506.md` and
`docs/research/verify_506_r1_length_composite.py` fetched from
`origin/research/506-s49-r1len-20261211` at `f2ddaaea`; the audited branch was
not edited. Context was read on `origin/optimal-noisy` at `e5df7d2`:
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md) (`B*`,
its Sec. 6 repairs),
[regime-r1-cover-506.md](regime-r1-cover-506.md) with
[regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md) (`WIN_R1`,
`MARKext`, the `Clust` adaptation, its repairs),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X9'`, `X5(2)`, `X5(3)`, `X2'(c)`),
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md)
(`(V1)`-`(V3)`, the length-only cap obstruction),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`,
Theorem 3.7, Lemma 1.4),
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Sec. 7
(`X5(2)`, `c_B = 1/52500`) and
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (`X5(3)`, audited
in [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md)).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This audit proves no new estimator, no lower bound on `N*`, no Lean claim and
no milestone completion.

Companion finite verifier:
[`verify_506_r1_length_composite_audit.py`](verify_506_r1_length_composite_audit.py)
(standard library only; independent re-implementation importing neither the
audited verifier nor any shipped verifier; exact `Fraction`/integer
arithmetic with series brackets for `ln 2` and `e`).

## 0. Verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, or **FAIL**.
"PASS with stated repairs" means the mathematical conclusion survives after
the repair written here; the audited text does not contain that repair.

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Guard change `J >= L+1` (instead of `ceil(6L/5)`) and upper guards `J <= Bcap`, `J <= Kguard` are correct for `L < h < 6L/5` and at the `h = L` boundary | **PASS** (Sec. 1) |
| 2 | Deterministic cap `\|g\| <= Bcap(n,L,u)`, `\|g\| <= Kguard(L)`; `B <= Bcap` under `n >= C0 N*` with the `40/21` factor repair | **PASS** (Sec. 1.3) |
| 3 | `K <= Kguard(L)` for `L >= 400` | **PASS** (Sec. 1.4) |
| 4 | Gap lemma `E_S[d_g]-E_g[d_g] >= delta-bar/4 >= L/(4\|S\|)` for every class truth `S`, `\|S\| <= B`, including `\|S\| = L`, `\|S\| = J`, `\|S\| < J`, `\|S\| >> J` | **PASS with a stated proof repair** (Sec. 2.1): in Lemma 5.1(iii) the bad-case index `z0` must be chosen at the maximum of `delta_z`; the conclusion is unchanged |
| 5 | Lemma 5.2(a)(b)(c), Lemma 5.3, Theorem 5.4 with the mgf repair | **PASS** (Secs. 2.2-2.3) |
| 6 | `m'` guard chain of Lemmas 6.1-6.2 | **PASS** (Sec. 3.1) |
| 7 | Worst-case `O(nL)` work | **PASS** (Sec. 3.2) |
| 8 | Exact integer precision of the purity test | **PASS** (Sec. 3.3) |
| 9 | Bounded-time simulation coins with per-read bias `tau/(100L)` | **PASS with a stated variance repair** (Sec. 3.3): the simulated-read variance is `<= L+1+L/2000`, not exactly `L+2`; the Bernstein denominator still closes |
| 10 | Every `B*` audit repair applied | **PASS** (Sec. 3.4); repair 8 is only partially applied (the third Bernstein event is still used), which is harmless |
| 11 | (P-complete) on `W_R1` at `N_q = ceil(1536 B^4 (u+1)/L)`, `c_q = 215040000` | **PASS** (Sec. 4.1) |
| 12 | (P-sound) for every `\|S\| <= B` at `n >= 10^8 N*` | **PASS** (Sec. 4.2) |
| 13 | Sample-size check via `X5(2)` for `B > L` and `X5(3)` at `B = L` | **PASS** (Sec. 4.3) |
| 14 | Verifier constant `192(u+1) <= 256u` | **PASS** (Sec. 4.4; equality at `u = 3`) |
| 15 | What is discharged of `X9'` and what remains | **PASS** (Sec. 5) |

Headline: **the R1 branch `B_R1*` is promise-certified on `W_R1` after the
repairs above.** The R1-specific guard change is forced and correct, the gap
lemma covers every rival length including the `h = L` boundary, the
branch-coupled test and its work accounting are `O(nL)`, and every constant
of Theorem 7.1 re-derives: `C0 = 10^8`, `N_q = ceil(1536 B^4 (u+1)/L)`,
`c_q = 4096/c_B = 215040000`. Full `X9'`, the uncoupled `(COMP)` and `(O3)`
remain open, exactly as the audited note says.

## 1. Length guards (packet item 1)

### 1.1 The guard change is forced and sufficient

On the home class, an integer truth length satisfies `h > L`, so
`h >= L+1`: the guard `J >= L+1` accepts every home truth. The `B*` guard
`J >= ceil(6L/5)` would instead reject every home truth, because
`h < 6L/5` gives `h <= ceil(6L/5)-1`. The change is therefore necessary, not
merely convenient.

It is also sufficient: after the change, every later use of a lower length
bound in the ported argument is one of `J >= 2` (implied by `L >= 400`) or
`J >= L` (used only through `h >= L` for the *truth* S, not the candidate).
The gap lemma never uses `J >= 6L/5`, and its `WinSep` step is valid for any
`J` with pairwise distinct windows. I found no step of the ported proof that
silently needs the old lower guard.

### 1.2 The `h = L` boundary

A truth of length `L` is outside `R1 = {h : L < h < 6L/5}` but inside the
(P-sound) quantifier, which ranges over all `S in C_506` with `|S| <= B`.
Every guarded candidate then has `J >= L+1 > h`. In Lemma 5.1(iii):

* the all-good case would give `x(z) = x0+z` in `Z_J` around `Z_h`, hence
  `J | h`; but `J > h >= 1` cannot divide `h`;
* so a bad index exists and the combinatorial case gives
  `sum_z delta_z >= P(P+1)/2 >= L` for `P >= 7L/50` and `L >= 400`
  (`P <= L <= h` keeps the `P` indices distinct).

Hence `delta-bar >= L/h = 1`. This is exactly the argument of Sec. 4.3 and
Sec. 5.6 of the audited note, and it is correct. No separate `h = L`
separation is needed. The same argument covers `|S| = L` when `B > L`.

### 1.3 The deterministic cap

Every returned word is a block word, and every block requires
`J <= Bcap(n,L,u)` and `J <= Kguard(L)` before its purity test, so both caps
hold deterministically. Under the promise `n >= C0 N*(B,L,2^-u)`:

* `B = L`: `Bcap >= L = B` by the `max`;
* `B > L`: `X5(2)` gives `N* >= c_B B^4 u/L`, so
  `nL/(1000u) >= (C0 c_B/1000) B^4 = (40/21) B^4 >= B^4`
  (`C0 c_B = 10^8/52500 = 40000/21`, so the quotient is `40/21`).

Thus `B` belongs to the set defining `Bcap` and `B <= Bcap`. The audited note
displays the corrected `40/21` (the R2 note's `40000/21` dropped the
`/1000`), so the `B*` audit's repair 1 is correctly applied. The binary
search range `[0, n+L+1]` is legitimate because `B^4 <= nL/(1000u) <= n^2`
under the promise, hence `B <= n <= n+L+1`.

### 1.4 `K <= Kguard`

`K = ceil(L sqrt(V^L))`, `V = 3307/3136`. Since
`(1027/1000)^2 = 1054729/10^6 >= 3307/3136` and `(1027/1000)^25 <= 2`
(exact integers), `sqrt(V)^L <= 2^{L/25} <= 2^{ceil(L/25)}` and
`K <= L 2^{ceil(L/25)} + 1 <= Kguard`. The consequence
`J <= Kguard => J <= 4L 2^{L/25+1}` used for `eps_L` and the TV term is
loose but valid.

## 2. The gap lemma (packet item 2)

Setting as in the audited note: `L >= 400`, candidate `g` with
`WinSep(2/5-1/L)`, `J = |g| <= Kguard`; truth `S in C_506` not a rotation of
`g`, `h = |S| >= L`. The band is not used.

### 2.1 Lemma 5.1

**(i)** With `x = x(z)`, the last `L-1` coordinates of `W_x^g` are the first
`L-1` of `W_{x+1}^g`, so comparing `w_{z+1}` to `W_{x+1}^g` costs at most
`delta_z + 1`, and symmetrically. Valid for all `h, J`, including `h = L` and
`J > h`.

**(ii)** If `delta_z, delta_{z+1} < 7L/50`: any other window of `g` is at
distance at least `(2L/5-1)-delta_z > (13/50)L-1 > 7L/50 > delta_z` from
`w_z` once `L > 25/3`, so the nearest window is unique. If
`x(z+1) != x(z)+1`, the two distinct windows `W_{x(z)+1}^g`, `W_{x(z+1)}^g`
would have distance at most `(delta_z+1)+delta_{z+1} < (7/25)L+1 < 2L/5-1`
for `L > 50/3`, contradicting `WinSep`.

**(iii)** The two cases:

* *Bad case.* **Repair:** the audited text says "If some
  `delta_{z0} >= 7L/50`, put `P = max_z delta_z`" and then uses
  `delta_{z0+i} >= P-i`. The inequality follows from (i) only when
  `delta_{z0} = P`; take `z0` to be a maximiser (one exists). Then for
  `0 <= i < P`, `delta_{z0+i} >= P-i`; the indices are distinct modulo `h`
  because `P <= L <= h` (a Hamming distance of length-`L` windows is at most
  `L`, and every class truth has `h >= L`). Hence
  `sum_z delta_z >= P(P+1)/2 >= L` for `L >= 4650/49`, in particular
  `L >= 400`.
* *All-good case.* By (ii), `x(z) = x0+z` in `Z_J` for every `z`; wrapping
  `Z_h` forces `J | h`, and uniqueness gives
  `delta_z = dist(w_z, W_{x0+z})`. Summing coordinatewise,
  `sum_z delta_z = L * #{j : S_j != g_{x0+j}}` (each position lies in exactly
  `L` windows; this count is valid for `h = L` too). The count is at least
  one: zero would make `S` a repetition of `g`, imprimitive when `h > J`
  (excluded by `S in C_506`) and a rotation of `g` when `h = J` (excluded by
  hypothesis); `h < J` is impossible in the all-good case because `J | h`.
  Hence `sum_z delta_z >= L`.

So `delta-bar >= L/h`, with the one-line repair above.

### 2.2 Lemma 5.2

**(a)** The upper bound `e(v_x) <= L/20` is `d_g(Y) <= dist(Y,v_x)`. For the
lower bound, `d_g(Y) >= dist(Y,v_x) - sum_{x' != x}
(dist(Y,v_x)-dist(Y,v_{x'}))_+`, and each summand is at most
`L * P(dist(Y,v_{x'}) <= dist(Y,v_x))`. The audited note uses the Markov-mgf
estimate at `s = 1` (the R2 audit's repair of a Hoeffding step that was
short by a factor 4): with clean letter `a = v_i`, `b = v_i`, `c = v'_{i}`,
the only nonzero type is `a = b != c`, whose factor is
`(19/20)e^{-1} + e/60 + 1/30 <= 2^{-6/5}`. Hence the probability is at most
`2^{-(6/5)dist(v_x,v_{x'})} <= 2^{-(6/5)(2L/5-1)} <= 2^{-L/3}` for
`L >= 90/11` (`(11/75)L >= 6/5`), and summing over the `J` windows gives
`e(v_x) >= L/20 - J L 2^{-L/3}`.

**(b)** With nearest `v`, `E[dist(Y,v)] = L/20 + (14/15)delta`. The mgf
factors at `s = 1` are `1`, `<= 2^{-6/5}`, `<= 2^{29/20}`, `<= 2^{1/25}` for
the four types. With `n_{11}+n_{10}+n_{01} = dist(v,v') >= 2L/5-1` and
`n_{10}+n_{01} <= delta`, the linear programme is maximised at
`n_{10} = delta`, giving
`[-(12/25)L + 6/5 + (53/20)delta] ln 2 <= [-(109/1000)L + 6/5] ln 2` for
`delta <= 7L/50`. Summing over `J <= 4L 2^{L/25+1}` windows gives
`eps_L <= 4L^2 2^{-(69/1000)L+11/5} <= 1/50` at `L >= 400` (endpoint plus
the monotone ratio `((L+1)/L)^2 2^{-31/500} <= 1`, since
`31/500 <= 69/1000`).

**(c)** Triangle inequality against every window of `g` and
`E[dist(Y,w)] = L/20`.

### 2.3 Lemma 5.3 and Theorem 5.4

Lemma 5.3: good indices form maximal cyclic runs on which `x(z)` increments
by one; a run contributes at most `J` to the `L1` deviation, the number of
runs is at most the number of bad indices, and the bad part contributes at
most `2 beta h`. Dividing by `2h` gives `TV <= beta(J/2+1)`. The `beta = 0`
case is uniform by Lemma 5.1(ii) (the audited note cites the right item,
unlike the R2 note).

Theorem 5.4: the decomposition
`avg_z[e(w_z)-e(v_{x(z)})] + (avg_z e(v_{x(z)}) - avg_x e(v_x))` is exact.

* Second term `>= -TV * (max-min) >= -TV * J L 2^{-L/3}`. If `beta > 0`,
  `beta <= delta-bar/(7L/50)` and `TV <= beta J`, so the magnitude is at
  most `(50/7) delta-bar J^2 2^{-L/3} <= delta-bar/1000` (with
  `J <= 4L2^{L/25+1}`; endpoint `L=400` plus monotonicity with exponent
  `19/75`).
* First term: good `z` with `w_z = v_{x(z)}` contribute `0`; the others
  contribute `(14/15)delta_z - eps_L`, and their count is at most
  `sum_good delta_z`, so the `eps_L` cost is at most
  `eps_L * delta-bar_good`; bad `z` contribute at least
  `delta_z - L/10 >= (2/7)delta_z`.
* Total `>= (2/7 - 1/50 - 1/1000) delta-bar = (1853/7000)delta-bar
  >= delta-bar/4`, and Lemma 5.1(iii) gives `delta-bar >= L/h`.

### 2.4 The special rival lengths

| `|S|` | What happens | Verdict |
|---|---|---|
| `= L` | `J >= L+1 > h`; all-good impossible, bad case gives `delta-bar >= 1 = L/h` | covered |
| `= J` | all-good would make `S` a rotation of `g` (excluded), so the letter count is `>= 1` | covered |
| `< J` | all-good impossible (`J | h` fails), so the bad case applies | covered |
| `>> J` | all-good gives `J | h` and `delta-bar = L/h`; a one-letter defect in a repetition of `g` is tight | covered |

No `WinSep` assumption on `S` is used, and the band is never used.

### 2.5 Exact finite instances at `L = 424`

The audit verifier constructs the binary m-sequence of period `h = 511` from
`x^9+x^4+1` and uses it as `g` at `L = 424`. Its shift autocorrelations are
`D_s = 256` exactly, so the sandwich `Hamming(W_x,W_y) >= D_s-(h-L) = 169`
gives `WinSep` (`169 >= 2*424/5-1 = 168.6`). On this `g` it computes
`delta_z = min_x Hamming(w_z^S, W_x^g)` exactly (bit-packed `popcount`) for
four primitive `S` not a rotation of `g`:

* `h = L` (`S` a prefix): `sum delta_z >= L`;
* `h = J` (one flip): `sum delta_z >= L`;
* `h = 2J`, one defect: all `delta_z < 7L/50` and `sum delta_z = L` exactly
  (the tight all-good case);
* `h = 2J`, many defects: `P >= 7L/50` and
  `sum delta_z >= P(P+1)/2 >= L` (the bad case).

These are finite instances only; they exercise the four cases at `L >= 400`
but prove nothing universally. The verifier checks primitivity and that `S`
is not a rotation of `g` (the hypotheses Lemma 5.1(iii) uses), not that `S`
has a singleton spectrum fibre. It also ships the explicit `L = 2`
failure of the analogue (`g = AAC`, `S = AC`: both `delta_z = 0`), which is
consistent with the `L >= 400` restriction and the thresholds `L > 50/3`,
`L >= 4650/49`.

## 3. The branch-coupled test and its work (packet item 3)

### 3.1 The `m'` guard chain

At the completeness scale `n >= 1536(u+1)B^4/L` (i.e.
`n >= 1536 nb B^4/L`), with `X = 192B^4/L >= 192L^3 >= 1`:

* `n_b = floor(n/nb) >= 8X-1 >= 4X`, hence
  `N_A = floor(n_b/2) >= X`;
* `U = floor((N_A L/192)^{1/4}) >= B >= 2`;
* the `min` in `m' = min(floor(n_b/U), n_b-N_A)` is resolved by
  `floor(n_b/U) <= n_b/2 <= ceil(n_b/2) = n_b-N_A`;
* `n_b >= 2N_A` and `U^4 <= N_A L/192` give
  `m' >= n_b/U - 1 >= 2*192^{1/4} N_A^{3/4}L^{-1/4} - 1
  = 2*192^{1/4}X' - 1 >= 7X'-1 >= 5X'` (`192^{1/4} >= 37/10`, `X' >= 1`);
* `n < nb(n_b+1)`, `n_b <= 2N_A+1`, `nb = u+1 <= 4u/3` give
  `n <= 12uN_A`; with `1000 Bcap^4 u <= nL` this gives
  `Bcap^4 <= 3N_A L/250`, hence `Bcap^3/L <= (3/250)^{3/4} X' <= X'/20`;
* therefore `m' >= 100 Bcap^3/L`. In the completeness `Bcap = L` case, the
  needed `1000 Bcap^4 u <= nL` is `1000 L^4 u <= nL`, which holds because
  `nL >= 1536(u+1)B^4 >= 1000u L^4`.

For soundness, the guard `m'L >= 100 Bcap^3` is assumed to pass, and
`|S| <= B <= Bcap` under the promise gives `m' >= 100|S|^3/L`. Then
`tau^2 = 25L/m' <= L^2/(4|S|^3)` and `tau <= 1/40` (from `m' >= 100L^2`).
The step `3tau <= delta-bar/8` is `tau <= delta-bar/24`, which after squaring
is `L^2/(4|S|^3) <= L^2/(576|S|^2)`, i.e. `|S| >= 144` (true since
`|S| >= L >= 400`). This is exactly the audited chain.

### 3.2 `O(nL)` work

All block parameters (`n_b, N_A, U, m_A, m', Bcap, Kguard`, thresholds) are
computed once: `O(log n + L)` word operations. Per block, `Clust` costs
`O(N_A L)`, the two distance passes cost `O(m'JL) <= O(n_b L)` each, the
simulation costs `O(m'L)`, and the cycle check `O(JL)`. Summing over
`nb` blocks gives `O(nL)` because `nb*n_b <= n`. Canonicalisation and
Boyer-Moore majority cost `O(nb J) <= O(nb sqrt(N_A)) <= O(n)`. The one-time
`K` (or `Khat`) costs `O(L^2)` or `O(L)` bits, `O(nL)` under `n >= L`.

The final `WinSep` check is `O(J^2 L)`. Since `J >= L+1` and `J <= Bcap` give
`Bcap > L`, the maximiser term applies: `1000 Bcap^4 u <= nL`. With
`L <= 1000un` (from `n >= L`, `u >= 3`), `Bcap^4 <= nL/(1000u) <= n^2`, so
`Bcap^2 <= n` and `J^2 L <= nL`. This is the R2 audit's corrected exponent
chain, and the audited note applies it.

Degenerate inputs: each failing block costs `O(1)`, and `nb = u+1 <= n+1`
under the guard `u <= n`, so `O(n)` there. The total is worst-case `O(nL)`
for all `n >= 1`.

### 3.3 Precision and simulation coins

The purity test `Dbar <= Ehat + 2tau`, `tau = sqrt(25L/m')`, `m'' = m'`, is
the exact integer test `S_B - S_sim <= 0` or
`(S_B - S_sim)^2 <= 100 L m'`. The `WinSep` threshold is the integer test
`5*dist >= 2L-5`, equivalent to `dist >= 2L/5-1` on integers. Header
comparisons and `Bcap` use saturated arithmetic. No floating point is used.

The bounded-time coin construction is sound: `b` bits per coordinate and
`r` bits for the start, with per-coordinate TV at most `4*2^{-b}` and start
TV at most `J/2^r`, so the per-read TV from `q_{g_b}` is at most
`tau/(100L)`; since `tau >= sqrt(25L/n)`, `b, r = O(log(nL))`, i.e. `O(1)`
words. Hence the simulated mean satisfies `|mu' - E_g| <= tau/100`, and the
Bernstein deviations at `0.98 tau` around `mu'` have exponent
`(0.98)^2*25/3 = 8.003 >= 8`.

**Repair:** the note says the simulated-read variance is "at most `L+2`".
A TV perturbation `eps = tau/(100L)` of a `[0,L]`-valued statistic changes
the second moment by at most `eps L^2` and the mean by at most `eps L`, so
the variance changes by at most `eps L^2 + 2L(eps L) + (eps L)^2
<= L/2000` at `tau <= 1/40`; the correct bound is `L+1+L/2000`, not `L+2`
for all `L`. The Bernstein denominator is `2(L+1+L/2000)+(2/3)L tau
<= 3L` for `L >= 3`, so the exponent `25/3` and every budget are unchanged.
This is a constant-display repair, not a change of conclusion.

### 3.4 The `B*` audit repairs

Mapping the R2 audit's Sec. 6 corrected statements to the R1 note:

1. *Factor `40/21`*: applied in Sec. 4.1.
2. *Lemma 5.2(a) mgf*: applied in Sec. 5.3.
3. *Work accounting* (parameters once, per-block cycle checks, one-time `K`,
   bounded-time coins, `0.98 tau`): applied in Secs. 3.1-3.3.
4. *Integer forms* (`5*dist >= 2L-5`, field lengths before entry loops,
   plurality = max-count, saturation): applied in Sec. 3.4.
5. *Sec. 7.3 exponent chain*: applied in Sec. 3.3 (with the corrected
   `Bcap^4 <= n^2`).
6. *Lemma 6.1 floors* (`m' = floor(n_b/U)`, the restored factor `L` in
   `nL <= 12uN_A L`, the `Bcap = L` case): applied in Sec. 6.1.
7. *Factor 5 not used*: applied in Sec. 7.1 (direct interface-`u` proof).
8. *Bernstein one-sided, third event dropped*: the note's Sec. 2.4 says the
   third completeness event is dropped, but Lemma 6.1 still charges it.
   Keeping it is harmless (the budget `1/48+3/256 <= 1/24` still closes),
   so this is a bookkeeping inconsistency only.

## 4. Definition P (packet item 4)

### 4.1 (P-complete) on `W_R1`

`N_q(B,L,u) = ceil(1536 B^4 (u+1)/L)`. Since the argument is at least one,
`ceil(x) <= 2x`, so
`N_q <= 3072 B^4 (u+1)/L <= 4096 B^4 u/L` because
`3072(u+1) <= 4096u` for `u >= 3` (equality at `u = 3`). On `W_R1`,
`B >= |S| > L`, so `X5(2)` applies:
`N_q <= 4096 B^4 u/L <= (4096/c_B) N* = 215040000 N*`.

At `n >= N_q`, Lemma 6.1 gives per-block success at least `1-1/24`
independently, and the `nb = u+1` block strict majority fails with
probability at most `2^{-(u+1)} <= 2^-u`. On the majority event every
successful block's canonical word is the canonical rotation of `S`, so the
chosen word is a rotation of `S`; the final `WinSep` check passes because
`S in W_R1`. The certificate of the first majority block verifies by
Sec. 3.4 of the audited note. This is (P-complete) with
`c_q = 4096/c_B`.

### 4.2 (P-sound)

At `n >= C0 N*(B,L,2^-u)`, `C0 = 10^8`, for every `S in C_506` with
`|S| <= B`:

* if a guard fails, no output;
* if the block word `g_b` is not `WinSep`, not a simple cycle, or a rotation
  of `S`, then `F_b` is empty;
* otherwise `B <= Bcap` (Sec. 1.3), so `m' >= 100 Bcap^3/L >= 100|S|^3/L`,
  `tau <= 1/40`, `3tau <= delta-bar/8` and Theorem 5.4 give
  `E_S[d_{g_b}] >= E_g + delta-bar/4` with `delta-bar >= L/|S|`. The
  simulation-side Bernstein event fails with probability at most `1/256`,
  and on its complement a purity pass forces a `[0,L]`-bounded B-read
  deviation of at least `delta-bar/8`; Hoeffding gives
  `exp(-2m'(delta-bar/8)^2/L^2) <= exp(-m'/(32|S|^2)) <= exp(-25/8) <= 1/22`.
  Total `1/22+1/256 <= 1/20`.

A strict majority of wrong blocks passing purity therefore has probability
at most `2^-u` by the Chernoff bound `D(1/2||1/20) = (1/2)ln(100/19) >= ln 2`.
This covers every truth length `|S| <= B`, separated or not, in or out of
`W_R1`, including `|S| = L` and `|S| >> |g|`. No claim is made for `|S| > B`,
where `N*` is not the yardstick and the gap is not known to close.

### 4.3 Sample-size checks `X5(2)` and `X5(3)`

For `B > L`, `X5(2)` is used both in the cap (Sec. 1.3) and in
`N_q <= c_q N*` (Sec. 4.1). For `B = L` (outside `W_R1`, inside
(P-sound)), `X5(3)` gives `N* >= 10^{-8}L(u+ln L)`, so
`n >= 10^8 N* >= L(u+ln L) >= max(L,u)` (as `L >= 400`): the guards are
inactive and `Bcap >= L` by the `max`. No `N_q` comparison is needed on the
soundness side. The `B = L` Theta bound is used exactly where it applies.

### 4.4 The verifier constant `192(u+1) <= 256u`

`192(u+1) <= 256u` is `192 <= 64u`, i.e. `u >= 3`, with equality at `u = 3`.
It is correct (and monotone, so checking `u = 3` suffices). It is the
conversion `192B^4(u+1)/L <= 256B^4u/L` used in the R1 coverage note's
Proposition 6.5 for `(P-sound)` completeness at internal exponent `u+1`; the
R1 length note's Theorem 7.1 is proved directly at interface exponent `u`
using `3072(u+1) <= 4096u`, so the constant is context, not a load-bearing
step of Theorem 7.1. The note's verifier block J checks it correctly.

### 4.5 `VERIFY_u`

The certificate fields, the header-first saturated checks, the exact field
lengths, the max-count plurality predicate, the `WinSep` reachability
(`J >= L+1 => Bcap > L`, hence `J^2L <= nL`), and the integer purity test are
all as the R2 audit required. Branch-produced certificates pass every
recomputation on the majority-success event. No soundness is assumed of
`VERIFY_u` itself, matching Definition V.

## 5. What is discharged of `X9'` (packet item 5)

`X9'` asks for a promise-certified branch with home class
`H_9 = {S in C_506 : L < |S| < 6L/5}` for all `L >= 2`, `N_9 <= c_9 N*`,
(P-complete) on all of `H_9`, (P-sound) and `O(nL)` work.

Discharged by Theorem 7.1: a promise-certified branch with the smaller home
class `W_R1 = {L >= 400, L < h < 6L/5, WinSep}`, `C0 = 10^8`,
`N_q = ceil(1536B^4(u+1)/L)`, `c_q = 215040000`, including a proved
(P-sound) clause for this branch.

Not discharged, exactly as the audited note states:

1. (P-complete) on `R1 \ W_R1`: non-`WinSep` truths at `L >= 400`, and all
   truths with `L < 400`. The final `WinSep` check rejects every non-`WinSep`
   word, so `B_R1*` cannot cover them.
2. Full `X9'`, and therefore the full-home-class hypothesis of
   Theorem 3.1'' for `NEARFULL`.
3. The uncoupled composite statement `(COMP)` for arbitrary presented simple
   `g <= B`: the Sec. 3 test is branch-coupled (it consumes the winning
   block's A assignments, B indices and simulated reads).
4. Exact `(O3)`: bypassed, not constructed; no lower bound claimed.
5. `(LEN_R1)` for the original `Clust` decoder: still open and not needed by
   `B_R1*`, because the cap is deterministic and the purity certificate
   handles `B < |g| <= Bcap`.

No milestone is claimed, and the audited note makes none.

## 6. Corrected statements (summary)

1. **Lemma 5.1(iii), bad case.** Choose `z0` with `delta_{z0} = P = max_z
   delta_z` before using `delta_{z0+i} >= P-i`. The audited wording "some
   `delta_{z0} >= 7L/50`" is not enough by itself. The conclusion
   `delta-bar >= L/h` stands.
2. **Simulated-read variance.** Replace "at most `L+2`" by "at most
   `L+1+L/2000`" (or any bound `<= 3L/2`); `2Var + (2/3)L tau <= 3L` and the
   exponent `25/3` are unchanged.
3. **Repair-8 bookkeeping.** Either drop the third completeness event
   `Ehat > L/20 + tau` as Sec. 2.4 says, or record that it is retained
   (harmless). The budget `1/48+3/256 <= 1/24` closes either way.
4. **Scope of Lemma 5.3/Theorem 5.4.** The TV step uses `J >= 2`; this is
   automatic in the branch (`J >= L+1`) and can be added to the lemma
   hypotheses for standalone use (at `J = 1` the frequency is uniform and
   the TV term is zero anyway).

None of these changes `C0 = 10^8`, `N_q = ceil(1536B^4(u+1)/L)`,
`c_q = 215040000`, the gap constant `1/4`, or any verdict of the audited
note's table.

## 7. Finite verifier

`python3 docs/research/verify_506_r1_length_composite_audit.py` (60910
checks, ends `r1-length-composite-audit checks passed`) checks independently,
with exact `Fraction`/integer arithmetic and series brackets for `ln 2` and
`e`:

* **A:** `e in [27/10,28/10]`, `ln 2 in [0.693,0.7]`, `c_B` reduced to
  `ln2 >= 45472/65625`; R1 integer ranges and guards at `L = 400, 401`
  (`L+1 < 6L/5`, `ceil(6L/5)-1 >= L+1`, `J = L+1 > h = L`, `(L+1) ∤ L`).
* **B:** `C0*c_B/1000 = 40/21 >= 1`, `c_q = 215040000`,
  `3072(u+1) <= 4096u`, `192(u+1) <= 256u`, `(u+1) <= 4u/3`,
  `1536(u+1) >= 1000u`, the ceil absorber.
* **C:** `sqrt(V) <= 1027/1000`, `(1027/1000)^25 <= 2`, and
  `Kguard <= 4L2^{L/25+1}` at `L = 400`.
* **D:** gap thresholds (`4650/49 <= 400`, `P(P+1)/2 >= L`,
  `25/3 < 400`, `50/3 < 400`, `13L/50-1 > 7L/50`, `7L/25+1 < 2L/5-1`),
  `1853/7000 >= 1/4`, `144 <= 400`, the `eps_L` and TV endpoints and
  monotone ratios, and the `e(v_x)` range `<= 1/100`.
* **E:** the mgf factors (`type-11 <= 2^{-6/5}`, `type-10 <= 2^{29/20}`,
  `type-01 <= 2^{1/25}`), the Hoeffding-insufficiency `81/1250 < 693/3000`,
  the mgf repair `(11/75)400 >= 6/5`, and the replacement worst case.
* **F:** the `m'` chain (`8X-1 >= 4X`, `192^{1/4} >= 37/10`,
  `7X'-1 >= 5X'`, `(3/250)^{3/4} <= 1/20`, `n <= 12uN_A`, `tau <= 1/40`).
* **G:** `e^8 >= 512`, `e^{25/8} >= 22`, `(0.98)^2 25/3 >= 8`,
  `1/22+1/256 <= 1/20`, `1/48+3/256 <= 1/24`, the two Chernoff conditions,
  and the Bernstein denominator `<= 3L` at `L = 400`.
* **H:** the `WinSep` integer-form equivalence on a grid, `L <= 1000un`,
  `Bcap^4 <= nL/(1000u) <= n^2`, and `m'J <= n_b`.
* **I:** the exact m-sequence instances at `L = 424` described in Sec. 2.5
  (`D_s = 256`, `WinSep` by sandwich, and the four rival-length cases).
* **J:** the R1 nonemptiness arithmetic (`49L^2/(800h) > 49L/960`,
  `2 ln 400 < 49*400/960`).

The audited verifier was re-run unchanged at `f2ddaae`:
`r1-length-composite checks passed (11334 checks)`. That is a consistency
check only; it does not audit any universal proof step. The finite checks of
this audit are evidence for the instances and constant inequalities they
name; the universal statements are the arguments in Secs. 1-5.

## Ledger

* **Question.** Independent audit of the R1 length-and-composite note at
  `f2ddaae`: (1) the guard change `J >= L+1` and the upper guards
  `J <= Bcap`, `J <= Kguard`, including the `h = L` boundary; (2) the gap
  lemma for every class truth `|S| <= B`, especially `|S| = L, J`, `< J`,
  `>> J`; (3) the `m'` guard chain, `O(nL)` work, exact precision,
  bounded-time simulation coins, and the `B*` audit repairs; (4) Definition P
  on `W_R1` with `N_q = ceil(1536B^4(u+1)/L)`, `c_q = 215040000`,
  `C0 = 10^8`, the `X5(2)`/`X5(3)` sample-size checks and the constant
  `192(u+1) <= 256u`; (5) what is discharged of `X9'`.
* **Result.** The port stands: all five packet items are PASS, with three
  display-level repairs (the bad-case maximiser choice in Lemma 5.1(iii), the
  simulated variance `L+1+L/2000`, and the repair-8 bookkeeping). The guard
  change is forced; the `h = L` boundary is covered by the bad case of
  Lemma 5.1(iii); the gap lemma covers every rival length; the `m'` chain and
  the `O(nL)` accounting re-derive; `B_R1*` is promise-certified on `W_R1`
  with the stated constants. No FAIL. Full `X9'`, uncoupled `(COMP)`,
  `(O3)` and `(LEN_R1)` remain open.
* **Epistemic class.** Independent analytical audit with exact finite
  computations; imported audited facts (`Clust` at its repaired scope,
  `X5(2)`, `X5(3)`, Definition P/V) used at their stated scopes. No new
  estimator, no lower bound, no Lean, no milestone.
* **Assumptions.** The #506 benchmark and scope lock; exactly `eps = 1/20`;
  Definition P/V of composition3 (audited); middle-band3 `Clust`
  Theorem 3.7 at `t0 = 3` with the audit repairs; the R1 `Clust` adaptation
  at its audited scope; `X5(2)` with `c_B = 1/52500` and `X5(3)`; standard
  Hoeffding, Bernstein, Efron-Stein and Chernoff inequalities as stated;
  bounded-bias simulation coins (or an exact uniform-word primitive).
* **Evidence.** `r1-length-composite-506.md` and
  `verify_506_r1_length_composite.py` at `f2ddaae` (verifier re-run: 11334
  checks pass); the context notes and audits listed in the header at
  `e5df7d2`; `verify_506_r1_length_composite_audit.py` (60910 exact checks);
  the re-derivations in Secs. 1-5.
* **Failed approaches.** Carrying the `B*` lower guard `ceil(6L/5)` into R1
  (would exclude every home truth). Reading Lemma 5.1(iii)'s bad case from
  an arbitrary `delta_{z0}` rather than a maximiser (wording gap, repaired).
  Claiming the simulated variance is exactly `L+2` for all `L` (it is
  `L+1+L/2000`; the Bernstein conclusion is unaffected). Quoting the
  internal `Clust` lemmas at exponent `u+1` and paying with `X2'(c)`
  (unnecessary: the theorem is proved directly at interface `u`). Treating
  `h`-correctness as (P-complete) without a fixed `VERIFY_u` (the note does
  not). Claiming full `X9'` from `W_R1` (the note does not).
* **Recommended next packet.** (i) A (P-complete) branch on `R1 \ W_R1`
  (non-`WinSep` truths) at `L >= 400`, or a covering theorem emptying the
  residual. (ii) The `L < 400` scope of `X9'` (a separate decoder or an
  explicit obstruction). (iii) The uncoupled `(COMP)` from `(Y,g,u)` alone,
  or `(O3)` restricted to branch-produced simple candidates with precision.
* **Branch and commit.** `research/506-s49-r1laudit-20261211`; this note and
  `verify_506_r1_length_composite_audit.py` are committed on that branch
  (signed commits). The audited branch
  `research/506-s49-r1len-20261211` at `f2ddaae` was not edited.
