# Independent audit of the fixed-`L` `R4` branch `F*` (`short-read-long-genome-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r4audit-20261211`, based on `origin/optimal-noisy` at
`5d05a00`. The auditor wrote neither the audited note nor its verifier. The
audited objects are `docs/research/short-read-long-genome-506.md` and
`docs/research/verify_506_short_read_long_genome.py`, fetched from
`origin/research/506-s49-r4short-20261211` at `092fed9` (the audited branch is
based on `origin/optimal-noisy` at `0e88b676`); the audited branch was not
edited. This audit settles no milestone, supplies no estimator, proves no
general lower bound, and makes no Lean claim.

Context was read on `origin/optimal-noisy` at `5d05a00`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (the
controlling plan and scope lock),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X1'`-`X5'`, `X4`, `X6'`),
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md) (the
coordinate certificate and its repairs),
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) (`#550`),
[dense-certified-prefix-506.md](dense-certified-prefix-506.md) (`#551`),
[projected-dense-prefix-506.md](projected-dense-prefix-506.md) (`#553`),
[dense-split-certificate-506.md](dense-split-certificate-506.md) (the moment
identity), [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(`X5(2)`), [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`), and
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with
their audits [nstar5-audit-506.md](nstar5-audit-506.md),
[nstar6-audit-506.md](nstar6-audit-506.md),
[nstar7-audit-506.md](nstar7-audit-506.md). Where a note and its audit
disagree, the audit's corrected statement is used.

Companion finite verifier:
[`verify_506_short_read_long_genome_audit.py`](verify_506_short_read_long_genome_audit.py)
(standard library only; exact integers and `Fraction`s; a rigorous rational
bracket for `ln 2`; it imports neither the audited verifier nor any shipped
verifier; 33956 checks, about 2 seconds).

## 0. Verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, **FAIL** (as
stated), or **NOT MET** (the claim is true but weaker than the target). "PASS
with stated repairs" means the mathematical conclusion survives after the
repair written here; the audited text does not contain that repair.

| # | Packet item / claim of the audited note | Verdict |
|---|---|---|
| 1 | Imports at their audited, corrected statements with hypotheses met | **PASS with repairs** (only 1g needs one) |
| 1a | Dense training chain (`#550`/`#551`) used at its audited scope | **PASS** |
| 1b | `nstar` separations `5`/`6`/`7` used at their audited statements | **PASS with presentation repairs** (shorter-word-first statements; exact numeric comparison) |
| 1c | `X4` regime partition | **PASS** |
| 1d | `X5(2)` adjacent-length lower bound | **PASS** (hypothesis `B > L` met where used) |
| 1e | `X5(3)` full-read lower bound | **PASS** (only the `B = L` case) |
| 1f | Definition P / Definition V | **PASS** |
| 1g | Short-read coordinate certificate | **PASS as a per-pair statement**; **FAIL as applied**: the verifier reads the training block, so the `n` iid-reads hypothesis is not met conditional on the candidate list (§4.2) |
| 2 | At most `5K` candidates, all within `2K` of `h`, with probability `1-2^{-u-7}` and read budget `C0 N*`, for every `R4` truth at every fixed `L` | **PASS** |
| 3 | Union bound over the candidates with the certificate, giving `(P-complete)` on `R4` and `(P-sound)` for every truth at `n >= C0(L) N*`, `C0` independent of `B, delta, h` | **PASS with the stated independence repair** (verify on the holdout block; `C0` doubles). `C0(L)` and `kappa(L)` recomputed, all terms finite, no hidden `B, h, delta` dependence |
| 4 | `O(nL)` worst-case word-RAM with the stated constants | **PASS at each fixed `L`**; the hidden constant depends on `L` (it is `2^{O(K4(L))}`-scale), so this is not a uniform-in-`L` `O(nL)` |
| 5 | That this closes `X6'` (`R4`) at each fixed `L`; what remains for the `#506` target | **PASS with repair for the fixed-`L` instance of `X6'`**; **NOT MET** for the benchmark target: `C0(L)` is unbounded in `L` (§4.4), while the target asks one `C` uniform in `B, L, delta` |
| 6 | The verifier: it runs, its checks are meaningful, exact arithmetic where claimed | **PASS with qualifications** (it runs and is exact; the claimed window-law injectivity check is vacuous as implemented, §7) |
| 7 | Merge safety into the current `origin/optimal-noisy`; zero `Merge pull request` commits | **PASS** |

Headline: **the fixed-`L` skeleton of the audited note is correct.** The
dense-chain import, the `5K`/`2K` candidate bound, the per-pair separation
assembly, the three `kappa` cases, the explicit `C0(L)` and the work bound all
re-derive at fixed `L`. There is one real proof gap: the coordinate verifier
is run on all `n` reads, but the candidate list is selected from the first
`n1 = floor(n/2)` reads, so the per-pair acceptance bounds are applied to a
list that is not independent of the verified reads. The repair is to verify on
the `n2 = n - n1 >= n/2` holdout reads and double `C0`; everything then goes
through. Independently of that gap, `C0(L)` is unbounded in `L`, so the note
proves a fixed-`L` version of `X6'`, not the `#506` target.

## 1. Setting

The benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
is used unchanged: exactly `eps = 1/20` symmetric substitution, primitive
circular DNA truths of unknown length `h >= L >= 2` with a singleton
own-length `L`-spectrum fibre, `n` iid oriented uniform-start reads of common
length `L`, the estimator gets neither `h` nor `B`, and `N*(B,L,delta)` is the
minimax requirement with a comparator that knows `B`. The target is
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, with
worst-case word-RAM `O(nL)`.

The audited note fixes `L`, defines `F*` (a training chain plus a coordinate
certificate), and claims `X6'` on `R4` at that `L` with `C0 = C0(L)`. The
definitions used below are:

```
V = 3307/3136,  D = 4^L,  K = ceil(L sqrt(V^L)),
K4 = max(64 K, ceil((D K L)^(1/4))),
R4 = {h : h >= K4},  c_L = 2 lambda^2 (28/31)^(2L),  lambda = 14/15,
c_B = 1/52500,  C_U = 2^13,
kappa(L) = c_L * min( c_B/(4L), c_B L^3/(64 K^4), 10^-8/(L (L+2K)^2) ),
C0(L) = max( 573440000, 36, 16384, 23334,
             ceil(2^13 3 K4 60^L/(c_B L^3)),
             ceil(2^13 3 K4 60^L/(10^-8 L)),
             ceil(2^27 3 K4 D/kappa),
             ceil((52 D/(3 kappa))(K+3/2)) ).
```

`R4` is exactly `{h >= 64K} cap {h^4 >= D K L}` by the definition of `K4`.

## 2. Imports (packet item 1)

### 2.1 Dense training chain (`#550`, `#551`)

The note uses only the *training* part of
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 2-3 and
[dense-certified-prefix-506.md](dense-certified-prefix-506.md) Sec. 2-3: the
event `E = {|z_w - c(w)/h| < u0 for all w}`, `u0 = K/U^2`, its Bernstein
probability, the exact support `A`, the count-one minimizer `z_min`, the
eligibility conditions, the proximity `|H-h| <= 2K`, the `M <= 4K+1` count and
the lap-closure membership in `C_506`. The sources prove their overall
theorems under the dense guard, but the chain derivations themselves use only
`h <= U`, `U >= 64K` and `E`; the dense condition `h >= 64K`, `h^4 >= DKL` is
used there to pay `D <= n/4`, `U >= 64K` and the work, not the chain. The audited note re-parameterizes the ceiling with
`C_U = 2^13` and re-proves the Bernstein guard `n1 u0^2 >= 3 V^L a`,
`a = u+2L+8`: from `nL >= C_U U^4 u` and `n1 >= n/4`,
`n1 u0^2 >= 2^11 u K^2/L >= 2^11 u L V^L >= 3 V^L a` for `L >= 2`, `u >= 3`.
The variance bound `Var(z_w) <= V^L/n1` is the audited moment identity of
[dense-split-certificate-506.md](dense-split-certificate-506.md), and
`u0 <= 1/64` from `U >= 64K` makes the Bernstein denominator at most
`3V^L`, so the failure probability is `2D exp(-a) = 2^{-u-7}`. This
re-derives. **PASS.**

### 2.2 `nstar` separations

The note's Lemma 5.1 assembles:

* same length: [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
  Theorem gives `KL >= (1/2)(4 lambda^2)^m/h^2` for every `m >= 1`
  (`m` is the least non-vanishing marginal order); with `m >= 1` this is
  `>= 2 lambda^2/h^2 >= c_L/(h^2 h_g^2)`. The note writes `m >= 1`; the
  source's headline uses `m >= 2` for `k* >= 3`, but its theorem is stated
  for all `m >= 1`, so the use is correct.
* different length, `k* = 1`:
  [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
  Proposition 4.1, audited PASS, gives `KL >= lambda^2 ||Delta||_1^2/(2h^2h_g^2)
  >= 2 lambda^2/(h^2h_g^2)`.
* different length, `k* >= 2`:
  [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md)
  Theorem 1, audited PASS, gives
  `KL >= 8 lambda^4 (28/31)^{2k*-4} g_0^2/(h^2 h_g^2)`; with `k* <= L` and
  `g_0 >= 1` this is `>= 8 lambda^4 (28/31)^{2L-4}/(h^2h_g^2) >=
  c_L/(h^2h_g^2)` because `4 lambda^2 (31/28)^4 = 923521/176400 > 1`.

Two presentation repairs, both already recorded in the short-read audit:
nstar5 Proposition 4.1 and nstar7 Theorem 1 are stated with the shorter word
first (`h < h'`), while the final bounds are symmetric in `h, h'`; the
Pinsker step bounds `KL` in either order by the same symmetric `l1` quantity,
so the target's use with `h_g` on either side is valid. The audited note's
numeric line is replaced by the exact `923521/176400 > 1`. **PASS with these
presentation repairs.**

### 2.3 `X4`, `X5(2)`, `X5(3)`

* `X4`: [composition3-promise-506.md](composition3-promise-506.md) §4,
  PROVED and audited. The five sets partition `{h >= L}`, `K >= 6L/5 > L`
  and `K4 >= 64K > K`. **PASS.**
* `X5(2)`: `N*(B,L,delta) >= c_B B^4 t/L` for `B > L`,
  [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7
  (independently audited; `c_B = 1/52500` is a rounded form of
  `ln2/(684 v5)`, `v5 = 45472/855`; my verifier checks
  `1/52500 <= ln2/(684 v5)` with the exact rational bracket `ln2 > 0.693147`).
  It is used only where `B > L`: on `R4` (`h >= K4 > L`) and in the explicit
  case `B > L` of Theorem 6.3. **PASS.**
* `X5(3)`: `N*(L,L,delta) >= 10^-8 L(t+ln L)`,
  [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0, audited
  PASS. It is used only in the `B = L` case, where `h = L`. **PASS.**

### 2.4 Definition P / Definition V

The note restates [composition3-promise-506.md](composition3-promise-506.md)
§3.2, audited in [composition3-audit-506.md](composition3-audit-506.md): a
branch `(H_q, N_q, out_q)` with `out_q` in `O(nL)` work using a fixed
deterministic `VERIFY_u`, `(P-complete)` with `N_q <= c_q N*`, and
`(P-sound)` for every truth `|S| <= B` at `n >= C_0 N*`. The restatement is
faithful, including that no soundness is assumed of the verifier itself.
**PASS** at the fixed-`L` reading of the `O(nL)` work (see §5).

### 2.5 Short-read coordinate certificate

The per-pair statement (the note's Lemma 5.2) re-derives correctly: for
`g` a rotation of `S`, Bernstein gives rejection `<= 2^{-u-1}`; for `g` not a
rotation, Pinsker/Bernstein on the maximizing coordinate gives
`Pr[accept] <= 2 exp(-min(3A^2/26, 3 n K_0/(52D)))`, with the audited `3/52`
in place of the source's `3/56`. The case split (`s^2 <= X`, `s^2 > X`,
`X < 2(As+A^2)`) is correct. The hypothesis that is not met is the
independence of the verified reads from the candidate list; this is the
subject of §4.2.

## 3. The candidate chain (packet item 2)

Re-derived. Under the guards of `F*` and `U >= h`, `U >= 64K`, on `E`:

1. `A` is the true support: for `c(w) >= 1`, `z_w >= 1/h - u0 >= 1/U - u0 >
   2u0` since `1/U > 3u0`; for `c(w) = 0`, `z_w < u0 < 2u0`.
2. `z_min` is at a count-one window and `|z_min - 1/h| < u0`
   (the kernel-checked count-one theorem of `#550`; the true masses are
   multiples of `1/h`).
3. `h` is eligible: `|h z_w - c(w)| < h u0 <= K/U <= 1/64 < 1/2`, so
   `c_h = c`; total and balance are those of the true spectrum; and
   `|h z_min - 1| < h u0 <= K/U`.
4. For every eligible `H`:
   `|H/h - 1| <= H |z_min - 1/h| + |H z_min - 1| <= H u0 + K/U <= 2K/U`;
   with `h <= U`, `|H - h| <= 2K`. All eligible `H` lie in an interval of
   `4K+1` integers, so `M <= 4K+1 <= 5K`.
5. The lap closure of `#551` applies: any two eligible spectra differ by a
   nonnegative circulation on true heavy edges; the heavy outgoing edge is
   unique; the circulation is a disjoint union of simple heavy cycles with
   constant flow. Hence every eligible spectrum has a count-one word, a
   unique cyclic Euler ordering (singleton own-length fibre) and is primitive.

Two minor missing lines: the arguments "`U >= B`" and "`U >= K4` by
maximality" also need `B, K4 <= n+L+1`, which holds because
`n >= C0 N* >= C0 c_B B^4 u/L` gives `B^4 <= nL` (so `B <= (nL)^{1/4} <=
n+L+1`), and `K4^4 <= nL` by the same chain. The dense truth restriction is
not used. **PASS.**

The read budget is `n >= C0 N*`; with the guards this gives `U >= h` and
`U >= 64K` on `R4` (Lemma 6.1). The probability of `E` is
`>= 1 - 2^{-u-7}`. This holds for every `R4` truth and every fixed `L >= 2`.

## 4. The union bound, `C0` and `kappa` (packet item 3)

### 4.1 The per-pair bounds

For a wrong candidate `g` in the list, the note bounds
`K_0 = KL(q_S||q_g)` from below and applies Lemma 5.2(2). The three cases of
Theorem 6.3 match the three terms of `kappa`:

| case | lower bound for `K_0` | resulting `n K_0` |
|---|---|---|
| `B > L`, `h >= 2K` | `c_L/(4h^4)` (`h_g <= 2h`) | `>= C0 c_B c_L u/(4L) >= C0 kappa u` |
| `B > L`, `h < 2K` | `c_L/(64K^4)` (`h_g < 4K`) | `>= C0 c_B c_L L^3 u/(64K^4) >= C0 kappa u` |
| `B = L` | `c_L/(L^2(L+2K)^2)` | `>= C0 10^-8 c_L u/(L(L+2K)^2) >= C0 kappa u` |

The `(P-complete)` case on `R4` uses the first line with `B >= h`, again
`n K_0 >= C0 c_B c_L u/(4L) >= C0 kappa u`. Then
`2 exp(-min(3A^2/26, 3 C0 kappa u/(52D))) <= 2^{-u-3}/M`:
the `52/3` entry gives `C0 kappa 3/(52D) >= K+3/2`, the `2^27` entry gives
`n K_0 >= 2^14 A^2 D`, and the verifier checks `3A^2/26 >= (K+3/2)u ln 2`
and `(K+3/2)u ln 2 >= (u+4) ln 2 + ln M` at `u = 3` (`M <= 5K`).

### 4.2 The independence gap and its repair

The candidate list is a function of the first `n1 = floor(n/2)` reads: it is
the set of eligible `H`, which depends on `z`, which depends on the training
histogram. The event `E` is also a training event. Theorems 6.2 and 6.3 argue
"on `E`, for a wrong candidate `g` ... Lemma 5.2(2)" -- but Lemma 5.2 is a
statement about `n` iid reads from `q_S`, and conditional on `E` (and on the
list) the reads are not iid: the first `n1` of them are conditioned.

This is not a cosmetic point. Given training, the verifier's histogram is
`N = N_train + N_hold` with `N_train` fixed. On `E`, writing `p_hat = N_train/n1`
and `q_g = K^{tensor L}(c_H/H)`, one has
`|p_hat - q_g|_inf <= |z - c_H/H|_inf <= 1/(2H) + u0` because `K^{tensor L}`
is stochastic. Hence
`|N_train - n1 q_g|_inf <= n1(1/(2L) + u0)`, while the verifier threshold is
`A sqrt(n q_g) + A^2`. In the completeness regime `n` is a large multiple of
`K4^4`, so `n1/L` dwarfs `A sqrt(n)`: the training shift is not controlled by
the threshold, and the conditional acceptance probability of a wrong `g` is
not bounded by Lemma 5.2(2).

**Repair (complete at the same statistical scale).** Run `VERIFY_u` on the
`n2 = n - n1 = ceil(n/2) >= n/2` holdout reads only. The verifier remains
fixed, deterministic and `O(nL)`. Given training (hence the list), the
holdout reads are iid from `q_S`, so Lemma 5.2 applies with `n2` in place of
`n`. Completeness is unchanged (`A^2/2 >= (u+1)ln2 + ln(2D)` does not involve
`n`). For soundness and for the wrong candidates of `(P-complete)`,
`n2 K_0 >= (n/2) K_0`; taking `C0' = 2 C0(L)` restores every displayed
inequality, since all of them are monotone in `C0`. The final error is again
`2^{-u-7} + 2^{-u-1} + 2^{-u-3} <= 2^{-u}`. The constants remain independent
of `B, h, delta` and depend only on `L`.

With this repair, the union bound gives `(P-complete)` on `R4` and
`(P-sound)` for every truth at `n >= 2 C0(L) N*`. **PASS with this stated
repair.** Without it, the proofs of Theorems 6.2 and 6.3 are invalid as
written (the statements may still be true).

### 4.3 `C0(L)` and `kappa(L)` recomputed

My verifier recomputes `K`, `K4`, `D`, `c_L`, `kappa` and `C0` from the
definitions with independent exact integer arithmetic, checks that `C0` is
the maximum of its eight terms, and checks every inequality the proof uses,
for `L = 2..399`:

* guards: `C0 c_B >= 4 C_U/3`, `C0 c_B K u >= 4` at `u = 3`;
* `s >= A` in both `B` cases: `C0 c_B L^3 >= C_U 3 K4 60^L` and
  `C0 10^-8 L >= C_U 3 K4 60^L`;
* `n K_0 >= 2^14 A^2 D`: `C0 kappa >= 2^27 3 K4 D`;
* union-bound exponent: `C0 kappa 3 >= 52 D (K+3/2)`;
* verifier completeness `A^2/2 >= (u+1)ln2 + ln(2D)` and
  `3A^2/26 >= (K+3/2)u ln2`.

All pass. Both `c_L` and `kappa` are strictly decreasing on `L < 400`, with
minima `c_L(399) ~ 9.259e-36` and `kappa(399) ~ 2.747e-63`; the `kappa`
minimum is attained by the third term for `L <= 305` and the second for
`L >= 306` (the first term is never the minimum on this range, but the first
case uses `kappa <= c_L c_B/(4L)` nonetheless). `K4(2) = 192` and `C0(2) =
13654425106278272488504`. `C0(399)` has 2598 bits; the maximum of `C0` on
`L < 400` is at `L = 399`. Every term is finite, `kappa > 0`, and `C0` is a
function of `L` alone: no `B`, `h` or `delta` enters its definition, and the
proof uses `u >= 3` only. The entries `36` and `16384` are not tied to any step
of `F*`'s proof (they only make `C0` larger); this is harmless.

For `L >= 400` the same construction is positive and finite; the finite
verifier checks the arithmetic only for `L < 400`, and the analytic exponent
checks hold for all `L` because `K4 >= 64K >= 64L` dominates the `L`- and
`u`-terms. The note's all-`L` reading is therefore plausible, but only
`L < 400` is machine-checked.

### 4.4 `C0(L)` is unbounded

This does not need the finite computation. From the displayed terms,
`C0(L) >= 2^27 3 K4 D/kappa`. With `K4 >= 64K >= 64L`, `D = 4^L` and
`kappa <= c_L c_B/(4L) = 2 lambda^2 (28/31)^{2L} c_B/(4L)`,

```
C0(L) >= (2^27 3 64 4 / (2 lambda^2 c_B)) L^2 (4 (31/28)^2)^L,
```

and `4 (31/28)^2 = 961/196 > 1`. Hence `C0(L) -> infinity`. The verifier
confirms the growth of the lower-bound term on the grid
`L = 10, 25, 50, 100, 200, 300, 399` (bit sizes 101, 146, 220, 367, 660, 949,
1242).

## 5. Work (packet item 4)

Re-derived at fixed `L`. The training histogram is `O(nL)`; the inverse
tensor is `O(n1 L + L D)`; the event sweep over `H <= U` is `O(U + D)` by the
audited incremental sweep of
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 3
(at most `3U` increment events since `sum_A z_w <= 2`; eligibility is `O(1)`
per `H` after its events). At most `5K` lengths are eligible; each is rounded
at the endpoints in `O(D)`, spelled in `O(U)`, and verified in `O(nL)` for
`VERIFY_u`. The verifier's `q_g` costs `O(nL + D^2 L + |g| L) = O(nL)` at
fixed `L` (`D^2 L` is constant, `|g| <= n+L+1`), and all comparisons are exact
integer comparisons on `O(log n + L)`-bit numbers, i.e. `O(1)` words at fixed
`L`.

Thus the total is `O(nL)` with a constant depending on `L` through `K`, `D`,
`5K` and the verifier's `D^2 L`; it is `2^{O(K4(L))}`-scale. It is
independent of `B`, `delta` and `h`. **PASS at each fixed `L`.** It is not a
single `O(nL)` algorithm uniform in `L`: the constant is not bounded as
`L -> infinity`.

## 6. `X6'` and what remains (packet item 5)

At each fixed `L`, with the repair of §4.2, `F*` is promise-certified with
`H_q = R4`, `c_q = C_0 = 2 C0(L)` and `N_q = 2 C0(L) N*`. This is the
fixed-`L` instance of `X6'` in the sense that the constants are allowed to
depend on `L`.

It does **not** meet the `#506` target. The target asks for one length-blind
algorithm with `N_A <= C_epsilon N*` uniformly in `B, L, delta` and
`O(nL)` worst-case work for that single algorithm. Here `C0(L)` is unbounded
in `L` (§4.4) and the work constant grows with `L` (§5). The note says this
itself ("No uniformity in `L`", "No milestone completion"), and the
controlling plan's scope lock explicitly excludes fixed-`L` extensions, so
this is an out-of-scope intermediate rather than milestone-2 progress.

What remains: one `L`-uniform constant for `X6'` (or a lower bound against
it), the `L`-uniform versions of `X7'`-`X10'`, and the `L`-uniform `O(nL)`
work bound. `X6'`'s `(P-sound)` is listed OPEN in
[composition3-promise-506.md](composition3-promise-506.md) §6.4; `F*`
supplies it only at fixed `L`. The "REFUTED for large `L`" line there is
under the old Definition 3.1 (no verifier), not under Definition P, and is
not a lower bound against `F*`. `F*` claims no lower bound.

At a fixed `L`, the audited short-read branch covers `R0`-`R3` and `F*`
covers `R4`. This does not immediately compose: the two branches use
different verifiers, while the selector `X3'` of
[composition3-promise-506.md](composition3-promise-506.md) assumes one fixed
`VERIFY_u`. A shared-verifier composition would have to be set up and proved
separately (the audited note does neither), and even then it would not be the
uniform target.

## 7. The verifier (packet item 6)

I ran `python3 verify_506_short_read_long_genome.py` read-only: it prints
`short-read-long-genome checks passed` in about 15.6 s. It uses only the
standard library, exact integers and `Fraction`s, with no floating point,
randomness or Monte Carlo; that part of the claim is accurate.

Blocks A-C are meaningful and load-bearing: `K` and `K4` are recomputed by
exact integer square/fourth-root comparisons, the ordering and `K4^4 >= D K L`
are checked for `L = 2..399`, `c_L >= 2^-130` and `kappa > 0` are checked, and
every defining inequality of `C0(L)` is checked at `u = 3`, including the
`2^27` completeness entry, the `52/3` union-bound entry, verifier
completeness and the `3A^2/26` exponent. The printed maximum `C0` is at
`L = 399`, consistent with the note.

Blocks D and D' are meaningful finite illustrations (grouping by spectrum at
`L = 2, 3`, lap changes with direct Euler enumeration, the guarded versus
unguarded rounded chain) but weaker than the docstring says:

* the claimed check that "the window law is injective on them" is **vacuous
  as implemented**: the dictionary `seen` is filled but never used, and
  `len(classes) == len(set(classes))` is a tautology for a set;
* the assertion that groups are unions of rotation classes is
  near-tautological, since `canon` is used as the group element;
* "singleton groups are exactly the `C_506` rotation classes" is only
  partially exercised: the truths are *defined* as primitive words with a
  singleton group, so no non-primitive singleton group is tested.

My own verifier supplies the missing small-case check independently: it
computes the exact integer window law `q` and verifies injectivity on
primitive singleton classes at `L = 2, h <= 7` and `L = 3, h <= 6`, checks
the count-one property, the lap closure with direct Euler enumeration, and
the rounded chain. Within that scope the audited verifier's checks pass and
test what they name. **PASS with these qualifications**; as the note says, it
proves no analytical statement.

## 8. Merge safety (packet item 7)

The audited branch has merge-base `0e88b676` with `origin/optimal-noisy`
(an ancestor of the current tip `5d05a00`) and adds exactly two files,
`docs/research/short-read-long-genome-506.md` and
`docs/research/verify_506_short_read_long_genome.py`. Neither path exists at
the current tip. `git merge-tree --write-tree origin/optimal-noisy
origin/research/506-s49-r4short-20261211` exits 0 with a clean tree, and
`git log origin/optimal-noisy..origin/research/506-s49-r4short-20261211 |
grep -c 'Merge pull request'` is `0`. The branch commits carry good
signatures (trust unknown). **PASS.**

## 9. Corrections to the audited note (summary)

1. **Independence.** The verifier must run on the holdout block (or the proof
   must control the training shift); with `C0` doubled the result goes
   through. This is the only gap that touches the conclusion's proof.
2. **Uniformity.** `C0(L) -> infinity`; the result is fixed-`L` only, and
   fixed-`L` extensions are excluded by the scope lock. The target's `C`
   may not depend on `L`.
3. **Work constant.** `O(nL)` holds at fixed `L` with an `L`-dependent
   constant; it is not a uniform `O(nL)`.
4. **Minor.** `36` and `16384` in `C0` are unused; the "`U >= B`"/"`U >= K4`"
   maximality steps need the one-line `B, K4 <= n+L+1`; `#551`'s dense
   hypothesis is `h^4 >= D K^2`, so `#553` (P17) is the covering dense
   branch for `R4`; the `nstar` cross-length statements are shorter-word-first
   with symmetric final bounds.

## Ledger

* **Question.** Independent audit of `short-read-long-genome-506.md` and its
  verifier at `092fed9`: imports at their audited statements, the
  `5K`-candidate/`2K` chain, the union bound and explicit `C0(L)`, the
  `O(nL)` work, whether this closes `X6'` at fixed `L` and what remains for
  the `#506` target, the verifier, and merge safety.
* **Result.** The fixed-`L` skeleton re-derives: the dense training chain
  (with the `C_U = 2^13` Bernstein guard), the exact support and count-one
  minimizer, `h` eligible, `M <= 4K+1 <= 5K` candidates all within `2K` of
  `h` and all in `C_506`, the three `kappa` cases, `C0(L)` finite and
  `L`-only, and `O(nL)` work at fixed `L`. One real gap: the verifier reads
  the training block, so the per-pair bounds are applied without
  independence; verifying on the `>= n/2` holdout block and doubling `C0`
  repairs it. Even repaired, `C0(L)` is unbounded in `L`, so this is not the
  `#506` target, only a fixed-`L` `X6'`. The verifier runs and is exact; its
  injectivity check is vacuous as implemented. The branch merges cleanly
  with zero merge commits.
* **Epistemic class.** Independent audit: re-derived proofs, exact finite
  arithmetic, source-scope reconciliation. One proof gap found and repaired
  here; no new estimator, no Lean, no lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; oriented
  uniform-start common-length reads; `N*` with a comparator that knows `B`
  but not `h`; Definition P/V of composition3; the audited context notes at
  `5d05a00`.
* **Evidence.** `short-read-long-genome-506.md` and its verifier at
  `092fed9` (run: passes); context notes and audits at `5d05a00`; the
  re-derivations in §§2-6; `verify_506_short_read_long_genome_audit.py`
  (33956 exact checks).
* **Failed approaches.** Applying the coordinate certificate to a candidate
  list selected from the same reads without accounting for the conditioning.
  Reading an `L`-dependent constant as uniform in `L`. Treating a fixed-`L`
  adaptation as milestone progress. Treating the Definition-3.1 `X6'`
  refutation as a lower bound against a Definition-P branch.
* **Recommended next packet.** (i) Apply the holdout repair and re-check the
  constants. (ii) Seek a genuinely `L`-uniform constant for `X6'`, or a
  lower bound against it; the same question for `X7'`-`X10'`. (iii) If a
  fixed-`L` intermediate is wanted for the record, state it explicitly as
  such, since the current scope lock excludes fixed-`L` extensions.
* **Branch and commit.** `research/506-s49-r4audit-20261211`, based on
  `origin/optimal-noisy` at `5d05a00`; this note and
  `verify_506_short_read_long_genome_audit.py` are committed on it
  (signed).
