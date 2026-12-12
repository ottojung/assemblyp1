# `L`-uniform `(P-sound)` for the dense `R4` branch at 5% (#506)

Status: **research note, analytical proof**, session 49, 2026-12-11,
branch `research/506-s49-r4big-20261211`, based on
`origin/optimal-noisy` at `b186095`. It proves the `X6'` promise
obligation (Definition P of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2,
audited in [composition3-audit-506.md](composition3-audit-506.md)) for
`R4 = {h >= K4}` at **every** `L >= 2`, in particular every
`L >= 400`, with one absolute promise constant `C0` and worst-case
`O(nL)` work with an absolute constant. The new content is the
`(P-sound)` half for every benchmark truth; the `(P-complete)` half is
the audited dense branch
[projected-dense-prefix-506.md](projected-dense-prefix-506.md)
(`#553`, P17, audited at `9dcdd1f`) on top of
[dense-certified-prefix-506.md](dense-certified-prefix-506.md)
(`#551`, P16) and [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
(`#550`, P15). The fixed-`L` coordinate-certificate route `F*` of
`short-read-long-genome-506.md` / `short-read-long-genome-final-506.md`
(the latter on `research/506-s49-r4fix-20261211`, audited in
`short-read-long-genome-final-audit-506.md`) diverges in `L`; Sec. 7
states exactly why, and why the dense-prefix certificate does not.
No Lean formalization, no manuscript change, no milestone-2
completion (only `X6'` is discharged here; `X7'`-`X10'` are untouched).
Independent audit (`dense-long-read-sound-audit-506.md`, `cd48a4b`):
imports, Theorem 6.1 `(P-complete)` with `C0 = 2^42`, work and honesty
PASS; Theorem 5.1 `(P-sound)` and the `F*` comparison PASS with repairs
(separate dyadic mesh exponent `a0 = ceil(log2(10^4 n2 D))`; state
`N* >= 1`; make the `B = L` singleton case of `#553` explicit; pass `c`
sparsely so `VERIFY_u` is `O(nL)` on every input; the work-divergence
witness and Remark 8.2's reason are imprecise as written). No fatal
error; `X6'` holds at every `L` modulo these repairs. All six repairs are
applied in this revision; the companion verifier's blocks H-J check the
mesh exponent, the `N* >= 1` / `B = L` finite cases and the corrected work
inequality.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `X6'` at every `L >= 2`: (P-complete) on `R4`, (P-sound) for every truth, absolute `C0`, absolute-constant `O(nL)` | **PROVED here** (Theorems 5.1, 6.1), conditional on the audited `#550`/`#551`/`#553` imports |
| 2 | `L`-uniformity of the promise constant for this branch | **PROVED here**: `C0 = 2^42` (Sec. 5.2); the `L`-dependent quantities enter only logs and budget-checked work |
| 3 | The coordinate-certificate route `F*` at `L >= 400` | **DIVERGES** (source fact, Prop. 7.1): `C0(L) >= c L^2 (961/196)^L`; this is a statement about that proof, not a lower bound |
| 4 | Deterministic variant | **PROVED** on `{h^4 >= D K^2} ⊊ R4` by the same argument with `#551`'s exact distances (Remark 8.1) |
| 5 | A general lower bound / impossibility of `L`-uniform `(P-sound)` | **NOT CLAIMED**; item 1 shows it is false for this branch class |
| 6 | Milestone 2, `X7'`-`X10'`, shared-verifier composition | **OPEN / NOT CLAIMED** (Sec. 9) |

## 1. Setting (source facts)

The benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
is used unchanged: exactly `epsilon = 1/20` symmetric substitution,
primitive circular truths of unknown length `h >= L >= 2` with a
singleton own-length `L`-spectrum fibre (`C_506`), `n` iid oriented
uniform-start reads of common length `L`, the estimator gets neither
`h` nor `B`, and `N*(B,L,delta)` is the minimax requirement whose
comparator may use `B` (composition3 Sec. 1.2). Definitions:
`lambda = 14/15`, `V = 3307/3136`, `D = 4^L`,
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^(1/4)))`,
`R4 = {h >= K4} = {h >= 64K} cap {h^4 >= D K L}` (`X4`, audited).
`c_B = 1/52500` is the `X5(2)` constant:
`N*(B,L,delta) >= c_B B^4 t / L` for `B > L`, `t = log2(1/delta)`
([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7, audited); `X5(3)` gives
`N*(L,L,delta) >= 10^{-8} L (t + ln L)` (audited). Definition P /
Definition V are as in composition3 Sec. 3.2. The exponent is called
`u >= 3` throughout (the `t` of `#551`/`#553`); `delta = 2^{-u}`. The
`5%` channel tensor inverse gives estimates `z_w` with
`E[z_w] = c(w)/h` and `Var(z_w) <= V^L / n1` from `n1` reads
(audited moment identity, [dense-split-certificate-506.md](dense-split-certificate-506.md)).

## 2. The branch `G*` and its verifier

Fix `L >= 2`, `u >= 3`, `C_U = 2^13`, `a = u + 2L + 8`, and
`U = max{u0 in [0, n+L+1] : C_U u0^4 u <= nL}` (`U = 0` if empty).
Let `c_w` be the absolute budget constant of Sec. 7 (chosen once,
from the audited `#553` work accounting). On reads `Y_1..Y_n`:

1. **Guards (saturated arithmetic, before any dense allocation).**
   If `n < 4` or `u > n`, return `ABSTAIN`. Compute `D = 4^L`
   saturated at `n/4 + 1` (`O(L)` capped doublings); if `D > n/4`,
   `ABSTAIN`. Compute `U`; if `U < L` or `U < 64K` (with `K` computed
   by capped binary search; under `D <= n/4` one has
   `L = O(log(n+2))`, so all powers have `O(L)` bits, a fixed
   number of benchmark words, `#551` Sec. 5), `ABSTAIN`.
2. **Training.** `n1 = floor(n/2)`, `n2 = n - n1 = ceil(n/2)`
   holdout. From the first `n1` reads compute `z_w` by the inverse
   tensor; `u0 = K/U^2`. `A = {w : z_w > 2u0}`; require
   `1 <= |A| <= U`, `sum_A z_w <= 2`, weakly connected de Bruijn
   support, else `ABSTAIN`. `z_min = min_A z_w`.
3. **Eligible lengths.** The event sweep of `#550` (at most `3U`
   increment events, `O(U + D)` work): `H in [L,U]` is eligible iff
   `sum c_H = H`, `c_H` balanced, `|H z_min - 1| <= K/U`, where
   `c_H(w) = floor(H z_w + 1/2)` on `A`, `0` outside. If the list is
   empty or has `M > 5K` elements, `ABSTAIN`. Each `c_H` is positive
   on `A` and balanced with connected support, so it has an Euler
   spelling `g_H` (fixed tie order).
4. **Budget-checked laws and distances.** Before each loop below,
   check its displayed operation count against `c_w (nL + L)` by
   saturated products; if any check fails, `ABSTAIN` (Sec. 7). Form
   the noisy laws `q_H(y) = (K^{tensor L}(c_H/H))(y) =
   a_H(y)/(H 60^L)`. Compute `#553` Secs. 2-3 projected distances:
   reference `q_1`, `x_i(y) = q_i(y)/sqrt(q_1(y))`,
   `d_ij = ||x_i - x_j||^2`, dyadic rounding at `2^{-a0}` with the
   **separate mesh exponent** `a0 = ceil(log2(10^4 n2 D))` (not the
   Bernstein exponent `a = u + 2L + 8`),
   `k = ceil(C1 (u + log2(2M+2) + 10))`
   Rademacher rows (`C1` the absolute Johnson-Lindenstrauss
   constant of `#553`), `dlow_ij`, `e_ij = floor(n2 dlow_ij / 72)`.
   The sign bits are counted as operations (as in `#553`). Since
   `D <= n/4` on guard-passing inputs, `a0 = O(log n)` and the mesh
   costs no more than the other `O(log n)`-bit quantities; the
   rounding error `sqrt(D) 2^{-a0} <= 1/(10^4 n2) <= eps` with
   `eps = 1/(100 n2)`, which is the bound `#553` uses.
5. **Certified prefix and holdout ML.** With `b = ceil(log2(16(M+1)))`
   and `#551`'s sentinel weights `W_ij` built from `e_ij`, take the
   longest length-ordered prefix all of whose row sums (over the
   prefix) are `<= 2^{b-2}` (a singleton is vacuously certified).
   Score the `n2` holdout reads by approximate log-likelihood
   (`#551` Sec. 5 fixed-point series, absolute score error `<= 1/4`)
   and pick the maximum (fixed tie order). Return `(g_H, c_H)`.
6. Output is `ABSTAIN` on every guard failure; no retries.

**Verifier (Definition V).** `VERIFY_u((g,c), Y_1..Y_n, L)` accepts
iff `L <= |g| <= n+L+1`, `c` is a nonnegative integer vector over
`4^L` words summing to `|g|`, and `c` equals the recomputed
length-`L` window multiset of `g`. The vector `c` is passed
**sparsely**, as a list of `(word, count)` pairs with support at most
`|g|`: no dense `4^L`-vector is materialised, so the comparison with
the window multiset of `g` costs `O(|g| L)` and the verifier is
`O(nL)` on **every** input, including `D >> n`. It is deterministic
and touches the reads only through `n`. No soundness is assumed of it
(Definition V). On every input the branch emits, `g_H` spells `c_H`,
so `VERIFY_u` accepts every emitted pair; it also accepts other pairs
whose `c` is the window multiset of `g` (it is not an "exactly"
characterisation), and `(P-sound)`/`(P-complete)` are properties of
the emission event, as Definition P intends.

## 3. The training chain (imported, with new guard arithmetic)

**Lemma 3.1 (audited chain; guard consumed here).** Let `S in C_506`,
`h = |S| <= U`, guards of step 1-3 passed, `U >= 64K`.
Let `E = {|z_w - c(w)/h| < u0 for all w}`, `u0 = K/U^2`. Then
`Pr[E] >= 1 - 2^{-u-7}`; on `E`, `A` is the exact support,
`z_min` is at a count-one window, `h` is eligible with `c_h = c`,
every eligible `H` has `|H-h| <= 2K` and `M <= 4K+1 <= 5K`, and
every eligible `c_H` is the spectrum of a word in `C_506` (lap
closure, `#551` Sec. 3, using only `U >= 64K` and `E`; the dense
truth hypothesis is not used).

*Proof.* Items after `E` are Lemma 4.1 of
`short-read-long-genome-506.md`, re-derived and passed in
`short-read-long-genome-audit-506.md` Sec. 3 (source fact). The
Bernstein guard is re-derived here for all `L`: `U` is never capped
(`C_U (n+L+1)^4 u > nL` for all `n >= 1`, `L >= 2`, `u >= 3`), so
`C_U U^4 u <= nL`, i.e. `U^4 <= nL/(C_U u)`. With `n1 >= n/4`
(`n >= 4`), `K^2 >= L^2 V^L`, `C_U = 2^13`:

```
n1 u0^2 >= (n/4)(K^2/U^4) >= 2^11 u K^2 / L >= 2^11 u L V^L
        >= 3 V^L (u + 2L + 8) = 3 V^L a,
```

since `2^11 uL - 3u - 6L - 24` is increasing in each variable
(coefficients `2048L - 3 > 0`, `2048u - 6 > 0`) and equals
`12243 > 0` at `(u, L) = (3, 2)`. Centered Bernstein per window
(variance `<= V^L/n1`, bound `2 alpha^L`, `u0 <= 1/64` from
`U >= 64K`, as in `#550`/`#551`, audited) plus the union bound over
`D` windows gives failure `2D e^{-a} = 2^{1} 4^L e^{-(u+2L+8)}
<= 2^{-u-7}`: indeed `2^8 (4/e^2)^L e^{-8} <= 256 (2304/4225)^2
(24/65)^8 < 1`, using `e > 65/24 = sum_{k=0}^4 1/k!` and that
`(4/e^2)^L` decreases in `L` with `L >= 2` (exact check in the
verifier, block C). `[]`

Note where `L` entered: only through `a = u + 2L + 8`, and
`4^L e^{-2L} = (4/e^2)^L` with `4/e^2 < 1` *absorbs* the `D` factor.
No exponential-in-`L` constant appears.

## 4. The prefix certificate (imported, audited `#553`)

Conditional on training, the candidate laws are fixed. On `E` they
are pointwise comparable: eligibility gives `H z_w >= 1 - K/U >=
63/64` on `A`, rounding gives `(3/7) z_w <= c_H/H <= (11/7) z_w`,
hence clean-mass ratios in `[3/11, 11/3] ⊂ [1/4, 4]`, and the
positive channel preserves this for `q_H` (`#551` Sec. 5; the
calculus is `H z_w >= 7/8` which `63/64` implies). With
`d_ij = ||q_i/sqrt(q_1) - q_j/sqrt(q_1)||^2`, comparability gives
`KL(q_j||q_i) <= 4 d_ij` and `H^2(q_i,q_j) >= d_ij/72` (`#553` (1)).
For a candidate `j` at rank `r` among alternatives to `i` in the
*reconstructible prefix* (candidates of length `<= B`, which on `E`
lie in `C_506` by Lemma 3.1 and are reconstructed by an unrestricted
rule at `s = N*(B,L,2^{-u})` samples with error `<= 2^{-u}`),
binary testing + Bretagnolle-Huber and local Fano give
`s d_ij >= (u + log2(r+1))/64` (`#553` (2), from `#551` (2) via
`KL <= 4d`; audited at `9dcdd1f`). On the projection event
(probability `>= 1 - 2^{-u-4}` conditional on training, `#553`
Sec. 3, Johnson-Lindenstrauss over the fixed rounded vectors),
`d_ij/4 - 5 eps/4 <= dlow_ij <= d_ij` with `eps = 1/(100 n2)`.
The `#551` row-sum certificate then has the deterministic property:
**every certified prefix has maximum approximate-ML error at most
`2^{-u}/4` over its own candidate laws** (the pair bound
`P_i(j scores >= i) <= 2^{1-e_ij} <= 2^{-u} W_ij / 2^b` needs only
`dlow <= d`, i.e. `n2 H^2 >= e_ij`; sentinels `e_ij < u` make the
relevant row exceed `2^{b-2}`, so such a pair never lies in a
certified prefix). And when `n2 >= 2^20 s`, the reconstructible
prefix is certified (`e_ij >= u + 2 log2(r+1) + 8` from `#553`
(2)-(3)), so the longest certified prefix contains it. These are
the audited claims of `#551` Sec. 4 and `#553` Secs. 2-4; they are
used here as source facts. Crucially the certificate is computed
from the laws alone: it does not know `B`, `s`, or which candidate
is the truth, and its error bound is uniform over the prefix.

## 5. `(P-sound)` for every truth, with absolute `C0`

**Theorem 5.1 (proved here).** Let `C0 = 2^42`. For every
`L >= 2`, every `B >= L`, every `S in C_506` with `h = |S| <= B`,
every `u >= 3` and every `n >= C0 N*(B,L,2^{-u})`:

```
Pr[ G* returns a verified (g,C) with g not a rotation of S ] <= 2^{-u}.
```

*Proof.* If any guard fails the branch returns `ABSTAIN` (probability
of a wrong verified output is `0`); assume all guards pass. The
guards give `n >= 4`, `u <= n` (from `n >= C0 N*` and
`N* >= c_B L^3 u` for `B > L`, `N* >= 10^{-8} L u` for `B = L`,
`C0` as chosen; Sec. 5.2), `D <= n/4`, `U >= 64K`, `U >= L`.
We show `U >= h`, so Lemma 3.1 applies:

* `B > L`: `nL >= C0 c_B B^4 u >= C_U B^4 u` since
  `C0 c_B = 2^42/52500 >= 2^13 = C_U`, and `B <= (nL)^{1/4} <= n+L+1`
  (from `C0 c_B u >= 1`), so `B` is feasible in the definition of
  `U` and `U >= B >= h`.
* `B = L`: then `h = L <= U` by the guard `U >= L`.

Condition on the training block. Decompose over the training event
`E` (Lemma 3.1: `Pr[E^c] <= 2^{-u-7}`; on `E^c` charge the full
failure probability regardless of output), the projection event
(failure `<= 2^{-u-4}` for every fixed training), and the holdout.
On `E` the truth `h` is eligible and `q_h = q_S` is a candidate law.
The reconstructible prefix (lengths `<= B`) contains `h`
(`h <= B`). First, `N* >= 1`: with no reads no estimator can have
error `<= 1/8` over `C_506`, since at every `L >= 2` there are at
least two rotation classes in `C_506` (e.g. `A^{L-1}C` and
`A^{L-1}G`, both primitive with singleton `L`-spectrum fibre), which
a read-free estimator cannot distinguish. Hence
`s = N* <= N* + 1 <= 2 N*`. With `n2 >= n/2 >= C0 N*/2` and
`C0 >= 2^22`, `n2 >= 2^20 s`. At `B = L` the reconstructible prefix
is the singleton `{h}` (`h = L`): `#553` is stated for `B > L`, its
per-pair bound (2) is vacuous there, and a singleton is certified by
definition, so the row-sum certificate is trivial; the projection
and comparability parts of Sec. 4 do not need `B > L`. For `B > L`,
by Sec. 4 the reconstructible prefix is certified on the projection
event, the longest certified prefix contains it and hence `h`, and
the approximate-ML error under `q_h` (hence under `q_S`) is at most
`2^{-u}/4` by the certificate property — which bounds *every*
candidate law in the prefix, including candidates of length
`> B`, with no hypothesis on them beyond comparability on `E`.
Total:

```
Pr[wrong verified output] <= 2^{-u-7} + 2^{-u-4} + 2^{-u}/4
                           = 2^{-u} (1/128 + 1/16 + 1/4) < 2^{-u}.
```

Budget-guard failures only replace an output by `ABSTAIN` and can
only decrease the wrong-output event. `[]`

### 5.2 The constant

`C0 = 2^42` is required to satisfy, for all `L >= 2`, `u >= 3`:
(i) `C0 >= 2^22` (holdout + projection requirement `n2 >= 2^20 s`);
(ii) `C0 c_B >= C_U`, i.e. `2^42 >= 2^13 * 52500 = 430080000`
(`2^42 ≈ 4.4 * 10^12`); (iii) at `B = L`: `C0 * 10^{-8} * 2 >= 1`
(so `u <= n`); (iv) on `R4` (Sec. 6): `C0 c_B K u >= 4` with
`K >= 3` for `L >= 2` except `K = 3` at `L = 2` — all verified
exactly in the companion script (blocks B, C). No term involves
`L`, `B`, `delta` or `h` beyond monotone quantities bounded at
their minima (`L = 2`, `u = 3`, `K = 3`). This is the whole point:
the certificate's union bound runs over the `M <= 5K` candidates
through the row-sum weights (cost `log M = O(L)` inside the
projection dimension `k`, not in `C0`), and its separation input is
the minimax identity `s = N*` itself via Fano, not a pairwise
`KL` separation decaying in `L`.

## 6. `(P-complete)` on `R4`

**Theorem 6.1 (proved here from `#553`).** With
`H_q = R4`, `N_q(B,L,u) = C0 N*(B,L,2^{-u})`, `c_q = C0 = 2^42`,
`G*` is `(P-complete)` on `R4` with absolute-constant `O(nL)` work.

*Proof.* This is the estimator of `#553` Sec. 1 with the dense
condition (A) read as `S in R4` (`h >= 64K`, `h^4 >= DKL` =
`h >= K4`), wrapped by `VERIFY_u` of Sec. 2. At
`n >= C0 N*(B,L,2^{-u})` with `B >= h >= K4 > L`: `U >= B >= h`
(Sec. 5), `U >= K4 >= 64K`, `D <= n/4` (from
`n >= C0 c_B D K u`, Sec. 5.2(iv)), `n2 >= 2^20 s`; on `E` the
list, prefix and ML are as in Sec. 4, the truth is in the certified
prefix, and the error is `<= 2^{-u-7} + 2^{-u-4} + 2^{-u}/4 < 2^{-u}`
exactly as in Theorem 5.1 (the emitted `g_h` spells the true
spectrum, hence is a rotation of `S` by singleton fibre, and
`VERIFY_u` accepts it). The emitted pair is verified; work is
Sec. 7. `[]`

Together Theorems 5.1 and 6.1 are `X6'` at every `L >= 2` under
Definition P, with `C_0 = c_q = 2^42`.

## 7. Work, and why `F*` diverged but `G*` does not

**Work (absolute constant).** Base steps (guards, histogram,
inverse tensor `O(LD)` with `D <= n/4`, event sweep `O(U + D)`)
are `O(nL)` with absolute constants on guard-passing inputs.
The remaining loops (`O(MDL + MD log(n+2) + D M k + M^2 k)`,
`M <= 5K`, `k = O(u + L)`) are preceded by explicit budget checks
against `c_w (nL + L)` (Sec. 2 step 4); on failure the branch
abstains, so worst-case work is `O(nL)` with absolute constant
`c_w` on *every* input. On `R4 ∩ E` the checks pass: with
`M <= 5K`, `h^4 >= DKL`, `log(n+2)` split at `log2(U+1) ≶ 4L`
using `DK <= 2^{4L}` for `L >= 2` in the large-`U` branch, all
terms are `O(U^4 u) = O(nL)` (this is `#553` Sec. 4's accounting,
with absolute hidden constant; `c_w` is chosen to dominate it).
Off `R4` the checks may fail and the branch abstains — soundness
(Theorem 5.1) is unaffected. The `D = 4^L` allocation is guarded
*before* allocation (step 1), which is what makes the bound hold
on undersampled inputs with `n ≪ 4^L` as the benchmark requires.

**Proposition 7.1 (source fact; `F*` diverges).** The `F*`
coordinate-certificate branch of `short-read-long-genome-final-506.md`
has promise constant `C0'(L) = 2 C0(L)` with
`C0(L) >= c L^2 (961/196)^L → ∞` (its Prop. 3.3, audited). Its work
constant likewise diverges: the `D = 4^L`-window verifier evaluates
the `D`-by-`D` channel tensor, costing `O(D^2 L)` (`short-read-long-genome-506.md`
Sec. 3.3), so at `n = 4D` the ratio `work/(nL)` is at least
`D^2 L/(4 D L) = D/4 → ∞`. At `n = 4D` the guard `D <= n/4` holds with
equality and `U >= 64K` for all large `L`, since
`U^4 ~ 4^{L+1} L/(C_U u)` grows like `4^L` while `(64K)^4` grows like
`V^{2L}` with `4 > V^2`; on a dense truth `h <= U` the verifier is
reached, so this is a guard-passing input. The earlier displayed chain
`4^L/(C_U 64^4 K^4 u) >= (4/V^2)^L/(C_U 64^4 L^4 u)` is not a valid
lower bound on `D/(nL)`: `K >= L V^{L/2}` is a *lower* bound, the
valid upper bound is `K <= 2L V^{L/2}` (since `K = ceil(L V^{L/2})`),
which gives `4^L/K^4 >= (4/V^2)^L/(16 L^4)` (the factor `16`), and
`nL >= C_U 64^4 K^4 u` gives the *opposite* direction
`D/(nL) <= D/(C_U 64^4 K^4 u)`; at `n = 4D` one has
`D/(nL) = 1/(4L)`. The divergence conclusion rests on the `D^2 L`
verifier term, not on `D/(nL)`.

*Why.* `F*` unions over all `D = 4^L` window coordinates and needs
a per-coordinate Bernstein exponent `min(3A^2/26, 3 n K_0/(52 D))`
with a pairwise separation `K_0 >= c_L/(h^2 h_g^2)` whose constant
`c_L = 2 lambda^2 (28/31)^{2L}` (nstar5/6/7 assembly) decays
exponentially in `L`. `G*` avoids both: no union over windows
(the training union is absorbed by `(4/e^2)^L < 1`, Lemma 3.1),
no pairwise separation (Fano at `s = N*`), and the candidate union
is the row-sum certificate over `M <= 5K` laws. Proposition 7.1
is a statement about the `F*` *proof*; it implies nothing about
optimal constants or about `G*`. Theorem 5.1 is the disproof of
the corresponding impossibility guess for the dense-chain class:
an `L`-uniform `(P-sound)` *does* exist for this branch. No
general lower bound is claimed anywhere.

## 8. Remarks

**Remark 8.1 (deterministic sub-regime).** Replacing the projected
distances by `#551`'s exact `O(M^2 D)` distances removes the
projection coins and the `2^{-u-4}` term; the same Theorems 5.1/6.1
then hold deterministically on `{h^4 >= D K^2} ⊊ R4` (the `#551`
dense condition), with the same absolute `C0`. On all of `R4` the
randomized `#553` certificate is currently the covering one.

**Remark 8.2 (Definition 3.1).** The "REFUTED for large `L`" row
for `X6'` in composition3 is under the old Definition 3.1 (no
verifier), via Theorem 3.3'. Under Definition P it does not apply
for the precise reason recorded by the final audit: Definition P's
soundness threshold is per-truth, `C_0 N*(B,L,2^{-u})`, while the
coupling in the proof of Theorem 3.3' needs the *same* `n` at the
truth `g` and at the close truth `S_k`. Since `N*(B,L,2^{-u})` grows
quartically in `B`, at the soundness scale for `S_k` the
total-variation distance `n * O(L)/|S_k|` is not small, so the
coupling does not run at the Definition-P scale. (The conclusion
that the old refutation does not apply is correct; this is the
final audit's Sec. 6 observation, now discharged constructively.)

**Remark 8.3 (shared verifier).** `G*`'s `VERIFY_u` (spectrum
consistency) is not literally the verifier of the short-read
branch or of any `X7'`-`X10'` branch. The selector `X3'` needs one
fixed `VERIFY_u` across scheduled branches; rebuilding the
composition with a single verifier that also accepts `G*`'s
certificates is **not** done here (Sec. 9).

## 9. What remains (honest list)

* **Independent audit** of this note (the guard arithmetic of
  Sec. 5, the budget-guard placement of Sec. 7, and the
  `N*`-infimum step `s <= 2N*` in Theorem 5.1) before reliance.
* **`X7'`-`X10'`** promise clauses are untouched; in particular
  their `(P-sound)` halves and the `X10'` `O(nL)` decoder.
* **One shared `VERIFY_u`** across all five branches and the
  rebuilt selector (Remark 8.3); `X6'` alone does not compose.
* **Lean**: nothing here is formalized; the lap-closure and
  certificate lemmas remain analytical (kernel-checked pieces are
  only the `#550` imports).
* The `#553` Johnson-Lindenstrauss constant `C1` and its
  probability `2^{-u-4}` are imported as audited; an explicit
  numeric `C1` is not recomputed here.
* `c_q = 2^42` is a convenient overestimate, not a sharp constant;
  no optimality in `C0` is claimed.

## 10. Finite verifier

`python3 docs/research/verify_506_dense_long_read_sound.py`
(standard library only; exact integers and `Fraction`s; one
clearly-labelled seeded Monte Carlo block that is corroboration
only and load-bearing for nothing) checks:

* **A** thresholds: `K`, `K4` by exact integer comparisons
  (`L = 2..60` and spot `L = 400..405`), `K >= 6L/5`, `K4 >= 64K`,
  `K4^4 >= DKL`;
* **B** guard constants at `C0 = 2^42`, `C_U = 2^13`,
  `c_B = 1/52500`: `C0 c_B >= C_U`, `C0 >= 2^22`,
  `C0 c_B K u >= 4` and the `u <= n` bounds on the grid
  `L = 2..500`, `u = 3..20`, `K >= 3`;
* **C** Bernstein/union constants: `2^11 uL >= 3(u+2L+8)` on the
  grid plus the endpoint monotonicity values; `e > 65/24` by the
  exact partial sum; `256 (2304/4225)^2 (24/65)^8 < 1` exactly;
  `1/128 + 1/16 + 1/4 < 1`; ratio algebra `11/3 <= 4`, `63/64 >= 7/8`;
* **D** certificate arithmetic: `M <= 2^b/16` for
  `b = ceil(log2(16(M+1)))` on a grid, `sum_{r>=1} (r+1)^{-2} <= 1`
  by partial sum + tail bound, and the row-sum inequality
  `2^b/16 + 2^b/128 < 2^{b-2}`;
* **E** `DK <= 2^{4L}` for `L = 2..200` (exact big integers) and
  `4/V^2 > 3` as rationals (the `F*` work divergence);
* **F** exhaustive small cases (`L = 2`, `h <= 7`; `L = 3`,
  `h <= 6`): spectrum-fibre grouping, singleton classes are exactly
  the primitive classes found, and at exact `z = c/h` with
  `U = 64K` every eligible `H` spells (Euler) to a primitive word,
  in `C_506` whenever `H <= hmax`, with `|H-h| <= 2K` — finite
  evidence for Lemma 3.1(5), not a proof of it;
* **G** (labelled Monte Carlo corroboration only, seeded): empirical
  frequency of the training event `E` at `L = 2` against the
  analytic bound's scale. Not used in any proof.

The script checks finite arithmetic and small instances; the
analytical steps (Bernstein, Fano, Johnson-Lindenstrauss, lap
closure) are imported audited results or proved above.

## Ledger

* **Question.** At every `L >= 2`, is the dense branch (`#553` P17)
  `(P-complete)` on `R4` and `(P-sound)` for every truth with one
  absolute `C0` (independent of `L, B, delta, h`) in worst-case
  `O(nL)` word-RAM with an absolute constant — e.g. by keeping the
  dense prefix's complete side and adding an `L`-uniform holdout
  verification — or is `L`-uniform `(P-sound)` false for a natural
  verifier class (explicit family + fastest provable alternative)?
* **Result.** Yes for the dense-prefix route. `G*` = the `#553`
  training chain + projected-distance prefix certificate +
  holdout approximate ML, with spectrum-consistency `VERIFY_u`
  and explicit pre-loop budget guards, is promise-certified on
  `R4` (`X6'`) at every `L >= 2` with `C_0 = c_q = 2^42`:
  `(P-complete)` on `R4` (Theorem 6.1, from `#553`) and
  `(P-sound)` for every truth (Theorem 5.1: guards give
  `U >= h` whenever the branch does not abstain; on the training
  event the truth is in the certified prefix; errors
  `2^{-u-7} + 2^{-u-4} + 2^{-u}/4 < 2^{-u}`). No
  `L`-uniformity obstruction arises: the `D`-window union is
  absorbed by `(4/e^2)^L < 1`, and separation comes from Fano at
  `s = N*`, not from a decaying pairwise `KL`. The coordinate
  route `F*` diverges (`C0(L) >= c L^2 (961/196)^L`, Prop. 7.1) —
  a statement about that proof, not a lower bound. Deterministic
  variant on `{h^4 >= D K^2}` (Remark 8.1).
* **Epistemic class.** Proved analytical results conditional on
  audited imports (`#550`/`#551`/`#553` incl. the `9dcdd1f`
  projected-distance audit, `X4`, `X5(2)`, `X5(3)`, Definition
  P/V); new guard-arithmetic and soundness assembly proved here;
  exact finite computations (companion script, one labelled
  Monte Carlo corroboration block). Not a Lean result, not
  milestone 2 (only `X6'`), no lower bound.
* **Assumptions.** The `#506` scope lock; exactly
  `epsilon = 1/20`; oriented uniform-start common-length reads;
  comparator knows `B` not `h`; audited sources at their corrected
  statements; `C1` (JL) and `#553` probability imported.
* **Evidence.** Theorems 5.1, 6.1; Lemma 3.1 guard derivation;
  Sec. 4 imported certificate; Sec. 7 work accounting;
  `verify_506_dense_long_read_sound.py`.
* **Failed approaches.** Coordinate goodness-of-fit verification
  (`F*`): `C0(L)` diverges via the `D = 4^L` union bound and the
  `(28/31)^{2L}` pairwise separation (Prop. 7.1) — the mechanism
  the packet asked to test; it fails as an `L`-uniform proof, not
  as a theorem about all verifiers (Theorem 5.1 is the
  counterexample to that stronger reading). Reading the
  Definition-3.1 refutation of `X6'` as applying under
  Definition P (Remark 8.2). Verifying on training reads without
  the holdout split (parent audit gap; `G*` trains/scores on
  disjoint halves).
* **Recommended next packet.** (i) Independent audit of this note.
  (ii) One shared `VERIFY_u` accepting `G*`'s certificates plus
  rebuilt selector `X3'` composition. (iii) The same
  certificate-first soundness treatment for `X7'`-`X10'`
  (their `(P-complete)` halves still need general branches).
* **Branch and commit.** `research/506-s49-r4big-20261211`, based
  on `origin/optimal-noisy` at `b186095`; this note and its
  verifier are committed on it (signed).
