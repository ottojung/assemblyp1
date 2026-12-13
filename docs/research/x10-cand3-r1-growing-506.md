# Growing lag classes do not decode `R1`: the normalized-argmax obstruction at `M(L)` classes, exact computation-kind accounting, and the word-packed refinement bound (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, not yet independently audited.** Session 50,
2026-12-13, branch `research/506-s50-r1c-20261213`, based on
`origin/optimal-noisy` at `7bbca9c1`. This packet addresses route (c)
of the audited `R1` anchored-profile note
[x10-cand3-r1-506.md](x10-cand3-r1-506.md) (audited, repairs
R-A1–R-A6 applied): growing-class exact sums with an argmax, and the
refinement inside the winning class. The main result
(**Theorem G**, proved here) extends the `BLOCK_M` obstruction of that
note from a fixed number of classes to `M = M(L)` classes: the
obstruction holds for every partition whose largest class is
`b_max >= 715827883 * C_s * (3 + ln L)`, in particular for
`M = Theta(log L)` classes, with success at most `19/32 < 7/8` on
**each** of the `R1` mirror truths `S = (9,3000,L-3009)`,
`S' = (9,L-3009,3000)` at the slice `B = L`, `u = 3`. The exact
computation-kind costs at growing class counts are recorded,
including a new word-packed kind (iv) and its exact limits: no kind
(i)-(iv) computes `M(L)` class sums in `O(nL)`, while the refinement of the
winning class at class size `Theta(log L)` is `O(nL)` by word packing.
What remains open is stated exactly in Section 0.4; it still contains
all of `R_rem ∪ N_rem`. No general word-RAM lower bound is claimed, no
method outside the named classes is ruled out, and no `O(nL)`
procedure meeting `(P-complete)` on `R1` is found. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.

Companion finite verifier:
[`verify_506_x10_cand3_r1_growing.py`](verify_506_x10_cand3_r1_growing.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness — every
check is exhaustive or a deterministic sweep, labelled finite evidence
for the listed instances only).

Labels: **proved here** (argument in this note), **imported audited**
(proved in a named independently audited note, at that scope),
**verified finite** (exact bounded computation; evidence for the listed
instances only), **context** (named, not used in a proof), **open**,
**standard** (a named standard external theorem, stated with its
constant; not an audited import).

## 0. Result

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`,
`d0 = x0 - y0 = 14/15`, `L >= 2`, `u >= 3` an integer, `B0 = 2000`,
`L1 = 5000`, and `C_506`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1,
1.2, 3.2 (imported audited). `[S]` is the rotation class of the
circular word `S`; `C_S` is its set of `C` positions. `R1`, `R0`,
`R_rem`, `N_rem` and `(P-complete)` are as in
[x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Section 0
(imported audited, repaired): `R1` is the primitive `A`-else three-`C`
family with `L > L1` and cyclic gaps `(x,a,L-x-a)`, `1 <= x <= B0`,
`B0 < a < L-B0`, `B0 < L-x-a < L-B0` (so `Pk = {x}`).

**Word-RAM model (imported from the audited `R1` note, Section 0).**
Let `N = nL` be the input size in symbols. A word holds `Theta(log N)`
bits; an index in `[0,L)`, a lag, and a counter up to `nL` fit in one
word; arithmetic, comparison and one uniform draw from `Z_L` by
estimator coins cost `O(1)` word operations. All `O(nL)` statements
are worst case over all inputs of `n` reads of length `L`, including
undersampled and adversarial inputs. Word packing (Section 5) is
discussed separately and always with the model it assumes.

**Sample sizes.** `n0 = ceil(C_s L (3 + ln L))` with a fixed budget
constant `C_s >= 1`; then `3L <= n0 <= (4/3) C_s L (3 + ln L)`
(the ceiling bound as in the audited `R1` note, Section 2; `n0 >= 3L`
because `C_s >= 1` and `ln L >= 0`). `ln` is the natural logarithm.

### 0.1 The class and the theorem

Fix the anchor `x = 9` gratis (a strengthening: a length-blind member
that ignores the gratis anchor is still a member), the non-degenerate
lag set `A_9 = {1,...,L-1} \ {L-9}`, and for a read `y` and
`a in A_9`

```
F_a(y) = #{t : y_t = y_{t+9} = y_{t+9+a} = C},   S_J(y) = sum_{a in J} F_a(y),
```

with `Fbar_a`, `Sbar_J` the averages over the `n` reads. For
`S in R1` with small gap `9` and gap order `(9,a0,L-9-a0)`,
`N_3(a) = 1` iff `a = a0` (imported Lemma 4.3 of
[x10-cand3rest-506.md](x10-cand3rest-506.md), as used in the `R1`
note Section 2).

**Definition GROW (growing-class exact sums, then argmax, then refine).**
Let `M = M(L) >= 2`. A *lag partition* of `A_9` into `M` classes is the
partition into `M` consecutive classes in increasing lag order with
sizes as equal as possible: `b_min = floor((L-2)/M)`,
`b_max = ceil((L-2)/M)`. An estimator is in `GROW(M,C_W)` if:

- stage 1 computes the exact normalized class sums `S_J/|J|` for every
  class `J` of the partition (by any method whatsoever);
- it selects an argmax class `J*` (`S_{J*}/|J*| >= S_J/|J|` for all
  `J`; ties are resolved by any rule);
- stage 2 outputs a lag in `J*` (any computation, any reuse of the
  reads, any tie-break);
- its total work is at most `C_W n L` word operations (`C_W >= 1` a
  fixed constant).

Since Theorem G below gives the class sums for free and allows an
arbitrary stage 2, it obstructs every member.

**Theorem G (growing class count does not escape the normalized-argmax
obstruction; proved here).** *Let `C_s >= 1`, `C_W >= 1`,
`M = M(L) >= 2`, `L >= max{2*10^11, 12021}`, and suppose*

```
b_max >= 715827883 * C_s * (3 + ln L).                                    (G)
```

*Then at `n = n0`, `u = 3`, `B = L` (`h = L`), every `GROW(M,C_W)`
estimator outputs the spike lag `a0` on each of the mirror truths
`S = (9,3000,L-3009)` and `S' = (9,L-3009,3000)` with probability at
most `19/32 < 7/8`. Since `19/32 < 1 - 2^-3`, no such estimator is
`(P-complete)` on `R1`, for every pair `(C_s,C_W)`.*

The proof is the `BLOCK_M` proof of the audited `R1` note (Section
4.3) with `b_max` kept symbolic instead of being replaced by
`L/(2M)` and `M` fixed: the imported per-read variance lower bound
(Lemma 4.1), the imported third-moment bound (Lemma 4.2) and the
imported mean bounds `1/(4b_max) <= mu <= 4/b_max` are already uniform
in `M`; only the ratio arithmetic changes (Section 3). All constants:
`536870912 = 16*64*524288` and
`715827883 > (4/3)*536870912 = 715827882 + 2/3`.

The obstruction is a **statistical** one at the slice `B = L` for the
class `GROW`; it does not depend on the computation model of stage 1
(the sums are free) and it holds for any stage 2 with output in `J*`.

### 0.2 Does a growing number of classes escape `BLOCK_M`?

No, not until the number of classes is essentially linear in `L`.

`BLOCK_M` is stated for a fixed `M` because its displayed threshold is
`L0_block(M,C_s) = max{2*10^11, 10M, 10^20 (C_s M)^2}` and its
displayed ratio bound is `8192 sqrt(C_s M)/L^{1/4}`; the threshold
condition `L >= 10^20 (C_s M)^2` is exactly what makes the ratio
`<= 1/8` after `b_max >= L/(2M)` is substituted. Keeping `b_max`
symbolic gives the same ratio bound as

```
mu / sigma_bar <= 4 sqrt(524288 * n0 / (L * b_max)),                     (R)
```

which is `<= 1/8` exactly when `b_max >= 536870912 * n0 / L`, and since
`n0 <= (4/3) C_s L(3+ln L)` condition `(G)` suffices. Hence:

- `M = ceil(log2 L) = Theta(log L)` classes have
  `b_max = Theta(L/log L)`, far above `(G)`, and are obstructed by
  Theorem G for `L >= 10^14 C_s` (Section 4.1: boundary check plus
  monotonicity; the verifier checks the boundary arithmetic);
- more generally every `M <= (L-2)/(715827883 C_s (3+ln L))` is
  obstructed;
- the only escape is `b_max < 536870912 n0/L`, i.e. roughly
  `M > L/(7.2*10^8 C_s ln L)`: at that point each class has size
  `O(C_s log L)`, and the class sums are (up to a factor
  `O(C_s log L)`) the full anchored profile; Section 5 records why no
  known exact computation kind computes them in `O(nL)`.

So the growth of `M` alone is not what circumvents `BLOCK_M`; the
class *size* is. At class size `Theta(log L)` the pairwise bound `(R)`
is provably `>= 1` (Section 4.2: `(R)^2 >= 16*524288*C_s*ln2 >= 1`),
hence vacuous, and the argmax question there is **open**, as the `R1`
note Section 7 records.

### 0.3 Computation kinds and word-RAM accounting

For a partition of `A_9` into `M = M(L)` classes the exact class sums
`(S_J)_J` can be computed by the following kinds; costs are per the
whole input of `n` reads (worst case):

| kind | method | cost | reference |
|---|---|---|---|
| (i) | per-class window/prefix scan | `Theta(M n L)` | `R1` note Sec. 0.2 |
| (ii) | per-read radix-2 FFT + class summation | `Theta(n L log L)` | `R1` note Sec. 0.2 |
| (iii) | sparse pair enumeration `A_r x C_r` | `Theta(n L^2)` worst case | `R1` note Thm X |
| (iv) | word-packed bit-parallel (new here) | `O(nL)` for any `O(w)` lags (unit-cost popcount; `O(w/(1+log w))` if popcount costs `O(log w)`); `Theta(n L^2 / w)` for all `L` lags | Section 5 |

Here `w = Theta(log(nL))` is the word size and (iv) assumes unit-cost
bitwise boolean operations and popcount (a stated model strengthening;
popcount can be replaced by `O(log w)` word operations if it is not a
primitive). Kind (iv) is exact: `F_a = popcount(v AND (u >> (9+a)))`
with `v = u AND (u >> 9)`. Consequences:

- for `M = omega(1)` no kind (i)-(iv) is `O(nL)`: (i) exceeds by `M`, (ii) by
  `log L`, (iii) by `L`, (iv) by `L/w` (all unbounded factors);
- the refinement of the winning class is a different matter: at class
  size `b <= c w` kind (iv) computes all `b` lag values in
  `O(nL)` total. So the refinement at class size `Theta(log L)` is
  within budget (positive), while the class sums are not.

### 0.4 Exact remaining open set

No completeness on `R1`, `R0` or `N_rem` is proved. The remaining open
completeness set among three-`C` truths is unchanged:

```
R_rem ∪ N_rem,   R_rem = R1 ∪ R0,
N_rem = {S in C_506 : |S|=L, exactly three C's} \ (H_S ∪ H_A ∪ R_collapse ∪ N_bin^good)
```

([x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Theorem 6.2,
imported audited, repaired). Inside `R1 ∪ R0` the subcases **not**
settled by this note are exactly:

1. the argmax over `M` classes at `b_max < 715827883 C_s (3+ln L)`
   (in particular at class size `Theta(log L)`, where `(R)` is
   vacuous): a maximum over many correlated class sums, not a pairwise
   comparison; neither success nor failure is proved here;
2. any `O(nL)` computation of the `M(L)` class sums for `M = omega(1)`
   outside kinds (i)–(iv) (a hypothetical new kind);
3. stage 2 rules outside exact refinement and word packing (Lemma R
   covers word-packed refinement given a correct winning class);
4. `B > L` (soundness of the anchored-profile branch for `B > L`
   remains open exactly as in the `R1` note);
5. `R0` and `N_rem` by any method.

**Goal A (the whole three-`C` class) and milestone 2 are not
achieved**; no general lower bound is claimed.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common
length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). The word-RAM model is the one stated in Section 0.

The only statements used as premises are the imports below; every other
displayed statement is proved in this note (the standard theorem is
stated with its constant; nothing unaudited is used as a premise).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-NUP) | `N*(L,L,delta) <= 15000 L(t + ln L)`, `t = log2(1/delta)` | [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) + audit, via `x10-cand3-remainder` Section 1 | imported audited |
| (I-C3) | `out_c3` gates; Lemma 4.1 mean formula `E[F_g] = L y0^3 + 9 y0^2 d0 + y0 d0^2 P(g) + d0^3 N_3(g)` for three-`C` truths and distinct-offset `g`; Corollary 4.2 `P(g) <= 6`; Lemma 4.3 `N_3(g) = 1` iff `g` is a rotation of `S`; Lemma 4.4 concentration; Lemma 4.5 tournament completeness; (I-VAR) `Var(F_g) <= 500L` | [x10-cand3rest-506.md](x10-cand3rest-506.md) Sections 1–5 (audit FAIL→repairs R1–R5, re-audit PASS with repairs P1–P8 applied) | imported audited (repaired version; its ledger records it has not itself been re-audited since the repairs) |
| (I-REM) | `R1`/`R0` definitions and peak sets; open set `R_rem ∪ N_rem`; FFT context `O(nL log L)` | [x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Sections 0, 6–8 (independently audited; repairs R-1–R-6, R-F applied, not re-audited since) | imported audited at the repaired scope |
| (I-R1) | Lemma HC and its corollary `E|F|^3 <= 20000 (E F^2)^{3/2}` for degree-3 forms; Lemma 4.1 `Var(D_r) >= L/(524288 b_max)`; Lemma 4.2 `E|D_r - ED_r|^3 <= 20000 Var(D_r)^{3/2}`; Section 4.3 mean bounds `1/(4b_max) <= mu <= 4/b_max`; the `SVOTE`, `BLOCK_M` (fixed `M`), `A0`, `SS-FFT` obstructions; the open list of Section 0.3 | [x10-cand3-r1-506.md](x10-cand3-r1-506.md) (audited, repairs R-A1–R-A6 applied) + [x10-cand3-r1-audit-506.md](x10-cand3-r1-audit-506.md) | imported audited |

**Standard theorem used (stated with constant).**
(S1) Berry–Esseen, independent centred form, constant `1`: for
independent centred `X_1,...,X_m` with `sigma^2 = sum Var X_i > 0` and
`rho_i = E|X_i|^3`, `sup_x |Pr[(sum X_i)/sigma <= x] - Phi(x)| <=
sum rho_i / sigma^3` (as in the `R1` note Section 1; the iid form is the
special case).

No other external theorem is used. The elementary inequalities
`ceil(z) <= 4z/3` for `z >= 6`, `ln L <= 2 sqrt(L)` for `L >= 1`, and
`ln 2 > 69/100` (certified bracketing series, verifier [B]) are used
with these constants.

## 2. Setup

Fix `L >= max{2*10^11, 12021}` and `C_s >= 1`, so `n0 >= 3L` and
`n0 <= (4/3) C_s L(3+lnL)`. Fix `M = M(L) >= 2` and the lag partition of
`A_9` into `M` consecutive classes with sizes `b_min, b_max in
{floor((L-2)/M), ceil((L-2)/M)}`; `b_min >= b_max - 1` and
`b_min >= b_max/2` (for `b_max >= 2`; under `(G)` `b_max` is huge), and
`b_min >= 4` whenever
`b_max >= 5` (which holds under `(G)`). The anchor is `x = 9`.

The mirrors (imported audited, `R1` note Section 3.2 / audit Section 3):
`S = (9,3000,c0)`, `S' = (9,c0,3000)`, `c0 = L-3009`, are primitive
`A`-else three-`C` words in `R1` (`9 <= B0`, `3000, c0 in
(B0,L-B0)` for `L > 5009`); the `C`-sets are `{0,9,3009}` and
`{0,9,9+c0}`. Their gap order differs, so they are distinct oriented
truths. Let `J` be the class containing `3000` and `J'` the class
containing `c0`. Under `(G)`,

```
b_max <= (L-2)/M + 1 and b_max < L - 6009 = |c0 - 3000|,
```

(the second from `b_max <= (L-2)/2 + 1 = L/2 < L - 6009` for
`L > 12018`), so `J != J'`. Both `3000` and `c0`
lie in `A_9` (`3000 != L-9`, `c0 != L-9` for `L > 6009`), and every lag
of `A_9` has distinct offsets `{0,9,9+a}`, so (I-C3) Lemma 4.1 applies
literally to every lag in every class.

## 3. Theorem G

Let `D_r = S_J^{(r)}/b_J - S_{J'}^{(r)}/b_{J'}` per read
`r` (sizes `b_J, b_{J'} in [b_min,b_max]`), `Dbar` its average over the
`n0` reads, `mu = E[D_r]`, `sigma_bar^2 = Var(Dbar)`.

**3.1 Mean (imported audited, `R1` note Section 4.3, uniform in `M`).**
Under `S`: `1/(4 b_max) <= mu <= 4/b_max`; under `S'`: the same with
`-mu`. The derivation uses (I-C3) Lemma 4.1 per lag, Corollary 4.2
(`P <= 6`), the crude pair bounds `sum_{a in J} N_pair(a) <= 6`,
`sum_{a in J} N_pair(9+a) <= 9` (hence `pairsum_J <= 15`), the
cancellation of the `b_J N_pair(9)` term up to the residual
`|b_J - b_{J'}| <= 1` (absorbed by the displayed bounds), and
`82/225 >= 1/4`, `d0^3 + 15 y0 d0^2 <= 2` (verifier [A]).

**3.2 Variance and third moment (imported audited).**
`Var(D_r) >= L/(524288 b_max)` (Lemma 4.1: `b_min >= 4`,
`b_min >= b_max/2`), hence `sigma_bar^2 >= L/(524288 b_max n0)`, and
`E|D_r - ED_r|^3 <= 20000 Var(D_r)^{3/2}` (Lemma 4.2).

**3.3 Ratio.** By 3.1 and 3.2,

```
mu/sigma_bar <= (4/b_max) * sqrt(524288 b_max n0 / L)
              = 4 sqrt(524288 n0/(L b_max)).                            (R)
```

By `n0 <= (4/3) C_s L(3+lnL)`,

```
(R)^2 <= 16 * 524288 * (4/3) C_s (3+lnL)/b_max.
```

`(R) <= 1/8` iff `16*524288*(4/3) C_s(3+lnL)/b_max <= 1/64` iff
`b_max >= 1024*524288*(4/3) C_s(3+lnL) = (715827882 + 2/3) C_s(3+lnL)`,
which is implied by `(G)` (verifier [V]: `1024*524288 = 536870912` and
`(4/3)*536870912 = 715827882 + 2/3 < 715827883`).

**3.4 Berry–Esseen.** `n0 >= 3L >= 6*10^11 >= 640000^2 = 409600000000`
at `L >= 2*10^11`, so the error is at most `20000/sqrt(n0) <= 1/32`
(S1, iid form, with 3.2).

**3.5 Conclusion.** By 3.3, 3.4 and `Phi(-1/8) >= 7/16` (audited
(S3) of the `R1` note),

```
Pr_S[Dbar < 0] = Pr[(Dbar-mu)/sigma_bar < -mu/sigma_bar]
              >= Phi(-1/8) - 1/32 >= 7/16 - 1/32 = 13/32.
```

A successful output is `a0 in J`; since the output lies in an argmax
class, success implies `S_J/|J| >= S_{J'}/|J'|`, i.e. `Dbar >= 0`.
Hence

```
Pr_S[success] <= Pr_S[Dbar >= 0] = 1 - Pr_S[Dbar < 0] <= 19/32 < 7/8.
```

The mirror argument under `S'` is identical with `J` and `J'`
exchanged. Since `19/32 < 1 - 2^-3`, and at `B = L` the hypothesis
`n0 >= N_q` holds for `C_s := max(1, 15000 c_q)` by (I-NUP) (slice logic
of the `R1` note Section 7 / audit Section 7, imported), `(P-complete)`
on `R1` fails for every `GROW(M,C_W)` member. `[]`

Remark 3.6: the theorem uses only `b_max >= (G)` and `L >= 2*10^11`;
it is uniform in `C_W` (stage 2 is free) and in the partition's `M`.

## 4. Growing `M` versus the fixed-`M` threshold

### 4.1 The arithmetic of the escape point

Condition `(G)` in terms of `M`: since `b_max >= (L-2)/M`,

```
M <= (L-2)/(715827883 C_s (3+lnL))   implies (G).                        (G')
```

For `M = ceil(log2 L)`: `b_max >= (L-2)/log2 L >= L/(4 ln L)` for
`L >= 4` (`log2 L = lnL/ln2 <= 2 lnL` as `ln2 >= 1/2`, and
`(L-2) >= L/2` for `L >= 4`), so `(G)` holds once

```
L/(4 ln L) >= 715827883 C_s (3+lnL).                                     (G'')
```

At `L = 10^14 C_s` with `ln L <= 63` (as `ln(10^14 C_s) <= 32.3 + 30 < 63`
for `C_s <= 10^13`; more generally the boundary inequality
`10^14 >= 4T(3+T)715827883` holds for `T = ln L <= 185`; the verifier
checks the `C_s = 1` boundary `L = 10^14`, `ln L <= 42` with Fractions),
the left side is `>= 10^14/(4*63) = 3.97*10^11` and the right side
`<= 715827883 * 1 * 66 = 4.73*10^10`. The function
`L/(4 lnL) - 715827883 C_s(3+lnL)` is increasing for `L >= e^2`
(derivative `(lnL-1)/(4 ln^2 L) - 715827883 C_s/L >=
1/(8 lnL) - 715827883 C_s/L > 0` for `L >= 10^14 C_s`). Hence `(G)`
holds for `M = ceil(log2 L)` classes for all `L >= 10^14 C_s` whenever
`ln(10^14 C_s) <= 185` (in particular for every `C_s <= 10^13`), and in
general for all `L` at or above the root of `(G'')`.

So the `Theta(log L)`-class instance of route (c) is refuted by
Theorem G for `L >= max{10^14 C_s, 2*10^11}` (when
`ln(10^14 C_s) <= 185`; in general for `L >= max{L*(C_s), 2*10^11}`,
`L*(C_s)` the root of `(G'')`).

### 4.2 Class size `Theta(log L)`: the pairwise bound is vacuous

If `b` denotes the *class size* (the reading of the `R1` note Section 7,
`b = omega(1)`, `M = L/b`), then `b_max = b` and `(R)` gives

```
mu/sigma_bar <= 4 sqrt(524288 n0/(L b))
             <= 4 sqrt(524288 * (4/3) C_s (3+lnL)/b).
```

This is an *upper* bound on the ratio. To see that it is vacuous (does
not prove the ratio small) at class size `Theta(log L)`, use
`n0 >= C_s L(3+lnL)` in `(R)`:

```
(R)^2 >= 16*524288*C_s*(3+lnL)/b_max >= 16*524288*C_s*ln2
      >= 16*524288*C_s*(69/100) = 5788139.52 C_s >= 1
```

for `b_max = ceil(log2 L)` (`(3+lnL)/log2L >= ln2`, `ln2 > 69/100`).
So the proved bound is `>= 1` at class size `Theta(log L)`: it gives no
obstruction. The same arithmetic shows `(G)` can never hold at class
size `ceil(log2 L)`: `b_max/(3+lnL) <= 2/ln2 < 2.9 < 715827883 C_s`
(verifier [B]: `ln2 > 69/100`). The argmax question at class size
`Theta(log L)` is therefore **open** (item 1 of Section 0.4), exactly as
the `R1` note Section 7 records; this note adds nothing in either
direction there.

More generally, `(R)^2 >= 8388608 C_s lnL / b_max` (as
`16*524288 = 8388608` and `n0 >= C_s L lnL`), so the proved bound is
provably `>= 1` whenever `b_max <= 8388608 C_s lnL`: the pairwise bound
cannot obstruct there.

**Raw versus normalized sums.** Definition GROW compares the
normalized sums `S_J/|J|`, as `BLOCK_M` does. If the classes are
compared by their **raw** sums `S_J` and have equal size `b_J = b_J'`
(otherwise the per-lag constant `L y0^3 + 9 y0^2 d0` does not cancel:
at `L >= 222153` it alone exceeds `d0^3 + 15y0d0^2`), the spike class has
mean excess at least `98/135` (not `d0^3/b_J`) while the difference
variance lower bound is only `b_max L/524288` (the monomial count of
Lemma 4.1 without the `1/b` normalization), so

```
mu/sigma_bar <= (d0^3 + 15 y0 d0^2) sqrt(524288 n0/(b_max L))
              <= 862 sqrt(C_s (3+lnL)/b_max),
```

which is `<= 1/8` when
`b_max >= 64*524288*(3479/3375)^2*(4/3) C_s(3+lnL) > 47537714 C_s(3+lnL)`
(verifier [V]). Neither the raw nor the normalized form is settled at
class size `Theta(log L)`.

## 5. Computation kinds and the word-packed refinement

### 5.1 Kinds (i)–(iii)

Imported from the `R1` note Section 0.2 / Theorem X: (i) `M` classes by
per-class scans cost `Theta(M n L)` (each read's window sums over one
class cost `Theta(L)`); (ii) per-read radix-2 FFT costs `Theta(nL log L)`
(standard operation count for the named FFT kind, context (I-REM)
Section 8); (iii) sparse enumeration costs `Theta(nL^2)` worst case
(all-`C` reads: `|A_r| = |C_r| = L`).

### 5.2 Kind (iv): word-packed bit-parallel evaluation (new here)

**Model.** Word-RAM as in Section 0, with word size `w = Theta(log(nL))`
bits, and in addition unit-cost bitwise boolean operations (`AND`, `OR`,
`XOR`, `NOT`), shifts by an arbitrary number of bits, and `popcount`
(if `popcount` is not a primitive it is computed in `O(log w)` word
operations; every constant below is then divided by `1+log w`).

**Lemma W (proved here).** *For one read `y`, with `u in {0,1}^L`,
`u_i = 1[y_i = C]`, and any lag set `D subset of A_9`, the exact values
`(F_a(y))_{a in D}` are computable in `O((1+|D|) L/w)` word operations;
over `n` reads, `O((1+|D|) n L/w)`. In particular `O(nL)` for
`|D| = O(w)` when `popcount` is a primitive (and `O(nL)` for
`|D| = O(w/(1+log w))` when it costs `O(log w)`).*

*Proof.* Build `v = u AND (u shifted by 9)` in `O(L/w)`. For each
`a in D`, `F_a = popcount(v AND (u shifted by 9+a))`: shifting takes
`O(L/w)`, the AND and popcount `O(L/w)`. Sum over `a`. `[]`

Consequences (exact):

- the refinement stage of route (c) at class size `b = O(w)`
  (popcount primitive) is inside the `O(nL)` budget (positive result:
  the last step of the route is affordable);
- all `M` class sums need every one of the `L-2` lags: kind (iv) costs
  `Theta(n L^2/w)` (the per-lag cost times `L`), over budget by the
  unbounded factor `L/w`;
- no kind (i)–(iv) computes `M(L) = omega(1)` class sums in `O(nL)`.

### 5.3 Stage 2: exact refinement versus word packing

If stage 2 refines the winning class of size `s = L/M` by computing exact
`Fbar_a` for all its lags on `m` reads, its work is `m s L`; the budget
`C_W n L` allows

```
m <= C_W n0/s <= (4/3) C_W C_s (3+lnL) M.                                (BUD)
```

Without word packing (`s` lags, each an `O(L)` scan per read) at
`s = Theta(log L)` and `m = n0` this is `Theta(nL log L)`: over budget.
With kind (iv) (Lemma W) the per-read cost is `O(L)` for `s <= c w`,
so `m = n0` is affordable, and then the refinement
also succeeds statistically for large `C_s`:

**Lemma R (word-packed refinement succeeds for large `C_s`; proved
here).** *Suppose the winning class `J` has size `s >= 2` and contains
the spike `a0`, `s <= c w`, and*

```
C_s^2 (3+lnL)^2 >= 8(s-1) * 531444 * (2000)^2 / Delta^4,
Delta = 98/135.                                                          (R2)
```

*Then the argmax of `Fbar` over `J` equals `a0` with probability at least
`7/8`.*

*Proof.* For `a in J`, `a != a0`: `D_a = Fbar_{a0} - Fbar_a` has
`E D_a >= Delta` (Section 0.1: `N_3(a0) = 1`, `N_3(a) = 0`,
`P(a) <= 6`) and, over the `m = n0` reads,
`E|D_a - E D_a|^4 <= (531444/n0^2)(2000L)^2` (Lemma HC corollary
`E|X-EX|^4 <= 9^6 Var^2` per read, `Var <= 2000L` by (I-VAR), and the
average's 4th moment bound). Markov:
`Pr[D_a <= 0] <= 531444(2000L)^2/(n0^2 Delta^4)`. Union over `s-1`
competitors gives `(s-1) 531444 (2000)^2/(C_s^2(3+lnL)^2 Delta^4) <= 1/8`
by `(R2)`. `[]`

In particular `(R2)` holds with `C_s = 10^6`, `s = ceil(log2 L)` for
`ln L >= 100`; the verifier checks the arithmetic
`8*531444*(2000)^2 = 17006208000000` and
`Delta^4 = 92236816/332150625`. So the refinement is not the
obstruction: with word packing it is `O(nL)` and statistically
sufficient for large `C_s`, given a correct winning class. The
obstruction is the class-sum computation (Section 5.1–5.2) and the
argmax (Theorem G).

## 6. What is not proved

No statement is made here about:

- the argmax over many classes at `b_max < 715827883 C_s(3+lnL)`,
  including class size `Theta(log L)`: neither success nor failure;
- an `O(nL)` computation of `M(L) = omega(1)` class sums by any method
  outside kinds (i)–(iv);
- stage 2 rules outside exact refinement and word packing;
- `B > L`, `R0`, `N_rem`, `(P-sound)` beyond its imported slice statement;
- any general word-RAM lower bound, and any milestone completion.

The `SS-FFT` tradeoff of the `R1` note is imported as context and not
re-proved; this note's Theorem G is disjoint from it (it fixes no FFT
stage and allows exact class sums).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_cand3_r1_growing.py` (standard
library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness).

It checks:

- [A] the channel constants: `d0 = 14/15`, `d0^3 = 2744/3375`,
  `6y0d0^2 = 98/1125`, `d0^3 - 6y0d0^2 = 98/135`,
  `d0^3 + 6y0d0^2 = 3038/3375`, `15y0d0^2 = 49/225`,
  `82/225 >= 1/4`, `(d0^3 + 15y0d0^2) <= 2`;
- [B] certified rational brackets `69/100 < ln 2 < 7/10` (atanh
  series with rational tail bound) and `2/ln2 < 29/10 < 715827883`;
- [V] the ratio arithmetic: `16*524288 = 8388608`,
  `1024*524288 = 536870912`,
  `(4/3)*536870912 = 715827882 + 2/3 < 715827883`,
  `640000^2 = 409600000000`, `3*2*10^11 >= 640000^2`, and the finite
  boundary instance `L = 10^14`, `C_s = 1`, `M = ceil(log2 L)`:
  `ln(10^14) < 42` (from `e > 12/5`, `(12/5)^3 > 10`) and
  `10^14/(4*42) >= 715827883*(3+42)`, plus the monotonicity margin
  `1/(8*42) >= 715827883/10^14`; `L >= 4` and `(L-2) >= L/2` at
  `L = 10^14`; the raw-sum coefficient
  `64*524288*(3479/3375)^2*(4/3) > 47537714` and
  `(3479/3375)^2*524288*(4/3) <= 862^2`;
- [H] the hypercontractivity constants used: `9^6 = 531441`,
  `27^3 = 19683 <= 20000`, and the Lemma R arithmetic
  `8*531444*(2000)^2 = 17006208000000`,
  `(98/135)^4 = 92236816/332150625`, and the instance of `(R2)` at
  `C_s = 10^6`, `ln L = 100`, `s = 145`;
- [C] finite instances at `L = 10000`: for both mirrors `S` and `S'`:
  `R1` gap inequalities, `Pk = {9}`, `C`-set non-invariance (hence
  primitivity for these `A`-else words), `N_3(3000) = 1` and
  `N_3(6991) = 0` under `S` (and symmetrically under `S'`) by exhaustive
  rotation comparison, the class separation `3000` vs `6991` for
  `M in {2,3,4}`, and `b_max < L-6009` for `M in {3,4}` (and for
  `M = 2` at `L = 12021`).

Recorded output 2026-12-13 (55 checks after R-B8, all passing):

```
OK: all x10-cand3-r1-growing checks passed (55 checks)
```

(Full line-by-line output is reproduced by running the verifier.)

## 8. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
  route (c) for the `R1` subcase of the three-`C` remainder from the
  audited `R1` note: growing-class exact sums with an argmax and a
  refinement inside the winning class. Either a full `O(nL)` worst-case
  procedure with a complete proof of `(P-complete)` on `R1` and
  `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`, or an exact
  obstruction on the mirrors `S = (9,3000,L-3009)`,
  `S' = (9,L-3009,3000)` at `B = L`, `u = 3`; and: why does a growing
  number of classes escape `BLOCK_M`, or why not?
- **Result.** Theorem G: `BLOCK_M` extends to `M = M(L)` classes: for
  `b_max >= 715827883 C_s(3+lnL)` (Theorem G condition `(G)`), every
  estimator with exact normalized class sums (free), argmax class and
  arbitrary in-class stage 2 succeeds with probability at most
  `19/32 < 7/8` on each mirror at `n0`, `u = 3`, `B = L`. A growing
  number of classes does **not** escape while `b_max` is that large:
  the escape needs `M` essentially linear in `L` (class size
  `O(C_s log L)`), where the class sums are the full profile and no
  known exact kind computes them in `O(nL)`; at class size
  `Theta(log L)` the pairwise bound is vacuous and the argmax is open.
  Word-RAM accounting: kinds (i)–(iii) cost `Theta(MnL)`,
  `Theta(nL log L)`, `Theta(nL^2)`; the new word-packed kind (iv)
  computes any `O(w)` lags in `O(nL)` (so the refinement at
  class size `Theta(log L)` is affordable) but all class sums in
  `Theta(nL^2/w)`. Lemma R: word-packed refinement of the winning class
  (size `s <= c w`) on all `n0` reads succeeds with
  probability `>= 7/8` whenever
  `C_s^2 (3+lnL)^2 >= 8(s-1)*531444*(2000)^2/Delta^4`.
  No procedure is found; `R_rem ∪ N_rem` remains open as in Section 0.4.
  No general lower bound claimed; milestone 2 not achieved.
- **Epistemic class.** Research note: Theorem G is proved here from
  imported audited lemmas (`R1` note Lemmas 4.1–4.2, HC, mean bounds) at
  their audited scopes plus standard Berry–Esseen with constant `1`;
  finite verifier evidence for the listed constants and instances only;
  **not yet independently audited**; no kernel check; no milestone
  completion.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the
  obstruction at the slice `B = L`, `u = 3` (failure there refutes
  `(P-complete)`); primitive singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*`, Definition P/V and the word-RAM
  model as imported / stated; the word-packed kind (iv) assumes the
  stated bit-operation model.
- **Evidence.** Sections 2–5; verifier output in Section 7 (exact
  checks, integers/Fraction only); `scripts/check-research-docs.py`
  passes on this branch (recorded at commit time).
- **Failed approaches.** The positive route: computing `M(L)` exact
  class sums within `O(nL)` by per-class scans (`Theta(MnL)`), per-read
  FFT (`Theta(nL log L)`), sparse enumeration (`Theta(nL^2)`), or word
  packing (`Theta(nL^2/w)`) all fail by unbounded factors; the argmax
  over `Theta(log L)` classes is refuted (Theorem G) before any of them
  is needed. Earlier failed routes not repeated: `SVOTE`,
  `SPARSE-EXACT`, `BLOCK_M` (fixed `M`), `A0`, scoped `SS-FFT` (audited
  `R1` note); uniform-`C` voting and adaptive uniform-`C` shortlists
  (`x10-cand3-r1-next-506.md`, unaudited); bounded-anchor voting and
  two-block aggregation (remainder note Theorems E–F).
- **Recommended next packet.** Either (a) the argmax-over-many-classes
  analysis at class size `Theta(log L)` (a maximum over correlated class
  sums; the pairwise bound is vacuous there), together with a new
  `O(nL)` computation kind for `M(L) = omega(1)` class sums, or (b) a
  delimited word-RAM lower bound separating `O(nL)` from `O(nL log L)`
  for the anchored profile, or (c) the exact-refinement-free stage 2
  (word-packed refinement is `O(nL)` at class size `Theta(log L)`:
  whether it makes the full route work with an `O(nL)` class-sum kind is
  open).
- **Branch and commit.** `research/506-s50-r1c-20261213`, based on
  `origin/optimal-noisy` at `7bbca9c1`; commits signed (Otto Jung, GPG
  `-S`, co-authored-by the managed agent identity); pushed to origin
  (verified with `git ls-remote`); no merge into `main`; no GitHub post.
