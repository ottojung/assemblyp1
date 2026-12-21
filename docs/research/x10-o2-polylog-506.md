# The polylog factor of the `SQ` threshold `h*(L)`: the block-intersection algorithm at the sharp scale matches the audited lower bound (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; the polylog factor of the `SQ`
uniform-ensemble threshold `h*(L)` is closed up to constants, the exact
constants and the minimax/worst-case threshold are not.** Session 50,
2026-12-21, branch `research/506-s50-o2polylog-20261221`, based on
`origin/optimal-noisy` at `51f45589`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`,
`(PSOUND)`, `X8'`, `O2` and milestone 2 remain open; no leaf is upgraded.**
Independently audited (2026-12-21):
[x10-o2-polylog-506-review.md](x10-o2-polylog-506-review.md), overall
**PASS with repairs** `R-O2PL-1..5`; the repairs are applied below with
dated notes. The support-recovery half `(DET)`/`(MAR)`/guard/`(I)` is not
addressed.

This note works the recommended next packet (a) of
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) §Ledger ("close the
polylog factor of `h*(L)`: an identification-based lower bound ... or an
improved algorithm reaching `h^alpha (log h)^{1-alpha}`"), in the repaired
form of `R-O2T-1..9`
([x10-o2-threshold-506-review.md](x10-o2-threshold-506-review.md)). It
does not reopen any recorded failed approach and does not use the
withdrawn fixed-truth theorem of [x10-o2-qs-506.md](x10-o2-qs-506.md)
(`R-O2Q-6`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite check:
[`verify_506_x10_o2_polylog.py`](verify_506_x10_o2_polylog.py) (standard
library only; exact `int`/`Fraction` arithmetic; no floating point in any
decision; no randomness; every block fatal; the final count is pinned; a
mutation block requiring real checks to fail on semantically changed
inputs). It checks finite instances and exact arithmetic only; it checks
no analytical proof of this note.

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | Close the polylog factor of `h*(L)`: an identification-based lower bound or an improved algorithm; the exact threshold or the exact obstruction | **CLOSED UP TO CONSTANTS by an improved algorithm.** Theorem 2.4 runs the block-intersection algorithm at the scale `p = floor(log_4 h) - floor(log_4 log_4 h)` that witnesses the lower bound of the audited Lemma 2.1; its expected cost is `O(h^alpha (log h)^{1-alpha})` and its success is at least `1 - 9e^{-8} - o(1) > 0.99` on the uniform ensemble. With the imported audited impossibility (Theorem 3.1 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md)) this pins `h*(L) = Theta((L/(log L)^{1-alpha})^{1/alpha})` (Theorem 3.2), so the exponent of `log L` in `h*(L)` is exactly `(1-alpha)/alpha = 26.0268...`. The exact constants and the minimax/worst-case threshold remain **OPEN**. |
| 2 | If that fails, an adaptive `SQ` lower bound or a comparison-augmented algorithm/lower bound | **NOT NEEDED (item 1 succeeded); not reopened.** Both remain **OPEN** as recorded in [x10-o2-threshold-506.md](x10-o2-threshold-506.md) §5. |
| 3 | State exactly what is proved and what remains for `O2` | **DELIVERED** in Section 4 and the Ledger. `O2` stays **OPEN**: no branch is constructed, `(P-complete)` and `(P-sound)` on `R2_open` are untouched, and everything here is the `SQ` subset-query model on the uniform-truth ensemble, not the minimax threshold. |

Nothing open is called proved. No lower bound for general `O(nL)` word-RAM
algorithms is claimed; the lower bound used is the audited subset-query
bound of [x10-o2-mid-506.md](x10-o2-mid-506.md) Theorem 5.3, in the
query-only model of its Definition 5.1 (`R-O2M-4`).

Labels: **proved** is a mathematical argument in this note; **imported
audited** is a statement of a merged note with its recorded audit status;
**computed exact** is a finite exact computation, evidence for the listed
instances only; **computed float** is displayed for orientation only and is
never a decision; **open** means no proof.

## 1. Setting, notation and imports

### 1.1 Benchmark and interfaces (imported audited)

`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton.
Reads are `n` iid oriented uniform-start length-`L` windows of `S`, each
coordinate independently substituted with probability `1/20`:
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; `q_S` is the one-read law.
`N*(B,L,delta)` is the minimax requirement with a comparator that knows
`B` but not `h` ([composition3-promise-506.md](composition3-promise-506.md)
§1, **imported audited**). Definition V and Definition P are ibid. §3.2,
**imported audited**.

The residual band is `R2 = {S in C_506 : ceil(6L/5) <= h < K}`,
`K = K(L) = ceil(L sqrt(V^L))`, `V = 3307/3136`, and
`R2_open = R2 \ (W_band u H_gamma3)` at `L >= 400`
([r2-open-506.md](r2-open-506.md) §1.2, repaired form `R1-R4`, **imported
audited**). `R2_small = R2_tri^m` is the subclass with every component of
`G_tau` of size at most `3` and diameter at most `2`,
`tau = 8L/25 - 1`, with arbitrary window multiplicities `m_w >= 1`
([r2-sup5-506.md](r2-sup5-506.md) §1.2, [r2-sup3-506.md](r2-sup3-506.md)
§1.1, **imported audited with repairs**).

### 1.2 The subset-query model and the audited lower bound (imported audited)

`SQ` ([x10-o2-mid-506.md](x10-o2-mid-506.md) §5, Definition 5.1, repaired
by `R-O2M-4`, **imported audited**): preprocessing sees the middle profile
`Z` at `O(hL)` word-RAM time and space; the query phase accesses `Z` only
through queries `(P,w)`, `P subseteq [d]`, `d = L - 2`, `w in Sigma^{|P|}`,
whose answer is the set of indices `{x : z_x|_P = w}` and whose cost is
`|P|` plus the size of that answer; the query positions are oblivious
(they may depend on the read middle `m` and public coins, not on the
answers); the output is an index in `Z_h`; success is output `= x*`.

The lower bound is Theorem 5.3 of [x10-o2-mid-506.md](x10-o2-mid-506.md)
(**imported audited**, `R-O2M-4`; its `+1/h` guess term is used as
audited, `R-O2Q-6`): for a uniformly random circular truth `g` of length
`h`, every `SQ` algorithm of expected total cost `C` has

```
P(success) <= C * max_{0 <= p <= d} (19/20)^p / ( p + (h-1) 4^{-p} ) + 1/h .   (5.3)
```

Its sharp maximum is Lemma 2.1 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md)
(repaired by `R-O2T-1`, **imported audited**): for `h >= 16` and
`d >= floor(log_4 h)`,

```
(1/8) h^{-alpha} s^{alpha-1}
      <= max_{0 <= p <= d, p integer} (19/20)^p/(p + (h-1)4^{-p})
      <= 2 h^{-alpha} s^{alpha-1},          s = log_4 h,          (2.1)
```

with `alpha = log_4(20/19)`. The lower-bound witness of its proof is
exactly

```
r = floor(log_4 s),      p = floor(s) - r                              (2.2)
```

(the proof of Lemma 2.1 at lines 183-189 of
[x10-o2-threshold-506.md](x10-o2-threshold-506.md)). The consequent
impossibility is Theorem 3.1 there (**imported audited**): for `L >= 400`,
`h in R2`, `C = c'L`, every `SQ` algorithm of expected total cost `C` has
`P(success) <= 2 c' L h^{-alpha} (log_4 h)^{alpha-1} + 1/h + o(1)`.

The agreement bounds of the audited Theorem 3.2 proof are also imported
(**imported audited**, `R-O2T-4..6`): for a fixed block `P` of `p`
positions, `P(agree on P) <= 2^{-p}`, with the exact value `4^{-p}` when
the two middle supports are disjoint (Corollary 4.2); the sum over
non-source indices of the two-block agreement probability is at most
`h 4^{-2p} + p^2 2^{-2p}` (`R-O2T-5`); and

```
E|A_i| <= h 4^{-p} + p^2 2^{-p} + (19/20)^p.                          (2.3)
```

(`R-O2T-6`). The source Chernoff bound is
`P(Bin(t,p_s) <= 1) <= e^{-(mu-1)}(1+mu)` with `mu = t p_s`
(`R-O2T-3`, **imported audited**).

### 1.3 What is not repeated

Recorded failed approaches are not retried: the fixed-point contraction,
the constant-cap mass interface, the two non-search interfaces, the
sub-read branches, the score self-check, the marginal-Eulerian interface,
the Eulerian support step, the A-family exact-window search (inconclusive,
not refuted, `R-O2A-5`), the exact-lookup middle interface, the
distance-query exact normalizer, the capped range-DFS trie, the
fixed-truth averaging route (`R-O2Q-6`), and the adaptive union-bound
route ([x10-o2-threshold-506.md](x10-o2-threshold-506.md) §5).

## 2. The block-intersection algorithm at the sharp scale

Throughout `s = log_4 h` (real), `alpha = log_4(20/19)`,
`d = L - 2`, `h in R2`, `L >= 400`.

**Definition 2.1 (`BLK-SHARP`).** Put `r = floor(log_4 s)`,
`p = floor(s) - r`, `t = ceil(8(20/19)^p)`. Let `B_0,...,B_{t-1}` be
disjoint blocks of `p` consecutive positions in `[d]`. Query
`(B_i, m|_{B_i})` for all `i`, give one vote to each index in the answer,
and output an index of maximum vote (uniformly among ties).

This is the algorithm of Theorem 3.2 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md)
with the block length changed from `ceil(log_4(2h))` to the lower-bound
witness (2.2) of Lemma 2.1.

**Lemma 2.2 (`p` is in range). [proved]** If `L >= 400` and `h in R2`,
then `0 <= p <= s <= d`.

*Proof.* `h in R2` gives `h >= 6L/5 >= 480`, so `s = log_4 h > 4` and
`floor(s) >= 4`; `r = floor(log_4 s) <= log_4 s < s`, so
`p >= s - log_4 s - 1 >= 0` (as `4^{s-1} >= s` for `s >= 2`). And
`p <= floor(s) <= s <= d` by Lemma 2.2 of
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) (**imported audited**,
`R-O2T-2`). `[]`

**Lemma 2.3 (the sharp-scale bounds). [proved from imported audited (2.1), (2.3)]**
For `h in R2`, with `p` as in (2.2):

```
p <= s - log_4 s + 1,      h 4^{-p} <= 4 s,      t <= 9 (20/19) h^alpha s^{-alpha}.
```

*Proof.* `floor(s) <= s` and `r >= log_4 s - 1` give the first display.
Then `h 4^{-p} <= 4^{s - p} <= 4^{log_4 s + 1} = 4 s`. For the third,
`(20/19)^p <= (20/19)^{s - log_4 s + 1} = (20/19) h^alpha s^{-alpha}`, and
`t = ceil(8(20/19)^p) <= (9/8) 8 (20/19)^p` because `8(20/19)^p >= 8`. `[]`

**Theorem 2.4 (matching algorithm). [proved from imported audited (2.1), (2.3), (5.3) machinery]**
Let `L >= 400`, `h in R2`, `p = floor(s) - floor(log_4 s)`, `t = ceil(8(20/19)^p)`,
and suppose `t p <= d`. Then `BLK-SHARP` has expected cost at most

```
t (p + 4s + 2) <= 57 h^alpha s^{1-alpha} = O(h^alpha (log h)^{1-alpha})
```

and success probability at least `1 - 9e^{-8} - o(1) > 0.99` on the uniform
ensemble, and hence at least `1 - 9e^{-8} - o(1)` on its conditioning to
`C_506 cap R2_small`.

*Proof.*
*Source votes.* The blocks are disjoint, so the number of source votes is
`Bin(t,(19/20)^p)`; `mu = t(19/20)^p >= 8` by `t >= 8(20/19)^p`; by
`R-O2T-3` the source has at most one vote with probability at most
`e^{-(mu-1)}(1+mu) <= 9e^{-7} < 0.05`.
*False two-vote indices.* For `x != x*`, a vote from blocks `i` and `j`
requires agreement on `B_i u B_j`, `|B_i u B_j| = 2p`; by `R-O2T-5` the sum
over `x` of that probability is at most `h4^{-2p} + p^2 2^{-2p}`, and
there are `C(t,2) <= t^2/2` pairs. Using Lemma 2.3 and
`t^2 <= 64(20/19)^{2p+2}`:

```
C(t,2) h 4^{-2p} <= 32 (20/19)^2 h^{2alpha} s^{-2alpha} * 16 s^2 / h
                 = 512 (20/19)^2 h^{2alpha-1} s^{2-2alpha} -> 0,
C(t,2) p^2 2^{-2p} <= 32 p^2 (20/19)^{2p} 4^{-p}
                 = 32 p^2 (100/361)^p -> 0,
```

since `2alpha < 1` and `100/361 < 1`.
*Answer size.* By (2.3), Lemma 2.3 and `p^2 2^{-p} + (19/20)^p <= 2`:
`E|A_i| <= 4s + 2`.
*Cost.* `p + 4s + 2 <= 6s` for `s >= 2`, so
`t(p + 4s + 2) <= 9(20/19) h^alpha s^{-alpha} * 6s
<= 54(20/19) h^alpha s^{1-alpha} <= 57 h^alpha s^{1-alpha}`.
*Success.* On the event that the source has at least two votes and no
other index has two, the source is the unique maximum and the output is
`x*`; its complement has probability at most `9e^{-8} + o(1)`.
*Conditioning.* With `E = C_506 cap R2_small` and `psi = o(1)` as in
Section 1.4 of [x10-o2-threshold-506.md](x10-o2-threshold-506.md)
(**imported audited**, `R-O2T-2`), `P(success | E) >= (P(success) - psi)/(1 - psi)`.
`[]`

R-O2PL-2 (audit, 2026-12-21). The source-vote chain displayed gives
`e^{-(mu-1)}(1+mu) <= 9e^{-7} < 0.05`, not `9e^{-8}`. The stated `9e^{-8}`
is still correct but needs one more line: `(1-q)^{t-1} <= e^{-(t-1)q} =
e^{-mu+q}` with `q = (19/20)^p = mu/t`, so the failure is at most
`e^{-mu+q}(1+mu) <= 9e^{-8}(1+o(1))` because `mu >= 8` and `q -> 0`. The
audit verifier checks the exact binomial tail against `9/2.72^8` at
`p = 2..20` and `p = 61`, and that the crude chain cannot give `9e^{-8}`
(`9/2.71^7 > 9/2.72^8`).

R-O2PL-3 (audit, 2026-12-21). The display `t^2 <= 64(20/19)^{2p+2}` is
false: at `p = 1`, `t = 9` and `81 > 64(20/19)^4` (the audit verifier
checks `81*19^4 > 64*20^4`). Lemma 2.3 gives `t^2 <= 81(20/19)^{2p}`; with
it the first display reads
`C(t,2) h 4^{-2p} <= 40.5 (20/19)^{2p} h 4^{-2p}
 = 648 h^{2alpha-1} s^{2-2alpha} -> 0`, so the conclusion is unchanged.

R-O2PL-4 (audit, 2026-12-21). The display `32 p^2 (100/361)^p` drops a
factor: with `t^2/2 <= 32(20/19)^{2p+2}` the term is
`32(20/19)^2 p^2 (100/361)^p -> 0`. The conclusion is unchanged.

**Remark 2.5 (where the gain comes from). [proved]** The audited algorithm
uses `p = ceil(log_4(2h)) >= s`, where `h 4^{-p} <= 1/2` but
`t >= 8(20/19)^s = 8h^alpha`, so its cost is `Theta(h^alpha s)`. At the
sharp scale `p = s - log_4 s + O(1)` the number of queries drops by
`s^{-alpha}` while the answer size rises only to `O(s)`; the product is
`s^{1-alpha}`. The audited lower bound (2.1) is attained by this `p`, so
no further log-power can be gained in the exponent: the cost scale
`h^alpha s^{1-alpha}` is the one on both sides.

## 3. The threshold `h*(L)` is pinned

**Definition 3.1 (`h*(L)`, imported definition).** For `L >= 400`, as in
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) §3.4:

```
h*(L) = max { h in R2 : some SQ algorithm of expected cost <= L
             has success >= 1/2 on the uniform ensemble conditioned
             on C_506 cap R2_small }.
```

**Theorem 3.2 (polylog factor closed). [proved from Theorem 2.4 and the imported audited Theorem 3.1]**
There are constants `c_1, c_2 > 0` and `L_0` such that for every
`L >= L_0`,

```
c_1 ( L / (log L)^{1-alpha} )^{1/alpha}
      <= h*(L) <=
c_2 ( L / (log L)^{1-alpha} )^{1/alpha}.
```

Hence the exponent of `log L` in `h*(L)` is exactly
`(1-alpha)/alpha = 1/alpha - 1 = 26.0268...` (computed float; the
statement is the two-sided `Theta`), and the polylog factor of
[x10-o2-threshold-506.md](x10-o2-threshold-506.md) Remark 3.5 is closed up
to a multiplicative constant.

*Proof.*
*Lower bound.* Let `s_L = log_4 L` and
`h = floor((L/(57 s_L^{1-alpha}))^{1/alpha})`. For `L` large, `h >= 6L/5`
(as `1/alpha > 1`) and `h < K(L)` (as `h = O(L^{1/alpha} s_L^{-(1-alpha)/alpha})`
and `K(L) = L V^{L/2} = L 4^{0.0775... L}` dominates every fixed power of
`L`), so `h in R2`. Also `s = log_4 h <= s_L`, since `h <= L`. Then
`h^alpha s^{1-alpha} <= (L/57) s_L^{alpha-1} s_L^{1-alpha} = L/57`, so
`57 h^alpha s^{1-alpha} <= L`, hence `t p <= t(p+4s+2) <= L` by Theorem
2.4, and Theorem 2.4's success exceeds `1/2`. Thus
`h*(L) >= h >= c_1 (L/s_L^{1-alpha})^{1/alpha}`.
*Upper bound.* Let `h = h*(L)`. Success `>= 1/2` at cost `<= L` and the
imported audited Theorem 3.1 with `C = L` give
`1/2 <= 2 L h^{-alpha} s^{alpha-1} + 1/h + o(1)`, so for `L` large
`h^alpha <= 4 L s^{alpha-1}(1+o(1))`. Since `s^{alpha-1} <= 1` this gives
`h <= (4L)^{1/alpha}(1+o(1))`, hence `s = log_4 h <= (1/alpha)(1+s_L) + O(1)`
with `s_L = log_4 L`. Substituting,
`h^alpha <= 4L ((1/alpha)(1+s_L))^{alpha-1}(1+o(1))`, so
`h <= c_2 (L/s_L^{1-alpha})^{1/alpha}`.
`[]`

R-O2PL-1 (audit, 2026-12-21). The lower-bound witness does not satisfy
`h <= L`, so the line `s <= s_L, since h <= L` is false: with `s_L < 50`
and `alpha < 1/27`, `(L/s_L)^{1-alpha} > 57` at `L = 10^30` (exact:
`10^{780} > 57^{27} 50^{26}`), hence
`h = floor((L/(57 s_L^{1-alpha}))^{1/alpha}) > L`. The theorem statement
survives with a corrected witness: let
`u = floor((1/alpha)(s_L - log_4 57 - (1-alpha) log_4 s_L - 3))` and
`h = 4^u`. Then `u <= s_L/alpha`, so
`4^{alpha u} u^{1-alpha} <= (L/57)(1/alpha)^{1-alpha}/64 < L/57`
(as `(1/alpha)^{1-alpha} < 28` and `28/64 < 1`), hence
`57 h^alpha u^{1-alpha} <= L`; `h >= 6L/5` and `h < K(L)` for large `L`;
and `h >= c_1 (L/s_L^{1-alpha})^{1/alpha}` with
`c_1 = 4^{-3/alpha-1} 57^{-1/alpha} > 0`. The `t p <= d` line also needs
one step: `t p <= t(p+4s+2) - (4s+2) <= L - 2` since `t >= 1`. The audit
verifier certifies the explicit instance `L = 10^30`, `u = 1100`
(`57^28 4^{28*41} 1100^27 <= (10^30)^28`, `5*4^1100 >= 6*10^30`,
`120*1100 < 10^30`, `2^2121 49^26 > 10^675`).

**Remark 3.3 (the constants are not pinned). [open]** Theorem 3.2 gives only
`Theta`. The explicit constants carried by the proofs are far apart: the
algorithm succeeds at cost at most `57 h^alpha s^{1-alpha}`, while the
impossibility needs `C <= (1/5) h^alpha s^{1-alpha}` (from (2.1) with the
upper constant `2`: `P(success) <= 2C h^{-alpha}s^{alpha-1} + 1/h`, so
`C <= (1/5)h^alpha s^{1-alpha}` makes the bound at most `2/5 + 1/h < 1/2`
for `h >= 11`). The constant window is `57 * 5 = 285`. The exact constant
of `h*(L)` is **OPEN**.

**Remark 3.4 (what the closure does not decide). [open]** (i) The
minimax/worst-case threshold: `Q_s` is unbounded on `R2_small`
(Theorem 3.2 of [x10-o2-qs-506.md](x10-o2-qs-506.md), repaired by
`R-O2Q-1..4`; see also `R-O2Q-8`), and the algorithm's cost is
average-case over the uniform ensemble. (ii) Adaptive `SQ` and the
comparison-augmented model ([x10-o2-threshold-506.md](x10-o2-threshold-506.md) §5).
(iii) The branch: `(SUP')` on `R2_open`, `(P-complete)`, `(P-sound)`,
support recovery, `X8'`, `O2`.

## 4. What remains, exactly

1. **The exact constants of `h*(L)`** in the `SQ` uniform-ensemble model:
   **open** (Remark 3.3).
2. **The minimax/worst-case threshold**: **open**, because `Q_s` is
   unbounded on `R2_small` and `BLK-SHARP`'s cost is average-case
   (Remark 3.4).
3. **Adaptive `SQ` and comparison-augmented queries**: **open**, as
   recorded ([x10-o2-threshold-506.md](x10-o2-threshold-506.md) §5); this
   note gives no new bound there.
4. **The branch**: `(SUP')` on `R2_open`, `(P-complete)`, `(P-sound)`,
   support recovery `(DET)`/`(MAR)`/guard/`(I)`, `X8'` and `O2` remain
   **open**. This note constructs no branch.

## 5. What is proved, imported, finite, open

**Proved here.** Lemma 2.2 (`p` in range); Lemma 2.3 (sharp-scale bounds);
Theorem 2.4 (matching algorithm); Remark 2.5 (the gain); Theorem 3.2
(pinned threshold).

**Imported audited (or at the recorded repaired scope).** The benchmark,
`C_506`, `R2`, `K`, `N*` and Definitions V/P (composition3 §1, §3.2);
`R2_small` and `G_tau` (r2-sup3 §1.1, r2-sup5 §1.2); `SQ` and the lower
bound `(5.3)` (x10-o2-mid Theorem 5.3, `R-O2M-4`); the sharp maximum
`(2.1)` and Theorem 3.1 (x10-o2-threshold Lemma 2.1 with `R-O2T-1`,
Theorem 3.1 with `R-O2T-2`); the agreement and answer-size bounds
`R-O2T-3..6`; `Q_s` unboundedness (x10-o2-qs Theorem 3.2, `R-O2Q-1..4`).

**Finite computations (evidence for the listed instances only).**
[`verify_506_x10_o2_polylog.py`](verify_506_x10_o2_polylog.py): Block A
the exact constants; Block B the sharp maximum's lower bound at
`h = 4^{4^j}` with exact rational values; Block C the `BLK-SHARP`
parameters and every inequality of Theorem 2.4 at pinned `(s,L)`
instances; Block D the threshold arithmetic at the same instances
(algorithm side and impossibility side); Block E real mutations.

**Open.** The exact constants of `h*(L)`; the minimax/worst-case
threshold; adaptive subset queries; comparison-augmented queries; the
fixed-truth subset-query lower bound; support recovery; `(SUP')` on
`R2_open`; `(P-complete)` and `(P-sound)` on `R2_open`; `(PSOUND)`;
`X8'`; `O2`; milestone 2.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o2_polylog.py` (standard library
only; `int`/`Fraction`; no floating point in any decision; no randomness;
every block fatal; the total count pinned; a mutation block). Blocks:

* **A.** Exact constants: `V^25 < 4`; `(20/19)^28 > 4` and
  `(20/19)^27 < 4` (so `1/28 < alpha < 1/27`, used as the audited bracket);
  `54 * (20/19) < 57`; `5 * (20/19) < 8`; the window `57 * 5 = 285`.
* **B.** At `s = 4^j`, `j = 1..5`, `h = 4^s`: the exact value
  `h^{-alpha} s^{alpha-1} = (19/20)^s (20/19)^j / s` and
  `f_h(p) >= (1/8) h^{-alpha} s^{alpha-1}` for `p = s - j`.
* **C.** `BLK-SHARP` at `(s,L)` in a pinned table: `h = 4^s`,
  `h >= 6L/5`, the `h < K` certificate `V > 4^{1/60}` with
  `s < floor(log_4 L) + L/120` (R-O2PL-5), the `r` and `p`
  pins, the `t` pin, `mu >= 8`, `t p <= d`, the two-block union bound
  `< 1/100`, the answer size `<= 4s+2`, and the cost `<= L`.
* **D.** Threshold arithmetic at the same instances: with
  `h^alpha = (20/19)^s` and `s^alpha = (20/19)^j` exact, the algorithm's
  scale `57 h^alpha s^{1-alpha} <= L`, and at a smaller `L'` the
  impossibility value `2 L' h^{-alpha}s^{alpha-1} + 1/h < 1/2`, with the
  cost ratios `L/L'` pinned at `10^5` and `10^6`.
* **E.** Mutations, each required to fail a named check: the sharp-maximum
  constant `1` instead of `1/8`; `t+1` in the `t` pin; `t-1` in the source
  mean; `4^{-p}` replaced by `2^{-p}` in the answer size; `4^{-2p}` replaced
  by `2^{-2p}` in the pair bound; the window `286`; the `V` constant against
  `3*3136^25`; the `alpha` bracket against `5*19^28`.

R-O2PL-5 (audit, 2026-12-21). The `h < K` certificate `L >= 50(s+1)` as
displayed does not give `h < L V^{L/2}`: `V < 4^{1/25}` makes
`V^{L/2} < 4^{L/50}`, so `s < log_4 L + L/50` is the wrong side. The
instances are still in `R2`: `V > 4^{1/60}` (exact: `3307^60 > 4*3136^60`)
and `s < floor(log_4 L) + L/120` give `s < log_4 L + (L/2) log_4 V`. The
audit verifier checks this exact form.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in
the `O2`/`E13` setting: can the polylog factor of the `SQ` threshold
`h*(L)` of the middle-index step be closed, by an identification-based
lower bound or by an improved algorithm, or is there an exact obstruction?

**Result.** Closed up to constants by an improved algorithm. `BLK-SHARP`
(Definition 2.1) is the audited block-intersection algorithm at the block
length `p = floor(log_4 h) - floor(log_4 log_4 h)` that witnesses the lower
bound of the audited sharp-maximum lemma. Its expected cost is
`O(h^alpha (log h)^{1-alpha})` and its success is at least
`1 - 9e^{-8} - o(1) > 0.99` on the uniform ensemble (Theorem 2.4), matching
the imported audited subset-query lower bound `(5.3)` with `(2.1)`.
Consequently `h*(L) = Theta((L/(log L)^{1-alpha})^{1/alpha})` (Theorem
3.2): the exponent of `log L` is exactly
`(1-alpha)/alpha = 26.0268...`, and the earlier sandwich
`(L/log L)^{1/alpha} <= h*(L) <= L^{1/alpha}` is narrowed on both sides.
The exact constants (Remark 3.3), the minimax/worst-case threshold,
adaptive and comparison-augmented queries (Remark 3.4) remain **OPEN**,
and `O2` stays **OPEN** with no leaf upgraded.

**Epistemic class.** Proved here: the sharp-scale lemmas, the matching
algorithm, and the pinned threshold. Imported audited: the benchmark,
definitions, the `SQ` lower bound and its sharp maximum, the agreement
bounds, the impossibility theorem, and `Q_s` unboundedness. Computed
exact: the verifier's pinned instances. Open: the exact constants, the
minimax threshold, adaptive and comparison-augmented models, the branch.
No general `O(nL)` lower bound is claimed.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the
scope lock; `L >= 400` for the `R2` statements; the subset-query model
with query-only access (`R-O2M-4`); the uniform-truth ensemble for the
positive side and for `h*(L)`; `Q_s` as defined.

**Evidence.** [`verify_506_x10_o2_polylog.py`](verify_506_x10_o2_polylog.py)
(exact arithmetic, every block fatal, count pinned, mutation block); the
proofs of Sections 2-3; the imported audited statements of Section 1.

**Failed approaches.** None of my own against the claims. Not repeated:
the fixed-point contraction, the constant-cap mass interface, the two
non-search interfaces, the sub-read branches, the score self-check, the
marginal-Eulerian interface, the Eulerian support step, the A-family
exact-window search (inconclusive), the exact-lookup middle interface, the
distance-query exact normalizer, the capped range-DFS trie, the
fixed-truth averaging route (`R-O2Q-6`) and the adaptive union-bound
route.

**Recommended next packet.** (a) The exact constant of `h*(L)` (or a
better constant on either side), still in `SQ` on the uniform ensemble.
(b) The minimax/worst-case threshold: a `Q_s`-aware middle-index structure
or a lower bound covering large `Q_s`. (c) An adaptive `SQ` lower bound or
an adaptive algorithm beating `h^alpha (log h)^{1-alpha}`. (d) The
support-recovery half `(DET)`/`(MAR)`/guard/`(I)`, which is untouched
here.

**Branch and commit.** `research/506-s50-o2polylog-20261221`, based on
`origin/optimal-noisy` at `51f45589`; see the tip commit for this note and
the verifier. Unaudited.
