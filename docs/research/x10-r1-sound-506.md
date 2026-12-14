# An exponential maximum tail for bounded `R1` classes at every `u`, a promise-certified `CHI`-wrapped bounded branch with every scheduled call counted, and the `CHI` length obstruction at `B > L` (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, not yet independently audited.** Session 50,
2026-12-14, branch `research/506-s50-r1sound-20261214`, based on
`origin/optimal-noisy` at `721dd505` (merge 159). This packet addresses
gap-map leaf O3 of [m2-gap-map-506.md](m2-gap-map-506.md) on the `R1`
word family, in the order of the packet:

- **Theorem BST-GEN (general-`u` tail; proved here).** The `u = 3`
  B-stat argument of [x10-r1-bounded-506.md](x10-r1-bounded-506.md)
  (audited) has a direct exponential maximum tail that does not use
  Borell-TIS or the high-dimensional CLT. For every fixed integer
  `b >= 1`, every integer `u >= 3`, every anchor `x in [1,B0]`, at
  `n0 = ceil(C_s L (u + ln L))` with `C_s = 10^7 b^2`, every
  bounded-`GROW(b)` estimator with exact normalized class sums and
  exact in-class refinement outputs the spike lag with probability at
  least `1 - 2^-u` on every `R1` (`3C`) truth at `h = L`. This closes
  open item (3) of the bounded note (item (2) of the fast note) at the
  same `C_s` and the same gate `c_q = 2*10^15 b^2`, with no
  `C_CCK`-dependent `L0(b)`. It uses only Bernstein's inequality, the
  imported mean formula, `P(a) <= 6`, the exact-lag signal
  `Delta = 98/135`, and the audited variance bound `Var(F_a) <= 500L`.
- **Theorem BRANCH-CHI (promise-certified branch; proved here
  conditional on `H_SUM` only).** Assume an exact `O(nL)` computation
  of the bounded normalized class sums (`H_SUM`, open; the class-sum
  computation is the one obstruction recorded in every `x10-r1-*`
  note). Then the branch `q_s` of Section 3 (peak localization,
  bounded `GROW(b)`, exact refinement, wrapped in the audited `CHI_u`
  certificate as a new shared-verifier tag) is promise-certified in
  Definition P on the home class `H_q = {S in C_506 : S in R1 (3C),
  h = L}` for every integer `u >= 3`, with
  `C_0 = 2^203`, `c_q = max{2^203, 2*10^15 b^2}` and worst-case
  `O(nL)` work. Every internal call and every exponent shift is
  enumerated in Section 3.3. This is the `(P-sound)` certificate the
  packet asks for, joined to the B-stat completeness at every `u`;
  `H_SUM` is the only remaining hypothesis of this branch.
- **Proposition B-L-CHI (exact obstruction at `B > L`; proved here).**
  `CHI_u` rejects every candidate whose encoded length is not `L`
  deterministically at step 0. Hence no branch whose `VERIFY_u` is
  `CHI_u` can be `(P-complete)` on a home class containing a truth
  `S` with `|S| != L`: every rotation of `S` has length `|S|` and is
  rejected. In particular the `h = L+1` truths of `R1reg` cannot be
  covered by the `CHI` wrap; `B > L` completeness needs a verifier
  that accepts length-`h` candidates and remains open.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. This note does **not** prove `H_SUM`, does not close leaf
O3, and does not complete milestone 2. No Lean, no manuscript change,
no GitHub post.

Companion finite verifier:
[`verify_506_x10_r1_sound.py`](verify_506_x10_r1_sound.py) (standard
library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness; finite
instances are labelled evidence for the listed instances only).

Labels: **proved here** (argument in this note from the Section 1
imports), **imported audited** (proved in a named independently
audited note, at that scope), **standard** (a named standard external
theorem, stated with its constant in Section 1), **verified finite**
(exact bounded computation; listed instances only), **context**
(named, not used in a proof), **conditional** (proved from an explicit
unproved hypothesis), **open**.

## 0. Result

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`,
`d0 = x0 - y0 = 14/15`, `L >= 2`, `u >= 3`, `B0 = 2000`, `L1 = 5000`,
and `C_506`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited).

`R1` in this note is the word family of
[x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Section 0
(imported audited, repaired): primitive `A`-else three-`C` words with
`L > L1` and cyclic gaps `(x,a,L-x-a)`, `1 <= x <= B0`,
`B0 < a < L-B0`, `B0 < L-x-a < L-B0`. This is **disjoint** from the
regime reading `R1reg = {L < h < 6L/5}` of leaf O3 proper: the slice
below is `B = L`, hence `h = L`.

### 0.0 Two readings of `R1` (kept apart as in the bounded note)

- **`R1reg` (the regime):** `{L < h < 6L/5}`, the home band of `X9'`.
  Only `(P-complete)` on `W_R1` is proved there (imported audited,
  E17 of the gap map); no `(P-sound)`.
- **`R1` (`3C`) (the word family):** as above, at the operating slice
  `B = L`, `h = L`. All of Sections 2-3 is about this family. Nothing
  here closes O3 proper.

### 0.1 Theorem BST-GEN statement

**Theorem BST-GEN (general-`u` exponential maximum tail; proved
here).** *Fix an integer `b >= 1`, an integer `u >= 3`, and an anchor
`x in [1,B0]`. Let `L > L1`, `C_s := 10^7 b^2`, and
`n0 := ceil(C_s L (u + ln L))`. Let `S in R1` (`3C`) with small gap
`x` and spike lag `a0` (the gap after `x` in the oriented cyclic
order), at `h = L`, and let `A_x = Z_L \ {0,-x}` be partitioned into
`M = ceil((L-2)/b)` consecutive classes of size at most `b` (the
balanced bounded partition). Then every bounded-`GROW(b)` estimator
with exact normalized class sums `S_J/|J|` and exact in-class
refinement outputs the spike lag (hence a rotation of `S`) with
probability at least `1 - 2^-u`. Moreover
`n0 <= 2*10^15 b^2 N*(L,L,2^-u)`.*

The statement is uniform in `S`, in `L > L1` and in `u`; for each fixed
`b` the constant `C_s = 10^7 b^2` depends only on `b`. At `u = 3` it is
the `7/8` conclusion of the audited Theorem B-stat at the same `C_s`,
by a different (elementary) route.

### 0.2 Theorem BRANCH-CHI statement

**Hypothesis `H_SUM(b, B0)`.**
*For every `L > L1`, every anchor `x in [1,B0]`, every integer
`b >= 1` and every input one can compute all exact normalized class
sums `S_J/|J|` of the balanced bounded partition of `A_x` in worst-case
`O(nL)` word-RAM operations, with a constant depending only on
`(b,B0)`.*

This is the open class-sum computation (goal (1) of the bounded, fast
and pass packets; method obstructions in Theorem B-comp of the bounded
note and Theorems LOC', PSK* of the pass note for named kinds and
sampled first stages).

**Theorem BRANCH-CHI (promise-certified bounded branch; proved here
conditional on `H_SUM`, using imported `CHI`).** *Fix `b >= 1` and
assume `H_SUM(b,B0)`. There is a branch `q_s = (H_q, N_q, out_q)` in the
sense of Definition P with*

- `H_q = {S in C_506 : S in R1 (3C), |S| = L}` *(all small gaps
  `x in [1,B0]`)*;
- `N_q(B,L,u) = c_q N*(B,L,2^-u)` *with*
  `c_q = max{2^203, 2*10^15 b^2}`;
- `C_{0,q} = 2^203`;
- `out_q` *of worst-case `O(nL)` word-RAM work on every input
  `n >= 1` (and `O(L)` at `n = 0`), using `VERIFY_u` as the new
  shared-verifier tag `CHI` whose check is `CHI_u` of the audited fast
  note;*

*such that for every integer `u >= 3`:*

- **(P-complete)** *for every `S in H_q`, every `B >= |S|` and every
  `n >= N_q(B,L,u)`, `out_q` returns a `VERIFY_u`-verified certificate
  for a rotation of `S` with probability at least `1 - 2^-u`;*
- **(P-sound)** *for every `B >= L`, every `S in C_506` with
  `|S| <= B`, every `u >= 3` and every `n >= C_{0,q} N*(B,L,2^-u)`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S]
  <= 2^-u`.*

The `(P-sound)` half is **unconditional** (it is Theorem CHI of the
audited fast note; no `H_SUM` is used). The `(P-complete)` half and the
`O(nL)` work bound are conditional on `H_SUM`; `N_q` additionally uses
Theorem BST-GEN and Theorem CHI's completeness.

### 0.3 Proposition B-L-CHI statement

**Proposition B-L-CHI (`CHI` cannot be complete at `B > L`; proved
here).** *Let `u >= 3`. On every input whose candidate `g` is well
formed (its encoded length field equals `|g|`) and has `|g| != L`,
`CHI_u` rejects. Consequently, for every truth `S` with `|S| != L`
and every well-formed `g` in the rotation class of `S`, `CHI_u`
rejects `g` with probability `1`. A branch whose `VERIFY_u` is
`CHI_u` therefore cannot satisfy `(P-complete)` on any home class
containing such a truth. In particular the `h = L+1` regime family
`S_L = A^{L-1}C` of Theorem REG (bounded note Section 6.3) cannot be
covered by the `CHI` wrap, and `B > L` completeness for bounded
branches remains open.*

The obstruction is exactly the length gate; it is not a general
impossibility for every certificate. Steps 2-3 are also written for
length-`L` candidates (`D_9(g)` is the cyclic 9-mer spectrum of a
length-`L` word and step 3 scans `t in Z_L` with offsets reduced mod
`L`), so removing the gate alone would not make them length-correct
checks; this is stated as a structural fact, not as a theorem.

### 0.4 Exact remaining set of this note

1. `H_SUM` (exact `O(nL)` bounded class sums): **open** (Section 0.2;
   not addressed here).
2. `B > L` completeness for a bounded branch: **open**; `CHI` is
   obstructed there (Proposition B-L-CHI) and a length-`h` certificate
   is missing.
3. `X9'` on `R1reg \ W_R1`: **open** (O3 proper; untouched here).

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`eps = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n`
iid uniform-start oriented reads of common length `L`; the estimator
gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read at their audited statements:
[x10-r1-bounded-506.md](x10-r1-bounded-506.md) with
[x10-r1-bounded-audit-506.md](x10-r1-bounded-audit-506.md) (PASS,
repairs R-B1-R-B8);
[x10-r1-fast-506.md](x10-r1-fast-506.md) with
[x10-r1-fast-audit-506.md](x10-r1-fast-audit-506.md) (PASS, repairs
R-F1-R-F5);
[x10-r1-pass-506.md](x10-r1-pass-506.md) with
[x10-r1-pass-audit-506.md](x10-r1-pass-audit-506.md) (mixed; PSK
restated as PSK*) and
[x10-r1-psk-fix-audit-506.md](x10-r1-psk-fix-audit-506.md);
[x10-r1-argmax-506.md](x10-r1-argmax-506.md) with
[x10-r1-argmax-audit-506.md](x10-r1-argmax-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with its
audit. The failed routes recorded there (kinds (i)-(iv), scoped
`SS-FFT`, `SVOTE`, `SPARSE-EXACT`, `BLOCK_M`, `A0`, `UC`/`ADAPT-UC`,
`ANCHOR-POS`, growing-class exact argmax, HT token thinning on its
sub-range) are **not** repeated here.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) Sections 1-3.2 + audit | imported audited |
| (I-X5) | `N*(L,L,2^-u) >= 10^-8 L(u + ln L)`; monotonicity in `B`; `N*(B,L,2^{-(u+s)}) <= 5^{ceil(s/2)} N*(B,L,2^-u)` | composition3 `X5`(1)(3) and `X2'`(c), audited | imported audited |
| (I-C3) | Mean formula at general anchor `x`: `E[F_a] = common + y0 d0^2 P(a) + d0^3 N_3(a)`, `common = L y0^3 + 9 y0^2 d0 + y0 d0^2 N_pair(x)`, `P(a) = N_pair(a) + N_pair(x+a) <= 6` for primitive `A`-else truths, `N_3(a) = 1` iff `a` is the spike lag, exact-lag signal `E[F_{a0}] - E[F_a] >= 98/135` | [x10-cand3rest-506.md](x10-cand3rest-506.md) Sections 1-5 (repaired), [x10-r1-bounded-506.md](x10-r1-bounded-506.md) Section 2, [x10-r1-fast-506.md](x10-r1-fast-506.md) Section 3.4 (BSTAT-X adaptation) | imported audited (repaired) |
| (I-VAR) | `Var(F_a) <= 500L` for one read, hence `Var(X_J^{(r)}) <= 500L` and `Var(D_r) <= 2000L` for class differences | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) Section 3.1 (audited), [x10-cand3rest-506.md](x10-cand3rest-506.md) | imported audited |
| (I-CHI) | Theorem CHI: `CHI_u` deterministic, length-blind, worst-case `O(nL)`; soundness for every truth `|S| <= B` and every read-dependent wrong candidate at `n >= 2^203 N*(B,L,2^-u)`; completeness on every `R1` truth at `h = L`, any small gap, at `n >= 2^203 N*(L,L,2^-u)`; its internal calls `Psi_long_{u+2}` and the order-9 front end at `u+3`, with the failure allocation `(1/4 + 1/8 + 1/4) 2^-u = (5/8)2^-u` for completeness and `(1/8 + 1/4) 2^-u = (3/8)2^-u` for soundness | [x10-r1-fast-506.md](x10-r1-fast-506.md) Sections 0.2, 3 + [x10-r1-fast-audit-506.md](x10-r1-fast-audit-506.md) Sections 1-2 | imported audited |
| (I-PEAK) | Peak step: `Pk = {d in [1,B0] : 3600 T_d >= n(L+1776)}` from `B0` pair-count scans in `O(nL)`; on `|C_S| = 3` three-`C` truths the computed peak equals `Pk(S)` except with probability `<= 4000 exp(-(6/235)(n/L))` | [x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Section 2.2, Theorem A proof (audited, repaired; scope note R-F4 of the fast audit) | imported audited |
| (I-REM) | `R1` definition, `Pk = {x}` on `R1`, slice logic `B = L => h = L` | [x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) Section 0 | imported audited (repaired) |
| (I-REG) | `R1reg` definition, `MARK9` | [regime-r1-cover-506.md](regime-r1-cover-506.md) + audit | imported audited |
| (I-BSTAT) | Theorem B-stat at `u = 3`, anchor `9`, `C_s = 10^7 b^2`, gate `2*10^15 b^2`; Lemma GAP; the `u = 3` proof | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) + audit | imported audited |

**Standard theorem used (stated with its constant; not an audited
import).**

- (S-BERN) Bernstein for iid centred `X_1..X_n` with `|X_i| <= M` and
  `Var(X_i) <= sigma^2`: for every `t > 0`,
  `Pr[|Xbar| >= t] <= 2 exp(-n t^2/(2(sigma^2 + M t/3)))`
  (the form stated in [x10-r1-fast-506.md](x10-r1-fast-506.md)
  Section 1 and used in its Lemma TRIPLE-MEAN).

Elementary facts used with certified rational brackets
`69/100 < ln 2 < 7/10`, `ln 5000 > 8` (verifier [B], [E]):
`ln x <= x-1` for `x > 0`.

No other external theorem is used. In particular the Gaussian maximum
bound, Borell-TIS and the high-dimensional CLT for maxima of Theorem
B-stat are **not** used in Section 2.

## 2. Proof of Theorem BST-GEN

### 2.1 Setup and the two mean statements

Fix `b >= 1`, `u >= 3`, `x in [1,B0]`, `L > L1`, and an `R1` (`3C`)
truth `S` at `h = L` with small gap `x`, spike lag `a0`, and third gap
`c0 = L - x - a0`; `a0, c0 > B0`. The lag set is `A_x = Z_L \ {0,-x}`
of size `L-2`, partitioned into `M = ceil((L-2)/b)` consecutive classes
with `b_max <= b`, `b_min >= b_max - 1`, `b_min >= b_max/2` for
`b_max >= 2` (imported partition facts). Let `J*` be the class of the
spike lag and `b_* = |J*| > 0`.

For a read `r` and class `J`, put
`X_J^{(r)} = (1/|J|) sum_{a in J} F_a^{(r)}` with
`F_a = #{t : y_t = y_{t+x} = y_{t+x+a} = C}`, and
`X_J = (1/n) sum_r X_J^{(r)}`; `D_r = X_J^{(r)} - X_{J*}^{(r)}`.

By (I-C3), for every lag `a`:
`E F_a = common + y0 d0^2 P(a) + d0^3 N_3(a)`, where `common` does not
depend on `a` (it contains `N_pair(x)`), `P(a) <= 6`, `N_3(a0) = 1` and
`N_3(a) = 0` for `a != a0` (a candidate offsets triple `{0,x,x+a}` is a
translate of `C_S` iff `a = a0`). Therefore:

**Lemma GAP (imported; bounded note Section 2 with `x` in place of
`9`).** *For every class `J != J*`,*
`gap_J := E X_{J*} - E X_J >= (3/5)/b_max >= (3/5)/b`.

*Audit remark (x10-r1-sound-audit-506.md, R-A1):* the cited derivation of this
bound uses `pairsum_J/b_J <= 6` and then a `/b_J` step that requires the
separate (unproved) sum bound `pairsum_J <= 6`. From the note's own imported
`P(a) <= 6` the valid crude bound is only
`gap_J >= d0^3/b_max - 6 y0 d0^2`, which gives `(3/5)/b` only for `b <= 2`
(and positivity to `b <= 9`). Hence Theorem BST-GEN's claimed all-`b` tail is
not established by the current proof; see the audit note for the exact
computation. The Bernstein, variance, union, budget and gate machinery is
otherwise correct.

For completeness, the imported proof: `common` cancels,
`gap_J = y0 d0^2 (pairsum_{J*}/b_* - pairsum_J/b_J) + d0^3/b_*`,
`pairsum_J/b_J <= 6`, and
`gap_J >= d0^3/b_max - 6 y0 d0^2/b_min`; for `b_max = 1` this is
`d0^3 - 6y0d0^2 = 98/135 >= 3/5`, and for `b_max >= 2`
`b_min >= b_max/2` gives `(d0^3 - 12 y0 d0^2)/b_max = (2156/3375)/b_max
>= (3/5)/b_max` (verifier [A]).

**Lemma SIG (imported; exact lag).** *For every `a in A_x`,
`a != a0`: `E[F_{a0}] - E[F_a] >= Delta := 98/135`.*

Proof: `d0^3 + d0^2(P(a0)-P(a)) >= d0^3 - 6d0^2 y0 = 98/135`.

### 2.2 Variance and range

By (I-VAR), `Var(F_a) <= 500L` for one read. The triangle inequality in
`L^2` gives, for a class average over `|J|` lags,
`sd(X_J^{(r)}) <= max_a sd(F_a) <= sqrt(500L)`, hence
`Var(X_J^{(r)}) <= 500L` and
`Var(D_r) <= (2 sqrt(500L))^2 = 2000L` (imported bounded note
Section 3.1, audited). Also `X_J^{(r)} in [0,L]`, so
`|D_r - E D_r| <= 2L`. For the refinement difference
`F_{a0}^{(r)} - F_a^{(r)}` the same bounds give
`Var <= 2000L` and `|.| <= 2L`.

### 2.3 Bernstein per class, and the union bounds

Fix a competitor class `J != J*`. On the event `X_J >= X_{J*}`,
`X_J - X_{J*} - E(X_J - X_{J*}) >= gap_J` (because `E(X_J - X_{J*})
<= -gap_J`). Apply (S-BERN) to the iid centred summands
`D_r - E D_r` with `sigma^2 = 2000L`, `M = 2L`, `t = gap_J`:

```
Pr[X_J >= X_{J*}] <= 2 exp( -n gap_J^2 / (2(2000L + 2L gap_J/3)) )
                   <= 2 exp( -n (9/(25 b^2)) / (2L(2000 + 2/5)) )
                    = 2 exp( -(3/(33340 b^2 L)) n ),
```

using `gap_J >= 3/(5b)` and `2L gap_J/3 <= 2L/(5b) <= 2L/5`. A union
over the at most `M-1 <= L` competitor classes gives

```
Pr[argmax class != J*] <= 2L exp( -(3/(33340 b^2 L)) n ).        (G1)
```

For the refinement, fix `a in J*`, `a != a0`. On
`Fbar_a >= Fbar_{a0}`, the deviation is at least `Delta`. (S-BERN) with
`sigma^2 = 2000L`, `M = 2L`, `t = Delta`:

```
Pr[Fbar_a >= Fbar_{a0}] <= 2 exp( -n Delta^2 / (2(2000L + 2L Delta/3)) )
                         = 2 exp( -(2401/(18229410 L)) n ),
```

and a union over the at most `min(b, L-2) <= L` lags of `J*` gives

```
Pr[refinement wrong | argmax class = J*]
                         <= 2L exp( -(2401/(18229410 L)) n ).     (R1)
```

(The constants are exact: `Delta^2 = 9604/18225` and
`2(2000 + 2Delta/3) = 1620392/405`, ratio `2401/18229410`
= `0.0001317...`; verifier [C].)

### 2.4 At the budget

Let `n = n0 = ceil(C_s L (u+ln L)) >= C_s L (u+ln L)`,
`C_s = 10^7 b^2`. In (G1) the exponent is at least
`(3/(33340)) * 10^7 * (u+lnL) = (7500000/8335)(u+lnL) >= 899(u+lnL)`.
In (R1) it is at least
`(2401/18229410) * 10^7 (u+lnL) = (24010000000/18229410)(u+lnL)
>= 1317(u+lnL)`.
Hence, using `ln 2 < 7/10` and `ln L > 69/100` (as `L > 5000 > 2`),

```
899(u+lnL) - (u ln2 + ln(4L))
   > 899(u+lnL) - 0.7u - 1.4 - lnL
   = 898.3u + 898 lnL - 1.4
   >= 898.3*3 + 898*0.69 - 1.4 > 0,
```

so `4L exp(-899(u+lnL)) < 2^-u`; the same with `1317` in place of `899`
also holds. Adding (G1) and (R1):

```
Pr[not the spike lag] <= 4L exp(-899(u+lnL)) < 2^-u.
```

The same computation with `(u+4) ln 2` in place of `u ln 2` (i.e.
`0.7u + 2.8` instead of `0.7u`) gives the stronger bound used in
Section 3:

```
Pr[not the spike lag] <= 2^{-(u+4)}.                            (S)
```

(Check: `898.3*3 + 898*0.69 - 4.2 > 0`; verifier [E].)

### 2.5 The gate

`N*(L,L,2^-u) >= 10^-8 L(u+ln L)` by (I-X5). Hence

```
n0 <= C_s L(u+lnL) + 1 <= (4/3) C_s L(u+lnL)
   <= (4/3)*10^7 b^2 * 10^8 N*(L,L,2^-u)
   = (4/3)*10^15 b^2 N* <= 2*10^15 b^2 N*.                      (Gate)
```

This proves Theorem BST-GEN. `[]`

**Remark 2.6 (general anchor).** The proof above is written for a
general `x in [1,B0]`: the only `x`-dependent inputs are the mean
formula with `N_pair(x)` (which cancels), `P(a) = N_pair(a)+N_pair(x+a)
<= 6` at offsets `{0,x,x+a}`, the identification `N_3(a) = 1` iff
`a = a0`, and `Delta = 98/135` at `{0,x,x+a0}`. No step uses
`x = 9`. So Theorem BST-GEN holds for every anchor `x in [1,B0]`, as
stated; at `x = 9` it recovers the setting of Theorem B-stat.

**Remark 2.7 (what the proof does not use).** Lemma VB, Borell-TIS,
`C_CCK` and the Gaussian maximum bound are not used. The tail is a
plain Bernstein union bound over `M-1 = Theta(L/b)` classes; the
`Theta(1/b)` gap beats the `O(1/sqrt(C_s ln L))` per-class scale, and
the union costs only `ln L`. This is why the exponent is linear in
`u`. For a *fixed* `C_s` the per-class exponent is
`(9/100000) C_s (u+lnL)/b^2`, which vanishes for `b -> infinity`; that
is consistent with the audited Theorem T, which refutes growing class
size for every fixed `C_s`. Theorem BST-GEN only claims fixed `b`
(with `C_s = 10^7 b^2` depending on `b`), and no statement for growing
`b` is made here.

## 3. The branch `q_s` and its schedule

### 3.0 What `H_SUM` contains: the exact `b = 1` equivalence

At `b = 1` the balanced partition of `A_x` is into singletons,
`M = L-2`, and `S_J/|J| = F_a` for every lag `a in A_x`. Hence
`H_SUM(1,B0)` is exactly the computation of all `L-2` cross-correlation
values `F_a = sum_t v_t u_{t+x+a}` with `v = u & (u >> x)`, for every
binary read `u` and every anchor `x in [1,B0]`: a family of binary
cross-correlations, one per read. Conversely, if all `F_a` (`a in A_x`)
are available in `O(nL)`, then every class sum for every `b` is a
prefix-sum difference in `O(L)` total. So the open hypothesis is, up to `O(L)`
overhead, exactly an `O(nL)` algorithm for this family of binary
convolutions; the known exact algorithms for it are the imported kinds
(`Theta(nL^2)` naive, `Theta(nL log L)` FFT, `Theta(nL^2/w)` word-packed),
and no linear-time convolution algorithm is known. No general word-RAM
lower bound for convolution is known either, so this is a precise
characterization of the open problem, **not** an obstruction or a lower
bound. It is recorded here so that `H_SUM` is not mistaken for a
bookkeeping hypothesis.

### 3.1 The branch

Fix `b >= 1` and assume `H_SUM(b,B0)`. The branch `q_s` is:

```
out_q(reads Y of length L, n):
  if n = 0 or L <= L1: return ABSTAIN
  n_cap := min(n, ceil(C_s L(u+lnL)))          # C_s = 10^7 b^2
  xhat := peak(reads[1..n_cap])                 # (I-PEAK); ABSTAIN unless |Pk| = 1
  sums := all S_J/|J| at anchor xhat on reads[1..n_cap]   # H_SUM, O(nL)
  Jmax := argmax sums (ties: any fixed rule)
  ahat := argmax_{a in Jmax} Fbar_a             # exact refinement, O(nL)
  g := canonical word with C-set {0, xhat, xhat+ahat}
  C := (tag CHI, g)
  return (g, C)                                # VERIFY_u runs CHI_u(g)
```

`VERIFY_u` is the shared verifier extended by one tag, denoted `CHI`,
whose check is `CHI_u` of the fast note (no existing tag number is
reassigned; the numeric assignment is an implementation detail). Work:
peak `O(nL)` (I-PEAK, `B0` lag scans), class sums `O(nL)` (`H_SUM`),
refinement `O(b n L) = O(nL)` for fixed `b` (direct `b` lag scans),
`CHI_u` `O(nL)` (I-CHI). Total `O(nL)` worst case on every input,
including `n < n0`; at `n = 0`, `O(L)`.

### 3.2 The obligations

**(P-sound), unconditional.** `out_q` returns a verified pair only when
`CHI_u` accepts, and every returned `g` is `CHI`-verified. `CHI_u` is
run by the shared verifier `VERIFY_u` on the full `n` reads (Definition
V predicate on `(C, Y_1..Y_n, L)`), not only on the capped `n_cap`
reads used to *compute* `g`. Theorem CHI (I-CHI) says: for every
`B >= L`, every `S in C_506` with `|S| <= B`, every `u >= 3`, every
read-dependent `g` that is not a rotation of `S`, and
`n >= 2^203 N*(B,L,2^-u)`, `Pr[CHI_u accepts g] <= 2^-u`. Hence
`(P-sound)` holds with `C_0 = 2^203`. No `H_SUM` is used. For
`L <= L1` the `CHI` gate rejects at step 0 (fast note Section 0.2), so
the clause is vacuous; for `L > L1` it is Theorem CHI.

**(P-complete), conditional on `H_SUM` and on BST-GEN.** Let `S in H_q`,
so `S in R1` (`3C`), `h = L`, and `B >= |S| = L`. Let
`n >= N_q(B,L,u) = c_q N*(B,L,2^-u)`. Since `N*` is nondecreasing in `B`
(I-X5), `n >= c_q N*(L,L,2^-u)`. Three failure events:

1. *Peak.* `n >= c_q N* >= n0` (Section 3.4 below), and
   `Pr[xhat != x] <= 4000 exp(-(6/235)(n/L))
   <= 4000 exp(-(6/235)*10^7 (u+lnL)) <= 2^{-(u+4)}`.
   Check: `(6/235)*10^7 = 60000000/235 = 12000000/47`, and with
   `ln 4000 <= 3999` (from `ln x <= x-1`) and `ln 2 < 7/10`,
   `(12000000/47)(3+0.69) >= 3999 + 0.7*7` (verifier [F]).
2. *GROW at `xhat = x`.* Theorem BST-GEN gives failure `<= 2^{-(u+4)}`
   (equation (S)).
3. *CHI completeness at the correct rotation.* On the peak event
   `xhat = x`, every rotation of the `A`-else truth `S` is determined
   by its `C`-set, and `CHI`'s gate parameters `(x_g, a_g)` are
   rotation-invariant (the oriented cyclic gap sequence is the same up
   to rotation and `x` is the unique gap `<= B0`). Hence on the event
   that the refinement outputs a rotation of `S` it outputs the single
   fixed word `g*` with `C`-set `{0, x, x+a0}`, and Theorem CHI at the
   fixed candidate `g*` gives failure `<= (5/8)2^-u` at
   `n >= 2^203 N*(L,L,2^-u)` (I-CHI). No union over the output is
   needed.

Total: `2^{-(u+4)} + 2^{-(u+4)} + (5/8)2^-u
= (1/16 + 1/16 + 5/8)2^-u = (3/4)2^-u <= 2^-u`. The `B`-uniformity of
`N_q` is Definition P's, and the failure probabilities do not depend
on `B`. `[]`

### 3.3 Every call and every exponent counted

At the composition's outer exponent `u = ti + s` (`s = ceil(log2(k+1))`,
`ti = ceil(max(3,t))`), the branch `q_s` performs the following calls,
all `O(nL)` in the word-RAM:

| call | exponent at which its statistics are used | charged to |
|---|---|---|
| peak step (I-PEAK) | `u` | branch `(P-complete)` item 1 (`2^{-(u+4)}`) |
| class sums `S_J/|J|` (`H_SUM`) | `u` | deterministic (none) |
| in-class refinement | `u` | branch `(P-complete)` item 2 (`2^{-(u+4)}` via BST-GEN) |
| `CHI_u`: family gate | `u` | deterministic `O(L)` |
| `CHI_u`: `Psi_long_{u+2}` | `u+2` | Theorem CHI: completeness `1/4`, soundness (`h > L` case) `1/4` of `2^-u` |
| `CHI_u`: order-9 front end | `u+3` | Theorem CHI: completeness `1/8`, soundness (`h = L` case) `1/8` of `2^-u` |
| `CHI_u`: anchored triple scan | `u` | Theorem CHI: completeness `1/4`, soundness (`h = L` case) `1/4` of `2^-u` |
| selector's `VERIFY_u` on `C` | `u` | one call per scheduled branch, counted in `k` |

The exponent shifts `+2`, `+3` are internal to `CHI_u` and are already
covered by the audited proof of Theorem CHI through the stability
import (I-STAB); they are listed here so that no call is uncounted.
The branch's own `c_q` and `C_0` already include the `2^203` scale at
exponent `u`, so the composition needs no additional shift for `q_s`.

**Composition constants.** Adding `q_s` to the family `F` gives
`k' = k+1`, `s' = ceil(log2(k'+1))`, and the constant `C` of Theorem
3.1'' must satisfy `C >= 125 C_{0,q_s} = 125*2^203` and
`C >= 125 c_{q_s} = 125 max{2^203, 2*10^15 b^2}`. The imported branch
table records `C_0 = 2^4096` and `c_q = 2^4140` for the `SHORT` tag 10
branch ([x10-decoder-506.md](x10-decoder-506.md) Section 0), so if that
branch is scheduled the maxima are unchanged
(`max C_0 >= 2^4096`, `max c_q >= 2^4140`) and the new branch is
dominated in the constants; the quantities that change are `k` (one
more scheduled call), hence `s` and `u`. If `k` was at the design cap
`16`, the cap must be raised to `17` (then `s = 5` is unchanged since
`2^5 = 32 >= 18`); this is a bookkeeping change, not a mathematical
one. Work is `O(nL)` per call, and the number of calls is `k'`.

### 3.4 Why `n >= c_q N*` implies `n >= n0`

`n0 <= (4/3)*10^7 b^2 L(u+lnL)` by the ceiling bound, and
`N* >= 10^-8 L(u+lnL)` (I-X5). Hence
`n0 <= (4/3)*10^15 b^2 N* <= 2*10^15 b^2 N* <= c_q N*` for every
`b >= 1` (verifier [G]). No constraint on `b` is needed, since `c_q`
already contains `2*10^15 b^2`.

## 4. `B > L`: the exact `CHI` obstruction

*Proof of Proposition B-L-CHI.* Step 0 of `CHI_u` (fast note Section
0.2) rejects if the encoded length is not `L`. For a well-formed
candidate the encoded length is `|g|`, and a rotation of a truth `S`
has length `|S|`. If `|S| != L`, every candidate in the rotation class
is rejected at step 0, deterministically, for every read outcome.
Definition P's `(P-complete)` requires returning a *verified*
certificate for a rotation of `S`; a `CHI_u`-verified certificate must
have passed step 0, so it must have encoded length `L`, contradiction.
For the second part: step 2 compares `Dhat_9` with `D_9(g)`, the cyclic
9-mer spectrum of the length-`L` word `g`, and step 3 scans
`t in Z_L` with offsets `x_g, x_g + a_g` reduced modulo `L`; for a
candidate of length `h != L` these are not the cyclic 9-mer spectrum or
the cyclic triple count of `g`. `[]`

The witness family `S_L = A^{L-1}C` (`h = L+1`, `L > 5`) of Theorem REG
lies in `R1reg` and is primitive with singleton fibre; its rotations
have length `L+1` and are rejected by `CHI_u`. This does not refute any
other certificate design, and no `B > L` completeness theorem is
claimed here.

## 5. Finite verifier

`python3 docs/research/verify_506_x10_r1_sound.py` (standard library
and `fractions.Fraction` only; exact integer/Fraction arithmetic, no
floating point in any decision, no randomness). It checks:

- [A] channel constants `d0 = 14/15`, `y0 = 1/60`,
  `d0^3 - 6y0d0^2 = 98/135 >= 3/5`, `d0^3 - 12y0d0^2 = 2156/3375 >= 3/5`,
  `Delta = 98/135`, `Delta^2 = 9604/18225`, the exact-lag upper
  endpoint `3038/3375`;
- [B] certified brackets `69/100 < ln 2 < 7/10` and `ln 5000 > 8`
  (rational atanh/geometric-series checks);
- [C] the exact Bernstein coefficients
  `(9/25)/(2(2000+2/5)) = 3/33340` and
  `Delta^2/(2(2000+2Delta/3)) = 2401/18229410`;
- [D] at `C_s = 10^7`: `(3/33340)*10^7 = 7500000/8335 >= 899` and
  `(2401/18229410)*10^7 >= 1317` (cross-multiplied integers);
- [E] the exponential domination for all `u >= 3` and `L > 5000`:
  `899(u+lnL) >= (u+4)ln2 + ln(4L)`, checked symbolically with
  `ln2 < 7/10` and `lnL > 69/100` at the worst point `u = 3`,
  `lnL = 69/100` (both sides increasing in `u` and `lnL`), as exact
  rationals; and the same with `1317`;
- [F] peak domination `(12000000/47)(3+69/100) >= 3999 + 49/10`
  (using `ln 4000 <= 3999` and `7 ln 2 < 49/10`);
- [G] the gate `(4/3)*10^15 <= 2*10^15` and
  `(4/3)*10^7 b^2 L(u+lnL) <= 2*10^15 b^2 N*` under
  `N* >= 10^-8 L(u+lnL)`; `2^203 >= 10^15`;
- [H] branch failure `1/16+1/16+5/8 = 3/4 <= 1`; `CHI` soundness total
  `1/8+1/4 = 3/8 <= 1`; `125*2^203 = 5^3*2^203`;
- [I] the length gate on exact small instances: `g` of length `5` with
  `L = 4` is rejected, `g` of length `4` is not rejected by the length
  test;
- [J] partition facts on exact small instances: `b_max <= b`,
  `b_min >= b_max/2` for `b_max >= 2`, and
  `min(b, L-2) <= L`.

## 6. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
  gap-map leaf O3 on the `R1` word family: (1) a `(P-sound)`
  certificate for the bounded fixed-`b` branch, with exact constants
  independent of `L`, worst-case `O(nL)`, accepting the correct
  candidate at the B-stat budget, scheduled into the composition with
  every call counted; (2) the general-`u` tail of Theorem B-stat; (3)
  if time remains, `B > L` completeness at the slice.
- **Result.**
  (2) **Closed:** Theorem BST-GEN proves success `>= 1-2^-u` for every
  integer `u >= 3` at `n0 = ceil(10^7 b^2 L(u+lnL))`, gate
  `2*10^15 b^2`, by a Bernstein maximum bound (no Borell-TIS/CCK), for
  every fixed `b` and every anchor `x in [1,B0]`. This closes item (3)
  of the bounded note (item (2) of the fast note).
  (1) **Achieved modulo `H_SUM`:** Theorem BRANCH-CHI gives a branch
  with `(P-sound)` unconditional at `C_0 = 2^203`, `(P-complete)` for
  every `u >= 3`, `c_q = max{2^203, 2*10^15 b^2}`, worst-case `O(nL)`,
  on `H_q = R1 (3C)` at `h = L`, with all calls and exponent shifts
  tabulated; the only remaining hypothesis is the open exact `O(nL)`
  bounded class-sum computation.
  (3) **Obstructed for `CHI`:** Proposition B-L-CHI shows the length
  gate deterministically rejects every rotation of a truth with
  `|S| != L`; `B > L` completeness needs a different, length-`h`
  accepting certificate and remains open.
  Leaf O3 proper (`R1reg`) is untouched. No milestone completion.
- **Epistemic class.** Research note. Theorem BST-GEN is **proved
  here** from imported audited mean/variance lemmas plus (S-BERN).
  Theorem BRANCH-CHI is **proved here conditional on `H_SUM`**, using
  the imported audited Theorem CHI, (I-PEAK), (I-X5) and Theorem
  BST-GEN. Proposition B-L-CHI is **proved here** from the audited
  definition of `CHI_u`. Finite verifier evidence for listed constants
  only. **Not independently audited**; no kernel check; no milestone
  completion.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  primitive singleton-fibre truths; `n` iid uniform-start oriented
  reads; `N*`, Definition P/V and the word-RAM model as imported;
  `H_SUM` where stated; `C_CCK` is not used.
- **Evidence.** Sections 2-4; verifier
  [verify_506_x10_r1_sound.py](verify_506_x10_r1_sound.py) (exact
  integers/Fractions); `scripts/check-research-docs.py` passes;
  `git merge-tree` against `origin/optimal-noisy` clean (recorded at
  commit time).
- **Failed approaches.** None newly attempted and abandoned: the
  Bernstein maximum tail succeeded on the first complete attempt for
  the general-`u` tail, so no route needed to be recorded as failed.
  The `B > L` route via the `CHI` wrap was tried and obstructed exactly
  (Proposition B-L-CHI), stated no broader than proved. The
  class-sum computation was not attempted again: the imported
  obstructions (kinds (i)-(iv), `STAGE1-BLOCK` low-read, `SS-FFT`,
  `SVOTE`, `SPARSE-EXACT`, `BLOCK_M`, `A0`, `UC`/`ADAPT-UC`,
  `ANCHOR-POS`, growing-`b` argmax, HT thinning on its sub-range) were
  read and are not repeated.
- **Recommended next packet.** (a) An `O(nL)` exact (or
  margin-accurate) computation of the bounded class sums outside the
  refuted kinds (this would promote Theorem BRANCH-CHI to a genuine
  promise-certified branch at the slice); or (b) a length-`h`
  accepting certificate for `B > L` (the `CHI` gate is the exact
  obstruction); or (c) `X9'` on `R1reg \ W_R1`.
- **Branch and commit.** `research/506-s50-r1sound-20261214`, based on
  `origin/optimal-noisy` at `721dd505`; commits signed (Otto Jung,
  GPG `-S`, co-authored-by the managed agent identity); pushed to
  origin (verified with `git ls-remote`); no merge into `main`; no
  GitHub post.

## Repair notice (2026-12-14, packet r1gapfix)

The audit remark after Lemma GAP (§2) is correct: the merged proof does not
establish `gap_J >= (3/5)/b` for every fixed `b`. **The statement is,
however, true and is proved in
[x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) (Lemma GAP-R) for every `b`
and every anchor `x`.** Hence Theorem BST-GEN's all-`b` tail is not refuted;
its gap input is restored. This notice is additive: the text above
(including the audit remark and the `FAIL as stated` verdict of
[x10-r1-sound-audit-506.md](x10-r1-sound-audit-506.md) on the *proof*) is kept
as written. The `O(nL)` class-sum hypothesis `H_SUM` remains open, so
Theorem BRANCH-CHI `(P-complete)` stays conditional on it.
