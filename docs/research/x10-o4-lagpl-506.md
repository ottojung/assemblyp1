# Leaving kind DS at the `B = L` slice: what the `GROW-IMP` proof actually uses, a proved obstruction for the wider position-list kind DS+, and which properties a decoder could drop inside `O(nL)` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial and unaudited. Option (b) of the
packet. Section 2 writes down exactly which properties of kind DS
the audited `GROW-IMP` proof uses. Section 4 proves a precise
obstruction (Theorem GROW-IMP-PL) for a named strictly wider kind,
DS+ (Section 3): direct-scan present-set front ends that may use
read-independent subsets, multiple pairs per lag, position-list
evaluation (forward or backward, side chosen arbitrarily), and
content-dependent side choice, but still compute exactly the
statistics `Zbar_d^{a,c}` over content-independent read subsets and
decide by present sets. No DS+ front end with worst-case work
`<= C_w nL` is `(P-complete)` on the words with gaps `(d, 1, ...)`
for all `d <= B(L)` unless `B(L) <= 10^9 C_w c_q` for all
`L >= 20000`. This is a method obstruction for DS+ only, not a
general lower bound: content-adaptive subsets, sequential
elimination, position subsampling, ratio/other statistics and
joint convolution are outside DS+ and remain open (Section 5,
with one labelled heuristic). No decoder outside DS/WIDE2 is
constructed here, so option (a) is not claimed. O4 stays **OPEN**.
Not Lean-checked.** Session 50, 2026-12-16, branch
`research/506-s50-o4wide-20261216`, based on `origin/optimal-noisy`
(`c37b0c70`). *Filename note:* the packet named this file
`x10-o4-wide-506.md`, which already exists as the audited WIDE
packet; that file is not overwritten, and this note is
`x10-o4-lagpl-506.md` instead.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2: exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM
`O(nL)` for `n >= 1`, including preprocessing and output). No other
noise rate is considered. No merged note is edited except the
gap-map progress entry of Section 8.

Companion exact verifier:
[verify_506_x10_o4_lagpl.py](verify_506_x10_o4_lagpl.py)
(standard library and `fractions.Fraction` only; exact
integer/`Fraction` arithmetic; no randomness).

Labels: **proved here** (argument from the literal definitions and
the labelled imports), **imported audited** (proved in a named
merged note with an independent audit PASS at that scope),
**verified finite** (exact bounded computation; evidence only for
the displayed instances), **heuristic** (labelled; never used as a
premise), **open**, **conjecture** (labelled; none is used).

## 0. Result

The audited `GROW-IMP` theorem
([x10-o4-grow-506.md](x10-o4-grow-506.md), audit PASS with repairs
R-A1-R-A8 in [x10-o4-grow-506-review.md](x10-o4-grow-506-review.md))
rules out growing lag bounds inside kind DS: direct-scan
present-set stages with read-independent per-lag read subsets and
an explicit full double loop. The packet asks for the next step
outside that class at the `B = L` slice: either a decoder outside
DS/WIDE2, or a precise obstruction for a named wider class.

This note takes the second alternative and states its scope
exactly:

* **Decomposition (Section 2).** `GROW-IMP` uses seven properties
  of kind DS, (P1)-(P7) below. Only (P1) content-independence of
  the subsets, (P2) the exact statistic `Zbar`, and (P4) the
  present-set necessity are statistically load-bearing; (P3) the
  full-loop cost is the only place the evaluation method enters.
* **Wider kind and obstruction (Sections 3-4).** Kind DS+ drops
  (P3) completely: evaluation may iterate over the positions of
  one letter (forward or backward, chosen by coins or by the
  read contents), subsets may be arbitrary content-independent
  subsets (possibly different per lag and per pair), and several
  pairs may be scanned per lag. Theorem GROW-IMP-PL: no DS+
  front end with worst-case work `<= C_w nL` (absolute `C_w`, all
  inputs) is `(P-complete)` on a fixed home class containing
  `H_d(L)` for all `d <= B(L)`, `B(L) <= L/4`, at a gate
  `<= c_q N*`, unless `B(L) <= 10^9 C_w c_q` for all `L >= 20000`
  (quantitatively `B(L) <= (37500000000/49) C_w c_q (1 + (ln L)/u)`
  at fixed `u >= 3600`). In particular `PAIRW2`'s fixed bound
  `2000` remains qualitatively optimal inside DS+ as well.
* **Droppability (Section 5).** (P3) is dropped here at a factor
  `<= 150` in the constant. (P1), (P5) (content-independent subsets
  and scanned lags) and sequential dependence on earlier read
  statistics are droppable inside `O(nL)` in principle (one pass
  of features costs `O(nL)`), but they break Lemma LT's
  conditioning; a labelled heuristic computation (Section 5.2)
  shows the natural `T`-conditioned enrichment changes constants,
  not the `Omega(Lu)`-reads-per-lag scaling. (P2) (exact `Zbar`)
  is droppable by joint convolution at `O(nL log L)`, over the
  `O(nL)` budget; an exact `O(nL)` joint computation is open.
  (P4) is droppable by other decision statistics, at the price of
  re-proving a per-lag necessity for that statistic.

Everything outside DS+ is untouched: content-adaptive or
sequential front ends, position subsampling, ratio statistics,
convolution, gaps above `2000` by other means, and the rest of
`X10'`. O4 stays **OPEN**; no leaf is upgraded; no general lower
bound and no milestone completion is claimed.

*Context at `B = L` (imported, audited scopes).* The O3 border
packet ([x10-o3-border-506.md](x10-o3-border-506.md), unaudited at
packet time; Theorem B-L-FAIL there refutes `VERIFY_ext*` at the
`10^6 L^2 u` gate, and Theorem MARK** proves the repaired gate is
`(P-sound)` for all `B >= L` including `B = L` on the
anchored-unbordered feasible-span part, not `(P-complete)` at
`B = L` in general) and the O5 trace/vote packets record what is
known about slice `(P-sound)` at `B = L`; none of them decides the
lag-growth question of this note, and none is upgraded here.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for
`a != b`, `alpha = 1/60`, `beta = 14/15`, `L >= 20000` in the new
theorems, `u >= 3` an integer, `delta = 2^-u` unless stated
otherwise, and `C_506`, `N*`, Definition P and Definition V are as
in [composition3-promise-506.md](composition3-promise-506.md)
(imported audited). `[S]` is the rotation class of `S`. At the
slice `h = L`, `N_d(a,c;S) = #{p : S_p=a, S_{p+d}=c}`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P (fixed home class, absolute work constant, gate `N_q(B,L,u) <= c_q N*(B,L,2^-u)`), Definition V, `C_506` | composition3 Sections 1, 3.2 + audit | imported audited |
| (I-X5) | `N*(L,L,2^-u) <= 15000 L (u + ln L)` | composition3 X5 item 3 (`full-read-nstar-sharp`, audited PASS) | imported audited |
| (I-MEAN) | `E[X_a] = alpha + beta m_a(S)/L`, `E[Z_d^{a,c}] = (1/L)[alpha^2 L + alpha beta (m_a+m_c) + beta^2 N_d(a,c;S)]` at `h = L` | [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) Lemma 2.1 + audit | imported audited |
| (I-LT) | Lemma LT: for `R >= 467`, `Pr[Zbar_R <= thr] >= exp(-95 R/L) min{1/(2000 sqrt(LR)), 5*10^-5}` at a true lag with `N_d=1`; Lemmas V, M, TILT behind it | [x10-o4-grow-506.md](x10-o4-grow-506.md) Sections 3-4, audit PASS with repairs R-A2-R-A5 | imported audited |
| (I-GROW) | Theorem GROW-IMP proof skeleton: (1) present-set necessity, `q_d <= 1/50`, `E[r_d] >= (49/12500) L u`, work summation, uniformity in `u` | [x10-o4-grow-506.md](x10-o4-grow-506.md) Sections 2, 5, audit PASS with repairs R-A1, R-A6, R-A8 | imported audited |
| (I-PAIRW2) | `PAIRW2`/`PAIRWG2`: `(P-complete)` on `WIDE2` at lag bound `2000`, `(P-sound)` at `2^205`/`2^210`, work `<= 20000 nL` for its stage, tag-`15` registration at `C = 2^4149`; `Z_d^{a,c}(Y) = (1/(L-d)) #{i < L-d : Y_i=a, Y_{i+d}=c}`, `tau_P = 98/(225L)` | [x10-o4-next-506.md](x10-o4-next-506.md) Theorems GCW2/GSW2/REG2, Proposition 8.1 + audit PASS with repairs R1-R4 | imported audited |

No unaudited statement is used as a premise. Lemma LT is imported
at its repaired scope (`R >= 467`, constant `1/2000`); the
`GROW-IMP` proof only ever applies it at `R >= 288000`.

**Notation.** As in the grow note: target multiplicities
`A* = (L-3,1,1,1)`, pair `(T,C)`, `mu0 = alpha^2 + 2 alpha beta/L`,
`thr = mu0 + tau_P`, `a_gap = beta^2/L - tau_P = 98/(225L)`. For a
truth with `N_d(T,C;S) = 1`, `E[Z_d^{T,C}] = thr + a_gap` by (I-MEAN).
`H_d(L)` is `T` at `0`, `C` at `d`, `G` at `d+1`, `A` elsewhere
(primitive, in `C_506(L)`, multiplicities `A*`).

## 2. What the GROW-IMP proof uses about kind DS

Definition DS (grow note Section 2, as repaired by R-A1) has three
clauses: (1) letter frequencies over all reads; (2) for each
scanned lag `d` in a content-independent set `D(L)`, `Zbar_d^{a,c}`
by an explicit double loop over every position `i < L-d` in a
read subset `R_d` chosen independently of read contents; (3)
present sets by thresholds, candidates by letter tests plus
present-set patterns plus gap constraints, output iff exactly one
candidate. Reading the proof (grow Sections 3-5) literally, it
uses exactly:

* **(P1) Content-independence of subsets.** `R_d` (hence `r_d`)
  depends only on `(n,L,u)` and coins independent of the reads.
  *Used twice:* (a) Lemma LT applies conditionally on `r_d`,
  because the selected reads are then iid copies of one read;
  (b) the distribution of `r_d` does not depend on the truth, so
  the per-lag lower bound `E[r_d] >= (49/12500) L u`, proved under
  truth `H_d(L)`, may be summed over `d` in a single work
  expectation.
* **(P2) The statistic is exactly `Zbar_d^{a,c}`**, the average
  over `R_d` of the full-read pair frequency. *Used for:* the
  mean law (I-MEAN) giving `thr` and `a_gap`, and Lemma LT's
  tilting/Fourier lower tail for exactly this average.
* **(P3) Full-loop cost.** *Used once:* every coin outcome costs
  at least `sum_d r_d (L-d) >= (3L/4) sum_d r_d` (for `d <= L/4`).
  The repair R-A1 makes this clause load-bearing: iterating only
  over a precomputed position list of one letter is excluded from
  DS precisely because it computes the same `Zbar` at cost
  `r_d * #{a-positions}` instead.
* **(P4) Present-set necessity.** *Used for* implication (1):
  `(P-complete)` on `H_d(L)` forces
  `Pr[Zbar_d^{T,C} > thr] >= 1 - 2^-u`, because the type-`R`
  pattern spells a different rotation class and the type-`B`/`BG`
  candidates carry multiplicity vectors `B*`/`BG* != A*` (R-A1).
* **(P5) Content-independent scanned lags.** `D(L)` depends only
  on `(L,u)`. *Used for:* every `d <= B(L)` is scanned at the
  gate `n0` (otherwise `r_d = 0` and (1) fails with probability
  `1`; the `r_d = 0` case is R-A6).
* **(P6) Only marginals are used.** Cross-lag dependence of the
  subsets (`R_d` for different `d` may share reads and coins) is
  irrelevant: the proof uses `E[r_d]` per lag and sums costs.
  Dependence of `r_d` on *coins* is allowed throughout; dependence
  on *earlier read statistics from the same reads* is not (it
  would break (P1)(a)).
* **(P7) Uniformity in `u`.** Definition P fixes the home class
  and the work constant `C_w` independently of `u`; the proof
  instantiates `u = max(3600, ceil(6 ln L))`. *Used for:* the
  conclusion `B(L) = O(1)` uniform in `u`; at fixed `u` only
  `B(L) <= K'(1 + (ln L)/u)` follows.

Not used: `(P-sound)` (the obstruction is `(P-complete)` plus the
work cap only); the guard `Psi_long` (a post-decision filter, as
in R-A1); any property of lags `d > L/4`; any lower bound on the
letter-frequency pass beyond nonnegativity.

## 3. The wider kind DS+ (definition)

**Definition DS+.** A *position-list direct-scan present-set
front end* (kind DS+) is a branch stage which, on input
`(n, L, u)` and reads `Y_1..Y_n` (plus optional internal coins
independent of the reads), does the following, and nothing else
before deciding:

1. **Letter frequencies and/or position lists** over all `n`
   reads (one `O(nL)` pass; its cost is part of the work budget
   but is `>= 0`, so the lower bound below ignores it).
2. **Lag frequencies by position-list summation.** For a scanned
   set `D(L,u)` of lags `1 <= d < L` depending only on `(L,u)`
   (not on read contents), and for each ordered pair `(a,c)` it
   scans at lag `d`, it computes *exactly*
   `Zbar_d^{a,c} = (1/(r (L-d))) sum_{r' in R} N_d^{a,c}(Y^{r'})`,
   where `R` is a subset of read indices of size
   `r = r(n,L,u,coins)`, `0 <= r <= n`, chosen independently of
   the read contents given the coins (different subsets per lag
   and per pair are allowed; sharing reads across lags is
   allowed). The value `Zbar_d^{a,c}` is then evaluated by
   iterating, in each selected read, either over the positions
   `i < L-d` with `Y_i = a` and checking `Y_{i+d} = c` (forward),
   or over the positions `j >= d` with `Y_j = c` and checking
   `Y_{j-d} = a` (backward). The side may be chosen by coins or
   by the read contents (e.g. the cheaper side); the statistic
   is the same either way, and the cost in a read is the number
   of positions of the chosen side, hence at least
   `min(count_a^{<L-d}, count_c^{>=d})` and at most `L-d`. The
   full double loop over every `i < L-d` (cost `L-d`) is also an
   admissible evaluation mode: clause 2 is a cost floor (exact
   value, cost at least the min-side), not a restriction to one
   side. (Inclusion: kind DS is contained in DS+, since the full
   loop computes the same values at cost `L-d >= min-side` per
   read. `PAIRW2`, hence the stage of `PAIRWG2`, is in DS+.)
3. **Present sets and candidates.** Exactly as in `PAIRW2`:
   present iff `Zbar_d^{a,c} > mu0^{V*} + tau_P`; candidates by
   letter tests plus present-set patterns plus gap constraints;
   the stage outputs iff exactly one candidate is defined.

**Hypotheses of Theorem GROW-IMP-PL.** A kind-DS+ front end with
fixed absolute constants `C_w, c_q >= 1` such that (i) worst-case
work is `<= C_w n L` for every `n >= 1`, `L >= 20000`, `u >= 3`,
every read tuple and every coin outcome; (ii) it is
`(P-complete)` (Definition P) on a fixed home class containing,
for each `L >= 20000`, every word `H_d(L)` with `1 <= d <= B(L)`,
`B(L) <= L/4`; (iii) its gate `N_q(L,L,u) <= c_q N*(L,L,2^-u)`.
As in DS, `(P-complete)` on `H_d(L)` forces (1), the type-`A`
candidate being the only possible correct output (Section 2,
(P4)); the evaluation method in clause 2 does not change
`Zbar_d^{T,C}`, so (1) holds verbatim in DS+.

**Excluded from DS+ (part of the scope):** subsets or scanned-lag
sets depending on read contents; subsets depending on earlier lag
statistics computed from the same reads (sequential elimination);
subsampling of positions inside a read; statistics other than the
`Zbar_d^{a,c}` and letter frequencies (ratio statistics,
whole-read likelihoods, spectra at other orders); sharing one
pair examination across lags; FFT/convolution evaluation.

## 4. Theorem GROW-IMP-PL (proved here modulo imports)

**Theorem GROW-IMP-PL.** *Under the hypotheses of Section 3,
`B(L) <= 10^9 C_w c_q` for every `L >= 20000`. Quantitatively, at
each fixed `u >= 3600` with `L >= 20000`,
`B(L) <= (37500000000/49) C_w c_q (1 + (ln L)/u)`. The
forward-side-only variant (side fixed in advance) satisfies the
same bound with `10^9` replaced by `4*10^8`.*

*Proof.* Fix `L >= 20000`, `u = max(3600, ceil(6 ln L))`,
`c0 = 1/250`, `n0 = N_q(L,L,u) <= c_q * 15000 * L (u + ln L)` by
(I-PV) and (I-X5). For each `d <= B(L)` and the pair `(T,C)`, let
`r_d = r_d(n0,L,u,coins)` be the (possibly coin-random) subset
size. By (P1) (which DS+ clause 2 retains), `r_d` is independent
of the read contents given the coins and has the same
distribution under every truth; by (I-GROW) — implication (1),
Lemma LT (I-LT) applied conditionally on `r_d >= 1`, the
`r_d = 0` case handled separately, `q_d <= 1/50` — for every
`d <= B(L)`,

```
E[r_d] >= c0 L u (49/50) = (49/12500) L u.        (2)
```

(The evaluation in clause 2 computes the same `Zbar_d^{T,C}`, so
(I-LT) applies unchanged; only the cost accounting changes.)

*Work.* Fix any truth `H_{d0}(L)` (`d0 = 1` will do); all
`H_d(L)` have `m_T = m_C = 1`. For one read `Y` from `H_{d0}` and
lag `d <= L/4`, let `X = #{i < L-d : Y_i = T}` and
`Z = #{j >= d : Y_j = C}`. Averaging over the uniform start,
every position satisfies `P[Y_i = T] = alpha + beta/L` (exactly
one start aligns position `i` with the unique `T`), so by (I-MEAN)

```
E[X] = E[Z] = (L-d)(alpha + beta/L) >= (3L/4)(1/60) = L/80.   (3)
```

Given the start `x`, the summands of `X` are independent
Bernoulli, and `E[X|x] = (L-d) alpha + beta * 1{the length-`L-d`
interval contains the unique T}` lies in an interval of length
`beta`; hence `Var(X) <= E[Var(X|x)] + Var(E[X|x]) <= (L-d)/4 +
beta^2/4 <= L/4 + 1/4`, and likewise for `Z`. Therefore, with
equal means,

```
E[min(X,Z)] = E[X] - E[(X-Z)^+]
            >= E[X] - (1/2) sqrt(Var(X - Z))
            >= E[X] - sqrt((Var X + Var Z)/2)
            >= L/80 - sqrt(L/4 + 1/4) >= L/200
```

for `L >= 20000`: `Var(X - Z) <= 2(Var X + Var Z)` because
`|Cov(X,Z)| <= sqrt(Var X Var Z)`; the last step is the sufficient
inequality `3L/400 >= sqrt(L+1)/2`, i.e.
`9L^2 >= 40000 L + 40000` after squaring, true at `L = 20000`
(`3.6*10^9 >= 8.0004*10^8`) and increasing for `L >= 20000`
(verifier [A]). The sharper intermediate inequality
`Var(X - Z) <= Var X + Var Z` is not available: at `L = 20000`,
`d = 5000`, truth `H_1`, the exact covariance is
`-3203701/1125000 < 0` (audit verifier [B]).

Now take expectations over reads from `H_{d0}` and coins. By
hypothesis (i) the expected work at `n0` is at most `C_w n0 L`
(worst case over all inputs bounds every expectation). By
clause 2, for every coin outcome the stage-2 cost is at least
`sum_{d <= B(L)} sum_{r' in R_d} min(X_{r',d}, Z_{r',d})`
(other lags and pairs only add nonnegative cost). By (P1) the
subsets are independent of the reads given the coins, and
`E[min(X,Z)] >= L/200` under `H_{d0}` for every `d <= L/4`;
Wald's identity per lag and (2) give

```
C_w n0 L >= (L/200) * sum_{d<=B(L)} E[r_d]
         >= (L/200) * B(L) * (49/12500) L u.
```

With `n0 <= c_q * 15000 * L (u + ln L)` (I-X5),

```
B(L) <= C_w c_q * 15000 * 200 * (12500/49) * (1 + (ln L)/u).
```

At `u >= 6 ln L` the last factor is `<= 7/6`, giving
`B(L) <= (6250000000/7) C_w c_q <= 10^9 C_w c_q` (verifier [A]:
`15000*200*12500/49 * 7/6 = 6250000000/7 = 8.93*10^8`). For the
forward-only variant, (3) replaces `L/200` by `L/80`, giving
`2500000000/7 <= 4*10^8`. The fixed-`u` display is the same
computation without the `7/6` step when `u >= 6 ln L`; for
`u < 6 ln L` it follows from the uniform bound just proved, since
then `7/6 <= 1 + (ln L)/u`. `[]`

**Corollary (tag 15).** *No DS+ stage with fixed work/gate
constants can replace `PAIRWG2` in the tag-`15` slot with lag
bound `B(L) -> infinity` as `L -> infinity`, uniformly in `u`.
The registered `PAIRWG2` (lag bound `2000`, `C = 2^4149`) is
unaffected.*

Remarks. (i) The only step that changed relative to `GROW-IMP`
is (P3): the cost ratio is `(3L/4)/(L/200) = 150` in the worst
(min-side) case and `60` forward-only; the theorem is exactly
`GROW-IMP` with that factor absorbed into the constant.
(ii) Content-dependent side choice is allowed because it does
not change the statistic; the lower bound uses only
`cost >= min(X,Z)` per selected read. (iii) Clause 1's pass and
any other scanned pairs only increase cost, so no accounting
trick inside clauses 1-3 escapes the bound.

## 5. Which properties could a decoder drop inside `O(nL)`?

### 5.1 Droppable, with the proof surviving (proved here)

(P3) is dropped by DS+ (Section 4). The saving is real — at most
a factor `150` against the full loop at `d <= L/4`, because a
read of an `A*` truth contains `~L/60` positions of each
singleton letter — but it is a constant-factor saving only: the
expected position-list cost per selected read is still
`Theta(L)`, since `min(X,Z)` concentrates around `L/60`. A
decoder that needs `Omega(Lu)` reads at each of `B(L)` lags
therefore still pays `Omega(B(L) L^2 u)` expected work against a
budget of `O(n0 L) = O(L^2 (u + ln L))` at the gate.

### 5.2 Droppable in principle, proof breaks (no theorem claimed)

(P1)/(P5) and sequential subset choice. Selecting reads or lags
by read contents is compatible with `O(nL)` (build features in
one pass, then select), but it breaks both uses of (P1): Lemma LT
no longer applies conditionally (selected reads are biased), and
`r_d` is no longer truth-independent. **Heuristic (labelled, not
proved):** the natural enrichment — examine only pairs at
`T`-positions and test the conditional frequency
`P[Y_{i+d}=C | Y_i=T]` — does not change the scaling. Exactly
(verifier [D], `L=20000`, `d=5000`, `m_T=m_C=1`): by (I-MEAN) the
conditional mean is `P_{11}/P_T` with
`P_{11} = alpha^2 + 2 alpha beta/L + beta^2 N_d/L` and
`P_T = alpha + beta/L`, so the `N_d=1` vs `N_d=0` gap is
`delta = 98/37605 = 2.61*10^-3` against a Bernoulli variance
`< 1/50`. A normal approximation (heuristic only; the
`T`-position pairs within one read are dependent, and no
lower-tail theorem for the ratio statistic is proved here) would
need `~u sigma^2/delta^2 ~ (u/3)*7259` conditioned examinations
per lag — still `Omega(Lu)` *reads* must be scanned to harvest
that many `T`-positions (`~L/60` per read), and each harvested
examination is paid for per lag. So enrichment plausibly improves
constants, not the `B(L) = O(1)` conclusion; proving or refuting
that for a precise adaptive kind is the open bandit-style problem
already named in the grow note Section 6. **No claim is made.**

(P2) (exact `Zbar`). Dropping it by joint computation is the
convolution route: all lag pair counts for one read in
`O(L log L)` by FFT, hence `O(nL log L)` total — outside the
`O(nL)` budget. Whether the joint statistics needed here admit
an exact worst-case `O(nL)` computation is open (it is a
convolution-type question; no lower bound is proved here).
Dropping it by a different per-lag statistic (ratios, triples,
likelihoods) escapes (1) and Lemma LT; a per-lag necessity would
have to be proved afresh for that statistic, as was done for
`Zbar` in Lemma LT.

(P4) (present-set necessity) is specific to the `PAIRW2`
candidate patterns. Other decision rules (triple patterns as in
the O1 arms, whole-read likelihoods, spectrum inversion) are not
ruled out by anything here; they are also not constructed for
growing lags inside `O(nL)`.

(P6) Sequential elimination — later subsets depending on earlier
lag statistics from the same reads — is outside DS and DS+; the
bandit-style lower bound for it remains unproved (grow note
Section 6), and this note adds no proof for it.

(P7) cannot be dropped without leaving Definition P: a
`u`-dependent home class or work constant is not a
promise-certified branch in the sense of the milestone.

## 6. Scope: what is proved and what is not

Proved: Theorem GROW-IMP-PL for kind DS+ exactly as defined
(content-independent subsets and scanned lags, exact `Zbar`
statistics, position-list evaluation with arbitrary side choice,
present-set decisions), by the imported Lemma LT plus the
`E[min(X,Z)] >= L/200` cost bound proved in Section 4. DS+
strictly contains DS (`PAIRW2` included either way).

Not proved, and explicitly not claimed:

* No general lower bound, and no decoder outside DS/WIDE2.
  Content-adaptive subsets/lag choice, sequential elimination,
  position subsampling, ratio statistics and joint convolution
  are outside DS+; Section 5.2 is a labelled heuristic for one
  enrichment statistic, not a theorem about adaptive kinds.
* No `u`-dependent growing bound is constructed or refuted;
  uniformity in `u` is what forces `B(L) = O(1)` (P7).
* Nothing about `(P-sound)` is proved or needed.
* `L < 20000` is covered only by the trivial `B(L) <= L/4 < 5000`.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o4_lagpl.py`
(standard library and `fractions.Fraction`; exact integer/
`Fraction` arithmetic; no randomness):

* [A] Constants: `K_PL = 6250000000/7 <= 10^9`; forward-only
  `2500000000/7 <= 4*10^8`; fixed-`u` coefficient
  `37500000000/49`; the `E[r_d]` coefficient identity
  `(49/12500) = (1/250)(49/50)`; the min-side sufficient
  inequality `9L^2 >= 20000L + 20000` at `L = 20000` and its
  increase for `L >= 20000`; `E[count_T] = 2507/10` at
  `L=20000, d=5000` and `>= L/80`; the DS/DS+ ratio `150`.
* [B] Literal class members at `L = 20000`: `H_d` for
  `d in {1, 2, 5000}` primitive, multiplicities `A*`, `(T,C)`
  present set over `[1,5000]` equal to `{d}`.
* [C] Position-list identity toys (deterministic LCG reads,
  sizes up to `L=20000`): forward- and backward-list counts
  equal the full-loop counts exactly; min-side cost `<=`
  forward cost `<= L-d` per read.
* [D] `T`-conditioned exact means at `L=20000, d=5000`:
  conditional gap `98/37605` exactly; variance `< 1/50`; the
  heuristic examination estimate `(7000, 8000)` at `u=3`
  (labelled heuristic in Section 5.2, evidence only).
* [E] Note-text and gap-map checks: tokens `GROW-IMP-PL`, kind
  DS+, `10^9`, O4 OPEN, unaudited, ledger present; gap-map O4
  entry cites this note and retains OPEN.

## 8. Gap-map update and what remains open

*Gap-map update made by this packet:* one progress paragraph
under O4 in [m2-gap-map-506.md](m2-gap-map-506.md), before the
"Closes M2 if proved?" line, recording Theorem GROW-IMP-PL. The
O4 label is unchanged (OPEN).

**Open, honestly:** everything in Section 6, including a
growing-lag front end outside DS+ (content-adaptive, sequential,
subsampled, ratio-statistic, or convolution-based; the last is
`O(nL log L)`, over budget), gaps above `2000` by other means,
other marker patterns, non-`SING` pieces, `L < 2000` decoding,
and the rest of `X10'`. **Unaudited. Not Lean-checked. No leaf
is upgraded; O4 stays OPEN; no general lower bound and no
milestone completion is claimed.**

## 9. Honesty

**Proved here (from the literal definitions and the labelled
imports):** the decomposition (P1)-(P7) of the imported
`GROW-IMP` proof; `E[min(X,Z)] >= L/200` for `L >= 20000` under
`A*` truths; Theorem GROW-IMP-PL for kind DS+ exactly as
defined.

**Verified finite (exact, bounded; evidence only for the
displayed instances):** verifier blocks [A]--[E].

**Heuristic (labelled; not used as a premise):** Section 5.2's
normal-approximation estimate for the `T`-conditioned statistic.

**Imported audited:** the Section 1 table at their scopes.
**Standard (labelled):** Wald's identity for a
content-independent random sum; Cauchy-Schwarz for
`E|X-Z| <= sqrt(Var(X - Z))` at equal means, with
`Var(X - Z) <= 2(Var X + Var Z)`.

**Open:** every item of Sections 5.2-5.3 and 6. **This note has
not been independently audited and is not Lean-checked.**

## 10. Repairs from the independent audit (2026-12-16)

The independent audit
[x10-o4-lagpl-506-review.md](x10-o4-lagpl-506-review.md) (verifier
[verify_506_x10_o4_lagpl_audit.py](verify_506_x10_o4_lagpl_audit.py))
confirms the decomposition (P1)-(P7), Theorem GROW-IMP-PL, the
droppability analysis and the scope, with the following repairs (the
repaired note is not re-audited):

* **L-A1** (Section 3): clause 2 of DS+ is now a cost floor rather
  than a restriction to one-sided position lists: the full double
  loop (cost `L-d`) is also admissible, so kind DS, and the
  `PAIRW2` stage of `PAIRWG2`, are literally contained. The lower
  bound only uses that every admissible mode costs at least the
  min-side.
* **L-A2** (Section 4): the min-side chain bounded `E[(X-Z)^+]` by
  `(1/2) sqrt(Var X + Var Z)`, which needs
  `Var(X - Z) <= Var X + Var Z`; that inequality is false in
  general (exact covariance `-3203701/1125000` at `L = 20000`,
  `d = 5000`, truth `H_1`). The chain now uses
  `Var(X - Z) <= 2(Var X + Var Z)` and the sufficient inequality
  `9L^2 >= 40000 L + 40000`; the conclusion
  `E[min(X,Z)] >= L/200` is unchanged.
* **L-A3** (Section 4): the fixed-`u` display at `u < 6 ln L` and
  `L > 10^400` is not covered by the direct `q_d` computation; it
  follows from the uniform bound, since then
  `7/6 <= 1 + (ln L)/u`. The display itself is unchanged.

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, the
  `B = L` slice: write down exactly what the `GROW-IMP` proof
  uses about kind DS, and either give a decoder at `B = L`
  outside kind DS (or outside WIDE2) in worst-case `O(nL)`, or
  prove a precise obstruction for a named wider class than kind
  DS (stating exactly which front ends it covers, and that it is
  not a general lower bound).
- **Result.** Option (b). Decomposition (P1)-(P7) in Section 2.
  Theorem GROW-IMP-PL: no front end of kind DS+ (Section 3:
  content-independent subsets, exact `Zbar` statistics,
  position-list evaluation forward/backward with arbitrary side
  choice, present-set decisions; strictly wider than DS, which
  it contains) with worst-case work `<= C_w nL` is
  `(P-complete)` on a fixed home class containing the words with
  gaps `(d, 1, ...)` for all `d <= B(L)` at gate
  `<= c_q N*`, unless `B(L) <= 10^9 C_w c_q` for all
  `L >= 20000` (quantitatively
  `B(L) <= (37500000000/49) C_w c_q (1 + (ln L)/u)` at fixed
  `u`). Droppability: (P3) dropped here (factor `<= 150`);
  (P1)/(P5)/sequential and (P2)/(P4) droppable only by leaving
  the kind, with the proof breaking at Lemma LT / implication
  (1) respectively (Section 5; one labelled heuristic).
  Not proved: any decoder outside DS/WIDE2, anything about
  content-adaptive/sequential/convolution front ends, any
  general lower bound. O4 stays **OPEN**. *Filename:* the
  packet's `x10-o4-wide-506.md` already exists (audited WIDE
  packet) and was not overwritten; this note is
  `x10-o4-lagpl-506.md`.
- **Epistemic class.** Analytical research note composing
  audited imports, with exact finite verification of constants,
  literal class members, position-list identities and toy
  counts; one labelled heuristic; not Lean-checked, not
  independently audited, no milestone completion, no general
  lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  `L >= 20000` for the quantitative lemmas (`B(L) <= L/4`);
  `u >= 3` (the proof instantiates `u = max(3600, ceil(6 ln L))`);
  Definition P/V; kinds DS/DS+ as defined; the imports of
  Section 1.
- **Evidence.** Sections 2-6; `verify_506_x10_o4_lagpl.py`
  blocks [A]--[E]: recomputed constants (`K_PL`, `K_fwd`,
  fixed-`u` coefficient, min-side quadratic bound, `E[count]`
  values, DS/DS+ ratio `150`), literal `H_d` present sets at
  `L = 20000`, position-list/full-loop count identities up to
  `L = 20000`, exact `T`-conditioned gap `98/37605`.
- **Failed approaches.** A growing lag bound by position-list
  scans (the expected `~L/60` positions per read per lag still
  force `B(L) = O(1)` at the gate — Theorem GROW-IMP-PL).
  `T`-conditioned enrichment as a scaling improvement (exact
  conditional gap `98/37605` at `L=20000`; normal-approximation
  heuristic only, still `Omega(Lu)` reads to harvest from —
  recorded in Section 5.2, not promoted to a theorem).
  Attempting option (a): no decoder outside DS/WIDE2 was found
  in this packet; the honest deliverable is the wider-kind
  obstruction plus the decomposition.
- **Recommended next packet.** An independent audit of this
  note (in particular the `E[min(X,Z)]` bound, the DS+
  definition's exclusions, and the (P1) bookkeeping); then
  either a bandit-style lower bound for content-adaptive
  sequential elimination (the class Section 5.2 leaves open),
  or a growing-lag front end outside DS+ with a proved
  `O(nL)` bound, or a decoder for another named subclass of
  `U \ E_16` outside `WIDE2`.
- **Branch and commit.** `research/506-s50-o4wide-20261216`,
  based on `origin/optimal-noisy` (`c37b0c70`); signed commits
  per `AGENTS.md`, pushed to `origin` by the ssh URL.
