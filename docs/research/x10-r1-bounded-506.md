# Bounded lag classes of fixed size `b`: statistical success with free exact sums at `u = 3`, computation-kind obstruction, a sampled-anchor-position obstruction, and the exact uncovered set (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note, not yet independently audited.** Session 50,
2026-12-13, branch `research/506-s50-r1bounded-20261213`, based on
`origin/optimal-noisy` at `fe481937` (merge 140). This packet addresses
goal (1) and goal (2) of the bounded-class packet for gap-map leaf O3
of [m2-gap-map-506.md](m2-gap-map-506.md): the case left open by the
audited exact-argmax note [x10-r1-argmax-506.md](x10-r1-argmax-506.md)
(Theorem T and its Corollary: every growing class size
`b_max -> infinity` fails for exact-argmax `GROW`), namely **fixed
(bounded) class size** `b_max <= b` with `b` independent of `L`.
The settlement proved here is three-way:

- **Theorem B-stat (positive, statistical, at the slice `u = 3`).**
  With exact normalized class sums given free, anchor `x = 9` gratis,
  and the equal partition into classes of size at most a fixed
  `b >= 1`, the `GROW` argmax-plus-refinement output equals the spike
  lag (hence a rotation of the truth) with probability at least
  `7/8` on **every** anchor-9 `R1^{3C}` truth (Section 0.2), at
  `n0 = ceil(C_s L (3 + ln L))` with the explicit budget constant
  `C_s = 10^7 b^2` (depending only on `b`) and `L >= L0(b)` explicit
  in `b` and the standard constant `C_CCK` of (S-CCK). In particular
  **no anchor-9 three-`C` `R1` truth requires a growing class size**:
  Theorem T is sharp in the class size at this slice, at the
  `b`-dependent budget `C_s = 10^7 b^2`. The proof uses
  a crude gap bound `gap >= (3/5)/b_max` valid for every competitor
  class (Lemma GAP, Section 2), a variance lower bound
  `Var(D_r) >= (59/3600)^3 L/b_max^2` (Lemma VB), the Gaussian
  maximum upper bound, Borell–TIS, and the CCK transfer of the
  audited argmax note, with the inequalities reversed.
- **Theorem B-comp (computation-kind obstruction, bounded `b`).**
  For every fixed `b >= 1`, none of the exact computation kinds
  (i)–(iv) of the audited growing-class note computes the
  `M = Theta(L/b)` normalized class sums in worst-case `O(nL)`:
  the costs are `Theta(M n L)`, `Theta(nL log L)`,
  `Theta(nL^2)`, `Theta(nL^2/w)` respectively, each over budget by
  an unbounded factor (Section 5). No input-linear decoder is
  found; no general word-RAM lower bound is claimed.
- **Theorem AS (`POS-SUB` obstruction; a new design tried and
  refuted).** Sampling `tau` anchor **positions** per read and
  enumerating exact thirds at sampled anchors (`O(nL)` work for
  fixed `tau`), with a top-`K` shortlist and arbitrary in-shortlist
  stage 2, succeeds with probability at most `95/144 < 7/8`
  (`19/32` for `K = 1`) on each mirror at `n0`, `u = 3`, `B = L`,
  for every fixed `(tau, K, C_s)` and large `L` (Section 4). This
  sampling axis (anchor positions) is disjoint from `SVOTE`
  (sampled thirds), `UC`/`ADAPT-UC` (sampled observed-`C` thirds)
  and `A0` (sampled triples).

No `(P-sound)` certificate for a bounded-class branch is proved
here: the imported slice `(P-sound)` of the combined three-`C`
branch (Theorem C of [x10-cand3-remainder-506.md](x10-cand3-remainder-506.md),
at `B = L`) is a property of that branch's own checks and is not
transferred to a `GROW` output; soundness for `B > L` remains open
for every anchored-profile branch; and the audited shared check
`Psi^sharp` is complete only on the rigid `H_R1` slice, which the
mirrors are not in (Section 6.2). The general-`u` statistical tail
for bounded `GROW` is also open: the CCK transfer error is
polynomial in `L`, not `2^-u` (Section 3.5). **Goal A and milestone
2 are not achieved**; gap-map leaf O3 remains open. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.

Companion finite verifier:
[`verify_506_x10_r1_bounded.py`](verify_506_x10_r1_bounded.py)
(standard library and `fractions.Fraction` only; exact
integer/Fraction arithmetic; no floating point in any decision; no
randomness — finite instances are labelled evidence for the listed
instances only; 46 checks).

Labels: **proved here** (argument in this note from the §1 imports),
**imported audited** (proved in a named independently audited note,
at that scope), **standard** (a named standard external theorem,
stated with its constant in §1; not an audited import), **verified
finite** (exact bounded computation; listed instances only),
**context** (named, not used in a proof), **open**.

## 0. Result

Throughout `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`, `d0 = x0 - y0 =
14/15`, `L >= 2`, `u >= 3`, `B0 = 2000`, `L1 = 5000`, and `C_506`,
`N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections
1, 1.2, 3.2 (imported audited).

### 0.0 Two readings of `R1` (disambiguation, proved statements kept apart)

The packet framing overloads `R1` (gap map §4 item 9). This note
keeps the two readings separate and proves statements about both,
labelled:

- **`R1reg` (the regime):** `{L < h < 6L/5}`, the home band of `X9'`
  in gap-map leaf O3. Only `(P-complete)` on `W_R1` is proved there
  (imported audited, E17 of the gap map).
- **`R1` (`3C`) (the word family):** the primitive `A`-else three-`C`
  family with `L > L1` and cyclic gaps `(x,a,L-x-a)`,
  `1 <= x <= B0`, `B0 < a < L-B0`, `B0 < L-x-a < L-B0` (so
  `Pk = {x}`), at the operating slice `B = L`, `h = L`
  ([x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) §0,
  imported audited, repaired). The `GROW` class, Theorem G and
  Theorem T are defined on this family (anchor `x = 9` gratis,
  mirrors `S = (9,3000,L-3009)`, `S' = (9,L-3009,3000)`), and this
  note's Theorems B-stat, B-comp and AS are statements about it.
  They are **disjoint** from `R1reg` (which has `h > L`): settling
  bounded `GROW` on `R1` (`3C`) does not close O3, and this note
  does not claim it does. Section 6.3 treats `R1reg` separately
  (Theorem REG).

**Definition (bounded `GROW` at fixed `b`).** Fix an integer
`b >= 1` independent of `L`. The *bounded partition* of
`A_9 = {1,...,L-1} \ {L-9}` (size `L-2`) is into
`M = ceil((L-2)/b)` consecutive classes in increasing lag order with
sizes differing by at most one (`b_min = floor((L-2)/M)`,
`b_max = ceil((L-2)/M)`; then `b_max <= b` since `(L-2)/M <= b`, and
`b_min >= b_max - 1`, `b_min >= b_max/2` for `b_max >= 2`). A
*bounded-`GROW(b)` estimator* is a `GROW(M,C_W)` estimator
(Definition GROW of the audited growing note, §0.1 there) for this
partition, for some fixed `C_W >= 1`: stage 1 computes the exact
normalized class sums `S_J/|J|` (here: given free in Theorem
B-stat; costed separately in Theorem B-comp), selects an argmax
class, and stage 2 outputs any lag in that class. Theorem B-stat
takes stage 2 to be exact refinement (argmax of `Fbar` inside the
class); Theorem T's refutation allows arbitrary stage 2.

Sample sizes are `n0 = ceil(C_s L (3 + ln L))` with a fixed budget
constant `C_s >= 1`; then `3L <= n0 <= (4/3) C_s L (3 + ln L)`
(ceiling bound as in the audited notes). `ln` is the natural
logarithm. The word-RAM model is that of the audited `R1` note
Section 0 (word size `w = Theta(log(nL))`).

### 0.1 Theorem B-stat statement

**Theorem B-stat (bounded classes succeed statistically at `u = 3`;
proved here modulo (S-BT), (S-CCK)).** *Fix an integer `b >= 1`,
put `C_s := 10^7 b^2`, and let `C_CCK >= 1` be the constant of
(S-CCK) (enlarged to `>= 1` if necessary). Let
`L0(b) := max{2^64, 33048 * 10^7 b^2 * C_CCK, (86016 C_CCK)^{16},
(4644864 C_CCK)^8}`. For every `L >= L0(b)`, at `n = n0`, `u = 3`,
`B = L`, anchor `x = 9` gratis, every bounded-`GROW(b)` estimator
with exact normalized class sums and exact in-class refinement
outputs the spike lag with probability at least `7/8` on every
truth `S in R1` (`3C`) with small gap `9` (cyclic gaps
`(9,a0,L-9-a0)`, `a0, L-9-a0 > B0`; no distinctness is needed, see
Section 2). At the slice
`n0 >= N_q` holds with gate constant
`c_q = 2 * 10^15 b^2` (depending only on `b`): by (I-NUP)/(I-X5),
`n0 <= (4/3) C_s L (3 + ln L) <= 2 * 10^15 b^2 N*(L,L,1/8)`
(verifier [V3]). For `n > n0` the estimator discards all but the
first `n0` reads (work still `O(nL)` worst case including the
input scan), so the `>= 7/8` success holds for every
`n >= n0` at `u = 3`. Hence bounded class size is not obstructed
statistically at `u = 3` on this family, for every fixed `b`.*

The mirrors are included (`a0 = 3000` resp. `c0 = L-3009`, both
good lags in the sense of Lemma VB). The mechanism is the reverse
of Theorem T: the spike gap is `Theta(1/b)` (Lemma GAP) while the
maximum of the `Q = M-1 = Theta(L/b)` scaled competitor
fluctuations is `O(sqrt(ln L))` in units of the per-coordinate
standard deviation, and the standardized gap
`tau_- >= 42 sqrt(ln L)` at `C_s = 10^7 b^2` dominates it.

### 0.2 Theorem B-comp statement

**Theorem B-comp (no named kind computes bounded class sums in
`O(nL)`; exact costs by definition of the kinds, imported audited).**
*For every fixed `b >= 1` and `C_W >= 1`, and `M = Theta(L/b)`, none
of kinds (i) per-class prefix scans, (ii) per-read radix-2 FFT,
(iii) sparse enumeration `A_r x C_r`, (iv) word-packed per-lag
popcount computes all `M` exact normalized class sums within
`C_W n L` worst-case word operations for large `L`: the costs are
`Theta(MnL) = Theta(nL^2/b)`, `Theta(nL log L)`, `Theta(nL^2)`,
`Theta(nL^2/w)` respectively (imported audited costs, growing note
§5; Section 5 restates them at bounded `b`). The in-class
refinement at size `<= b` is affordable by kind (iv) for large `L`
(`b <= w` eventually; imported Lemma W), so the blocker is exactly
stage 1. No method outside kinds (i)–(iv) is ruled out.*

### 0.3 Theorem AS statement

**Class `ANCHOR-POS(tau,K)` (new here).** Anchor `x = 9` gratis.
Stage 1: per read, draw `tau >= 1` fixed independent uniform
positions `t in Z_L` (estimator coins); for each draw with
`y_t = y_{t+9} = C`, enumerate the observed `C` positions `s` of the
read and vote for lag `a = s-(t+9)` (equivalently
`vote_a += u_{t+9+a}`). `Cnt(a)` is the total vote count. The
shortlist is the set of `K >= 1` fixed lags with largest `Cnt`
(any tie-break). Stage 2: any procedure with output in the
shortlist. Worst-case work of the natural instance is `O(nL)` for
fixed `(tau,K)`: one `O(L)` scan per read plus
`tau |C_r| <= tau L` per read.

**Theorem AS (proved here).** *Fix `C_s >= 1`, `tau >= 1`, `K >= 1`
integers. Let `M' = 10K` and
`L0_AS(C_s,tau,K) := max{864000000, 9640^4 (tau C_s)^2, 7010+10K}`. For every
`L >= L0_AS(C_s,tau,K)`, at `n = n0`, `u = 3`, `B = L`, every
`ANCHOR-POS(tau,K)` estimator succeeds (outputs the spike lag:
`3000` under `S`, `c0 = L-3009` under `S'`) with probability at
most `95/144 < 7/8` on **each** mirror, for any tie-break and any
stage-2 rule with output in the shortlist. For `K = 1` the bound
is `19/32`. Hence no `ANCHOR-POS(tau,K)` estimator is
`(P-complete)` on `R1` (`3C`) at the `N*` scale.*

### 0.4 Goal (2): which truths require growing classes, and what is uncovered

- **Three-`C` reading.** No anchor-9 `R1` (`3C`) truth requires a
  growing class size: by Theorem B-stat, every fixed `b >= 1`
  suffices statistically at `u = 3` (with free exact sums and
  `C_s` depending only on `b`). Every growing choice
  `b_max -> infinity` fails by the audited Theorem T Corollary
  (imported). The truths still uncovered for a length-blind
  `O(nL)` decoder are exactly: (a) truths with small gap
  `x != 9` (anchor localization is not part of `GROW`; the imported
  `out_c3` peak machinery is `(P-complete)` only on
  `H_S u H_A u R_collapse u N_bin^good`, disjoint from `R1`);
  (b) anchor-9 truths computationally (Theorem B-comp: no named
   kind; an unknown `O(nL)` kind is open); (c) the general-`u`
  tail (§3.5); (d) `(P-sound)` (§6.2); (e) `R0` and `N_rem`
  (imported open set). A design other than per-class selection is
  therefore still needed for (a) and (b); the design tried here for
  (b), `ANCHOR-POS`, is refuted (Theorem AS), as are the imported
  designs `SVOTE`, `UC`/`ADAPT-UC`, `A0`, scoped `SS-FFT`.
- **Regime reading.** On `R1reg`, the explicit family
  `S_L = A^{h-1}C` at `h = L+1` has bounded-ambiguity (BA6)
  subgroup order exactly `h -> infinity` (Theorem REG, §6.3,
  proved here): its close starts are all of `Z_h`, so no fixed `Q`
  covers the family in the BA6 sense, and it is not in `W_R1`.
  It is, however, covered at the `h`-correct level by the
  imported marker branch `MARK9` (the pattern `CAA` on offsets
  `{0,1,2}` occurs exactly once), which is a design other than
  per-class selection; the imported `(P-complete)` form is proved
  on `W_R1` only, `S_L` is not in `W_R1`, and every `(P-sound)`
  clause there is open, so O3 remains open (§6.3).

### 0.5 Exact remaining open set

No completeness on `R1` (`3C`), `R0`, `N_rem`, or `R1reg` is proved.
The remaining open set is: `R_rem u N_rem` (imported audited,
remainder note Theorem 6.2, repaired), with the `R1` (`3C`)
subcases not settled by this note exactly: (1) an `O(nL)`
computation of the class sums (fixed or growing class size) outside
kinds (i)–(iv), or
any `O(nL)` decoder for anchor-9 `R1` (`3C`) outside the refuted
classes (`SVOTE`, `SPARSE-EXACT`, `BLOCK_M` fixed `M`, `A0`,
scoped `SS-FFT`, `UC`/`ADAPT-UC`, `ANCHOR-POS`); (2) anchor
localization `x != 9` in `O(nL)` on `R1` (`3C`); (3) the
general-`u` (`u >= 4`) statistical tail of bounded `GROW`;
(4) `(P-sound)` for any bounded-`GROW` branch (slice transfer and
`B > L` both open, §6.2); (5) `R0`, `N_rem` by any method;
(6) `X9'` on `R1reg \ W_R1` (O3 proper). **Goal A and milestone 2
are not achieved**; no general lower bound is claimed.

## 1. Scope, sources, imports and standard theorems

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output).

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P (`(P-complete)`, `(P-sound)`), Definition V, `C_506`, `N*` | [composition3-promise-506.md](composition3-promise-506.md) §§1–3.2 + audit | imported audited |
| (I-NUP) | `N*(L,L,delta) <= 15000 L(t + ln L)`, `t = log2(1/delta)` | [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) + audit, via remainder §1 | imported audited |
| (I-X5) | `N*(L,L,2^-u) >= 10^-8 L(u + ln L)` | composition3 `X5`(3), via remainder §1 | imported audited |
| (I-C3) | Lemma 4.1 mean formula `E[F_g] = common + y0 d0^2 P(g) + d0^3 N_3(g)` (distinct offsets; `common` including the pair `(0,9)` term as in the audited argmax note §2); Corollary 4.2 `P(g) <= 6` for primitive `A`-else `S`; Lemma 4.3 `N_3(g) = 1` iff `g` is a rotation of `S`; (I-VAR) `Var(F_g) <= 500L`; exact-lag signal interval `[98/135, 3038/3375]` | [x10-cand3rest-506.md](x10-cand3rest-506.md) §§1–5 (repaired) + [x10-cand3-r1-506.md](x10-cand3-r1-506.md) §3.2 (audited) | imported audited (repaired) |
| (I-R1) | Lemma HC corollary `E|F-EX|^3 <= 20000 (E(F-EX)^2)^{3/2}`, `E(F-EX)^4 <= 531441 (E(F-EX)^2)^2` for degree-`<=3` multilinear forms; Lemma 4.1 proof pattern (degree-3 monomials, unique representation off progressions, rotation invariance at `h = L`); §4.3 mean bounds; obstructions `SVOTE`, `SPARSE-EXACT`, `BLOCK_M`, `A0`, scoped `SS-FFT` | [x10-cand3-r1-506.md](x10-cand3-r1-506.md) (audited, repairs R-A1–R-A6) | imported audited |
| (I-G) | `GROW(M,C_W)` definition; Theorem G; computation kinds (i)–(iv) costs; Lemma W (word-packed `O(w)` lags in `O(nL)`); Lemma R refinement form | [x10-cand3-r1-growing-506.md](x10-cand3-r1-growing-506.md) (audited, repairs R-B1–R-B8) | imported audited |
| (I-T) | Theorem T and Corollary: every `b_max -> infinity` fails for exact-argmax `GROW` on each mirror (`<= 5/16` / `<= 19/32`); Lemma P (`pairsum <= 6` for the mirrors); Lemmas VL/VU | [x10-r1-argmax-506.md](x10-r1-argmax-506.md) (audited, repairs R-T1–R-T6) | imported audited |
| (I-REM) | `R1`/`R0`/`R_rem`/`N_rem` definitions; Theorem C slice `(P-sound)` of `out_c3ext` at `B = L` with `C0_ext = 1.2*10^26`; `out_c3` `(P-complete)` on `H_S u H_A` | [x10-cand3-remainder-506.md](x10-cand3-remainder-506.md) (audited, repaired) | imported audited at repaired scope |
| (I-PS) | `Psi^sharp_u`: sound for length-`L` candidates, every truth `|S| <= B`, at `C = 2^203`; complete only on the rigid `B = L` slice `{h = L, S R1 at width min(9,L)}` | [psound-selfcheck-506.md](psound-selfcheck-506.md) (audited, repairs R-1–R-4) | imported audited |
| (I-REG) | `W_R1`/`WinSep`, `SEP`, `BA6` (subgroup order `Q <= 6`, thresholds `2k + 12(Q+1) a_h^{(Q)}`), `MARK9` definitions; `(P-complete)` on `W_R1` | [regime-r1-cover-506.md](regime-r1-cover-506.md) (audited) + audit | imported audited |

**Standard theorems used (stated with constants; not audited
imports).**

- (S1) Berry–Esseen, independent centred form, constant `1` (as in
  [x10-cand3-r1-506.md](x10-cand3-r1-506.md) §1); the iid form is
  the special case.
- (S3) `Phi(-1/8) >= 7/16` (normal density `<= 1/sqrt(2pi) < 1/2`).
- (S-BT) Borell–TIS concentration (two-sided form): for a centred
  Gaussian process with `sigma_+^2 = sup_t Var(G_t) < infinity`,
  `P(|sup_t G_t - E sup_t G_t| >= t) <= 2 exp(-t^2/(2 sigma_+^2))`
  for all `t >= 0`. (The audited argmax note quotes the lower-tail
  form with constant `1`; the upper tail used here is the same
  standard theorem with the factor `2`.)
- (S-CCK) High-dimensional CLT for maxima
  (Chernozhukov–Chetverikov–Kato, Ann. Statist. 41 (2013),
  Thm. 2.2), **exactly as stated in §1 of the audited argmax note**
  (constant `C_CCK > 0` carried symbolically; we enlarge it to
  `C_CCK >= 1` without loss, since enlarging `C_CCK` only weakens
  the bound and enlarges the `L0` conditions below). We apply it
  to coordinate-scaled summands with variances `1`
  (`c1 = C1 = 1`), standardised third moment `<= 20000` and fourth
  moment `<= 531441` by (I-R1).

No other external theorem is used. The elementary facts used with
their constants: `ln x <= x - 1` (hence `ln L <= 2 sqrt(L)` and
`ln L <= 14 L^{1/14}`), `n0 <= (4/3) C_s L (3 + ln L)` (imported
ceiling bound), and the certified bracket `e > 12/5` (partial
series; verifier [B]).

## 2. Setup, the crude gap bound, and the variance lower bound

Fix the anchor-9 section: `S in R1` (`3C`) with cyclic gaps
`(9,a0,c0)`, `a0, c0 > B0` (S is primitive `A`-else by the definition of
`R1`; equal gaps `a0 = c0` are allowed: (I-C3) Lemma 4.3 gives
`N_3(g) <= 1` and `N_3(g) = 1` iff `g` is a rotation of `S`, for
arbitrary gaps), at `B = L`, `h = L`. For `a in A_9`, (I-C3) Lemma 4.1 (audited argmax
§2 form) gives
`E[F_a] = common + y0 d0^2 P(a) + d0^3 N_3(a)` with
`common = L y0^3 + 9 y0^2 d0 + y0 d0^2 N_pair(9)`,
`P(a) = N_pair(a) + N_pair(9+a)`, `N_3(a0) = 1`, `N_3(a) = 0` for
`a != a0` in `A_9`. For a class `J` of the bounded partition write
`pairsum_J = sum_{a in J} P(a)` and `X_J = S_J/|J|` (normalised
class sum averaged over reads; `Z_J = X_J - E X_J`). Let `J*` be
the class containing `a0`, `b_* = |J*|`.

**Lemma GAP (crude gap for every competitor; proved here from
(I-C3)).** *For every class `J != J*` of the bounded partition,
`gap_J := E X_{J*} - E X_J >= (3/5)/b_max`, where `b_max <= b` is
the largest class size.*

*Proof.* `common` cancels in the difference:
`gap_J = y0 d0^2 (pairsum_{J*}/b_* - pairsum_J/b_J) + d0^3/b_*`.
Imported Corollary 4.2 applied to candidate offsets
`{0,9,9+a}` gives
`N_pair(9) + N_pair(a) + N_pair(9+a) = P_candidate(a) <= 6`, hence
`P(a) = N_pair(a) + N_pair(9+a) <= 6` for every lag, and
`pairsum_J/b_J <= 6` (average of `P(a)` over `J`). Dropping the
nonnegative term `y0 d0^2 pairsum_{J*}/b_*` and using
`1/b_* >= 1/b_max`,
`gap_J >= d0^3/b_max - 6 y0 d0^2/b_J >= d0^3/b_max - 6 y0 d0^2/b_min`.
For `b_max = 1` (`b_min = 1`): `gap_J >= d0^3 - 6 y0 d0^2 =
98/135 >= 3/5` (verifier [A]). For `b_max >= 2`,
`b_min >= b_max/2`, so
`gap_J >= (d0^3 - 12 y0 d0^2)/b_max = (2156/3375)/b_max
>= (3/5)/b_max` (verifier [A]: `2156/3375 >= 3/5`). `[]`

Remark: Lemma GAP needs no pairsum clustering (contrast Lemma P
of the audited argmax note, used there for the *upper* gap bound
in the obstruction). The crude bound suffices for the positive
direction at bounded `b` because the competitor maximum is
controlled in standardised units (§3).

**Lemma VB (variance lower bound vs the spike class; proved
here).** *For every competitor class `J != J*`, with `D_r` the
normalised per-read difference `X_J^{(r)} - X_{J*}^{(r)}`,
`Var(D_r) >= (59/3600)^3 L / b_max^2 > 0`. The same holds
unconditionally (the conditional law given the rotation is
rotation-invariant at `h = L`, imported pattern (I-R1)).*

*Proof.* Conditional on the rotation, `D_r` is multilinear of
degree `<= 3` in `u` with orthogonal monomial expansion
(imported audited Lemma 4.1 proof pattern, (I-R1)). Degree-3
monomials from non-progression triples
`T = {t,t+9,t+9+a}` with `a notin {9, L-18}` have a unique
representation overall (a second representation would be a second
forward-9 pair in `T`, forcing `a = 9` or `a = L-18`; imported
audited argument), hence coefficient exactly `1/b_J` or
`1/b_{J*}` in `D_r` (times sign) and no cancellation between the
two classes. The spike lag `a0` is good: `a0 > 2000` and
`a0 < L-2009` (since `c0 = L-9-a0 > 2000`), so
`a0 notin {9, L-18}` for `L > 2027`. The `L` triples from lag
`a0` are distinct non-progression triples with coefficient
`1/b_* >= 1/b_max`; dropping all other monomials (nonnegative
contributions) and using `prod v_i >= (59/3600)^3` (verifier [A]),
`Var(D_r) >= L b_max^{-2} (59/3600)^3`. `[]`

## 3. Proof of Theorem B-stat

Throughout §3, `b >= 1` and `C_s = 10^7 b^2` are fixed, `n0` is as
above, `Q = M-1 <= L` is the number of competitor classes, and
`sigma_j^2 = Var(Z_j - Z_{J*})` (average over `n0` reads, `j` over
competitors), `sigma_j^{pr}` the per-read standard deviation,
`sigma_j = sigma_j^{pr}/sqrt(n0)`.

### 3.1 Variance upper bound

For a class `J`, `Var(X_J^{(r)}) <= 500L`: each lag has
`Var(F_a) <= 500L` by (I-VAR), and the standard deviation of an
average is at most the average of the standard deviations
(triangle inequality in `L^2`). Hence
`Var(D_r) <= (sqrt(500L) + sqrt(500L))^2 = 2000L` for every
competitor difference, and
`sigma_+^2 := max_j sigma_j^2 <= 2000L/n0 <= 2000/(C_s (3+ln L))`
using `n0 >= C_s L (3+ln L)`.

### 3.2 Gaussian side

Let `(G_j)` be centred Gaussian with covariance `Cov(Z_j - Z_{J*})`
(scaled coordinates `G_j/sigma_j` have variance `1`).
Elementary maximum bound (proved here): for `lambda > 0`, by
Jensen,
`exp(lambda E sup_j G_j/sigma_j) <= E exp(lambda sup_j ...) <=
sum_j E exp(lambda G_j/sigma_j) = Q exp(lambda^2/2)`; optimising
`lambda = sqrt(2 ln Q)` gives
`E sup_j (G_j/sigma_j) <= sqrt(2 ln Q) <= sqrt(2 ln L)`.
Standardised gaps: with `gamma := (3/5)/b <= (3/5)/b_max <=
min_j gap_j` (Lemma GAP, since `b_max <= b`),
`tau_- := min_j gap_j/sigma_j >= gamma/sigma_+`. At
`C_s = 10^7 b^2`,
`tau_- >= (3/5) sqrt(C_s (3+ln L)/(2000 b^2))
= (3/5) sqrt(5000 (3+ln L)) >= 42 sqrt(ln L)`
(`sqrt(5000) >= 70`, `(3/5)*70 = 42`, verifier [V]; constants
depending only on `b` through `C_s/b^2 = 10^7`). Also
`sqrt(2 ln L) <= (3/2) sqrt(ln L)` (`2 <= 9/4`, verifier [V]).
Hence, by the two-sided form of (S-BT) applied to the scaled
process (`sigma_+ = 1`), at threshold `tau_-/2`:
`P_G(max_j G_j/sigma_j > tau_-/2)
<= P(sup >= E sup + (tau_-/2 - E sup))`
with `tau_-/2 - E sup >= 21 sqrt(ln L) - (3/2) sqrt(ln L)
>= 19 sqrt(ln L)`, so the bound is
`2 exp(-(19 sqrt(ln L))^2/2) = 2 exp(-(361/2) ln L)
<= 2 exp(-180 ln L) <= 1/64` (since `ln L >= 1` gives
`180 ln L >= 180 >= 8` and `e^8 > (12/5)^8 > 128`, verifier
[B][V3]).

### 3.3 CCK transfer

Apply (S-CCK) to the scaled per-read summands
`Y_{rj}/sigma_j^{pr}` (`j` over `Q <= L` competitors), as in §4.2
of the audited argmax note: variances `1`, standardised third
moment `<= 20000`, fourth `<= 531441` by (I-R1). With
`gamma_e := e^{-6}/(2 C_CCK)`,
`err <= C_CCK { n0^{-1/8} * 12 * log^{7/8}(Q n0/gamma_e)
+ n0^{-1/2} log^{3/2}(Q n0/gamma_e) u(gamma_e) + gamma_e }`
where `12` bounds `max(20000^{1/4}, 531441^{1/8})` (verifier [H])
and `u(gamma_e) <= 27 gamma_e^{-1/4} Q^{1/4}` by the fourth-moment
union bound (`27^4 = 531441`, verifier [H]), as in the audited
note. Under the conditions

- (LB2) `log(Q n0/gamma_e) <= 4 ln L`,
- (LB3) `L^{1/8} >= 6144 C_CCK (ln L)^{7/8}`,
- (LB4) `L^{1/4} >= 331776 C_CCK ln L`,

the three terms are at most `1/128` each:
Term1 `<= 12 * 4 * C_CCK (ln L)^{7/8} / L^{1/8}
= 48 C_CCK (ln L)^{7/8}/L^{1/8}` (using `n0 >= L ln L`,
`4^{7/8} <= 4`);
Term2 `<= 2592 C_CCK (ln L)/L^{1/4}` (using
`gamma_e^{-1/4} = (2 C_CCK)^{1/4} e^{3/2} <= 2 C_CCK * 6`:
`e^{3/2} <= 6` since `e^3 < 27 < 36`, and `(2C_CCK)^{1/4} <=
2 C_CCK` for `C_CCK >= 1`; `27*8*6*2 = 2592`, verifier [V3]);
Term3 `= C_CCK gamma_e = e^{-6}/2 <= 1/128` since
`e^6 > (12/5)^6 > 128` (verifier [V3]). Hence `err <= 3/128
< 1/32`. It remains that (LB2)–(LB4) hold at `L >= L0(b)`:
(LB2) reduces to `(8/3) C_s C_CCK e^6 (3+ln L) <= L^2`; with
`e^6 < 729` and `3+ln L <= 17 L^{1/14}` the left side is at most
`33048 C_s C_CCK L^{1/14}` (`(8/3)*729*17 = 33048`, verifier
[V3]), and `L >= 33048 C_s C_CCK` gives
`L^{27/14} >= L >= 33048 C_s C_CCK`.
(LB3): `ln L <= 14 L^{1/14}` gives
`(ln L)^{7/8} <= 14 L^{1/16}`, so `(86016 C_CCK)^{16} <= L`
suffices (`6144*14 = 86016`). (LB4): `ln L <= 14 L^{1/8}` for
`L >= 1` gives `(4644864 C_CCK)^8 <= L` suffices
(`331776*14 = 4644864`). All constants are recorded in verifier
[V3]. This proves `L0(b)` in Theorem B-stat is sufficient
(with `C_s = 10^7 b^2` substituted).

### 3.4 Assembly at `u = 3`

Failure of the argmax class (strict win required; ties counted as
failure) implies `exists j: X_j >= X_{J*}`, i.e.
`max_j (Z_j - Z_{J*})/sigma_j >= tau_-`, hence `> tau_-/2`. By
§3.2–3.3,
`P(argmax class wrong) <= P_G(max > tau_-/2) + err
<= 1/64 + 3/128 < 1/16`.
Refinement inside the correct class (size `<= b`): for
`a in J*`, `a != a0`, `D_a = Fbar_{a0} - Fbar_a` has
`E D_a >= Delta = 98/135` (imported exact-lag signal, (I-C3)) and
`E|D_a - E D_a|^4 <= 531444 (2000L)^2/n0^2` (imported Lemma HC
form, audited growing note Lemma R: `531444 = 531441 + 3`).
Markov and a union bound over `<= b-1` competitors give
`P(refine wrong) <= b * 531444 * (2000L)^2 / (n0^2 Delta^4)
<= b * 531444 * 2000^2 / (9 C_s^2 Delta^4) <= 1/16`
at `C_s = 10^7 b^2` (worst case `b = 1`; cross-multiplied exact
check, verifier [V]). Total failure `<= 1/16 + 1/16 = 1/8`, i.e.
success `>= 7/8 = 1 - 2^-3` on every anchor-9 `R1` (`3C`) truth,
for every tie-break. The gate comparison is in Theorem B-stat.
`[]` modulo (S-BT), (S-CCK).

### 3.5 Why this is only the `u = 3` slice

The CCK error `err` above is polynomial in `L` (`L^{-1/8}`
polylog terms), uniform in `u`; it cannot be made `<= 2^-u` for
`u -> infinity` at fixed `L` by enlarging `C_s` alone. A
general-`u` bounded-`GROW` proof would need an exponential
maximum tail (e.g. a chaos-concentration bound with explicit
constants), which is not proved here and is listed open (§0.5
item 3). The general-`u` statement for the *full* exact profile
is imported (audited Lemma 2.1 of the `R1` note: tournament
argmax at `n >= N_A(L,u)`), but computing the full profile is
kind (ii), cost `Theta(nL log L)` — not bounded `GROW` in `O(nL)`.

## 4. Theorem AS: sampled anchor positions do not decode the mirrors

Fix anchor `x = 9` gratis, mirrors `S = (9,3000,c0)`,
`S' = (9,c0,3000)`, `c0 = L-3009`, `L > 6009` (imported audited
membership, growing note §2). Class `ANCHOR-POS(tau,K)` is defined
in §0.3. Fix a competitor lag `a` in the subfamily
`A' = {4000, ..., 4000+10K-1}` (all in `A_9`, distinct from spike
and mirror, for `L > 7009+10K`, implied by `L >= L0_AS(C_s,tau,K)`). For a
read `Y_r` and one uniform anchor position `t`, the vote
difference contribution is
`xi = 1[y_t = y_{t+9} = C] (u_{t+9+a} - u_{t+9+a*}) in {-1,0,1}`,
where `a*` is the spike lag. Let `X_r` be the sum of the `tau`
trial contributions in read `r`; `D_a = sum_r X_r`. Success
(a* in the top-`K` shortlist) requires `N_beat := #{a in A' :
D_a > 0} <= K-1`.

**Per-read moments (proved here).** `E[X_r] =
tau (E F_a - E F_{a*})/L in [-tau/L * 3038/3375, -tau/L *
98/135]` (imported exact-lag signal interval, (I-C3); verifier
[A]). `Var(X_r) >= tau/216000` for `L >= 864000000`: conditional
on `Y_r`, trials are iid, so by total variance
`Var(X_r) >= tau E[Var(xi|Y_r)]` and
`E[Var(xi|Y_r)] = E[xi^2] - E[(E[xi|Y_r])^2]`. Now
`E[xi^2] = (E F_a + E F_{a*} - 2 E H)/L` with
`H = sum_t u_t u_{t+9} u_{t+9+a} u_{t+9+a*}` (since
`(u-v)^2 = u+v-2uv` for bits, `u,v` at distinct positions
`t+9+a`, `t+9+a*`). `E F_a >= L y0^3 = L/216000` (imported
Lemma 4.1, all terms nonnegative). `E H <= L y0^4 + 12`:
conditional on the rotation, `E[u_t u_{t+9} u_{t+9+a}
u_{t+9+a*}] = prod p` over the four distinct positions, equal to
`y0^4` unless at least one position is a truth `C` position; each
of the 4 offsets hits each of the 3 `C` positions for exactly one
`t`, so at most 12 values of `t` have a hit, each contributing
`< 1`. Hence `E[xi^2] >= 2/216000 - 2/12960000 - 24/L`
(`y0^4 = 1/12960000`). Also `E[(E[xi|Y_r])^2] =
E[(F_a - F_{a*})^2]/L^2 <= (2000L+1)/L^2` (imported (I-VAR):
`Var(F_a - F_{a*}) <= 2000L`, plus `(E diff)^2 <= 1`). For
`L >= 864000000`: `24/L <= 1/36000000` and
`2000/L + 1/L^2 <= 1/432000 + 1/36000000` (verifier [A]), so
`E[Var(xi|Y_r)] >= 59/6480000 - 1/432000 - 1/36000000
>= 1/216000` (verifier [A]).

**Signal-to-noise and Berry–Esseen.** `|E D_a| <= tau n0/L`
(since `3038/3375 < 1`), `Var(D_a) >= n0 tau/216000`, so
`|E D_a|/sqrt(Var(D_a)) <= sqrt(tau n0) sqrt(216000)/L
<= 1205 sqrt(tau C_s)/L^{1/4} <= 1/8` for
`L >= 9640^4 (tau C_s)^2` (using `n0 <= (4/3) C_s L (3+ln L)`,
`3+ln L <= 5 sqrt(L)` for `L >= 9` from `ln L <= 2 sqrt(L)`,
`sqrt(216000) <= 465`, `sqrt(20/3) <= 2.59`; verifier [V2]).
`X_r` are iid, `|X_r| <= tau`, `E|X_r - E X_r|^3 <= 2 tau
Var(X_r)`; Berry–Esseen (S1) error
`<= 2 tau/sqrt(n0 Var(X_r)) <= 2 sqrt(216000 tau/n0)
<= 1/32` for `L >= 29760^2 tau` (verifier [V2]; implied by
`9640^4 (tau C_s)^2` since `tau C_s >= 1`). Hence
`P(D_a > 0) >= (1 - Phi(1/8)) - 1/32 >= 13/32` (S3) for each
`a in A'`, on each mirror (the mirror argument swaps `a*`).

**Markov count.** `E[N_beat] >= (10K)(13/32)`, so
`P(success) <= P(N_beat <= K-1)
<= E[10K - N_beat]/(9K+1) <= 10K * (19/32)/(9K+1)
<= (19/32)(10/9) = 95/144 < 7/8` (verifier [V2]), for every
stage-2 rule with output in the shortlist and every tie-break.
At `n0` with `C_s := max(1, 15000 c_q)`, `n0 >= N_q` at `B = L`
by (I-NUP), so `(P-complete)` fails for every
`ANCHOR-POS(tau,K)` member, for every fixed `(tau,K,C_s)`. `[]`

Scope: fixed `tau` anchor positions per read, exact thirds at
sampled anchors, anchor gratis, `u = 3`. Growing
`tau = tau(L) -> infinity` (work `Theta(tau n L)`, over budget
unless capped) and capped variants are outside the class; the
cap converts the design to anchor subsampling with discarded
reads, whose signal-to-noise scaling is the same `tau`-per-read
computation above with `tau` replaced by the cap — no proof is
given for capped variants, and none is claimed.

## 5. Computation kinds at bounded `b` (Theorem B-comp)

Imported audited costs (growing note §5.1–5.2), restated at
`M = ceil((L-2)/b) = Theta(L/b)` for fixed `b >= 1`:

| kind | method | cost (whole input, worst case) | over-budget factor |
|---|---|---|---|
| (i) | per-class window/prefix scan | `Theta(M n L) = Theta(n L^2/b)` | `Theta(L/b)` |
| (ii) | per-read radix-2 FFT + class summation | `Theta(n L log L)` | `Theta(log L)` |
| (iii) | sparse enumeration `A_r x C_r` | `Theta(n L^2)` | `Theta(L)` |
| (iv) | word-packed per-lag popcount | `Theta(n L^2/w)` | `Theta(L/w)` |

Kind (iv) is exact (`F_a = popcount(v AND (u >> (9+a)))`,
`v = u AND (u >> 9)`; imported Lemma W): computing all `L-2` lags
costs `Theta(L^2/w)` per read by definition of the per-lag kind.
At bounded `b` the refinement inside the winning class (at most
`b <= w` lags for `L` large, since `w = Theta(log(nL)) -> infinity`
at the operating `n0`) costs `O(nL)` by kind (iv) (imported Lemma
W), and is statistically sufficient at `C_s` as in §3.4 — so
Theorem B-comp is exactly a stage-1 computation obstruction for
the named kinds, with no unknown-kind lower bound claimed.

## 6. Goal (2) in detail

### 6.1 Three-`C` truths: none requires growing `b`; the uncovered list

By Theorem B-stat every anchor-9 `R1` (`3C`) truth is covered
statistically at `u = 3` by every fixed `b >= 1`; by the imported
Theorem T Corollary every `b_max -> infinity` choice fails on
the mirrors. Hence the set of anchor-9 truths "whose classes must
grow with `L`" (in the sense that bounded `b` fails but growing
`b` succeeds) is **empty**, and the set whose bounded class fails
statistically at `u = 3` (free sums) is also empty. What remains
uncovered for an `O(nL)` length-blind decoder is exactly §0.5
items (1)–(5): computation kind, anchor `x != 9`, general-`u`
tail, `(P-sound)`, `R0`/`N_rem`. A design other than per-class
selection is needed for items (1)–(2); Theorem AS refutes the
sampled-anchor-position design tried here, and the imported
audited obstructions refute `SVOTE`, `SPARSE-EXACT`, `BLOCK_M`,
`A0`, scoped `SS-FFT`, `UC`/`ADAPT-UC`. No successful alternative
design is exhibited.

### 6.2 Certificates and `(P-sound)`

Theorem B-stat is a completeness statement for the free-sums
statistic; it does not by itself give a branch in Definition P,
which also requires an `O(nL)` computation and a
`VERIFY_u`-accepted certificate with `(P-sound)`. Two imported
facts delimit what is available:

- Slice soundness at `B = L` is proved for `out_c3ext`'s own
  checks (Theorem C, (I-REM), `C0_ext = 1.2*10^26`), not for an
  arbitrary `GROW` candidate `g_a`. Transferring it would require
  proving that `GROW`'s output passes exactly those checks with
  the same wrong-accept bound; this is **open** and is not claimed.
- `Psi^sharp` (I-PS) is sound for length-`L` candidates at every
  truth `|S| <= B` (`C = 2^203`), but complete only on the rigid
  slice `H_R1` (width `min(9,L)`). The mirrors are not in `H_R1`:
  in `S = (9,3000,c0)` the 9-mer `A^9` occurs at `Theta(L)`
  cyclic starts, so the vertex `A^8` of `G9(S)` has non-loop
  out-edge multiplicity `> 1`, violating `R1mult`. Hence wrapping
  bounded `GROW` with `Psi^sharp` would reject correct mirror
  outputs; it gives no certificate here.

Soundness for `B > L` for anchored-profile branches remains open
exactly as in the audited `R1` note (§0.4 item 4 there).

### 6.3 Regime reading: an explicit growing-ambiguity family

**Theorem REG (proved here).** *For every `L > 5`, the word
`S_L = A^{h-1}C` with `h = L+1` lies in `C_506(L)` and in
`R1reg`; `D_s(S_L) = 2` for every `s != 0`; hence every subgroup
`H0 <= Z_h` covering all close starts in the BA6 sense
((I-REG): `D_s >= 2k + 12(Q+1) a_h^{(Q)}` for `s notin H0`,
`k = h-L = 1`) equals `Z_h`, so the BA6 ambiguity order of `S_L`
is `h -> infinity`. The family is not in `W_R1` (`WIN_R1` of (I-REG): `L >= 400` and
`WinSep(2/5-1/L)`) for any `L`: by the `L >= 400` clause for
`L < 400`, and for `L >= 400` because
`Hamming(W_0,W_s) <= D_s = 2 < 2L/5 - 1` (window Hamming is a
sub-sum of the rotation comparison, regime note Lemma 3.1(2)).*

*Proof.* `S_L` is primitive (a single `C`; a nontrivial period
would preserve the `C`-set). Singleton own-length `L`-spectrum
fibre: the cyclic `L`-windows of `S_L` (`h = L+1` starts) are
`A^L` (exactly one start, the one missing the `C` position) and
`A^j C A^{L-1-j}` for `j = 0,...,L-1` (exactly one window per
`C` position). If a length-`h` word `T` has the same multiset,
`T` has an all-`A` window, so `T` has a run of `L` consecutive
`A`'s cyclically; if `T` had `>= 2` `C`'s, every length-`L`
window (missing exactly one position) would still contain a
`C`. Hence `T` has exactly one `C`, is a rotation of `S_L`, and
the fibre is the rotation class: `S_L in C_506(L)`. `h = L+1`
satisfies `L < h < 6L/5` iff `L > 5`. `D_s(S_L) = 2`: rotation by
`s != 0` moves the unique `C` to a different position, creating
exactly two mismatches. The BA6 threshold
`2k + 12(Q+1) a_h^{(Q)} >= 2 + 24 > 2` for every `Q >= 1`
(`a_h^{(Q)} >= 1`; `A_Q` is defined for `Q = 1..6`), so every `s != 0` is a close start and any
covering subgroup is `Z_h` itself, of order `h`. `W_R1` (`WIN_R1`, (I-REG)) membership needs `L >= 400` and
`Hamming(W_x,W_y) >= 2L/5 - 1` for all starts `x != y`; here
`Hamming(W_0,W_s) <= D_s = 2 < 2L/5 - 1` for `L >= 400`
(window Hamming is a sub-sum of the rotation comparison,
regime note Lemma 3.1(2)), and the `L >= 400` clause excludes
smaller `L`. `[]`

Finite evidence: verifier [C4] checks `D_s = 2` for
`L = 2..60`; [C5] brute-forces the singleton fibre for
`L = 2..7` (all `4^h` words). The general fibre proof above is
the proof; the brute force is instance evidence only.

Coverage remark (honest scope): `S_L` is `h`-correctly covered by
the imported marker branch `MARK9` (pattern `CAA` on offsets
`{0,1,2}`, span `2 <= 9L/10`, occurs exactly once cyclically;
(I-REG)), which is a design other than per-class selection. So
Theorem REG shows the BA6/per-class design needs growing `Q` on
this family — it does not show `S_L` is uncovered by every
audited branch, and it does not close O3. The `(P-complete)` form
on `W_R1` (imported) does not include `S_L`.

### 6.4 Census (finite evidence only)

- Mirrors at `L = 10000`: `R1` gap inequalities, distinct gaps,
  trivial `C`-set stabiliser (all 9999 rotations), six directed
  distances, `P(a) <= 6` on `A_9` (verifier [C][C2]).
- Scaled three-`C` census: `L = 12..48`, `C`-sets with pairwise
  distinct gaps, counted as pointed presentations at a distinguished
  start (15576 presentations = 3 x 5192 rotation classes; the literal
  `R1` (`3C`) needs `L > 5000`, so this is a scaled analogue,
  labelled as such): for `b = 1..5`, `P(a) <= 6` for every lag and
  the exact Lemma 4.1 gap satisfies `gap_J >= 3/(5 b_max)` for
  every competitor class (verifier [C3]). This is finite evidence
  for the instances listed; Lemma GAP is proved for all `L`
  in §2.
- Regime family: [C4][C5] above.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_r1_bounded.py` (standard
library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no floating point in any decision; no randomness).

It checks:

- [A] channel constants `d0^3 = 2744/3375`, `y0 d0^2 = 49/3375`,
  crude gap `d0^3 - 12 y0 d0^2 = 2156/3375 >= 3/5`, exact-lag
  `98/135 >= 3/5` and `Delta^4`, POS-SUB mean upper endpoint
  `3038/3375`, the variance-lower-bound fraction
  `59/6480000 - 1/432000 - 1/36000000 >= 1/216000` and
  `24*36000000 = 2000*432000 = 864000000`, Bernoulli
  `v(1/60)^3`;
- [B] certified `e > 12/5` (partial series) and
  `e < 3` (partial sum plus geometric tail), `(12/5)^4 > 32`;
- [V] `sqrt(5000) >= 70`, `(3/5)*70 = 42`, `sqrt(2) <= 3/2`,
  Gaussian exponent `27*10^7/400000 = 675`, the `E sup` condition
  `9*10^7 >= 400000`, and the refinement inequality at
  `C_s = 10^7`, `b = 1` (cross-multiplied exact integers);
- [V2] POS-SUB thresholds: `sqrt(216000) <= 465`,
  `sqrt(20/3) <= 259/100` (squared exact form
  `465^2*20 <= 3*1205^2`), `1205*8 = 9640`, `9640^2`,
  `29760^2`, `2000/864000000 = 1/432000`, `95/144 < 7/8`,
  `10K/(9K+1) <= 10/9` at `K = 1,2,3,10,100,10000`;
- [V3] CCK allocation constants `48*128 = 6144`,
  `2592*128 = 331776`, `6144*14 = 86016`,
  `331776*14 = 4644864`, `(8/3)*729*17 = 33048`,
  `27*8*6*2 = 2592`, `(12/5)^6 > 128`, `19^2 = 361`,
  `361/2 > 180`, gate constant `(4/3)*10^15 <= 2*10^15`;
- [H] hypercontractivity constants `27^4 = 531441`,
  `20000^(1/4) < 12`, `531441^(1/8) < 6`, `531444 = 531441+3`;
- [S] final fractions `1/16+1/16 = 1/8`, `13/32`;
- [C][C2] mirrors at `L = 10000` (gaps, stabiliser over all
  rotations, directed distances, `P(a) <= 6`);
- [C3] scaled census `L = 12..48` (15576 truths: `P(a) <= 6`,
  `gap_J >= 3/(5 b_max)` for `b = 1..5`);
- [C4][C5] regime family `A^{h-1}C`: `D_s = 2` for `L = 2..60`,
  singleton fibre by brute force for `L = 2..7`.

Recorded output 2026-12-13 (46 checks, all passing):

```
OK: all x10-r1-bounded checks passed (46 checks)
```

(Full line-by-line output is reproduced by running the verifier.)

## 8. Ledger

- **Question.** #506 milestone 2, exactly `eps = 1/20`, scope lock
  of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
  gap-map leaf O3: settle the bounded-class case left open by
  Theorem T — for classes of size at most a fixed `b` (independent
  of `L`), either an input-linear decoder for `R1` truths with
  ambiguity classes `<= b`, with a `(P-sound)` certificate, exact
  constants depending only on `b`, and worst-case `O(nL)` time, or
  an exact obstruction; and say exactly which `R1` truths remain
  uncovered (must any have growing classes?), whether a design
  other than per-class selection is needed for them, with an exact
  census for small `L` where it helps.
- **Result.** Bounded `GROW` is settled three-ways, with the two
  `R1` readings kept apart (§0.0). Statistically at `u = 3`
  (free exact sums, anchor 9 gratis): **success** — Theorem
  B-stat: every fixed `b >= 1` succeeds with probability `>= 7/8`
  on every anchor-9 `R1` (`3C`) truth at `C_s = 10^7 b^2`,
  `L >= L0(b)` explicit in `b` and `C_CCK`; gate constant
  `c_q = 2*10^15 b^2`. Hence no anchor-9 truth requires growing
  `b`, and Theorem T is sharp in class size at the `b`-dependent
  budget. Computationally:
  **obstruction for the named kinds** — Theorem B-comp: kinds
  (i)–(iv) cost `Theta(nL^2/b)`, `Theta(nL log L)`,
  `Theta(nL^2)`, `Theta(nL^2/w)` at bounded `b`; no `O(nL)` decoder
  is found and no general lower bound is claimed. New design
  tried: `ANCHOR-POS(tau,K)` (sampled anchor positions, exact
  thirds) — **refuted** (Theorem AS, success `<= 95/144` on each
  mirror). Regime reading: the family `A^{h-1}C` at `h = L+1`
  has BA6 ambiguity order `h -> infinity` and is outside `W_R1`
  (Theorem REG), but is `h`-correctly covered by the imported
  marker design `MARK9`, so it shows per-class (BA6) selection
  needs growing `Q` there, not that the family is uncovered.
  No `(P-sound)` certificate for a bounded branch is proved
  (slice transfer and `B > L` open; `Psi^sharp` incomplete on the
  mirrors), and the general-`u` tail is open (CCK is polynomial).
  Exact remaining open set: §0.5. Milestone 2 not achieved.
- **Epistemic class.** Research note: Theorem B-stat is proved
  here modulo (S-BT) and (S-CCK) (standard, constants carried
  symbolically as in the audited argmax note) from imported
  audited lemmas at their audited scopes; Theorem AS is proved
  here from imported audited lemmas plus (S1), (S3); Theorem
  B-comp restates imported audited exact kind costs; Theorem REG
  is proved here from the imported BA6/`W_R1` definitions;
  finite verifier evidence (46 exact checks) for listed
  constants/instances only, including a scaled census
  (`L = 12..48`) labelled as an analogue of the literal
  `L > 5000` family; **not yet independently audited**; no kernel
  check; no milestone completion.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  statistical statements at the slice `B = L`, `u = 3` (failure
  there refutes `(P-complete)`; success there is not full
  `(P-complete)`); primitive singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*`, Definition P/V, the
  word-RAM model, and `GROW` as imported/stated; anchor `x = 9`
  gratis where stated (strengthening for obstructions,
  limitation for the positive theorem).
- **Evidence.** Sections 2–6; verifier output in §7 (46 exact
  checks, integers/Fraction only); `scripts/check-research-docs.py`
  passes on this branch (recorded at commit time);
  `git merge-tree` against `origin/optimal-noisy` clean (recorded
  at commit time).
- **Failed approaches.** Positive `O(nL)` routes not found:
  computing bounded class sums by kinds (i)–(iv) (each over budget
  by an unbounded factor at every fixed `b`); sampled
  anchor-position voting with exact thirds (`ANCHOR-POS`,
  Theorem AS: per-read signal `O(tau/L)` against conditional
  `sd Theta(sqrt(tau))`, ratio `-> 0`). Imported failed routes
  not repeated: `SVOTE`, `SPARSE-EXACT`, `BLOCK_M` (fixed `M`),
  `A0`, scoped `SS-FFT`, `UC`/`ADAPT-UC`, growing-class exact
  argmax (Theorems G and T). Certificate routes not available:
  `Psi^sharp` (incomplete off the rigid slice; mirrors not rigid),
  slice `(P-sound)` transfer (open). General-`u` route blocked:
  CCK error is polynomial in `L`, not `2^-u`.
- **Recommended next packet.** Either (a) an `O(nL)` computation
  kind outside (i)–(iv) for the `Theta(L/b)` bounded class sums
  (equivalently, enough of the anchored profile at bounded class
  aggregation), together with the general-`u` exponential tail
  and a `(P-sound)` check for its outputs; or (b) anchor
  localization for `x != 9` in `O(nL)` on `R1` (`3C`) joined to
  (a); or (c) a delimited word-RAM lower bound separating
  `O(nL)` from `O(nL log L)` for the bounded class sums. For O3
  proper (`R1reg \ W_R1`), the regime family of Theorem REG is
  covered only at the `h`-correct marker level; a
  promise-certified branch there remains open.
- **Branch and commit.** `research/506-s50-r1bounded-20261213`,
  based on `origin/optimal-noisy` at `fe481937`; commits signed
  (Otto Jung, GPG `-S`, co-authored-by the managed agent
  identity); pushed to origin (verified with `git ls-remote`);
  no merge into `main`; no GitHub post.

## Repair notice (2026-12-14, packet r1gapfix)

**The proof of Lemma GAP in §2 is invalid as written; the statement is
repaired and proved, for every `b` and every anchor `x`, in
[x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) (Lemma GAP-R).** The step
`-6 y0 d0^2/b_J` silently uses the sum bound `pairsum_J <= 6`, which is not
established; only the average bound `pairsum_J/b_J <= 6` is. The repair note
gives a complete elementary proof by splitting on `b_max` (crude for
`b_max <= 2`, an overlap bound for `b_max = 3`, a pair-mass bound for
`b_max >= 4`), with exact `Fraction` checks in
`verify_506_x10_r1_gap_fix.py`. Consequently the gap input of Theorem B-stat
(§3.2) is restored. No other statement in this note changes, and this notice
is additive: the text above is kept exactly as written.
