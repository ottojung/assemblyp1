# Independent audit of `lemmaw-span-506.md` (#506 milestone 2, leaf O7, `o7spanaudit` packet)

Status: **independent audit review; no Lean, no milestone completion.**
It audits [lemmaw-span-506.md](lemmaw-span-506.md) (Theorem SpanPos:
same-length Lemma W at exponential `B`, including the Theorem Blind pair;
Theorem SpanObs: defeat of the studentised width-`L` coordinatewise
classes near `B ~ L`) and its companion verifier
[verify_506_lemmaw_span.py](verify_506_lemmaw_span.py) as shipped on
`origin/research/506-s50-o7span-20261215` (tip `84c63acf`, based on
`origin/optimal-noisy` at `33ea2364`). This audit branch is based on that
packet branch with `origin/optimal-noisy` merged in (local merge
`aabd0010`). Exactly `epsilon = 1/20`; the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) applies
unchanged (milestone 2, primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, the
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM
`O(nL)` for `n >= 1` including preprocessing and output).

Audit verifier, written for this review with no code shared with the
packet's verifier:
[`verify_506_lemmaw_span_audit.py`](verify_506_lemmaw_span_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; `10,482` exact checks, about 1 s; blocks
A–G: channel inverse and Lemma F2 exhaustive/support counterexample,
elementary exponential/Chernoff bounds, finite spectra/fibres/membership
and same-length gaps, SpanPos inequalities/Bernstein/dispatch/delta
conversion, SpanObs sufficient-condition instances at explicit `L` and
class-threshold arithmetic, exact deconvolved numerator representation,
and scope/repair text).

Labels as in the packet note: **PASS**, **PASS with repairs**, **FAIL**;
**proved**, **imported audited**, **verified finite**, **evidence**,
**open**.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem SpanPos: subsampled deconvolved width-`L` check with fixed threshold `1/(4U)`, worst-case `O(nL)` for all `n >= 1`, concentration/`C N*` sample count uniformly in `0 < delta <= 1/8`, exact Theorem Blind gap `>= 1/h` at a support coordinate | **PASS with repairs** (R-SPAN-2, R-SPAN-3, R-SPAN-5; core theorem and blind-pair separation correct) |
| 2 | Theorem SpanObs: classes `SD/PD_c/SN/PN_c` precisely defined and containing `Psi_W`/`Psi_N`; `Var_g(T_w) >= V^L/m - 1` with `V = 3307/3136`; Lemma Typ; defeat at `B = 2L+12` for every fixed `C,c`, same- and cross-length; not a general lower bound | **PASS with repairs** (R-SPAN-4, R-SPAN-6; proof and quantifiers correct) |
| 3 | Lemma F2 and imports (J1)–(J8) used at their audited scopes | **PASS with repairs** (R-SPAN-1: support restriction on the final variance bound; imports (J1)–(J8) at audited scope) |
| 4 | Scope: Lemma W general and O7 stay OPEN, cross-length Lemma W at general `L` not claimed, E27 keeps its label, no other leaf upgraded | **PASS** |
| 5 | Packet verifier rerun: `2,552` checks test stated claims and are not vacuous | **PASS** (minor inert assertion in `find_L`, N-SPAN-1) |

AUDIT-STATUS: <<item 1 **PASS with repairs** (R-SPAN-2 dispatch arithmetic, R-SPAN-3 arbitrary-delta extension via (J8), R-SPAN-5 word-RAM runtime accounting; theorem SpanPos and the Theorem Blind gap `>= 1/h` are correct); item 2 **PASS with repairs** (R-SPAN-4 precise class definitions and Psi_W/Psi_N membership, R-SPAN-6 g'_L membership; obstruction at `B = 2L+12` for every fixed `C,c`, same- and cross-length, correct and not a general lower bound); item 3 **PASS with repairs** (R-SPAN-1: Lemma F2's `Var >= V^L/|x| - 1` holds only for `w in supp(p_x)`; false outside support with exact `L=100` counterexample; imports (J1)-(J8) at audited scopes); item 4 **PASS** (Lemma W general and O7 stay **OPEN**, cross-length Lemma W at general `L` not claimed, E27 label unchanged, no other leaf upgraded); item 5 **PASS** (packet verifier reruns `OK (2552 exact checks)` in about 7.6 s and tests stated claims; minor inert tautology in `find_L`; independent audit verifier 10,482 exact checks, no shared code)>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

## 1. Repairs

All repairs are applied inline in [lemmaw-span-506.md](lemmaw-span-506.md)
with dated notes.

**R-SPAN-1 (2026-12-16, Lemma F2, support restriction).** The final
inequality `Var_x(T_w) >= p_x(w) V^L - p_x(w)^2 >= V^L/|x| - 1` is
**false as written for `w notin supp(p_x)`**. Exact counterexample:
`L = |x| = 100`, `x = A^99 C`, `w = G^100`. Then `p_x(w) = 0`,
`E_x[T_w] = 0`, every window of `x` mismatches `w` at all 100 positions,
so `Var_x(T_w) = E_x[T_w^2] = U0^100` (with `U0 = 59/3136`), while
`V^100/100 - 1 > 0` (with `V = 3307/3136`). The proof's step
`p_x(w) >= 1/|x|` requires `w in supp(p_x)`. The repaired statement
restricts the inequality to `w in supp(p_x)` and records the
counterexample. This does not affect Theorem SpanObs: every use there is
on `T(g) subset supp(p_g)`, and for `w in supp(p_g)` the bound
`Var_g(T_w) >= V^L/m - 1` is valid. The audit verifier reproduces the
counterexample exactly and also exhaustively verifies the corrected
bound on small words.

**R-SPAN-2 (2026-12-16, §2 dispatch chain).** The displayed chain
`C_1 c_B >= 8*10^13 * (4/3) >= (4/3)G` was arithmetically miswritten
(the middle quantity is much larger than `C_1 c_B > 10^15/60000`).
Corrected to `C_1 c_B > 10^15/60000 = (5/3)*10^10 > (4/3)*10^9 =
(4/3)G`, equivalently the sufficient condition `C_1 >= (4/3)G*60000 =
8*10^13`, which holds for `C_1 = 10^15`. The dispatch conclusion
`U >= B` and the theorem are unaffected.

**R-SPAN-3 (2026-12-16, Theorem SpanPos arbitrary `delta`).** The packet
proved the dyadic case `delta = 2^{-u}`, `u >= 3`; the scope lock and the
audit request concern all `0 < delta <= 1/8`. Added the extension: put
`u = ceil(log2(1/delta)) >= 3`, so `2^{-u} <= delta < 2^{-(u-1)}`;
import (J8) (`X2'(c)` of
[composition3-promise-506.md](composition3-promise-506.md) §X2',
PROVED and audited) gives
`N*(B,L,2^{-u}) <= 5^{ceil(s'/2)} N*(B,L,delta) <= 5 N*(B,L,delta)`
at `s' = u - log2(1/delta) in [0,1)`. Hence `n >= 5 C_1 N*(B,L,delta)`
implies `n >= C_1 N*(B,L,2^{-u})`, and running `Psi_span(...,u)` gives
completeness `>= 1-delta`, same-length soundness `<= delta`, still
worst-case `O(nL)`. Updated the ledger to imports (J1)–(J8).

**R-SPAN-4 (2026-12-16, Theorem SpanObs class definitions).** The note's
class paragraph left `q_g`, `qhat`, the noisy acceptance condition, the
candidate header and the allowed dependence of thresholds implicit, and
the theorem statement could be read as a joint probability over both
wrong candidates. Added explicit definitions
`q_g(w) = sum_v p_g(v) prod_i K(v_i,w_i)`,
`qhat(w) = (1/n) sum_i 1[Y_i=w]`, `Pdec(w) = (1/n) sum_i T_w(Y_i)` over
all `n` reads, `supp(p_g)`, header `L <= m <= U'`, arbitrary subset
`T(g) subset supp(p_g)` (read-dependent allowed), deterministic
read-dependent thresholds satisfying the class lower bounds on every
input, acceptance conditions `|Pdec(w)-p_g(w)|<=tau_w` (SD/PD_c) and
`|qhat(w)-q_g(w)|<=tau_w` (SN/PN_c), and clarified that the `>= 7/8`
probability is per candidate (`g_L` and `g'_L` separately). Verified
containment: on `L <= m <= U'`, `Psi_W`'s threshold
`sqrt(24(s_x^2+2b_L^2 z/n)z/n)+3b_L z/n >= 3b_L z/n` puts it in SD, and
`Psi_N`'s threshold
`sqrt(24(sN_x^2+2z/n)z/n)+3z/n >= 3z/n` puts it in SN. No change to the
obstruction or its conclusion.

**R-SPAN-5 (2026-12-16, §2 runtime accounting).** The original runtime
paragraph bounded `O(n_1|W_g|L)` as if each exact `T_w(Y_i)` product
cost `O(L)` word operations, without saying how rational arithmetic is
done. Added the exact representation: with
`k_{i,w} = #{j : w_j != Y_{i,j}}`,
`T_w(Y_i) = (-1)^{k_{i,w}} 59^{L-k_{i,w}} / 56^L`; precompute the
signed integer numerators `c_k = (-1)^k 59^{L-k}` and `56^L` by repeated
multiplication by one-word constants (`O(L^2)`, dominated by `O(nL)`
since `L^3 <= n` on header-passing inputs), scan each pair once to count
`k_{i,w}`, accumulate `S_w = sum_i c_{k_{i,w}}` as an `O(L+log n)`-bit
integer (word-cost inside `O(L)` under the `Theta(log(nL+2))`-bit
word-RAM model), and test
`|S_w m - n_1 56^L D_w(g)| * 4U <= n_1 56^L m` exactly. Deterministic
listing/deduplication of the `m` windows costs `O(m^2 L) <= O(nL)`
(using `m^2 <= n` on header-passing inputs), final comparisons cost
`O(mL) <= O(nL)`, and the total remains worst-case `O(nL)` for all
`n >= 1`.

**R-SPAN-6 (2026-12-16, `g'_L` membership).** The assertion
`g'_L = A^(L+5)G in C_506(L)` was true but only implicit. Added the
argument: the width-`L` spectrum determines all letter multiplicities
(each position lies in exactly `L` cyclic `L`-windows, so summing counts
over all windows gives `L` times the Parikh vector), hence any word in
the own-length width-`L` fibre of `g'_L` has Parikh vector
`(L+5,0,1,0)` and is a rotation of `A^(L+5)G`; unique `G` gives
primitivity, so the fibre is the singleton `[g'_L]` and
`g'_L in C_506(L)`, with `[g'_L] != [S_L]` (different Parikh vector).

Minor editorial fix (same date): removed the stray word `signalling`
from the `SD/SN` sentence in §4. No mathematical change.

## 2. Item 1: Theorem SpanPos — PASS with repairs

Re-derived independently of the packet verifier:

- **Check and header.** `Psi_span` rejects when `m < L` or `m > U`,
  computes `U` in `O(log(n+L+1))` word operations, and otherwise uses
  the first `n_1 = floor(n/(2m))` reads and threshold `1/(4U)`. The
  algorithm uses only `n,L,u,g` and the reads, so it is deterministic
  and length-blind.
- **Uniform concentration event.** For `m' in [L,U]`,
  `n_1' = floor(n/(2m'))`, `Z_i=(T_w(Y_i)-p_S(w))/b_L` satisfies
  `|Z_i| <= 1` and `Var Z_i <= 1` by (J1)–(J2). At
  `tau = 1/(4 U b_L)` (J1) gives
  `2 exp(-3 n_1' / (160 b_L^2 U^2))`, exactly the displayed exponent.
  A union over at most `U` subsample sizes and `4^L` patterns needs
  exponent `E' = (u+1) ln 2 + ln U + L ln 4`; conditions (a)–(c) and
  `n_1' >= n/(2U)-1` give `n_1' >= (160/3)b_L^2 U^2 E'`. The audit
  verifier checks the exact exponent algebra and the sample inequalities
  `3 max(A,B_0)-1 >= A+B_0`; the note's binomial lower bounds,
  `b_L^2 < (5/4)^L`, ratio monotonicity and `L = 32` endpoints cover all
  `L >= 32`. The repair R-SPAN-2 makes the dispatch step
  `C_1 c_B > (4/3)G` valid, so `U >= B > 2^{L-2}`.
- **Completeness and same-length soundness.** On the uniform event,
  `g in [S]` implies `p_g=p_S`, hence acceptance. If `m=h` and `g` is
  not a rotation of `S`, the singleton own-length fibre of `S` gives some
  `w in supp(p_g)` with `D_w(S) != D_w(g)`; counts are integers, so
  `|p_S(w)-p_g(w)| >= 1/h = 1/m >= 1/U`, and on the uniform event
  `|Pdec(w)-p_g(w)| >= 1/U - 1/(4U) = 3/(4U) > 1/(4U)`, so rejection.
  The uniform event
  covers every `m' in [L,U]` and all patterns, hence read-dependent
  candidates are covered.
- **Arbitrary `delta`.** The extension R-SPAN-3 proves, via (J8), the
  uniform-in-`delta` statement at absolute constant factor `5 C_1`:
  for every `0 < delta <= 1/8`, `u = ceil(log2(1/delta))`,
  `2^{-u} <= delta`, and `n >= 5 C_1 N*(B,L,delta)` gives
  completeness `>= 1-delta` and same-length soundness `<= delta`. The
  audit verifier checks the threshold and ceil-log arithmetic on a grid
  of rational deltas spanning dyadic and non-dyadic values.
- **Theorem Blind pair.** For a Theorem Blind pair (`L >= 32`, prime
  `h in (2^{L-2}, 2^{L-1})`, `B=h`, both words in `C_506(L)`, distinct
  rotation classes), the two same-length class words have different
  own-length `L`-spectra, so some `w in supp(p_g)` has integer count
  difference `>= 1` and exact rational gap `>= 1/h`. Since `U >= B = h`,
  `1/(4U) <= 1/(4h)`, and the soundness argument rejects with
  probability `>= 1-2^{-u}` (or `>=1-delta`) at the stated sample count.
  Finite instances (including `L=10`, `S=A^15C`, `g'=A^15G`, exact gap
  `1/16` at `A^9G`) and exhaustive small same-length `C_506` pairs check
  the gap logic; the general blind pair is the audited (J7) input.
- **Runtime.** R-SPAN-5 closes the exact-arithmetic accounting; the
  bound remains worst-case `O(nL)` for every `n >= 1`, including
  preprocessing, header rejection and output.

Verdict: **PASS with repairs** (R-SPAN-2, R-SPAN-3, R-SPAN-5).

## 3. Item 2: Theorem SpanObs — PASS with repairs

- **Classes and containment.** After R-SPAN-4, `SD/PD_c/SN/PN_c` are
  precisely defined with explicit `q_g`, `qhat`, `Pdec`, header
  `L <= m <= U'`, arbitrary subset `T(g) subset supp(p_g)` and
  deterministic read-dependent thresholds satisfying the stated lower
  bounds on every input. On the Lemma W candidate domain `L <= m <= U'`,
  `Psi_W in SD` and `Psi_N in SN` because their empirical-variance
  thresholds are respectively `>= 3 b_L z/n` and `>= 3 z/n`.
- **Exact variance factor.** Lemma F2 computes the per-coordinate
  second moment as `V = 3307/3136` on a match and `U0 = 59/3136` on a
  mismatch; the audit verifier checks `K M = M K = I`, all 16
  per-position moments, and Lemma F2 exhaustively at small `L`. With
  R-SPAN-1, for `w in supp(p_g)`,
  `E_g[T_w^2] >= p_g(w)V^L`, hence
  `Var_g(T_w) >= p_g(w)V^L - p_g(w)^2 >= V^L/m - 1`, and `A2/V`
  (`V^L >= 2m`) gives `Var_g(T_w) >= V^L/(2m)`. All uses in the
  obstruction are over `T(g) subset supp(p_g)`.
- **Lemma Typ.** Conditional on a start, mismatch indicators are
  independent with probabilities `1/20` (clean match) or `59/60`
  (clean mismatch), both `>= 1/20`; `k` stochastically dominates
  `Bin(L,1/20)`. The Chernoff constant
  `D(1/25||1/20) >= 1/1250` and the large-deviation bound
  `|T_w| <= exp(-L/10)` on `k > L/25` follow from the rational bounds
  `ln(5/4) <= 23/100`, `ln(1+x)` inequalities and `e^4 < 59 < 64`, all
  checked exactly in the audit verifier. Union bounds over `W` and the
  noisy bound `q_x(w) <= (19/20)^L` are correct. At
  `n_L <= 5121 max(C,1) L^5 = poly(L)`, conditions (T1)/(T2) make the
  deconvolved and noisy typical events each have probability `>= 7/8`,
  so `Pdec(w)` and `qhat(w)` are near zero at polynomial `n`.
- **Defeat at `B = 2L+12` for every fixed `C,c`.** (`B_L = 2L+12`,
  `n_L = ceil(4 C B_L^4(B_L+3))`.) By Lemma Upoly (J5),
  `n_L >= C N*(B_L,L,1/8)`, and `n_L <= nbound(L)` for `L >= 10`.
  The seven conditions (T1),(T2),(A1),(A2/V),(B1),(B2) and the header
  condition are all satisfied for sufficiently large `L`; the audit
  verifier checks them explicitly at
  `L = 163872*5040*1250^7*max(C,1)` for
  `(C,c) in {(1,1),(10^6,1),(1,1/10),(1,10)}`, and the note records
  exponential-beats-polynomial thresholds valid for every fixed
  `C,c > 0`. On the typical events the deviations are `<= 2` for
  deconvolved and `<= (19/20)^L` for noisy; the class thresholds are
  `>= 2` (SD via (A1), PD_c via (A2/V)) or `>= (19/20)^L` (SN via
  (B1), PN_c via (B2)) times the extra factors, so every check in each
  class accepts the wrong candidate with probability `>= 7/8` (per
  candidate separately). Both the cross-length two-run pair
  `S_L=A^(L+5)C`, `g_L=A^(L+12)CA^(L-2)C` (J6) and the same-length
  pair `S_L`, `g'_L=A^(L+5)G` (R-SPAN-6 membership) are in `C_506(L)`;
  `g_L` and `g'_L` are not rotations of `S_L`. Hence no check in
  `SD/PD_c/SN/PN_c` satisfies Lemma W (same-length or cross-length)
  uniformly near `B ~ L`.
- **Not a general lower bound.** The theorem's quantifiers are
  `forall C,c exists L,B=2L+12,n >= C N*` inside the defined classes
  only. The note explicitly recalls that the read laws differ
  (`TV >= 14/(15B^2)`), that pair/triple span-`L` marginals separate
  the two-run pair (Theorem P2), and that fixed-threshold width-`L`
  checks separate at exponential `B` (Theorem SpanPos); it says no
  general lower bound is claimed. The audit verifier checks the scope
  text.

Verdict: **PASS with repairs** (R-SPAN-4, R-SPAN-6).

## 4. Item 3: Lemma F2 and imports (J1)–(J8) — PASS with repairs

Lemma F2's per-position `V/U0` computation and positivity on the support
are exact; the one false clause was the final `V^L/|x|-1` bound applied
to `w notin supp(p_x)`, repaired by R-SPAN-1 with an exact `L=100`
counterexample and a support-restricted statement. All downstream uses
already lie in the candidate support.

The imports used are at their audited scopes:

- **(J1)** Bernstein form of [lemmaw4-506.md](lemmaw4-506.md) §4.3
  (audited PASS with repairs R1–R6): `|Z|<=1`, `Var Z<=1`, `tau<=1`
  gives `2 exp(-3 n tau^2/10)`. Used for the scaled summands in §2.
- **(J2)** Lemma W1 of [psound-wide-506.md](psound-wide-506.md) §2.2
  (audited PASS with repairs R-W1–R-W8): range `b_L=(31/28)^L` and
  variance base `16549/15680 <= (961/784) = b_L^2` base. Used to scale
  the summands to `[-1,1]` with variance `<=1`.
- **(J3)** `N*(B,L,2^{-u}) >= c_B B^4 u/L` for `B>L`, `u>=3`,
  `c_B=(ln 2)/(684 v_5) > 1/60000`,
  `v_5=45472/855` ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7, audited context in [nstar-audit-506.md](nstar-audit-506.md) §1b;
  same use as in audited lemmaw4/lemmaw-adaptive).
- **(J4)** Dispatch fact of [b-gt-l-width9-506.md](b-gt-l-width9-506.md)
  §1 (from composition3 `X1'` item 3, audited): `C c_B >= (4/3)G` and
  `n >= C N*` with `B>L` imply `U>=B`. Applied with the repaired
  dispatch arithmetic R-SPAN-2.
- **(J5)** Lemma Upoly of [psound-wide-506.md](psound-wide-506.md) §4.1
  (audited modulo its nstar8 inputs):
  `N*(B,L,2^{-u}) <= 4 B^4 (B+u)` for `B>=L>=2`, `u>=3`. Used at
  `B=B_L`, `u=3`.
- **(J6)** Two-run family membership, Proposition 4.1 of
  [psound-wide-506.md](psound-wide-506.md) §4.2 (audited): for `L>=10`,
  `S_L,g_L in C_506(L)` primitive, `D_9(g_L)=2D_9(S_L)`, width-`L` gap
  `1/m` at `A^L`. Used for both the membership and the cross-length
  candidate.
- **(J7)** Theorem Blind of [lemmaw-select-506.md](lemmaw-select-506.md)
  §0 (audited PASS with repairs R1–R4): blind pairs at `L>=32` with
  prime `h in (2^{L-2},2^{L-1})`. Used only as the named test instance
  in §2, and the note's derivation of the exact support gap `>=1/h` is
  independent of the blind pair's internal construction.
- **(J8)** `X2'(c)` of
  [composition3-promise-506.md](composition3-promise-506.md) §X2'
  (PROVED, audited): `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)`
  uniformly in `B,L`. Used only for the arbitrary-`delta` extension in
  §2, with `s'=u-log2(1/delta) in [0,1)`, giving factor `<= 5`.

No new unaudited import, axiom, or Lean dependency is introduced.

Verdict: **PASS with repairs** (R-SPAN-1; (J1)–(J8) at audited scope).

## 5. Item 4: Scope — PASS

The note explicitly and consistently keeps the general problem open:

- Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no
  other leaf is upgraded; no milestone completion or general lower bound
  is claimed; exactly `epsilon = 1/20`; no Lean.
- Theorem SpanPos is same-length only (`m=h` is used for the `1/h` gap
  and threshold); the cross-length integrality `1/lcm(h,m)` and the
  audited factor-`L` obstruction are unchanged. Theorem SpanObs supplies
  a cross-length obstruction example but never claims cross-length
  Lemma W.
- Theorem SpanObs is a failure result for the named classes
  `SD/PD_c/SN/PN_c`, not a benchmark lower bound; the note lists the
  quantifiers and the separating evidence outside the classes.
- The `m2-gap-map-506.md` O7 entry is updated only by adding the audit
  paragraph quoting this AUDIT-STATUS; the tree label `O7` and `E27`
  labels remain unchanged.

Verdict: **PASS**.

## 6. Item 5: Packet verifier — PASS

Reran `python3 docs/research/verify_506_lemmaw_span.py`: prints
`OK (2552 exact checks)` in about 7.6 s. It uses only integer/Fraction
arithmetic, no randomness, no floating point in decisions, and its
checks are non-vacuous overall: channel inverse and `V/U0` direct sums,
exhaustive Lemma F2 at `L=3`, rational `e`/`ln`/Chernoff bounds,
two-run spectra/primitivity and finite fibres at `L=10..20`/`10..12`,
obstruction sufficient-condition checks at the explicit threshold and
at `Lstar` with exact `math.comb`, positive-theorem inequalities on a
grid plus ratio checks, finite separation instance gap `1/16`, runtime
inequalities, and dispatch constants.

Minor observations (not blocking): `find_L` begins with
`assert pred(lo) or True`, which is tautological/inert (N-SPAN-1); the
returned `b` is nevertheless independently checked by the following
`chk(pred(L_*))` lines, so no check depends on the inert assertion.
Block [G] tests only concrete runtime tuples, and block [D] uses
sufficient binomial forms; the all-parameter statements are proved in
the note and the support/delta/runtime details are independently checked
in the audit verifier. The audit verifier shares no code with the packet
verifier and passes `10,482` exact checks in about 1 s.

Verdict: **PASS**.

Overall for merge into `optimal-noisy`: **PASS with repairs**
