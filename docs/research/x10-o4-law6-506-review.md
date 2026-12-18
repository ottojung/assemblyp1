# Independent audit of the O4 law5 and law6 notes: the Riccati obstruction and the Fourier lattice LLT at `e = L/4` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; law5 PASS; law6 PASS with repairs
R-X6-1-R-X6-10 (applied on this audit branch, Section 11 of the law6 note;
the law5 note has the display repair R-X6-7 only); the repaired notes are
not re-audited.** No general lower bound; no milestone completion;
`(Info-Upper)` stays a **conjecture** and `O4` stays **OPEN**. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.
Session 50, 2026-12-18, branch `research/506-s50-o4law6audit-20261218`,
based on `research/506-s50-o4law6-20261218` (`0d962f39`) with
`origin/optimal-noisy` merged first. I did not write the audited notes and
I did not reuse their verifier code.

Audit targets: [x10-o4-law5-506.md](x10-o4-law5-506.md) (author verifier
[verify_506_x10_o4_law5.py](verify_506_x10_o4_law5.py), `3015` checks,
`9` of `9` own mutations caught, about `23 s`) and
[x10-o4-law6-506.md](x10-o4-law6-506.md) (author verifier
[verify_506_x10_o4_law6.py](verify_506_x10_o4_law6.py), `103` checks,
`4` of `4` own mutations caught, about `34 s`). Both verifiers were left
unchanged; both were rerun and pass.

Companion finite verifier of this audit:
[verify_506_x10_o4_law6_audit.py](verify_506_x10_o4_law6_audit.py)
(written from the definitions, sharing no code with either target
verifier: the `m = 4` chain laws by enumeration of all `4^4` noisy words
instead of a DP, the polynomial powers by direct convolution instead of
the derivative recurrence (law5) or binary powering (law6), the kernel as
integer floor/ceil intervals refined with exact `Fraction`s only where the
interval is too wide, `U'_0 / V'_0` by an own marker-chain implementation
cross-checked against the definitional pooled law, and the LLT moments
re-derived with the odd moments bounded by log-convexity of the `L^p`
norms; `3564` exact checks, about `40 s`, well under `2 GB`).

Labels as in the audited notes: **proved here**, **imported audited**,
**computed exact** (evidence for the displayed instances only),
**computed float** (evidence only), **heuristic** (never a premise),
**conjecture** (never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | law5: each proved claim and the stated obstruction (why the Riccati induction fails); line by line or narrowed | **PASS** (all five proved lemmas re-derived independently: Q1 for `N = 1..12` with two power methods; Q2 items 1-4 including the product bound; Z0 for both bulk laws at `N = 3..40` with `N tau_j <= 1` on `j <= min(9,N+1)` and the `j > N+1` case by `b_j/N >= 1`; Z2 for all `j, j' <= 9` at `N <= 10`; Z3's `(39/400)^3` over all `256` truth chains with the exact minimum `13289/1440000` at `TCTC`; Lemma L1 at `e = 6, 8` against the definitional pooled law; `U'_0, V'_0` at `e = 8, 16, 32, 64` reproduce the displayed `0.322088, 0.286460, 0.974392, 0.286521`, `u_e(0)` exactly constant, `v_e(0)` increasing. The obstruction is correct: `rho(k) = k p_0/(p_1(N-k+1) + p_2(2N-k+2) rho(k-1))` is decreasing in `rho(k-1)`, so an upper bound propagates to a lower bound; and the required lower bound fails at `k = M`, where `rho(M) = N p_1/p_2 = 10798 N` against `exp((M-mu)/V) ~ e^2405`) |
| 2 | law6: the exact `|phi|^2` identity for the three-term bulk law | **PASS** (both displays are exact polynomial identities in `p_0, p_1, p_2, c`: `|phi|^2 = sum p_i p_j cos((i-j)t)` gives the first, and `sum p_i = 1` gives `1-|phi|^2 = 2(1-c)[p_1(p_0+p_2) + 2 p_0 p_2 (1+c)]`; checked at rational `c` for `gA_4`, `gT_4` and a normalized generic law. The inequality `1-|phi|^2 >= 2(1-c)p_1(p_0+p_2)` drops a non-negative term) |
| 3 | law6: `|phi(t)| <= exp(-c t^2)` on `|t| <= pi` with `c = p_1(p_0+p_2)/5` | **PASS with repair R-X6-1** (the proof is correct: `1-cos t >= 2t^2/pi^2 >= t^2/5` and `1-u <= e^{-u}`; the constant is `c = 1.66497*10^-4` with `1/7000 < c < 1/6000`. One display is backwards: `(22/7)^2 = 9.878 < 10`, so the chain is `pi^2 < (22/7)^2 < 10`, not `pi^2 < 10 < (22/7)^2`) |
| 4 | law6: the Cauchy remainder `C_rem < 4.52*10^-10` for `log phi` | **PASS with repair R-X6-2** (the exact value for the displayed constant is `4.51161*10^-10`. But the displayed lower bound `|phi(z)| >= p_0 - e p_1 - e^2 p_2` with `e = |Im z|` is wrong: `|e^{iz}| <= e^{|Im z|} <= e^3`, so it must be `p_0 - e^3 p_1 - e^6 p_2 = 0.9824...`, which is `> 9/10` but not `delta`; with it `M < 3.161` and `C_rem = 4.53*10^-10`, so `4.52*10^-10` needs the sharper `|arg phi| <= pi/2` (valid, `Re phi > 0`), which gives `C_rem < 2.28*10^-10`. The companion verifier checks only `C_rem < 10^-9`) |
| 5 | law6: the explicit lattice LLT `Eta(N,K) = exp(K^2/2 + Ee(N,K)) - 1` and its effectiveness at `N0 = 60000` (`Eta < 0.83` at `K = 1`); reproduce the numbers | **PASS with repairs R-X6-3, R-X6-4** (the structure of the proof is correct: Fourier inversion, the Gaussian main term, the tilt, `exp(y^2/(2kappa_2)) = exp(x^2/2)`; but `M_n` only sums even `r`, so it is not an upper bound on `E|s|^n` for odd `n` - it is false at `K = 0`, `M_3(0) = 0 < E|Z|^3`. Log-convexity gives `E|s|^(2p+1) <= (M_{2p} M_{2p+2})^(1/2)`; with it `Ee(60000,1) = 0.114608` and `Eta(60000,1) = 0.8489 < 1`: still effective at `N0`, but not `0.103463` / `0.829`. The "part `|s| > pi sqrt(N)`" is empty; the needed split is `|t| <= 1` against `1 < |t| <= pi`, and the tail is not below `C_rem N^{-19/2}` (the `|s| > pi sqrt(N)` integral is `4.5*10^-43` against `1.8*10^-55` at `N0`); the `|t| > 1` part, which is the one the proof needs, is below `2.2*10^-5` relative to the Gaussian normalisation at `N0`) |
| 6 | law6: the obstruction `N Ee(N,1) >= 23 sqrt(N)`, route only not (MI), and the note says so | **PASS with repair R-X6-6** (the inequality is true and survives the corrected moments: the cubic constant is `> 25`, so `N Ee >= 23 sqrt(N)` for every `N`; the displayed `N Ee/sqrt(N)` table (`25.34, 24.82, 23.80, 23.65`) uses the even-only `M_n` and becomes `28.07, 27.54, 26.52, 26.37`. The note correctly says the loss is in the error bound, not in (MI): "the truth is much better than the method (the computed `N(S_1-1)` stays below `1201.33` on `3 <= N <= 200`)", and that no choice of `K` or rearrangement of this Taylor expansion reaches the `/N` bound - an obstruction to the route, not to (MI)) |
| 7 | The exact tables: `b_j^2 = sup N(S_j-1)` on `3 <= N <= 200` (`1201.32` for `j = 1` up to `6.51e31` for `j = 9`) and the two-sided (MI) table on `3 <= N <= 100` for both laws; reproduce by a different method, state the range, check the labels | **PASS with repair R-X6-7** (reproduced with my own code: the `b_j^2` suprema on `3 <= N <= 200` for **both** bulk laws - `gA_4` gives `1201.32, 1.31062e6, 3.20289e9, 1.80095e13, 2.41249e17, 6.49777e21, 3.84237e24, 1.12094e29, 6.50934e31`, and `gT_4` gives much smaller values (`22.46` for `j = 1`), so the same `b_j` works - and the two-sided (MI) table on `3 <= N <= 100` for both laws, `10780` pairs, checking the exact interval on both sides and refining with exact `Fraction`s where it is too wide. Labels: Section 8 is headed `computed exact` and ends "This is evidence for `3 <= N <= 200`, **not** a proof for any `N`" - correct. Repair: the displayed `b_j^2` are 7-digit roundings, several rounded down (`b_5^2 = 2.41249223...e17`), and the displayed `b_5^2` is already violated at `N = 3`; the verifier's values are `ceil(sup*1e6)/1e6`. The same display issue affects law5's 6-digit list) |
| 8 | law6: the conditional `L chi^2` constant `3.9544e27`: conditional on the missing upper half, and the derivation correct | **PASS with repair R-X6-8** (it is stated as conditional and the note says plainly "It is not a bound on `L chi^2`: (MI) is not proved beyond `N = 100`"; the algebra `8(1/u_0+1/v_0) S_c^2` reproduces `3.95444e27` with `S_c = 8.657039e12`. Two hypotheses are not established: `V'_0 >= 0.286460` fails at `e = 8` (`0.286453`; `0.286460` is the `e = 64` value and `v_e(0)` increases in `e`), and the `d_V` sum is bounded by `S_c` nowhere - both are now explicit hypotheses; with the proved `V'_0 >= (39/400)^9` the constant is `7.5e35`) |
| 9 | The second-order Edgeworth plan recommended next | **PASS as a recommendation, with a limit** (see Section 7: with the exact `n = 3` term subtracted, the residual is the even `n = 4` term `O(1/N)` plus `O(N^{-3/2})`, so it can in principle give `O(1/N)` uniformly for `N >= N0'` with an explicit `N0'`; it cannot give it uniformly in `N >= 3`, because the error constant grows as `N` falls and at `N = 3` it is `O(1)`, not small - the exact table covers `3 <= N <= 200`. The remaining `200 < N < 60000` gap needs exact computation to `N0'` (practical only to a few hundred/few thousand with the Riccati recurrence) or a much sharper constant: the saddle-point lower bound for the tails is also still missing, and the sign of the subtracted `n = 3` term must be controlled on both sides) |
| 10 | Scope: O4 stays OPEN; (Info-Upper) stays a conjecture; no leaf upgraded; no claim removed by earlier audits reintroduced; no merged theorem contradicted | **PASS with repairs R-X6-9, R-X6-10** (both notes keep `O4` OPEN and `(Info-Upper)` a conjecture and upgrade no leaf; no merged theorem is contradicted. But law6's Section 1 restated `(MI)` with `j, j' >= 0`, the pre-R-X4-2 form that a fixed `b_j` cannot satisfy for `j > M`, and its Lemma 6.7 repeated the "`rho` nonincreasing" slip repaired as R-X3-4/R-X4-3 - both narrowed here) |
| 11 | The verifiers: rerun both; checks test the stated claims and are not vacuous (mutations) | **PASS with recorded limits** (both rerun: law5 prints `OK: 3015 exact checks passed` in `23 s`, law6 `OK: 103 exact checks passed` in `34 s`; their own mutation modes catch `9/9` and `4/4`. Limits: law6's `[E]` checks `C_rem < 1e-9` instead of the stated `4.52*10^-10` (a mutation of `M` to `3.2` survives), its `[F]` checks the exponent `< 1` rather than `Eta < 1` (doubling `Ee` survives), `[G]` does not assert its range (`NMAX = 100` survives) and `[H]` checks only the upper side of `T` (a one-sided mutation survives). law5's `[H]` prints the exact `U'_0, V'_0` without asserting them, its `[E]` checks only `j <= 6`, and range reductions in `[G]`, `[E]`, `[F]` and `[I]` survive because the per-block counts are printed but not asserted) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X6-1-R-X6-10 (applied on this audit branch); law5 passes as written apart from the shared display repair R-X6-7, and every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read both targets from scratch on their branch and did not write them.
Before judging them I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), the earlier notes they
cite ([x10-o4-law-506.md](x10-o4-law-506.md),
[x10-o4-law2-506.md](x10-o4-law2-506.md),
[x10-o4-law3-506.md](x10-o4-law3-506.md),
[x10-o4-law4-506.md](x10-o4-law4-506.md)) with their reviews, and the
audited imports they use (Lemmas X1-X3, C0, L1 at their repaired scopes).
The repairs R-L1-R-L5, R-A1-R-A4, R-X3-1-R-X3-11 and R-X4-1-R-X4-12 stay in
force; I re-read them in the notes' own repair sections and checked that
law5 and law6 use the repaired statements (law5 repeats the repaired `Z0`,
`Z2`, `Q2`; law6 repeats the repaired `X3` conclusion but re-introduced two
slips, R-X6-9 and R-X6-10).

Everything exact in the audit verifier is integer or `Fraction`
arithmetic: the chain laws are enumerated over all noisy words, the
powers are direct convolutions cross-checked by the multinomial formula,
the kernel entries are integer floor/ceil intervals with an exact
`Fraction` refinement only where the interval exceeds the bound, the
cumulants are exact rationals, and the LLT moments are rational bounds
with `sqrt(kappa_2) > 0.0288` and `(4/5) > sqrt(2/pi)`. Floats appear only
where the notes themselves label a statement computational evidence
(the Gaussian second-difference inequality of law5 Section 7), and there
they are never a premise.

## 2. law5: the proved claims and the obstruction (item 1)

Re-derived independently:

- **Lemma Q1.** `rho(1) = p_0/(N p_1)`, and the Riccati recurrence for
  every `k <= 2N` agrees with the exact ratios of `gA_4^N`, `N = 1..12`.
- **Lemma Q2.** `rho_A <= rho_B`; `E_k = A_k/(s^N B_k)` is nondecreasing
  with `E_0 = 1`, so `A_k >= s^N B_k`; the reverse inequality is false
  with the exact values `A_2 = 142495206 > 116596804 = s^2 B_2`; the
  product bound holds.
- **Lemma Z0.** `T_{0,j} = 1 - tau_j` exactly for both bulk laws, and
  `N tau_j <= 1` for `1 <= j <= min(9, N+1)`, `N <= 40`, both laws; for
  the remaining `j <= 9` (`N <= 7`, `j >= N+2`), `tau_j <= 1 <= b_j/N`.
  The numeric of the proof is reproduced: the sum at `N = 10` is
  `3.8*10^-8` for `gA_4` and `0.271` for `gT_4`.
- **Lemma Z2.** Chebyshev's sum inequality for every pair at `N <= 10`
  (`R_j` is nondecreasing since `rho` is), with `E_A[R_j] = 1 - tau_j`.
- **Lemma Z3.** For all `256` truth chains the exact `chain_law(0)` is at
  least `(39/400)^3`, with the exact minimum `13289/1440000` at `TCTC`;
  the displayed false product identity is reproduced (`7/72` against
  `140361/1440000`).
- **`U'_0, V'_0`.** My own marker-chain implementation, cross-checked
  against the definitional pooled law at `e = 6, 8`, gives at `e = 64` the
  displayed `0.322088, 0.286460` (`d = e`) and `0.974392, 0.286521`
  (`d = e+1`); `u_e(0)` is exactly constant in `e` and `v_e(0)` increases.

**The obstruction** (Section 7) is correct as stated: the Riccati
right-hand side is decreasing in `rho(k-1)`, so an upper bound on
`rho(k-1)` yields only a lower bound on `rho(k)`; a two-sided induction
would need `rho(k) >= exp((k-mu)/V - c/N)`, which fails near `k = M`
because `rho(M) = A_{M-1}/A_M = N p_1/p_2 = 10798 N` is polynomial while
`exp((M-mu)/V)` is about `e^2405`. The Gaussian second-difference
inequality `log R_1(k) <= (k-mu)/V` is labelled computational evidence,
and my own float scan reproduces it (worst all-`k` margin `-3.212` at
`N = 200, k = 1`; worst `k = 1` margin `-0.000648` at `N = 1201`), never
as a premise.

## 3. law6: the LLT and its constants (items 2-5)

- **`|phi|^2` (Lemma 6.2).** Both displays are exact polynomial
  identities, checked for `gA_4`, `gT_4` and a generic normalized law at
  rational `c`.
- **The exponential bound (Lemma 6.3).** Correct; `c = 1.66497*10^-4`,
  `1/7000 < c < 1/6000`. Only the `pi` display is backwards (R-X6-1).
- **The Cauchy remainder (Lemma 6.5).** `delta = 12916798/12960000`,
  `M = 3.1462 < 3.147`, `C_rem = 4.51161*10^-10 < 4.52*10^-10` for the
  constant as displayed; but the `|phi|` lower bound needs `e^3, e^6`
  (R-X6-2), and then the printed constant needs the sharper argument
  bound.
- **The LLT (Theorem 6.6).** The shape of the proof is right and I
  reproduce the main-term algebra. The one real gap is `M_n`: the sum
  over even `r` is an upper bound for `E|s|^n` only when `n` is even.
  At `a = 0` the note's `M_3` is `0`, while `E|Z|^3 > 0`. The valid
  log-convexity bound `E|s|^(2p+1) <= (M_{2p} M_{2p+2})^(1/2)` gives
  `Ee(60000,1) = 0.114608` and `Eta(60000,1) = 0.8489 < 1`, so the LLT
  remains effective at `N0 = 60000`; the displayed `0.103463` and
  `0.829` are not established. The verifier's `Eta < 1` check is
  actually `1/2 + Ee < 1`, which does not imply `Eta < 1`.

## 4. The obstruction (item 6)

With the corrected moments, the cubic constant is `|kappa_3| M_3(1)/6 >
25`, so `N Ee(N,1) >= 23 sqrt(N)` holds for every `N`; the displayed table
values change (R-X6-6). The interpretation is right and is stated in the
note: this obstructs the Fourier-LLT route (the error bound is
`Theta(N^-1/2)` because the third cumulant is non-zero and the Edgeworth
correction does not vanish identically), not `(MI)`: the exact
`N(S_1-1) <= 1201.33` shows the truth is far better behaved than the
bound.

## 5. The tables (item 7)

Reproduced with my own code, exact integer arithmetic and integer
floor/ceil intervals:

- `b_j^2 = sup_{3<=N<=200} N(S_j-1)` for `gA_4`:
  `1201.32, 1.31062e6, 3.20289e9, 1.80095e13, 2.41249e17, 6.49777e21,
  3.84237e24, 1.12094e29, 6.50934e31`; for `gT_4` the suprema are far
  smaller (`22.46, 695.2, 6.2e4, 1.6e7, 3.4e9, 2.1e11, 2.8e13, 2.3e15,
  1.9e17`), so the same `b_j` serves both laws. The `j >= 2` suprema are
  at the first `N` with `2N >= j`; `b_1^2` at `N = 3`.
- The two-sided (MI) table `|T_{j,j'} - 1| <= b_j b_{j'}/N` on
  `3 <= N <= 100`, all `0 <= j, j' <= 9`, **both** bulk laws: `10780`
  pairs, no violation, with exact refinement where the interval is too
  wide (only the `(1,1)` entries).
- The labels are right: computed exact, evidence for the displayed range
  only, not proved.
- The repair: the displayed `b_j^2` are rounded, several downward; at
  `N = 3`, `j = 5` the exact value exceeds the display. The verifier's
  values are rounded up (R-X6-7).

## 6. The conditional constant (item 8)

`Sc = sum_j |c_j| b_j = 8.657039e12` and
`8(1/u_0 + 1/v_0) Sc^2 = 3.95444e27` reproduce exactly, and the statement
is explicitly conditional on (MI) for all `N >= 3` and says it is not a
bound on `L chi^2`. Two inputs are not established: `V'_0 >= 0.286460`
(fails at `e = 8`, `0.286453`) and `sum |(d_V)_j| b_j <= Sc` (never
computed). With the proved `V'_0 >= (39/400)^9` the constant is
`7.5e35` (R-X6-8).

## 7. The second-order Edgeworth plan (item 9)

The plan is the right next step for this route: after subtracting the exact
`n = 3` term, the residual is the even `n = 4` term (`O(1/N)`) plus
`O(N^{-3/2})`, so with explicit constants it can give `O(1/N)` uniformly
for `N >= N0'` - but not uniformly in `N >= 3`, since the error constant
grows as `N` falls and the exact table already covers `3 <= N <= 200`
anyway. Whether it closes the packet depends on the explicit `N0'`: if
`N0' <= 200` the exact table finishes it, otherwise `200 < N < N0'`
remains and needs either exact computation to `N0'` (the Riccati
recurrence makes a few thousand feasible, `60000` is not established) or a
much sharper constant. It also still needs the saddle-point lower bound
for the tails, and a two-sided control of the subtracted Edgeworth term
(the odd correction does not simply "cancel against the symmetric
kernel": `T_{j,j'} - 1` is what must be bounded on both sides).

## 8. Scope (item 10)

Both notes keep `O4` **OPEN** and `(Info-Upper)` a **conjecture**, upgrade
no leaf, and prove no decoder or milestone completion. No merged theorem is
contradicted: Lemma X3's conclusion is used, not contradicted; the
`N(S_1-1)` value agrees with the imported `1201.324` of law3; the
two-sided `(MI)` is the repaired requirement, not the old one-sided form.
Two earlier repaired claims were reintroduced (R-X6-9, R-X6-10) and are
narrowed here. The gap map entry still says `O4 stays OPEN`.

## 9. The verifiers (item 11)

- `verify_506_x10_o4_law5.py`: rerun, `OK: 3015 exact checks passed`
  (`23 s`); `--mutations` catches `9/9`. Substantive blocks: `[B]` Lemma L1
  at `m = 4` against the definition; `[C]`, `[D]`, `[E]`, `[F]` the proved
  lemmas on ranges; `[G]` the exact two-sided (MI) with exact `b_j` and the
  sup locations; `[I]` the float Gaussian evidence. Limits: `[H]` prints
  the exact `U'_0, V'_0` without asserting them; `[E]` checks `j <= 6`
  only; five additional range reductions (in `[G]`, `[E]`, `[F]`, `[I]`,
  `[H]`) survive because the per-block counts are not asserted.
- `verify_506_x10_o4_law6.py`: rerun, `OK: 103 exact checks passed`
  (`34 s`); `--mutations` catches `4/4`. Substantive blocks: `[A]` the chain
  laws by brute force and DP; `[C]` the identity; `[G]`, `[H]` the exact
  tables; `[I]` the cubic term. Limits: `[E]` checks `C_rem < 1e-9`, not the
  stated constant; `[F]` checks the exponent instead of `Eta`; `[G]`
  does not assert its range; `[H]` checks only the upper side of `T`; `[K]`
  is heuristic (`eta = 3(1+Ee)` is not a valid `Eta` bound in general, and
  `G_hi` is a slack Gaussian bound). Four additional mutations survive.

## 10. Repairs

`R-X6-1` (`pi^2` display), `R-X6-2` (`|phi(z)|` lower bound and the
`C_rem` constant), `R-X6-3` (odd moments of the LLT; `Ee =
0.114608`, `Eta = 0.8489`), `R-X6-4` (the tail split), `R-X6-5`
(Lemma 6.9's `mu s` sign and `C_t = M/(18 sigma^3) > 7317`; with the
exact cumulants `C_t ~ 8`), `R-X6-6` (the obstruction table values),
`R-X6-7` (the rounded `b_j^2` displays, in both notes), `R-X6-8`
(`V'_0 >= 0.286460` fails at `e = 8`; the `d_V` sum needs its own
hypothesis), `R-X6-9` (`(MI)` narrowed to `j, j' <= 9`), `R-X6-10`
(`rho` is nondecreasing). They are applied in Section 11 of the law6 note
and in Section 6 of the law5 note; the repaired notes are not re-audited.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-X6-1-R-X6-10 (applied on this audit branch); law5 passes as written apart from the shared display repair R-X6-7, and every packet item passes after the repairs, and O4 stays **OPEN**.
