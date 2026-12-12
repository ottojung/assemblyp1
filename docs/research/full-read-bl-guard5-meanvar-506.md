# Mean-part variance on a certified regular-window subclass (#506)

Status: **research note; (GUARD) remains OPEN.** This packet does not prove
the mean-part bound on the whole remaining class and does not exhibit a
counterexample family. It proves an exact partial result: if a differing
9-mer has full-statistic window-count range at most two, its mean-part
variance is small enough for the guard5 full studentized component, provided
the candidate frequency is at least `1/512`. This is a structural
sub-class, not a claim that all remaining pairs belong to it.

## Scope and source status

The scope is exactly the #506 milestone-2 lock: symmetric substitution
`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator given neither
`h` nor `B`, uniform in `B >= L` and `0 < delta <= 1/8`, and worst-case
word-RAM `O(nL)` for `n >= 1`. No claim of milestone completion or general
lower bound is made.

The base is `origin/research/506-s49-lin9guard-20261212` at `40c18991`.
This work re-reads guard5 Section 5 and guard4 Lemma 5.1 / Proposition 5.3
from the source notes. Those mean-variance claims are marked **unaudited**
in guard5, so they are used below only as explicitly conditional imports;
this note supplies a separate elementary proof for the new range-to-variance
step. The independent audit mentioned in the packet is not treated as
evidence here.

The two guard5 estimators and their hypotheses are retained: `T_w` averages
the inverse-channel 9-mer statistics over all `M=L-8` positions of a read;
`N_w(r)` is the number of clean occurrences in that length-`M` arc when the
read starts at cyclic position `r`. Thus `E[T_w | r] = N_w(r)/M`, and
`f_w = c_9(w;S)/h`. `MI*_F(w)` requires
`n >= 10000 sigma_F^2 L_w/gap_w^2` and
`n >= 1000 L_w/gap_w`, where `L_w=u+8+B_w` and
`gap_w=|f_w-F_w|`.

## Exact proposition

**Proved (elementary).** For any cyclic truth and any 9-mer, if
`range_r N_w(r) <= 2`, then
```
Var_r(N_w(r)/M) <= 1/M^2.
```
Indeed, for a random variable supported in an interval of width two,
`Var(X) <= (width)^2/4 = 1`; divide by `M^2`. This does not require
primitivity, `E_9`, or a model assumption.

**Conditional corollary (guard5 imported bounds).** For `L >= 11857`,
`range N_w <= 2`, `F_w >= 1/512`, and `f_w != F_w`, guard5 Lemma 5.1 gives
the conditional-noise contribution at most `50/L`; the proposition gives
the mean contribution at most `1/(L-8)^2`. The exact inequality
`1/(L-8)^2 <= 1/L` holds for `L >= 17`. Therefore
```
sigma_F,w^2 <= 50/L + 1/L = 51/L.
```
Guard5 Proposition 5.3 then gives `MI*_F(w)` at
`n >= 2^48 N*(B,L,2^-u)` for integer `u>=3`, `B>=h`, using its stated
`X5(2)` lower bound, `B_w<=10`, and `gap_w>=1/(2L^2)` (`L<h<2L`). Its
Lemma 4.1 gives rejection probability at least `1-2^{-(u+1)}` from this
component. This implication is conditional on the imported guard5
concentration, scale, and estimator results; it does not prove those results
independently.

The range hypothesis is an explicit finite combinatorial subclass. It can be
tested using the unknown truth, so it is not an algorithmic promise available
to the estimator. The studentized statistic itself remains the guard5
statistic, which uses only `L,u,g` and reads and has `O(nL)` cost as stated
there.

## What this does not close

The result handles pairs outside `E*` whenever they have a differing
candidate-supported pattern with `F_w>=1/512` and full occurrence-count
range at most two. It does not handle every pair off `E*`: guard5's exact
remaining class also includes cases with no such pattern, and this note
proves neither a universal upper bound for `Var(N_w/M)` nor an exact
period-resonant family whose patterns all defeat `MI*`. The color-0 mean
term `Var(N_{c0}/m0)` is also not bounded here. No E*-emptiness argument for
`L>=11857` is supplied. Accordingly `(GUARD)` stays **OPEN**.

## Verifier

Run `python3 docs/research/verify_506_full_read_bl_guard5_meanvar.py`.
It uses only the standard library and `fractions.Fraction`. It checks the
range-to-variance inequality and the exact numerical boundary constants;
it is finite arithmetic evidence, not a verifier of the probabilistic
imports or of the research-class hypothesis.

## Ledger

- **Question.** Does the studentized guard5 mean-part variance obstruction
  disappear throughout the remaining `L<h<2L` class?
- **Result.** Exact partial result: full-statistic `MI*_F` follows on the
  stated range-at-most-two sub-class, subject to guard5's named imports.
  The general mean-part question, `E*` emptiness for `L>=11857`, and weak
  `(GUARD)` remain **OPEN**.
- **Epistemic class.** The range/variance lemma is proved. The `51/L`
  variance and `MI*_F` corollary are conditional on unaudited guard5 bounds
  and `X5(2)` as specified there. No finite computation is promoted to a
  general claim.
- **Assumptions.** Exactly the #506 scope lock above; `u>=3`, `L>=11857`,
  `B>=h`, and the displayed pair/pattern hypotheses for the corollary.
- **Evidence.** Companion exact `Fraction` verifier; guard5 Sections 4-5
  are the identified conditional sources.
- **Failed approaches.** No derivation from frequency `f_w` alone bounds
  arbitrary occurrence clustering. The range argument is insufficient
  when the range grows with `L`; color-0 residue-class counts need a
  separate argument.
- **Recommended next packet.** Prove a structural discrepancy theorem
  controlling the range of cyclic 9-mer counts on all `¬E*` pairs, or
  construct and exactly certify a primitive singleton-fibre resonant family
  violating the required `MI*` bounds; independently settle `E*` emptiness.
- **Branch and commit.** `research/506-s49-meanvar-20261212`; commit to be
  recorded after verification.
