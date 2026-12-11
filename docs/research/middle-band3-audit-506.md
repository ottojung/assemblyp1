# Independent audit of the third middle-band note (#506)

Status: **independent audit note with finite exact checks**, written by an
auditor who wrote neither the audited note nor the earlier audit,
2026-12-11 UTC. Issue #506, milestone 2, exactly `eps = 1/20` symmetric
substitution noise, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
proves no new estimator, no lower bound on `N*`, and no completed milestone.
It audits the mathematical claims it can re-derive and says so when a claim
is only an obstruction estimate.

Materials audited, fetched from `origin` at the stated heads:

* `docs/research/middle-band3-clustering-chernoff-506.md` with
  `docs/research/verify_506_middle_band3.py` on
  `origin/research/506-s49-midband3-20261211` at `858e75d` (the note);
* `docs/research/middle-band-audit-506.md` with
  `docs/research/verify_506_middle_band_audit.py` on
  `origin/research/506-s49-mbaudit-20261211` at `29df621` (the earlier
  audit whose corrected list `(O0)`-`(O4)` the note addresses);
* context from `middle-band-506.md` (`c0ae234`) and
  `three-stage-middle-band-506.md` (`98b4829`), quoted through the earlier
  audit where they are audited.

The accepted notes on `main` were read first (benchmark and scope lock,
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) for
the `N*` lower bound, [filtered-spectrum-506.md](filtered-spectrum-506.md)
and [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
for the near-full branches). The audited note's own verifier passes
unchanged; its recorded output is in §G.

Companion verifier:
[`verify_506_middle_band3_audit.py`](verify_506_middle_band3_audit.py)
(standard library only; exact `Fraction` arithmetic for the per-position
laws, floating point only for explicitly labelled large-deviation
comparisons). It checks the corrected statements in §F, not the audited
forms.

## Summary of verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, or **FAIL**
(as stated). "PASS with stated repairs" means the mathematical conclusion
survives after the repair written in this audit; the audited text does not
contain that repair.

| Claim | Verdict |
|---|---|
| (O0) main theorem: two-pass clustering, `m <= n/U`, `O(nL)` work, error `2^-t` on `WinSep` | PASS with stated repairs |
| (O0) capture tail `q1 <= e^{-0.2L}` | PASS (statement); the audited finite check computes a different law |
| (O0) duplicate-seed tail `q2 <= e^{-0.1L}` uniformly in `L` | FAIL as stated (true rate `0.09803...`); the budget `m q2 <= 2^-t/6` used in the proof still holds |
| Remark 3.4a: the `3L/10` threshold fails near `K` | FAIL (claimed rate `0.0259`; correct rate `0.1847`, so `h q1 -> 0`) |
| (O0) `L/4` is uniform in the band | PASS (with the correct tail) |
| Misassignment mgf `<= -0.206` per position | PASS (finite evidence, thin margin at `L = 400`; the audited verifier only asserts `-0.09`) |
| Lemma 3.8 confidence amplification with `g = ceil(t/3)` at `p = 1/48` | FAIL as stated (repairable with `g = t` or the sharper per-copy failure) |
| Claim 2: Chernoff separation `C(q_S,q_T) >= 49L/((7200+8640C)B^4)` from `(MIX_S)`, `(MIX_T)` | PASS (notation repaired; hypotheses listed in §B.3) |
| Claim 2: selector at `C_sel B^4 t/L`, list size absorbed for `M+M' <= 2^{a t}` | PASS conditional on `(MIX_T)`, fresh reads and the `O(L)`-per-read evaluation interface |
| Claim 3: length discovery = integer-spectrum recovery; closed on `WinSep` | PASS (with the repaired (O0)) |
| Remark 4.3: covering bound `h - r(h-L)` vacuous for `h >= (r+1)L/r` | FAIL as stated: `h - r(h-L) = rL - (r-1)h`, not `(r+1)L - rh`; corrected thresholds in §C.3 |
| Assumptions `t >= 3`, `L >= 400`, `G = 64` shrink the benchmark only by constants | PASS |

## A. Claim 1: `(O0)` and the two-pass clustering

### A.1 What I re-derived independently

The algorithm is `Clust(n,L,t)` of the note's §3.1: `U` from `n,L,G,t`,
`m = min(floor(n/U), K ceil(20Lt))`, a leader pass with fixed seeds and
creation threshold `L/4`, pruning at absolute counter `Lt`, a second pass at
nearest surviving seed, and per-position majorities with the seed's letter
on ties. I re-derived:

* **Budget.** The seed list is capped at `U`, so both passes cost
  `O(m U L)` and majorities `O(m L)`; `m U <= n` gives `O(nL)`. The output
  has at most `min(U,m)` words, `O(min(U,m) L) <= O(nL)`. This is correct.
* **Ceiling.** `n >= G B^4 t/L` gives `U >= B >= h`. Correct.
* **Average cluster size.** In the capped case `m/h >= K 20Lt/h > 20Lt`;
  in the uncapped case `U <= (nL/(Gt))^{1/4}` gives
  `n/U >= (Gt/L) B^3`, hence `m/h >= (Gt/L) h^2 - 1/h >= 92 t L`. So
  `E J = m/h >= 20Lt` is correct (I first used `U <= B`, which is false;
  the correct route is the one above).
* **Per-position laws.** The exact laws `29/300` (same window),
  `871/900` and `29/300` (different windows) are correct (`Fraction`
  recheck).
* **Misassignment mgf.** At `d = ceil(2L/5)-1` and the optimal negative
  `s`, the per-position log-mgf is `-0.20604` at `L = 400` and decreases to
  `-0.20806` as `L -> infinity`; the note's `-0.206` is supported at the
  sampled lengths with a thin margin.

### A.2 Findings

**A.2.1 The audited capture tail is not `q1` (check repaired).** The note
defines `q1 = P(Hamming(R_x,R'_y) <= L/4)` for two reads of different
windows. By fact 3.3 that is a sum of `d` Bernoulli(`871/900`) and
`L-d` Bernoulli(`29/300`) variables, `d = ceil(2L/5)-1`. The audited
verifier instead sums
`sum_j Bin(d,j;19/20) * P(Bin(L-d,1/20) <= L/4 - j)`, i.e. it uses
mismatch `1/20` on the differing positions and `1/20` on the agreeing
ones. At `L = 400` the correct tail is `8.089e-56` (rate `0.3171` per
position) while the audited law gives `3.268e-40` (rate `0.2273`). The
claim `q1 <= e^{-0.2L}` is true for the correct law (and comfortably so),
but the audited finite check does not test it: the audited law's rate is
above `0.2`, so its assertion would cross `e^{-0.2L}` beyond the checked
range. Repair: replace `capture_tail` by the two-binomial sum above.

**A.2.2 `q2 <= e^{-0.1L}` is not uniform in `L` (repair).** For
`q2 = P(Bin(L,29/300) > L/4)` the large-deviation rate is
`I(1/4 || 29/300) = 0.09803... < 0.1`, so `q2 = e^{-0.09803L + O(log L)}`
and the claimed bound `e^{-0.1L}` fails for large `L` (e.g. `L = 2*10^5`).
It holds on `L = 400..1200`, where the note's verifier checks it, but the
sentence "the margin only grows with `L`" is false for this constant. The
budget actually used in the proof, `m q2 <= 2^-t/6`, still holds at
`L = 400..800` for `t = 3..11` (checked), because
`m q2 <= e^{-0.0715L + O(log L)}` and `2^-t/6 >= e^{-0.02L}/6` on the base
range.

**A.2.3 Several displayed exponent chains are not established as written
(repair).** With `q1 <= e^{-0.2L}` and `h < K <= e^{0.02655L + ln L}` one
gets `h q1 <= e^{-0.17345L + ln L}`, which is **not** `<= e^{-0.17L}` at
`L = 400` (`ln L = 5.99 > 0.00345 L = 1.38`). The same happens for
`m q2 <= e^{-0.07L}` (`m q2 <= e^{-0.07345L + 2lnL + ln(20t)+1} =
e^{-12.3}` at `L = 400, t = 3`, not `e^{-28}`) and for
`m h p_ma <= e^{-0.15L}` (the chain gives `e^{-41.7}`, not `e^{-60}`).
In each case the *needed* weaker bound holds: `h q1 <= 1/(2j)` for
`j <= 10Lt`, `m q2 <= 2^-t/6`, `m h p_ma <= 2^-t/6`, because the true
tails are much smaller than the quoted exponential bounds. The note should
state the weaker exponents it can prove, or raise `L0`; this is a constant
repair, not a change of the theorem.

**A.2.4 Lemma 3.8 is false as stated (repair).** From `2^g (1/48)^{g/2}`
one gets `(2/sqrt(48))^g = 2^{-1.7925 g}`, not `2^{-2g}`
(`0.2887 > 0.25`). With `g = ceil(t/3)` this is only `2^{-0.597t}`; at
`t = 100`, `g = 34` gives `2^{-60.95}`, not `2^{-100}`. Two repairs keep
the theorem: (i) take `g = t` blocks; then `n/g >= 3G B^4/L` still follows
from `n >= 3G B^4 t/L`, and `2^{-1.7925t} <= 2^{-t}`; or (ii) use the
sharper per-copy failure `4e^{-0.02L}` (at `L = 400`, `1.35e-3`), which
with `g = ceil(t/3)` gives `(2 sqrt(p))^g = 2^{-3.77g} <= 2^{-1.26t}`.
The second repair uses the actual failure bound rather than `1/48`.

**A.2.5 First-pass assignment is not literally "to its own seed"
(minor gap).** A read of window `x` processed before `x`'s first seed
exists is assigned to another seed when it is within `L/4` of one; it
cannot be assigned to `x`'s seed. The note's Lemma 3.5 says "both passes".
The probability of such an early capture is at most `R_j q1` per read,
summed over reads it is `e^{-Omega(L)}`, so the pruning counter of `x`
is `J_x - o(1) >= Lt`; but this line is missing.

**A.2.6 Lemma 3.6 uses the mean cluster size (minor gap).** It says "there
are `m/h >= 20Lt` of them", but the good event only gives `J_x >= 10Lt`.
Majority failure at `c = 10Lt` is `e^{-4.05Lt}`, still far below
`2^-t/6` after the union over `hL` positions. Correct as a conclusion,
wrong as an input.

**A.2.7 Cap interaction (minor gap).** Step 1 of the leader pass drops a
read when `U` seeds already exist. The proof of "every window gets a seed"
assumes this never happens. Since `U >= h`, it happens only if extra
seeds exist, an event already bounded by `m q2`; the proof should order
the two events explicitly.

**A.2.8 Preprocessing `K` (minor interface).** `K = ceil(L sqrt(V^L))`
is an `L`-bit-scale integer; computing it exactly is not obviously `O(L)`
work. The algorithm only needs any `K_hat >= K`; for `L >= 400`,
`K_hat = L 2^{L/25} + 1` is such a bound and costs `O(L)`. This is a
small interface repair.

### A.3 Remark 3.4a: the `3L/10` threshold

The note claims that at `theta = 3L/10` the pair probability is
`q1(theta) = e^{-0.0259L+o(L)}`, so `h q1` is unbounded near `K`. With the
correct two-binomial law the rate at `theta = 0.3` is `0.1847` (exact tail
at `L = 400`: `8.276e-33`), so

    h q1(3L/10) <= e^{(0.02655 - 0.1847)L + o(L)} = e^{-0.158L + o(L)} -> 0.

The claimed obstruction therefore does not exist: the union bound at
`3L/10` is exponentially small (exponent `0.158L`, versus `0.29L` at
`L/4`). The audited
number `0.0259` is not reproduced by any of the exact per-position laws in
this note. This does not affect Theorem 3.7, which uses `L/4`, but it means
the note gives no reason to reject `3L/10`; whether the two-pass algorithm
with `3L/10` succeeds remains open, not refuted.

### A.4 Verdict

The main `(O0)` conclusion (existence of a length-blind estimator at
`C B^4 t/L` reads, `O(nL)` work, error `2^-t`, on `WinSep` truths in the
band) is **PASS with stated repairs** A.2.1-A.2.8. Remark 3.4a is
**FAIL**. The choice `L/4` itself is **PASS** (the correct tail has rate
`0.3171 > 0.2`, and `h q1 <= e^{-0.29L+ln L}`).

## B. Claim 2: Chernoff separation and the selector

### B.1 Re-derivation

* **Lemma 5.1 (mgf).** Conditional on the start,
  `f_u - E f_u = sum_i (u(Y_i) - lambda u(S[x+i])) + lambda Z`,
  `Z = W_x - L pi.u`. The first sum has centred terms in an interval of
  length `2`, so Hoeffding gives `L s^2/2`. For `Z`, `Var_x(Z) <= C L/lambda^2`
  from the variance hypothesis, `|Z| <= 2L`, and Bernstein with
  `s lambda 2L <= 1/2` gives `(3/5) s^2 C L`. Total
  `L s^2(1/2 + 3C/5)`. Correct.
* **Lemma 5.2.** The threshold test has both errors
  `<= exp(-N(s Delta/2 - s^2 A))`; Chernoff's theorem bounds any test's
  exponent by `C(P,Q)`, so `C(P,Q) >= s Delta/2 - s^2 A`. Correct.
* **Theorem 5.3.** With `delta = pi_S - pi_T` zero-sum,
  `Delta = lambda L delta.u`. Taking `u = F delta/||F delta||_inf`
  (`F` the channel matrix) gives
  `(F delta).u = ||F delta||_2^2/||F delta||_inf >= ||F delta||_1/4`.
  Since `F = lambda I + (1-lambda)J/4`, `F delta = lambda delta` and
  `||F delta||_1 = lambda ||delta||_1`. With `||delta||_1 >= 2/B^2` this
  gives `Delta >= 7L/(30B^2)`. `s = Delta/(4A) <= 1/(8L)` because
  `B >= L`. Then `C >= Delta^2/(16A) = 49L/((7200+8640C)B^4)`. The chain is
  correct.

### B.2 Notation defect

The proof writes `K delta` for the channel matrix, while §1 defines
`K = ceil(L sqrt(V^L))` as the band ceiling. The same symbol is used for
two objects in one note. Repair: write `F` for the substitution matrix
(e.g. `u = F delta/||F delta||_inf`). No mathematical change.

### B.3 What remains an assumption

* `(MIX_T)` for a general competitor `T` is a hypothesis, not proved; the
  earlier audit §B.6 shows the absolute form is false (block words have
  unbounded window-mean variance), and `(MIX)` is proved only for
  m-sequence truths (`C_S <= 2`, audited Lemma 6.2). Theorem 5.3 is
  conditional on `(MIX_T)` for `T`.
* The `O(L)`-per-read likelihood evaluation of `q_T` is an interface
  hypothesis (the note's `(O3)`); no such evaluation is constructed.
* The selector needs fresh reads independent of the candidate list
  (sample splitting). The note says "fresh reads"; that is the right
  hypothesis but it is not part of the benchmark.
* `pi_S != pi_T` is required. Equal composition `(O1)` is open.
* The threshold test of Lemma 5.2 uses `u` determined by `pi_S - pi_T`,
  which the selector does not know. The separation is genuinely pairwise
  (Theorem 5.3 is symmetric in `S,T`), but the selector as written is an
  interface, not an implemented algorithm.

### B.4 Verdict

**PASS** for Theorem 5.3 and Corollary 5.4 (with the `K`/`F` notation
repair). The claims that are not proved are exactly the listed
assumptions; the note says so itself.

## C. Claim 3: length discovery

### C.1 Lemma 4.1

`h` is the total multiplicity of the integer `L`-spectrum; a word with that
spectrum is an Euler circuit of the spectrum multigraph; the fibre is a
singleton exactly when the Euler circuit is `S` up to rotation. This is
correct for the circular "up to rotation" reading. The word "exactly" is
an information equivalence (the spectrum determines `h`, and `h` plus the
rotation class determines the spectrum), not an equivalence of all
possible algorithms; that is a wording issue, not an error.

### C.2 Corollary 4.2

Closed on `WinSep` via Theorem 3.7, Lemma 1.4 and Lemma 4.1. It inherits
the repairs of §A, nothing more.

### C.3 Remark 4.3: the covering algebra is wrong

The recorded inequality from the near-full covering argument
([partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md) §3)
is `|covering| >= h - r k` with `k = h - L` and `r` the number of distinct
queried coordinates. The note rewrites this as

    h - r(h-L) = (r+1)L - r h.

The correct identity is

    h - r(h-L) = rL - (r-1)h.

The two sides differ by `h - L`, and agree only at `h = L`. Consequences:

* the bound is positive exactly for `h < rL/(r-1)` (`r = 2`: `h < 2L`;
  `r = 5`: `h < 5L/4`), not for `h < (r+1)L/r` (`3L/2`, `6L/5`);
* the source's condition `p_P > 1/6` is `h < 6rL/(6r-5)` (`r = 2`:
  `h < 12L/7`; `r = 5`: `h < 6L/5`), not the note's thresholds;
* explicit witness: `L = 100`, `r = 2`, `h = 160` is in the band,
  `h - r(h-L) = 40 > 0`, but the note's formula gives `-20 < 0`.

The qualitative conclusion of Remark 4.3 (the near-full covering route does
not extend to the whole band) survives, because at `r = 5` the source's
`p_P > 1/6` already fails at `h = 6L/5`; but the precise thresholds stated
in the note and checked by its verifier are wrong. The note's verifier
block checks `(r+1)L - rh < 0` under `h >= (r+1)L/r`, which is a
tautology and does not check the recorded covering inequality.

The scan-guard algebra (`B >= L b^2/t` implies
`sum_{H<=B} H^2 b_H^2 = O(B^3 b^2) <= O(B^4 t/L)`) is correct as an
illustration; the per-`H` read count `Theta(H^2 b_H^2)` is quoted from the
near-full route and is not re-derived here.

### C.4 Verdict

Lemma 4.1 and Corollary 4.2: **PASS**. Remark 4.3: **FAIL as stated** for
the covering formula and thresholds; the qualitative obstruction is
**PASS with repairs** after replacing `(r+1)L - rh` by `rL - (r-1)h`.

## D. The constants `t >= 3`, `L >= 400`, `G = 64`

`t = ceil(log2(1/delta)) >= 3` is exactly the benchmark range
`0 < delta <= 1/8`, and `2^-t <= delta`. `G = 64` is a design constant
absorbed into the competitiveness constant `C` (the note uses
`C = 3G = 192`). For `L < 400`, the band is empty for `L = 2..8` and has
`h < K(L) < infinity` afterwards, so only finitely many `(L,h)` pairs are
excluded; each can be absorbed into `C` (the note does not carry out that
finite case analysis, but it is a constant-size gap, not a change of the
benchmark). For `L >= 400` the m-sequence family is infinite
(`h = 2^q - 1`, `L = floor(5h/6)`, `q >= 9`). So the restrictions do not
shrink the benchmark beyond constants.

## E. Verifier defects in `verify_506_middle_band3.py`

The audited verifier runs and prints `OK: middle-band3 checks passed`. Its
individual blocks:

1. band arithmetic: correct;
2. m-sequence family `q = 4..10`: correct (band, `WinSep`, primitivity,
   distinct windows and `(L-1)`-mers, single cycle, Euler spelling);
3. per-position laws: correct (`271/300`, `29/900`, `871/900`);
4. capture tail: **wrong law** (§A.2.1); the `q2` part is correct but the
   bound is only finite-range (§A.2.2);
5. misassignment: the value `-0.206036` is right, but the assertion is
   `<= -0.09`, not the note's `-0.206`; the margin at `L = 400` is
   `3.6e-5`, so this is finite evidence with no uniform proof;
6. race: uses the wrong `q1` of block 4; the true tail is smaller, so the
   conclusion is conservative here (with the true `q1`,
   `(10Lt)! (2hq1)^{10Lt} <= e^{-L^2 t}` holds);
7. Chernoff constants: correct (`K = 1.7`, `c' = 49/24480`,
   selector multiples);
8. covering: **tautological**, it checks the note's own formula against
   its own threshold (§C.3).

## F. Corrected statements

**F.1 (capture tail).** For two independent reads of different windows at
clean distance `d >= 2L/5 - 1`,
`q1 = P(sum_{d} Bern(871/900) + sum_{L-d} Bern(29/300) <= L/4)`; at
`L = 400` it is `8.089e-56`, and its rate is `0.3171` per position. Hence
`q1 <= e^{-0.2L}` and `h q1 <= e^{-0.29L + ln L}`. At `theta = 3/10` the
rate is `0.1847`, so `h q1(3L/10) -> 0` (Remark 3.4a does not hold).

**F.2 (duplicate-seed tail).** `q2 = P(Bin(L,29/300) > L/4)
= e^{-0.09803L + O(log L)}`. The uniform bound is `q2 <= e^{-0.098L}`, not
`e^{-0.1L}`; `m q2 <= e^{-0.0715L + O(log L)}`, which is at most
`2^-t/6` on `L >= 400`, `3 <= t <= 0.02L/ln 2`.

**F.3 (amplification).** If a procedure succeeds with probability
`>= 1 - p`, `p <= 1/48`, then the majority of `g` independent copies fails
with probability at most `(2 sqrt p)^g`. With `g = t` and `p = 1/48` this
is `<= 2^{-1.79t} <= 2^{-t}`; the block size `n/t >= 3G B^4/L` keeps the
ceiling `G B^4 t0/L` for `t0 = 3`. Alternatively `g = ceil(t/3)` works
with the sharper per-copy `p = 4e^{-0.02L}`.

**F.4 (covering).** `|covering| >= h - r(h-L) = rL - (r-1)h`, positive for
`h < rL/(r-1)`; the source's `p_P > 1/6` needs `h < 6rL/(6r-5)`. For
`r = 5` this is `h < 6L/5`, so the near-full argument indeed stops at the
band edge; for `r = 2` it survives to `h < 12L/7`, not just `3L/2`.

## G. Finite checks

`python3 docs/research/verify_506_middle_band3_audit.py`:

    laws_same_window_mismatch=29/300;laws_different_window_mismatch=871/900
    true_rate_min=0.3171;q1_L400=8.089e-56;audited_law_L400=3.268e-40;h_q1_le_1_over_2j_margin_min=98.86
    q1_3L10_rate_L400=0.1847;lnK_over_L<=0.0266;remark_3_4a_0.0259=0
    q2_rate=0.09803;q2_le_exp(-0.1L)_finite=1;asymptotic_fail=1;m_q2_budget=1
    misassign_min_logmgf_worst=-0.206036;le_-0.206=1
    race_logprod=-1213893.5;bound=-480000
    g_ceil_t_over_3_fails_with_p_1over48=3;sharper_p_repair=1;g_eq_t_repair=1
    note_formula_disagrees=21;L100_r2_h160_true=40_note=-20;threshold=rL/(r-1)
    band_empty=2..8;msequence_L_ge_400_from_q=9;finite_L_lt_400=1
    OK: middle-band3 audit checks passed

The audited verifier's own output at `858e75d` is:

    band_arithmetic=199;band_empty_L=2..8
    m_sequence_family=7;WinSep=1;single_cycle=1;length_from_edges=1
    agree_same=271/300;agree_diff=29/900;mismatch_diff=871/900
    tail_cases=9;q1_le_exp(-0.2L)=1;q2_le_exp(-0.1L)=1
    misassign_log_mgf_per_position_max=-0.206036;le_-0.09=1
    race_logprod=-782674.4;log_h=16.6;lnm_over_L=0.0667
    K=1.70;cprime=0.002002;selector_const_M1_t3=644.7;selector_const_2^(2t)_t3=1337.3
    covering_obstruction_cases=566;scan_guard_cases=18
    OK: middle-band3 checks passed

Finite checks are evidence only for the instances and rate comparisons they
name; the universal statements in §F are arithmetic or analytic, and the
only probabilistic statements proved are those in the audited note with
the repairs above.

## Ledger

* **Question.** Independently audit the third middle-band note: the `(O0)`
  two-pass clustering for `WinSep` truths in the band, the Chernoff
  separation and selector, and length discovery / the covering
  obstruction, with a verdict per claim.
* **Result.** `(O0)`: PASS with repairs (correct capture tail and rates;
  `q2` rate correction; exponent-chain repairs; amplification repair;
  minor first-pass/cap/`K` gaps). Remark 3.4a FAIL (`3L/10` rate is
  `0.1847`, not `0.0259`; no obstruction is shown). Chernoff separation:
  PASS with a notation repair (`K` is the channel matrix `F`), conditional
  on `(MIX_T)`, fresh selector reads and the `O(L)` evaluation interface.
  Length discovery: PASS; covering formula FAIL as stated with corrected
  thresholds `rL/(r-1)` (positivity) and `6rL/(6r-5)` (`p_P > 1/6`).
  Assumptions `t >= 3`, `L >= 400`, `G = 64`: constants only.
* **Epistemic class.** Independent analytical audit with exact finite
  checks. Rate computations and the covering correction are arithmetic;
  the audited proofs are analytical; the m-sequence membership and
  `(MIX)` for m-sequences are imported from audited notes. No Lean, no
  minimax theorem, no milestone claim.
* **Assumptions.** #506 benchmark and scope lock; exactly `eps = 1/20`;
  audited heads `858e75d` and `29df621`; imported results at their stated
  scopes.
* **Evidence.** Re-derivations in §§A-C; the audited verifier re-run
  unchanged (passes); `verify_506_middle_band3_audit.py` output in §G;
  exact tails and rates quoted in §A and §F.
* **Failed approaches.** In the audited note: the `1/20`-based capture law,
  the `e^{-0.1L}` duplicate-seed constant, the `3L/10` obstruction rate,
  the `2^{-2g}` amplification step, and the `(r+1)L - rh` covering algebra.
  In this audit: a first covering check that trusted the note's formula
  (rejected after substituting the recorded inequality), and an initial
  `U <= B` estimate for `m/h` (rejected; `U` can exceed `B`, the correct
  route uses `U <= (nL/(Gt))^{1/4}`).
* **Recommended next packet.** (a) A uniform proof of the true capture and
  duplicate-seed tails (or a direct exponential-tail lemma for the
  two-read Hamming law) so `(O0)` no longer depends on finite checks;
  (b) decide whether the two-pass algorithm works at `3L/10`, now that the
  claimed rate obstruction is withdrawn; (c) the source's `(C)`/`(A)`
  extension with the corrected covering thresholds, or a new
  length-narrowing mechanism; (d) `(O1)` equal-composition separation and
  the `(O3)` `O(L)`-per-read likelihood evaluation.
* **Branch and commit.** `research/506-s49-mb3audit-20261211`; verifier
  commit `f684ce7`, and the note is committed on the same branch (the
  branch tip after this note).
