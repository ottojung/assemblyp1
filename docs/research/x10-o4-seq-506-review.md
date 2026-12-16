# Independent audit of `x10-o4-seq-506.md`: SEQ-TC, the KL budget, the `L = 8` refutation, and the conditional corollary (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs S-A1-S-A7 (applied on
this review branch); item 4 fails as written and is repaired by
narrowing; not Lean-checked; no unconditional lower bound; no
milestone completion.** Session 50, 2026-12-16, branch
`research/506-s50-o4seqaudit-20261216`, based on
`origin/research/506-s50-o4seq-20261216` (`6a1085d7`) with
`origin/optimal-noisy` merged first (already an ancestor of the
packet tip; the merge was attempted and reported up to date). I did
not write the audited note and I did not reuse its verifier code.
Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered.

Audited note: [x10-o4-seq-506.md](x10-o4-seq-506.md), author verifier
[`verify_506_x10_o4_seq.py`](verify_506_x10_o4_seq.py) (`9020`
recorded checks, all passing on rerun; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_seq_audit.py`](verify_506_x10_o4_seq_audit.py)
(written from the definitions, sharing no code with the author's
verifier; standard library and `fractions.Fraction` only; exact
integer/rational arithmetic with rigorous `Fraction` intervals for
`ln`; no randomness beyond exhaustive enumeration; `7811` checks,
all passing on this branch).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **repair**, **conjecture**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Class SEQ-TC: precise definition; drops (P1),(P3),(P4),(P6), keeps (P2),(P5),(P7) against the lagpl decomposition as repaired by L-A1-L-A3 | **PASS with repairs S-A1, S-A6** (the drop/keep classification is correct, but the unrestricted definition let the all-read letter-count pass and other pairs feed the policy, which the KL-budget proof cannot allow; Sections 5-6 are now restricted to target-measurable policies) |
| 2 | Lemma INFO (`KL >= 739/(1200L)` both ways), Lemma SD, Lemma BANDIT-KL, Theorem KLB: statements, hypotheses (`L >= 20000`, `u >= 3`, `D(L) <= L/4`, Definition P/V), proofs, constants, import scopes | **PASS with repairs S-A2, S-A3** (Lemma SD and the INFO conclusion and Theorem KLB are correct after narrowing; the variance proof had two false steps, and BANDIT-KL's equality holds for the per-read target transcript, not the `Zbar`-only transcript) |
| 3 | Exact refutation of single-lag attribution at `L = 8` | **PASS** (recomputed independently by DP over positions and by brute force over all `4^8` reads; quoted count-0 probabilities and KL values confirmed; the laws are one-read laws, which already refute general coincidence) |
| 4 | Conditional corollary: (Info-Off) labelled conjecture; the two displayed bounds from Theorem KLB + (Info-Off); exact `L = 8` ratio `<= 0.0023` as evidence only | **FAIL as written; PASS after repair S-A5** (the ratio bound and the labelling are correct, with an `e = 1` range-labelling slip repaired by S-A4, but the derivation inverts Lemma INFO: a lower bound on `KL_e(e)` cannot lower-bound the read count. The numerical constants are arithmetically consistent given that false step. The repaired corollary assumes (Info-Off) and a new conjecture (Info-Upper) and has constants `8.7*10^6 (Kappa+1) U C_w c_q` / `45000 (Kappa+1) U C`) |
| 5 | Scope: no unconditional lower bound claimed, no general lower bound, O4 stays OPEN, no other leaf upgraded | **PASS with repairs S-A5, S-A6** (Section 7 and the headline claims are accurate; the one unconditional sentence in Section 6 and the original constants repeated in Section 0 / the gap map are removed/repaired) |
| 6 | The verifier: rerun; the `9020` checks test the stated claims and are not vacuous | **PASS with recorded limits S-A7** (all `9020` pass on rerun; blocks [A]-[E] are genuine exact computations over thousands of distinct cases, with recorded limits: the `e = 1` ratio instance at `D = 2` is vacuous, [C] checks only `H_{D'}` and one asymptotic point, and no check covers the BANDIT-KLB/ corollary logic, where the real flaws were) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** S-A1-S-A7 (applied on this review branch); item 4 fails as written and is repaired by narrowing to (Info-Off) + (Info-Upper).>>

## 1. Method and scope

I read the audited note in full and its companion verifier, the goal
scope lock ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V and the `X5` yardstick in
[composition3-promise-506.md](composition3-promise-506.md) §3.2/§X5,
Lemma 2.1 in [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md), the
`(P1)-(P7)` decomposition and repairs L-A1-L-A3 in
[x10-o4-lagpl-506.md](x10-o4-lagpl-506.md) with its audit
[x10-o4-lagpl-506-review.md](x10-o4-lagpl-506-review.md), and the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md).

Then I re-derived the statements from the definitions and recomputed
the exact claims with my own code
([`verify_506_x10_o4_seq_audit.py`](verify_506_x10_o4_seq_audit.py)):
Lemma SD pair counts for `8 <= L <= 60` via a position function; the
exact `L = 8` one-read laws by a position-wise DP (state = last `e`
letters), cross-checked against brute-force enumeration of all
`4^8` reads for three cases; exact means against the
orientation-averaged (I-MEAN) formula and exact variances in both
laws; the conditional means `E[Z|R]` over all rotations/orientations
(formula vs direct sum, alignment indicators, `Var(E[Z|R])`); rigorous
`Fraction`-interval KL values and both readings of the off-diagonal
ratio; the Le Cam `(u-1) ln 2` step (rigorous intervals for
`u = 3..64` plus the analytic monotonicity argument); the original
and repaired corollary constants; and note/gap-map text facts.

## 2. Item 1: the class SEQ-TC (PASS with repairs S-A1, S-A6)

**The drop/keep table is correct** against the lagpl decomposition
(Section 2 there, as repaired):

* **(P1) dropped.** `R_d` may depend on observations at lags `< d`
  (clause 2), where DS/DS+ required content-independence. Correct.
* **(P2) kept for `(T,C)`.** Clause 2 computes exactly
  `Zbar_d^{T,C}`. The original parenthetical "other pairs are optional
  and only add cost" is the flaw repaired by S-A1 (below): computed
  and discarded other pairs only add cost, but other pairs *used* by
  the policy add KL information and leave the scope of Sections 5-6.
* **(P3) dropped to the DS+ floor.** Full loop or one-sided position
  list, cost at least `min(count_T, count_C)` per selected read. This
  matches repaired DS+ clause 2 as a cost floor (L-A1): the full loop
  (`L-d`) also satisfies the floor. Correct.
* **(P4) dropped.** Clause 3 allows any decision rule; no present set
  is required. Correct (with the S-A1 measurability restriction for
  the theorems).
* **(P5) kept.** The lag set `{1,...,D}`, `D = D(L,u) <= L/4`, is fixed
  before seeing reads and processed in order. Correct.
* **(P6) dropped.** Later `R_d` may depend on earlier statistics,
  breaking the marginals-only use of `E[r_d]`. The original table
  phrase "of the same reads" was imprecise (reads are disjoint/fresh
  in SEQ-TC, so the dependence is on previously selected reads);
  corrected by S-A6. Classification correct.
* **(P7) kept via Definition P.** The bare class definition does not
  itself forbid `u`-dependent work constants; the theorems impose
  (P7) through their Definition-P hypotheses (fixed home class,
  absolute `C_w`, gate). Now stated explicitly (S-A1).

**The definition needed the measurability repair (S-A1).** As
originally written, clause 2 allowed `R_d` to depend on "the letter
counts" from the clause-1 pass over *all* reads, i.e. on the contents
of the fresh reads themselves, contradicting the following sentence
"not on the contents of the fresh reads (`R_d`) (those are not yet
observed)"; and clause 3 plus "other pairs may be computed too"
allowed selections and decisions to use other statistics. For such a
front end the target-pair KL budget (Theorem KLB) is false: it could
select many reads, ignore the `(T,C)` statistic (off-diagonal KL
tiny), and decide from another pair or a whole-read likelihood, so
`sum_e E[r_e] KL_e^{target}(d)` could be far below `(u-1) ln 2` while
`(P-complete)` holds. The repair restricts Sections 5-6 to
target-measurable policies (past target statistics + independent
coins; letter counts of previously selected reads only where stated).
Lemma 2.1's containment is correct under its stated restrictions
(pair `(T,C)` at every scanned lag, disjoint read sets, DS+ as
repaired by L-A1) and is now explicitly a class inclusion only:
a DS+ present-set front end using letter tests/other pairs need not
be target-measurable. Read-reusing front ends remain outside SEQ-TC,
as the note says.

## 3. Item 2: Lemma INFO, Lemma SD, Lemma BANDIT-KL, Theorem KLB (PASS with repairs S-A2, S-A3)

### Lemma SD — PASS

Each of `H_d`, `H_{D'}` has a unique `T` and `C` at circular distance
`d` resp. `D' > D`, so `N_e(T,C) = 0` for scanned `e != d` under both
and `1` vs `0` at `e = d`. Distinctness of the marker positions needs
`d+1 < L` and `D'+1 < L`, which hold for `L >= 8`, `d <= L/4`. My
verifier [A] recomputes this for all `8 <= L <= 60`, all `d, e <= L//4`,
with the same multiplicities `(L-3,1,1,1)`. Correct, and correctly
labelled "exact but insufficient".

### Lemma INFO — conclusion correct; proof repaired (S-A2)

*Mean gap.* With (I-MEAN) in the forward orientation the
`H_d` vs `H_{D'}` gap at lag `d` is `beta^2/L` (target counts `1`
vs `0`, multiplicities equal); in the reverse orientation it is
`beta^2/L (N_d(G,A;H_d) - N_d(G,A;H_{D'})) = 0`, both words having
their unique `G` followed at distance `d <= L/4` by an `A`. Averaging
the uniform orientation gives exactly `tau_P = 98/(225L)`. My
verifier confirms the gap *exactly* at `L = 8` (`d = 1, 2`) against
exhaustive enumeration. Correct.

*Variance proof — two false steps, conclusion salvaged.* The
negative-covariance step is correct: given rotation/orientation the
letters are independent, `I_i, I_j` are independent unless
`|i-j| in {0,d}`, and `Cov(I_i, I_{i+d}) <= 0` since
`I_i I_{i+d} = 0`. But then:

1. The bound `Var(Z|R) <= (L/123)/(L-d)^2` was derived from
   (I-MEAN)'s *rotation-averaged* mean. (I-MEAN) bounds `E[Z]`, not
   `sup_R E[Z|R]`, so the step as written is unjustified (at `L = 8`,
   `sup_R E[Z|R] ≈ 0.129 > 1/123`; the author's proof-bound formula
   nonetheless holds numerically there).
2. "`Var(E[Z|R]) <= (alpha beta/(L-d))^2`" rested on "the last term
   is constant in `R`". It is not: the alignment indicator is `1`
   iff the `T`-`C` pair falls inside the length-`(L-d)` window, which
   fails for rotations wrapping the pair past the end. My verifier
   computes `E[Z|R]` over all 16 rotations/orientations (formula
   checked against the direct sum per base): the alignment indicator
   is nonconstant and `Var(E[Z|R]) > (alpha beta/(L-d))^2` in the
   tested cases. Also the `1/(69L)` step needs `d <= L/4`, not
   `d <= L/2` as typed (my verifier: the inequality fails at
   `d = L/2`).

The repair (S-A2) uses the conditional-mean formula the note already
had, bounds `sup_R E[Z|R] <= alpha^2 + Q/(L-d)` with
`Q = 2 alpha beta + beta^2 = 203/225`, and bounds
`Var(E[Z|R]) <= Q^2/(4(L-d)^2)` by the interval-length variance
bound. The repaired total,
`Var(Z) <= 1/(2700L) + (16Q/9 + 4Q^2/9)/L^2 <= 1/(60L)` for
`L >= 20000`, `d <= L/4`, is *stronger* than claimed and is checked
in exact `Fraction` arithmetic. Also the lemma is narrowed to the
`H_{D'}`/`H_d` (`A*`) truths: for arbitrary words with only
`N_d in {0,1}` the averaged mean gap can be cancelled by differing
multiplicities (e.g. reverse-orientation `m_T + m_C = L-2` for `A*`
vs `2` forward), so the original "two truths with `N_d = 0, 1`"
scope was too wide. Hypotheses `L >= 20000`, `d <= L/4` are now in
the statement.

*Donsker-Varadhan + Bernstein.* Correct: with
`f = lambda(Z - E Z)`, `|lambda| = 3/2`, Bennett/Bernstein for
`Z in [0,1]` (`|Z - EZ| <= 1`) gives
`log E exp(lambda(Z-EZ)) <= lambda^2 sigma^2/(2(1-|lambda|/3))
= (9/4) sigma^2`, and
`(3/2)(98/225) - (9/4)(1/60) = 49/75 - 3/80 = 739/1200` exactly.
Both KL directions follow with the correct variances. The standard
inequalities are labelled as such in the honesty section.

### Lemma BANDIT-KL — equality repaired to the per-read transcript (S-A3)

As written ("`Tr` the complete transcript", equality for the
`Zbar` transcript) the lemma is false in general: the averages are a
data-processing of the individual per-read statistics, and
`KL` of an `r`-fold average is generally `< r · KL_1` (e.g. two
Bernoulli reads averaged). The proof's own product-likelihood
argument describes the *per-read* transcript. The repair states the
equality for `Tr_Z` (individual target statistics of selected reads
+ stopping + coins, conditioning on the coins) and records
`KL(Zbar transcript) <= sum_e E_P[r_e KL_e]` by data processing.
Theorem KLB needs only the inequality direction (decision is a
function of `Tr_Z`), so its conclusion survives. With enlarged
per-read observations the same proof gives the equality with the
enlarged `KL_e`; the target-only form needs S-A1. Finiteness is
fine (every count has positive probability under every truth).

### Theorem KLB — correct after fixing `n` (S-A3)

The original statement did not quantify the input size `n` at which
`(P-complete)` is applied; `(P-complete)` (Definition P) gives the
test only for `n >= N_q(B,L,u)`. Repaired: fix `n >= N_q(L,L,u)`,
`(P-complete)` at that `n`, `B = L`. Distinct rotation classes
(cyclic gaps `(d,1,...)` vs `(D',1,...)`) make the output a test
with error `<= 2^-u` under each truth. Le Cam:
`KL >= (1-2delta) ln((1-delta)/delta)`, and the further bound
`>= (u-1) ln 2` for `u >= 3` is now proved in the note
(`ln(1-delta) >= -8delta/7` reduces it to
`ln 2 >= delta(2u ln 2 + 8/7)`, true at `u = 3` since `ln 2 >= 4/7`,
and decreasing in `u`); my verifier checks it rigorously for
`u = 3..64` by intervals and the monotonicity step symbolically.
Imports at scope: (I-PV) for `(P-complete)`/gate at `B = L`;
(I-X5), (I-MIN) are not used in KLB itself. The theorem statement
(I.e. the budget identity (5.1)) is unchanged in content.

## 4. Item 3: the `L = 8` refutation (PASS)

Independently recomputed by two methods that agree with each other
and with the note: a position-wise DP over read letters (exact
integer weights `57`/`1` per position, per-base total `60^8`), and
brute-force enumeration of all `4^8` reads with per-base match
weights (cross-checked for `(H_1,e=2)`, `(H_3,e=1)`, `(H_2,e=2)`).

* Laws at `e = 2` differ between `H_1` and `H_3` (dict inequality;
  e.g. `Pr[count=0] = 857226191317/1343692800000` under `H_1` and
  `107719008843041/167961600000000` under `H_3`, exactly as quoted).
* Rigorous KL intervals contain the quoted floats:
  `KL(H_3||H_1)@e=2 = 0.00052172008235739644...`
  (quoted `0.0005217200823573564...`) and
  `KL(H_3||H_2)@e=1 = 3.6496485488819164e-07`
  (quoted `0.0000003649648548965...`).
* Diagonal KLs at `e = 1, 2` are `0.35203068...` and
  `0.23400085...`, both `>= 739/(1200·8)` as finite numerics (Lemma
  INFO itself needs `L >= 20000`).

The laws are one-read laws (`r_e = 1`); that already refutes the
general claim "the per-step laws coincide at `e != d`", since the
naive attribution would need it for every allowed `r_e`. The
explanation (joint moments; a lag-`e` pair can jointly hit both
markers) is correct. Lemma SD (first moments agree) plus this
refutation (full laws differ) is exactly the right combination.

## 5. Item 4: the conditional corollary (FAIL as written; repaired by S-A5, S-A4)

**Labelling (PASS).** (Info-Off) is labelled **conjecture** in the
status block, Section 0, Section 6 heading, Section 7, honesty and
ledger, and in the gap map; it is never used as a proved premise
outside the explicitly conditional corollary. After repair the same
holds for (Info-Upper).

**The `L = 8` ratio (PASS with labelling repair S-A4).** Recomputed
rigorously (upper numerator interval / lower diagonal interval):
`D = 2`, `e = 2`: ratio `0.00222956... <= 0.0023` under either range
convention; `e = 1`: ratio `0` for the written `d < D` sum (empty),
`0.00000103674...` for the extended `d <= D` sum. The original text
quoted the extended-range `e = 1` value under the `d < D` formula;
corrected. The maximum `<= 0.0023` claim stands, as evidence only —
the note says so, and at `L = 8` the diagonal `KL·L <= 2.82` says
nothing asymptotic.

**The derivation (FAIL).** Three defects:

1. *Wrong direction (fatal).* From
   `(D-1)(u-1)ln2 <= sum_e E[r_e] sum_{d<D} KL_e(d)
   <= Kappa sum_e E[r_e] KL_e(e)` and Lemma INFO's
   `KL_e(e) >= 739/(1200L)`, the note concluded
   `sum_e E[r_e] >= (D-1)(u-1)ln2 · 1200/(739 Kappa)`.
   This does not follow: a lower bound on the weights `KL_e(e)`
   gives no lower bound on `sum E[r_e]` (the KL mass could be
   carried by few reads with large KL). My verifier encodes the
   pattern (`A=100`, `S=1`, `KL=10000`, `c=739/(1200·20000)`):
   premises `A <= S·KL`, `KL >= c` hold, conclusion
   `S >= A/c` fails. What is needed is an **upper** bound
   `KL_e(e) <= U/L` — a different, unproved statement.
2. *`Kappa` vs `Kappa+1`.* (Info-Off) bounds the off-diagonal sum
   by `Kappa KL_e(e)`; including the diagonal term `d = e` gives
   `(Kappa+1) KL_e(e)`. At `Kappa = 1` this is a factor `2`.
3. *Unquantified `u`.* The displays were stated without restricting
   `u`; the proof instantiates `u0 = max(3600, ceil(6 ln L))`. For
   arbitrary `u >= 3` the ratio `(u + ln L)/(u-1)` is unbounded
   (`u = 3`, `L` large), so no absolute constant works. Also
   `D(L)` hid the `u`-dependence; repaired to `D(L,u0)`.

The *arithmetic given the false premise* is correct (checked
exactly): `ln2·1200/739 >= 1.12`, work coefficient
`1.12/200 = 0.0056`, `15000/0.0056 · 2 = 5357142... < 5.4·10^6`,
and `1.12·27000 = 30240 > 30000`. The original constants
`5.4*10^6 Kappa C_w c_q` and threshold `2.7*10^4 Kappa C` are
therefore **withdrawn**: no such bound follows from Theorem KLB +
(Info-Off) by this argument, and any repair must pay for an upper
bound `U/L` on the diagonal KL (which asymptotically is at least
of order `1/L` with a constant in the hundreds by a Gaussian
heuristic — not the `739/1200` lower-bound constant).

**Repaired corollary (S-A5).** Conditional on (Info-Off) with
`Kappa` *and* (Info-Upper) `KL_e(e) <= U/L` (new labelled
conjecture), for target-measurable front ends at
`u0 = max(3600, ceil(6 ln L))`:
`D-1 <= 8.7*10^6 (Kappa+1) U C_w c_q` and
`D-1 > 45000 (Kappa+1) U C => N_q(L,L,u0) > C N*(L,L,2^-u0)`.
I verified the repaired proof step by step: summation over `d < D`
under `H_{D'}` (reference fixed, `D-1` terms); `(Kappa+1)` uniformly
(for `e = D` the sum is purely off-diagonal); (Info-Upper) in the
correct direction; freshness `N_q >= sum E[r_e]` at `n = N_q`;
work `>= (L/200) sum E[r_e]` under `H_{D'}` by (I-MIN)
(`m_T = m_C = 1`, `e <= L/4`, `L >= 20000`) with the conditional
Wald step justified by disjointness + target measurability;
(I-X5) `N* <= 15000 L(u0 + ln L)` at its audited scope
(`L >= 2`, `t = u0`); `(u0 + ln L)/(u0-1) <= 2` from
`ln L + 2 <= u0` (checked exactly at sample `L` and by the
`max(3600, 6 ln L)` argument); constants
`15000·200·2/(693/1000) = 8658008... <= 8.7·10^6` and
`45000·693/1000 = 31185 > 30000`. The repaired statement is a true
conditional implication; both hypotheses remain conjectures.

## 6. Item 5: scope (PASS with repairs S-A5, S-A6)

Section 7 is accurate: no unconditional lower bound for adaptive
sequential elimination is proved (and after S-A5 none is asserted
anywhere — the Section 6 sentence "Unconditionally, this note proves
only `n >= cuL` (from ... `KL_e(d) <= O(1/L)`)" was an unproved
upper-bound assertion contradicting Section 7 and is removed);
(Info-Off)/(Info-Upper) are conjectures with finite support only;
read-reusing, position-subsampling, other-statistic and
convolution front ends are outside the (repaired) theorem scope;
no decoder is constructed; nothing about `(P-sound)`; no milestone
completion; O4 stays **OPEN** in the status block, Section 7, the
ledger and the gap map; the gap-map diff touches only the O4 entry
(one amended progress paragraph + this audit paragraph + the
AUDIT-STATUS quote). Scope lock respected: exactly `eps = 1/20`,
`B = L` slice only, no other leaf upgraded.

## 7. Item 6: the author's verifier (PASS with recorded limits S-A7)

Rerun: `python3 docs/research/verify_506_x10_o4_seq.py` prints
`OK: 9020 exact checks passed`. Assessment by block:

* **[A]** (the bulk of the 9020): genuine distinct `(L,d,e)` cases up
  to `L = 60`; would fail on any miscount. Not vacuous.
* **[B]**: exact mean equalities at `L = 8` for `d = 1, 2` against the
  orientation-averaged (I-MEAN) formula; would fail if the formula
  or enumeration were wrong (the `assert total == 60^L · 2L` in
  `law()` likewise crashes on a weight bug). Not vacuous.
* **[C]**: exact variance under `H_{D'}` only, against the author's
  proof-bound *formula* (whose derivation was flawed, S-A2 — the
  formula itself is true at `L = 8` and at `L = 20000`); the
  asymptotic step is a single point `L = 20000`. Limited.
* **[D]**: law inequality at `e = 2` is genuine; the ratio check at
  `e = 1`, `D = 2` sums over the empty set (`num_hi = 0`), hence
  vacuous for `e = 1` (the substantive instance is `e = 2`, and the
  extended-range `e = 1` value `1.04e-6` is checked in my verifier);
  the diagonal-KL lower-bound checks at `L = 8` are finite numerics
  (Lemma INFO needs `L >= 20000`), correctly not claimed as the lemma.
* **[E]**: coefficient identity exact; text tokens shallow (presence
  only).

No check covers Lemma BANDIT-KL/Theorem KLB measurability or the
corollary inference — universal statements a finite verifier cannot
test directly; those were audited line by line above and are where
the real defects were. Following the R-A7 precedent, limits are
recorded (S-A7, note Section 8) and the author verifier is left
unchanged; my verifier covers the gaps ([B] both laws + conditional
means, [C] both ratio readings + rigorous KL intervals, [D] Le Cam
and both constant sets).

## 8. Repairs applied

All repairs are inline in [x10-o4-seq-506.md](x10-o4-seq-506.md)
with a dated Section 11 "Repairs from the independent audit
(2026-12-16)", and in the O4 gap-map entry:

* **S-A1** (Section 2): target-measurable policy restriction for
  Sections 5-6; other pairs/letter counts used by the policy leave
  the theorem scope; (P7) via Definition P.
* **S-A2** (Section 3): Lemma INFO narrowed to `H_{D'}`, `H_d` at
  `L >= 20000`; variance proof rebuilt from the conditional-mean
  formula (alignment variation included, `d <= L/4`); conclusion
  unchanged.
* **S-A3** (Section 5): BANDIT-KL equality for the per-read target
  transcript (`Zbar`-only transcript `<=`); Theorem KLB at fixed
  `n >= N_q(L,L,u)`; `(u-1) ln 2` step proved.
* **S-A4** (Section 6): `L = 8` ratio range labelling corrected
  (empty `d < D` sum at `e = 1`; `0.00000104...` is the `d <= D`
  reading); `<= 0.0023` unchanged.
* **S-A5** (Section 6): original Corollary 6.2 withdrawn; repaired
  conditional form under (Info-Off) + (Info-Upper) at `u0` with
  constants `8.7*10^6 (Kappa+1) U C_w c_q` / `45000 (Kappa+1) U C`;
  `(Kappa+1)` and direction fixed; unconditional `n >= cuL`
  sentence removed.
* **S-A6** (Sections 0, 2 table, 7, 10, Ledger): status/scope/honesty
  updated to match; (P6) wording corrected.
* **S-A7** (Section 8): author-verifier limits recorded; author
  verifier left unchanged.

No repair changes Lemma SD, the `L = 8` refutation, the Lemma INFO
conclusion, or the Theorem KLB budget inequality. The repaired note
is not re-audited.

## Ledger

- **Question.** Are SEQ-TC and its drop/keep table, Lemma INFO,
  Lemma SD, Lemma BANDIT-KL, Theorem KLB, the `L = 8` refutation,
  and Corollary 6.2 in `x10-o4-seq-506.md` correct at their stated
  scopes, and is its verifier genuine?
- **Result.** The framework is correct after repairs S-A1-S-A7:
  SEQ-TC (target-measurable subclass for the theorems), Lemma INFO
  (`KL >= 739/(1200L)` both ways for `H_{D'}`, `H_d`, `L >= 20000`),
  Lemma SD, the per-read-transcript BANDIT-KL identity, Theorem KLB
  at fixed `n >= N_q`, and the exact `L = 8` refutation all stand.
  Corollary 6.2 as originally stated fails (inverted KL bound,
  `Kappa` for `Kappa+1`, unquantified `u`); the repaired corollary
  is conditional on (Info-Off) and (Info-Upper) with constants
  `8.7*10^6 (Kappa+1) U C_w c_q` / `45000 (Kappa+1) U C`. No
  unconditional adaptive lower bound is proved; O4 stays OPEN.
- **Epistemic class.** Independent audit of an analytical research
  note; exact finite verification with my own code (DP + brute
  force, rigorous KL intervals); not Lean-checked; the repaired
  note is not re-audited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  Definition P/V; `L >= 20000`, `u >= 3`, `u0 = max(3600,
  ceil(6 ln L))` where stated, `D <= L/4`; the audited imports
  (I-PV), (I-X5), (I-MEAN), (I-MIN) at their stated scopes.
- **Evidence.** This review; `verify_506_x10_o4_seq_audit.py`
  (`7811` exact checks: Lemma SD to `L = 60`, DP/brute-force laws at
  `L = 8` with exact means/variances in both laws, conditional-mean
  structure and the repaired variance bound, the `L = 8` refutation
  with rigorous KL intervals and both ratio readings, Le Cam and
  original/repaired constants, note/gap-map text); the author's
  verifier rerun (`9020/9020`).
- **Failed approaches.** Reading the `Zbar`-only transcript as the
  KL-budget transcript (data processing is strict); letting
  letter counts/other pairs feed the policy (budget can be carried
  by other statistics); bounding `sup_R E[Z|R]` from the averaged
  mean (I-MEAN) and treating the alignment term as constant in `R`;
  inverting Lemma INFO's lower bound to lower-bound the read count
  (needs the unproved upper bound (Info-Upper)); quoting the
  `d <= D` ratio under the `d < D` formula at `e = 1`.
- **Recommended next packet.** Prove (Info-Upper)
  (`KL_e(e) <= U/L`, the more tractable missing bound) and
  (Info-Off) (or a slowly growing `Kappa(L)`) to turn the repaired
  Corollary 6.2 into a theorem, or extend the budget argument to
  read-reusing front ends, or return to option (a) with a decoder
  for a named class of `U \ E_16` outside `WIDE2`.
- **Branch and commit.** `research/506-s50-o4seqaudit-20261216`,
  based on `origin/research/506-s50-o4seq-20261216` (`6a1085d7`)
  with `origin/optimal-noisy` merged first (already an ancestor);
  signed commits per `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
