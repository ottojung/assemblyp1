# TWO weighted multi-run meter candidate in XREP-RM / high-period instances (#506 M2, epsilon=1/20)

**Status.** One small exact candidate/obstruction note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note treats only the TWO weighted multi-run meter candidate in the XREP-RM regime, including high-period instances where applicable. No other noise rate, no general lower bound, no closure claim.

## 0. Question

HANDOVER priority 4 (M2): propose or audit one concrete weighted multi-run meter candidate for TWO in the XREP-RM regime, including high-period instances where applicable.

TWO is the `R_meter` subfamily with `J>=2`, no absent letter, and (R4) failing
([xreprm-remaining-506.md](xreprm-remaining-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7/§8).
The existing weighted-meter algebra is [two-meter-506.md](two-meter-506.md); the
prior candidate note is [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md).
This note adds the explicit high-period-instance analysis required by the task.

## 1. Sources and notation (imported)

Imported notation ([two-meter-506.md](two-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md)):
`S` is the truth of unknown length `h>L`, with run classes `P_1,...,P_J`
(periods `p_j=|P_j|`, letter counts `n_{j,b}` in `P_j`, windings `w_j`).
`f_b` is the count of letter `b` in `S`, `C`/`F_b^{all}` are winding-free graph/layout totals, so
`f_b = F_b^{all} + sum_j n_{j,b} w_j` and `h = C + sum_j p_j w_j` (Lemma GI'/WM(1)).
Noise model (epsilon=1/20 symmetric substitution): observed indicator `M(b,Y[c]) = 1_{Y[c]==b}`,
`q0=1/60`, `K=19/20`, `K-q0=14/15`.

Low/high run thresholds ([highp-witness-506.md](highp-witness-506.md)): for `L=1000`,
`p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`.
A "high-period" run class here means period `p_j` in `(p_R(L), p_high(L)]` (detected at the high threshold, not at the low threshold).

A weight is `v=(v_0,v_A,v_C,v_G,v_T) in Z^5` with winding coefficients
`A_{v,j} := v_0 p_j + sum_b v_b n_{j,b}` and winding-invariant
`D_v := v_0 C + sum_b v_b F_b^{all} = v_0 h + sum_b v_b f_b - sum_j A_{v,j} w_j`.

## 2. Candidate (explicit formula)

[proved algebra: imported from Lemma WM / Proposition WM-COST in [two-meter-506.md](two-meter-506.md); finite checks in verifier]

Fix a nonzero integer weight `v` with `A_{v,j}=0` for all run classes `j`.
Choose a read window length `L'` with `1 <= L' <= L` and `L'` a common multiple
of `p_1,...,p_J` (candidate choice: largest `m>=1` with `m*lcm(p_1,...,p_J) <= L`, when it exists).

For one oriented read `Y` of length `L'` (a length-`L'` prefix of the observed length-`L` read), define
`Z_v(Y) := (1/L') * sum_{c=0}^{L'-1} sum_{b in {A,C,G,T}} v_b * 1_{Y[c]==b}`.
For `n` iid reads `Y^(1),...,Y^(n)`, let `Z_v^ := (1/n) sum_{i=1}^{n} Z_v(Y^(i))`.

Candidate reciprocal estimator
`h^(v) := D_v / (((Z_v^ - q0 * sum_b v_b) / (K-q0)) + v_0)`,
undefined/unused when the denominator is 0.

Conditional certificate (imported WM(1)-(5)): assume `A_{v,j}=0` for all `j`,
`D_v != 0`, `L'` a common multiple of all `p_j`, and
`L' * Vsp(v,S,L') <= D_v^2 * Vsig(v)`, where
`Vsig(v) := (sum_b |v_b|)^2`,
`Vsp(v,S,L') := (1/h) sum_{s=0}^{h-1} (S_{v,s} - sum_b v_b f_b/h)^2`,
`S_{v,s} := (1/L') sum_{c=0}^{L'-1} sum_b v_b 1_{S[s+c]==b}`.
Then `E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h`.
On the concentration event `|Z_v^ - E Z_v| <= |K-q0|*|D_v|/(3*h^2)` one has
`u := h*(Z_v^-E Z_v)/((K-q0)*D_v)` with `|u| <= 1/(3h) <= 1/6` (for `h>=2`),
hence `|h^(v)-h| = h*|u|/|1+u| <= 2/5 < 1/2`; therefore nearest-integer rounding
of `h^(v)` recovers `h` on that event. (The stronger margin stated in some
earlier drafts is not needed; see R-TWMC-1 in [two-weighted-multirun-meter-candidate-506-audit.md](two-weighted-multirun-meter-candidate-506-audit.md).)

Cost shape (conditional, not a certified M2 constant): one read is `O(L')=O(L)` word-RAM;
`n` reads `O(nL)`; Bernstein gives sufficient `n = O(Vsig(v) * H^4 / L)` under
the WM(5) hypotheses for fixed confidence at scale `H>=h` (D_v dependence
suppressed in this non-constant shape).

## 3. Low-period TWO witness (imported / finite)

[numerical, imported from [two-meter-506.md](two-meter-506.md) and [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md)]
TWO witness: `L=1000`, `h=6000`, `S = A^4500 + R1 + (CGT)^400 + R2`,
`|R1|=|R2|=150`, `Random(50657)`, `J=2`, `p_1=1`, `p_2=3`, `L'=999`.
Letter counts `(f_A,f_C,f_G,f_T)=(4561,471,491,477)`.
For `v*=(0,0,1,-1,0)`: `A_{v*,1}=A_{v*,2}=0`, `D_{v*}=f_C-f_G=-20`,
`Vsig(v*)=4`, `Nbad_geom=Nbad_pattern=2295` of 6000 starts,
`L'*Vsp(v*,S,L') = 963223/29970000 <= 1600 = D_{v*}^2 * Vsig(v*)` (WM(5) passes).

This confirms the candidate is algebraically/numerically available on this low-period
TWO C_506 witness only. It is not an XREP-RM branch and not a closure.

## 4. High-period instances (explicit)

This section is the high-period addition requested by the task. It is arithmetic/parameter-level unless stated otherwise; no new C_506 singleton-fibre witness is constructed.

### 4A. High-threshold period range (proved arithmetic)

[numerical/arithmetic] For `L=1000`, the low threshold is `p_R=249` and the high threshold is
`p_high=floor((L-1)/2)=499` ([periodic-run-counts-506.md](periodic-run-counts-506.md), [highp-witness-506.md](highp-witness-506.md)).
A run class is "high-period" in this note when `p_j in {250,...,499}`.

### 4B. Admissible-lcm high-period TWO-parameter instance (arithmetic, not C_506)

[numerical/arithmetic] Take two distinct high-period classes with
`p_1=250`, `p_2=375` (both in `(249,499]`), `L=1000`.
Then `gcd(250,375)=125`, `lcm(250,375)=750 <= 999 <= L`.
Thus a common multiple window `L'=750` exists (and `L'=750` is the largest multiple <=1000).

For the winding equations `A_{v,j}=v_0*p_j + sum_b v_b*n_{j,b}=0` (j=1,2), a nonzero integer weight
exists whenever the two integer row vectors `(p_1,n_{1,*})` and `(p_2,n_{2,*})` are not collinear in a way
that forces only the zero solution in the ambient Z^5 constraint; in the generic two-class case the solution
space has dimension >=3 (two linear constraints on five integer variables). This is a parameter-level
algebraic availability statement only: it does not exhibit a C_506 genome, does not certify `D_v!=0`, and
does not certify `Nbad/Vsp`.

Conclusion (judgement, fail-closed): the weighted multi-run meter candidate is not excluded by the lcm
condition for this high-period pair; it remains conditional on certifying `D_v!=0` and `L'*Vsp <= D_v^2*Vsig`.

### 4C. Inadmissible-lcm high-period TWO-parameter instance (arithmetic, O-TWO-LCM)

[numerical/arithmetic] Take two distinct high-period classes with
`p_1=251`, `p_2=499` (both in `(249,499]`), `L=1000`.
Then `gcd(251,499)=1` and `lcm(251,499)=125249 > 1000`.
Therefore no positive common multiple `L' <= L` exists, and Lemma WM(4)'s exact common-period
cancellation cannot be applied. This is the high-period lcm obstruction instance (same mechanism as
O-TWO-LCM in [two-meter-506.md](two-meter-506.md), here placed in the high-threshold range).

### 4D. General high-period distinct-pair condition (proved arithmetic)

[proved arithmetic / finite exhaustive check] Let `p_1 != p_2` be integers in `(p_R(L), p_high(L)]` with
`p_high(L)=floor((L-1)/2)`. The lcm may be <=L or >L depending on commensurability.
A necessary-and-sufficient admissibility condition for WM(4) is:
`exists L' in {1,...,L}` with `p_1 | L'` and `p_2 | L'` iff `lcm(p_1,p_2) <= L`.
For `L=1000` (`p_R=249`, `p_high=499`) the verifier exhaustively checks this equivalence over all
31125 distinct pairs in `(249,499]`: 42 are lcm-admissible and 31083 are lcm-inadmissible.
Examples: admissible `(250,375)`, `lcm=750`; inadmissible `(251,499)`, `lcm=125249`.

This means "high-period" does not by itself imply lcm obstruction or lcm admissibility; it makes the
common-multiple condition an explicit arithmetic check per instance.

## 5. What this does / does not establish

**Proved/imported (algebraic).** WM(1)-(5) formula/mean/variance/common-period cancellation/reciprocal
margin shape as imported from [two-meter-506.md](two-meter-506.md); the rounding consequence on the
stated concentration event.

**Numerical (finite).** Low-period TWO witness values; high-period lcm arithmetic examples
(250,375 admissible; 251,499 inadmissible); exhaustive high-period pair lcm/admissibility check for
`L=1000`.

**Not proved / fail-closed.**
- No constructed C_506 singleton-fibre TWO witness with high-period classes is given here.
- No certification of `D_v != 0` or `Nbad/Vsp` from `G_S` alone.
- No algorithm for choosing `v,L'` from graph/read data.
- No handling of balanced-invariant cases (`D_v==0` for all winding-invariant `v`, O-TWO-BAL).
- No handling of inadmissible-lcm cases (O-TWO-LCM), including coprime high-period pairs.
- No XREP-RM branch, no family-size/count change, no M2 closure claim.

## 6. Verifier

[verify_506_two_weighted_multirun_meter.py](verify_506_two_weighted_multirun_meter.py) (standard library, `python3 -I`).
Checks: [A] WM(1) winding identity on random decompositions, [B] low-period TWO witness (`A_{v*,j}=0`, `D_{v*}`, `Nbad`, `L'*Vsp`, WM(5) for `v*`), [C] candidate reciprocal estimator recovers `h` on exact-mean event and fails when `D_v=0`, [D] high-period lcm/admissibility arithmetic (`L=1000`, pairs (250,375), (251,499), and exhaustive distinct-pair check in `(249,499]`), [L] local links. `--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: HANDOVER priority 4 (M2, epsilon=1/20) — concrete TWO weighted multi-run meter candidate in XREP-RM / high-period instances.
- Result: explicit candidate `Z_v` / `h^(v)` with formula, conditional certificate, low-period TWO C_506 witness (imported), and high-period arithmetic instances showing lcm-admissible (250,375) and lcm-inadmissible (251,499) cases; no closure.
- Epistemic class: proved algebraic identities (imported) + exact finite/arithmetic checks; conditional candidate only.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported WM/XREP-RM/TWO/HIGH-P sources cited above.
- Evidence: this note; `python3 -I docs/research/verify_506_two_weighted_multirun_meter.py` (PASS) and `--mutate` (exit 1).
- Failed approaches: no closure attempted; lcm/balanced-invariant/layout/G_S-certification obstructions recorded.
- Recommended next packet: a `G_S`-computable certification of `D_v!=0` and `Nbad/Vsp` (or an impossibility witness) for winding-invariant weights on `R_TWO`, including explicit handling/admissibility test for high-period lcm.
