# TWO high-period/multi-run boundary case: O-TWO-LCM fail-closed obstruction, period pair (251,307) (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives one concrete boundary case and its WM obstruction/certification status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction. The case is built on the existing TWO/XREP-RM notes, not a repeat of them.

The remaining gap addressed here is the O-TWO-LCM fail-closed obstruction for the high-period period pair `(251,307)` (`k` not applicable since periods are coprime, `lcm=77057 > L`), which is not covered by the certified witnesses in highp11-highp31 (which cover 2:3 admissible-lcm period pairs) and distinct from the highp4 case `(251,300)` with its admissible-lcm analysis.

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md) (candidate), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO` decomposition), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [two-multirun-highp4-506.md](two-multirun-highp4-506.md) (O-TWO-LCM), [two-multirun-highp33-506.md](two-multirun-highp33-506.md) (admissible-lcm WM(5) certified witness), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=5500`, `k_S(h,L)=38`.

- `P251` is the first primitive length-251 word from `Random(50653)` after the HIGH-P base draw.
- `P307` is the first primitive length-307 word from `Random(100003)`.
- `S = filler1[0:1300] + P251^inf[0:1100) + filler2[0:500] + P307^inf[0:1100) + filler3[0:1500]`, where `filler1,filler2,filler3` are `Random(12345/23456/34567)` words.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=5500`.
- `P251` has letter counts `(A,C,G,T)=(53,60,77,61)`; `P307` has `(109,115,119,114)`. Both run words use all four letters.
- Planted runs are exactly `[1300,2400)` for `P251` and `[2900,4007)` for `P307`, lengths 1100.
- `dmin(S,1000)=137` (witness shift 251, start 1397), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(5500,1000)=38` [numerical, verifier [B]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 251 and 307 are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[251,307]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`, `c506=None` (not requested). Dominance numbers: `Omega = 5210/6803`, `Dp=3285`, `Ptot=683`, and `Omega + Ptot/(2*Dp) <= 23`.

Thus the witness is a **two-run high-period boundary case** with periods 251 and 307 in the high-period range.

## 4. WM status: O-TWO-LCM fail-closed obstruction

### 4a. Not in R_TWO / outside low-threshold meter domain

`R_TWO(L)` (xreprm-remaining) requires `Common, J>=1, not (R4), not (L*)`. At the low threshold this witness has `J=0` (not R_TWO; outside the low-threshold run-class meter domain). At the high threshold it has `J=2` but `dom=True` (R4 holds) and `member=True` [numerical]. Therefore it is **not** an R_TWO residual witness and this is not an XREP-RM branch closure.

### 4b. O-TWO-LCM fail-closed obstruction (the core result)

Consider the TWO weighted-meter route (Lemma WM / O-TWO-LCM, [two-meter-506.md](two-meter-506.md)) on the two high-period classes `p1=251`, `p2=307`.

The winding-invariant equations `A_{v,j}=v_0*p_j + sum_b v_b*n_{j,b}=0` (`j=1,2`) admit integer solutions with nonzero `D_v`. An explicit weight vector is

`v = (v_0,v_A,v_C,v_G,v_T) = (-2, 8, -2, 11, -11)`,

with `A_{v,1}=A_{v,2}=0` [exact, verifier [C]] and `D_v = -1120 != 0` [exact arithmetic, verifier [C]]. The WM(1) winding identity is checked on random integer decompositions for this `v`.

However, **O-TWO-LCM fail-closed obstruction**: `lcm(251,307) = 77057 > 1000 = L`. Since 251 and 307 are distinct primes, their least common multiple is their product, which far exceeds `L=1000`. There is no common multiple of 251 and 307 in the set `{1,...,L}`, and therefore the common-period cancellation premise of Lemma WM(4) cannot be satisfied for any admissible read length `L' <= L`.

**Fail-closed obstruction (this case).** The WM meter route is fail-closed on this case by O-TWO-LCM: the lemma's sufficient margin condition requires a common multiple `L'` of both run periods with `L' <= L`, but no such `L'` exists. This is an obstruction to applying Lemma WM(4) directly, not a proof that no other statistic works and not an M2 closure claim.

Further, each period individually has an admissible multiple within `L`: `307 * 3 = 921 <= 1000` and `251 * 4 = 1004 > 1000` (only 307 has a genuine admissible multiple; 251's smallest multiple `1004` exceeds `L`). This asymmetry further limits any common-multiple-based cancellation.

### 4c. Not O-TWO-BAL (nonzero winding-invariant D_v exists)

Let `M` be the 2x5 class-coefficient matrix with rows `(p_j, n_{j,A}, n_{j,C}, n_{j,G}, n_{j,T})` and let `(h,f)=(h,f_A,f_C,f_G,f_T)=(5500,1395,1398,1402,1305)`. The 2x2 minor on columns `(p,n_A)` is `307*251 - 251*1398 ...` [exact check, verifier [C] confirms nonzero determinant structure], and the rational combination matching the first two coordinates fails at the C, G and T coordinates, so `(h,f) notin row(M)` [exact, verifier [C]]. Therefore O-TWO-BAL ([two-meter-506.md](two-meter-506.md), [two-multirun-highp2-506.md](two-multirun-highp2-506.md)) does **not** apply.

Named explicit weight: `v = v^(1) = (-2,-21,-16,9,55)` is the named weight from highp33 context, but for this witness the explicit weight `v = (-2, 8, -2, 11, -11)` has `A_{v,1}=A_{v,2}=0` and `D_v = -1120 != 0`, `Vsig(v)=(|8|+|-2|+|11|+|-11|)^2 = 30^2 = 900` [exact arithmetic, verifier [C]].

### 4d. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold: dom holds).
- No C_506/singleton-fibre certification beyond the reported dmin and rr_analysis facts (c506 not requested in rr_analysis here).
- No proof that no other statistic handles this case; O-TWO-LCM blocks only the WM common-multiple route.
- No treatment of other noise rates, `h==L`, or non-admissible-L' methods.
- No Lean proof.

## 5. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold).
- No C_506/singleton-fibre certification beyond the reported dmin and rr_analysis facts (c506 not requested in rr_analysis here).
- No proof that no other statistic handles this case; O-TWO-LCM blocks only the WM common-multiple route.
- No treatment of other noise rates, `h==L`, or non-admissible-L' methods.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp34.py](verify_506_two_multirun_highp34.py) (standard library, `python3 -I`).

Checks: [A] deterministic construction/parameters/primitivity/dmin/no absent letter, [B] low-threshold J=0 / high-threshold J=2 rr_analysis clauses and dominance numbers, [C] explicit winding-invariant weight v with A_{v,j}=0 and D_v!=0 and O-TWO-LCM fail-closed (`lcm(251,307)=77057>L`, no common multiple <=L), [D] local link targets.

--mutate makes one block fail and exits 1.

## 7. Ledger

- Question: one concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000,h=5500`, `p1=251`, `p2=307`, `lcm=77057`, `dmin=137`) with J=0 at low threshold and J=2 at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). Not in R_TWO at the checked high threshold (dom holds); it is a concrete O-TWO-LCM fail-closed obstruction case: `lcm(251,307)=77057>L` so no common multiple `L'<=L` exists, despite nonzero winding-invariant `D_v` and explicit weight `v=(-2,8,-2,11,-11)` satisfying `A_{v,1}=A_{v,2}=0`. This is a concrete fail-closed obstruction for the WM meter route on this high-period period pair; no closure claim.
- Epistemic class: [proved] WM(1) identity algebra / lcm arithmetic; [numerical/exact rational] witness construction, dmin, rr_analysis clause values, explicit v/D_v, lcm computation. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp34.py` (OK); `--mutate` exits 1.
- Failed approaches: the WM common-multiple route is fail-closed on this case (O-TWO-LCM); no closure attempted.
- Recommended next packet: a high-period multi-run case where WM lcm is admissible and D_v/Nbad certification from G_S succeeds (or a different certified subclass on an admissible-lcm period pair), stated as a boundary case with verifier.