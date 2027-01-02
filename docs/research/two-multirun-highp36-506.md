# TWO high-period/multi-run boundary case: admissible-lcm O-TWO-BAL fail-closed obstruction, period pair (290,435) (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives one concrete boundary case and its WM obstruction/certification status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction. The case is built on the existing TWO/XREP-RM notes, not a repeat of them.

The remaining gap addressed here is the intersection **high-period + admissible lcm + balanced invariant**: a high-period two-run witness with `lcm(p1,p2) <= L` (so O-TWO-LCM is not triggered) where nevertheless every winding-invariant weight has `D_v = 0` (O-TWO-BAL). Prior notes isolate the pieces separately: [two-multirun-highp2-506.md](two-multirun-highp2-506.md) has an admissible lcm but periods `(3,1)` (not high-period at `L=1000`); [two-multirun-highp6-506.md](two-multirun-highp6-506.md) is high-period and balanced but has `lcm(17,23)=391 > L=60`; the admissible-lcm high-period witnesses in [two-multirun-highp12-506.md](two-multirun-highp12-506.md)-[two-multirun-highp31-506.md](two-multirun-highp31-506.md) have nonzero `D_v`; [two-multirun-highp34-506.md](two-multirun-highp34-506.md) is high-period but O-TWO-LCM.

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-506.md](two-weighted-multirun-meter-506.md), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO`), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=5510`, `k_S(5510,1000)=38`.

- `P290` is the first primitive length-290 word from `Random(50630)`.
- `P435` is the first primitive length-435 word from `Random(100000)`.
- `run1 = P290^inf[0,1100)` and `run2 = P435^inf[0,1100)`.
- Let `target = (A,C,G,T) = (1378,1301,1337,1494) = 1*n(P290) + 12*n(P435)`. The filler multiset is
  `target - counts(run1) - counts(run2) = (839,754,779,938)` (3310 letters).
- Let `F` be a permutation of that multiset using `Random(12345)` (letters listed in `A,C,G,T` order, then shuffled), and split `F = F1 + F2 + F3` with lengths `1400, 500, 1410`.
- `S = F1 + run1 + F2 + run2 + F3`.

Checked properties [numerical/exact, verifier [A]]:
- `S` is primitive, `|S|=5510`.
- `P290` has letter counts `(A,C,G,T)=(70,77,77,66)`; `P435` has `(109,102,105,119)`. Both run words use all four letters; their union is the full alphabet.
- Planted runs are exactly `[1400,2500)` for `P290` and `[3000,4100)` for `P435`, lengths 1100.
- Total genome counts are `f(S)=(A,C,G,T)=(1378,1301,1337,1494)`, so `h=5510` and
  `(h,f(S)) = 1*(290,70,77,77,66) + 12*(435,109,102,105,119)` [exact].
- `dmin(S,1000)=130` (witness shift 290, start 1275), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(5510,1000)=38` [numerical/exact, verifier [B]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 290 and 435 are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[290,435]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`. Dominance numbers: `Omega = 5315/6764`, `Dp=3382`, `Ptot=725`, and `Omega + Ptot/(2*Dp) = 1510/1691 <= 23`.

Thus the witness is a **two-run high-period boundary case** with an admissible common multiple: `J` jumps `0 -> 2` across the low/high threshold boundary.

## 4. WM status: admissible lcm but O-TWO-BAL fail-closed

### 4a. Not in R_TWO / not a closure

`R_TWO(L)` ([xreprm-remaining-506.md](xreprm-remaining-506.md)) requires `Common, J>=1, not (R4), not (L*)`. At the low threshold this witness has `J=0` (outside the low-threshold run-class meter domain). At the high threshold it has `J=2` but `dom=True` (R4 holds) and `member=True` [numerical]. Therefore it is **not** an R_TWO residual witness and this is not an XREP-RM branch closure.

### 4b. O-TWO-LCM is not triggered

The two run periods are `p1=290`, `p2=435`, with `gcd=145` and `lcm(290,435)=870 <= 1000 = L` [exact, verifier [C]]. A positive common-multiple window `L'=870` exists, so the O-TWO-LCM fail-closed obstruction of [two-meter-506.md](two-meter-506.md) / [two-multirun-highp34-506.md](two-multirun-highp34-506.md) does **not** apply here.

### 4c. O-TWO-BAL is triggered (the core result)

Let `M` be the 2x5 class-coefficient matrix with rows
`row1=(290,70,77,77,66)` (for `P290`) and
`row2=(435,109,102,105,119)` (for `P435`).
Then `rank(M)=2` and the exact integer row-space identity is

`(h,f_A,f_C,f_G,f_T) = 1*row1 + 12*row2`
`= (5510,1378,1301,1337,1494)` [exact, verifier [C]].

Consequently, for every integer weight `v=(v_0,v_A,v_C,v_G,v_T)` satisfying the winding-invariance equations `A_{v,j}=v_0 p_j + sum_b v_b n_{j,b}=0` for `j=1,2`, WM(1) gives

`D_v = v_0*h + sum_b v_b f_b = A_{v,1} + 12*A_{v,2} = 0`.

An explicit integer nullspace basis of `M` is
`v^(1)=(-1253,3915,1160,0,0)`,
`v^(2)=(-1043,3045,0,1160,0)`,
`v^(3)=(142,-725,0,0,145)`.
All three satisfy `A_{v,1}=A_{v,2}=0` and `D_v=0` [exact, verifier [C]]; they are independent and `rank(M)=2`, so the nullspace has dimension 3 and every invariant integer weight is a linear combination, with `D_v=0` throughout. The identity `D_v = A_{v,1} + 12*A_{v,2}` and random invariant combinations are also checked [verifier [C]].

**Fail-closed obstruction (WM).** For any invariant `v` on this witness, WM(2) gives

`E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0*h)/h = q0*sum_b v_b - (K-q0)*v_0`
with `q0=1/60` and `K-q0=14/15` [exact, verifier [D]]. This mean is independent of `h` and of the windings. Since `D_v=0` for every invariant weight, Lemma WM(5)'s nondegeneracy requirement `D_v != 0` fails everywhere in the winding-invariant class; the reciprocal estimator `h^ = D_v / (((Z_v^ - q0*sum_b v_b)/(K-q0)) + v_0)` is undefined/degenerate. Hence the weighted meter route is **fail-closed on this high-period, admissible-lcm witness by O-TWO-BAL**.

### 4d. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold: `dom=True`).
- No C_506/singleton-fibre certification beyond the reported `dmin` and `rr_analysis` facts (`c506` not requested in `rr_analysis` here).
- No claim that every high-period admissible-lcm case is O-TWO-BAL; this is one concrete witness.
- No proof that no non-WM statistic works on this or any other TWO case; O-TWO-BAL blocks only the weighted-meter route.
- No treatment of other noise rates, `h==L`, or non-admissible-`L'` methods.
- No Lean proof.

## 5. Verifier

[verify_506_two_multirun_highp36.py](verify_506_two_multirun_highp36.py) (standard library, `python3 -I`).

Checks: [A] deterministic construction/parameters/primitivity/letter counts/planted runs/dmin, [B] low-threshold `J=0, member=False` / high-threshold `J=2` and `member/gap/dom/r1/r2/r5/r6/gcd_nc` with exact dominance numbers, [C] admissible `lcm=870<=L`, exact row-space identity `(h,f)=1*row1+12*row2`, explicit nullspace basis with `A_{v,j}=0` and `D_v=0`, random invariant combinations, [D] WM(2) mean degeneracy and `D_v=0` reciprocal obstruction, [E] local link targets.

`--mutate` makes a check in every block fail and exits 1.

## 6. Ledger

- Question: one concrete TWO weighted multi-run/high-period gap not yet certified on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000, h=5510, p1=290, p2=435, lcm=870<=L, dmin=130`) with `J=0` at low threshold and `J=2` at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). Despite admissible lcm (O-TWO-LCM not triggered), `(h,f)=1*row1+12*row2` lies in the class row space, so every winding-invariant weight has `D_v=0` (O-TWO-BAL), the WM mean is independent of `h`/windings, and the WM reciprocal estimator is degenerate: concrete fail-closed obstruction on the intersection high-period + admissible lcm + O-TWO-BAL. No closure claim.
- Epistemic class: [proved] WM(1)/row-space/nullspace linear algebra and WM(2) mean degeneracy; [numerical/exact] deterministic witness construction, dmin, rr_analysis clause values, explicit basis vectors and row-space identity. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp36.py` (PASS); `python3 -I docs/research/verify_506_two_multirun_highp36.py --mutate` exits 1; `python3 scripts/check-research-docs.py` passes.
- Failed approaches: the WM weighted-meter route is fail-closed on this case by O-TWO-BAL even though O-TWO-LCM does not apply; no closure attempted.
- Recommended next packet: a `G_S`-computable test/selection that separates winding-invariant `D_v=0` (O-TWO-BAL) from `D_v!=0` and certifies the WM(5) margin from graph/layout data on high-period admissible-lcm cases, or a non-WM statistic for the balanced high-period case; keep below M2 closure.
- Branch: `506-s51-two-multirun-highp36-20270102` (based on `origin/optimal-noisy`). Commit: signed commit for this packet (see `git log`).
