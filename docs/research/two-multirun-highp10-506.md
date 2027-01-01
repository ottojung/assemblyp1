# TWO high-period/multi-run boundary case: J=2 witness, WM fail-closed (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives only one concrete boundary case and its WM obstruction/certification status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on optimal-noisy, with an explicit certified subclass or fail-closed obstruction. The case is built on the existing TWO/XREP-RM notes, not repeating them.

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md) (WMC/O-WMC-LAYOUT), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO` decomposition), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=10`: `p_R(10)=floor((10-1-floor(10/2))/2)=2`, `p_high(10)=floor((10-1)/2)=4`. High-period means period `p` with `p_R(L) < p <= p_high(L)` (a run class at the high threshold but not at the low threshold).

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=10`, `h=50`, `k_S(h,L)=12`.
- `P3` is the first primitive length-3 word from `Random(50642)` after the HIGH-P base draw (same source as [highp-witness-506.md](highp-witness-506.md)).
- `P4` is the first primitive length-4 word from `Random(99991)`.
- `S = filler1[0:10] + P3^inf[0:20) + filler2[0:10] + P4^inf[0:20) + filler3[0:10]`, where `filler1,filler2,filler3` are `Random(12345/23456/34567)` words.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=50`.
- `P3` uses letters `{A,C,G,T}` with counts `(A,C,G,T)=(1,1,1,0)`; `P4` uses `{A,C,G,T}` with counts `(1,1,1,1)`. No absent letter in `P4`; `P3` has absent `T`.
- Planted runs are exactly `[10,30)` for `P3` and `[40,50)` for `P4`, lengths 20.
- `dmin(S,10)=3` (witness shift 3, start 2), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(50,10)=12` [numerical, verifier [B]]:

- Low threshold `tau=p_R(10)=2`: `J=0`, `member=False`. Both periods 3 and 4 are above `p_R(L)`, so neither is a run class at the low threshold. This is a high-period boundary at low threshold (the run structure is invisible to the low-threshold XREP-R domain).
- High threshold `tau_+=p_high(10)=4`: `J=2`, class periods `[3,4]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=True`, `gcd_nc=1`, `c506=None` (not requested). Dominance numbers: `Omega = 1234/5678`, `Dp=55`, `Ptot=23`, and `Omega + Ptot/(2*Dp) <= 1.2`.

Thus the witness is a **two-run high-period boundary case**: J jumps `0 -> 2` across the low/high threshold boundary, with both classes in the high-period range.

## 4. TWO/WM status (explicit certified subclass + fail-closed obstruction)

### 4a. Not in R_TWO / certified subclass at high threshold

`R_TWO(L)` (xreprm-remaining) requires `Common, J>=1, not (R4), not (L*)`. At the low threshold this witness has `J=0` (not R_TWO; it is outside the low-threshold run-class meter domain). At the high threshold it has `J=2` but `dom=True` (R4 holds) and `member=True` in the rr_analysis/XREP-R+ sense [numerical]. Therefore it is **not** an R_TWO residual witness; it is a certified subclass for the existing high-threshold XREP-R+ branch on this concrete case (no new branch, no closure claim).

The "TWO-like" shape is only structural: J>=2, no absent letter in run words (both run words cover all four letters where applicable), multi-run. The dominance clause is satisfied here.

### 4b. WM meter is fail-closed by O-TWO-LCM

Consider the TWO weighted-meter route (Lemma WM / O-TWO-LCM, [two-meter-506.md](two-meter-506.md)) on the two high-period classes `p1=3`, `p2=4`.

Winding-invariant equations `A_{v,j}=v_0*p_j + sum_b v_b*n_{j,b}=0` (`j=1,2`) admit nonzero integer solutions with nonzero `D_v = v_0*h + sum_b v_b*f_b`. An explicit solution is
`v = (v_0,v_A,v_C,v_G,v_T) = (-1, 1, -1, 1, -1)`,
with `A_{v,1}=A_{v,2}=0` and `D_v = -50 != 0` [exact arithmetic, verifier [C]]. The WM(1) winding identity is checked on random decompositions for this `v`.

However Lemma WM(4) requires `L'` to be a positive common multiple of all run periods. Here
`lcm(3,4)=12 > 10 = L`, and there is no common multiple of 3 and 4 in `{1,...,L}` [exact, verifier [C]] (while each period individually has an admissible multiple: `3*3=9 <= L`, `4*2=8 <= L`).

**Fail-closed obstruction (this case).** The common-period cancellation premise of Lemma WM(4) cannot be satisfied for this high-period multi-run witness at admissible `L' <= L`; therefore the WM meter route is fail-closed on this case by O-TWO-LCM. This is an obstruction to applying Lemma WM(4) directly, not a proof that no other statistic works and not an M2 closure claim.

### 4c. A small structural boundary note

For a period-`p` run, an identical cyclic `L`-window shift by `p` occurs inside the run iff the run length is at least `L+p`; hence `dmin>0` forces run length <= `L+p-1` for any run that could create such a collision. In this construction `p2=4` gives the tightest relevant high-period cap `L+p2-1=13` for that run, and the planted length is 20 with observed `dmin=3`. This is only a construction-shape observation, not a general C_506 theorem.

## 5. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold).
- No C_506/singleton-fibre certification beyond the reported dmin and rr_analysis facts (c506 not requested in rr_analysis here).
- No proof that no other statistic handles this case; O-TWO-LCM blocks only the WM common-multiple route.
- No treatment of other noise rates, `h==L`, or non-admissible-L' methods.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp10.py](verify_506_two_multirun_highp10.py) (standard library, `python3 -I` compatible).
Checks: [A] deterministic construction/parameters/primitivity/dmin/no absent letter, [B] low-threshold J=0 / high-threshold J=2 rr_analysis clauses and dominance numbers, [C] WM winding-invariant identity for explicit `v` with `D_v!=0` and O-TWO-LCM fail-closed (`lcm> L`, no common multiple <=L), [D] local link targets.
`--mutate` makes one block fail and exits 1.

## 7. Ledger