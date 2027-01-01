# TWO high-period/multi-run boundary case: lcm-admissible WM-certified witness, G_S-certification gap (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives only one concrete boundary case and its WM status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on optimal-noisy, with an explicit certified subclass or fail-closed obstruction. The case is built on the existing TWO/XREP-RM notes, not a repeat of them.

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-506.md](two-weighted-multirun-meter-506.md), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md) (candidate), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO` decomposition), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [two-multirun-highp4-506.md](two-multirun-highp4-506.md) (lcm-fail-closed contrast case), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=5600`, `k_S(h,L)=38`.
- `P250` is the first primitive length-250 word from `Random(77777)`.
- `P375` is the first primitive length-375 word from `Random(88888)`.
- `S = filler1[0:1400] + P250^inf[0:1100) + filler2[0:500] + P375^inf[0:1100) + filler3[0:1500]`, where `filler1,filler2,filler3` are `Random(12345/23456/34567)` words.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=5600`.
- `P250` has letter counts `(A,C,G,T)=(52,73,60,65)`; `P375` has `(106,101,81,87)`. Both run words use all four letters.
- Planted runs are exactly `[1400,2500)` for `P250` and `[3000,4100)` for `P375`, lengths 1100.
- `dmin(S,1000)=108` (witness shift 250, start 1299), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(5600,1000)=38` [numerical, verifier [B]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 250 and 375 are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[250,375]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`, `c506=None` (not requested). Dominance numbers: `Omega = 5315/6948`, `Dp=3474`, `Ptot=625`, and `Omega + Ptot/(2*Dp) <= 23`.

Thus the witness is a **two-run high-period boundary case**: J jumps `0 -> 2` across the low/high threshold boundary, with both classes in the high-period range.

## 4. WM status (lcm-admissible, concrete certified subclass instance)

### 4a. Not in R_TWO / certified subclass at high threshold

At the low threshold this witness has `J=0` (not R_TWO; outside the low-threshold run-class meter domain). At the high threshold it has `J=2` but `dom=True` (R4 holds) and `member=True` [numerical]. Therefore it is **not** an R_TWO residual witness; it is a concrete high-threshold certified subclass case (no new branch, no closure claim).

### 4b. LCM is admissible (contrast to highp4)

The two run periods are `p1=250`, `p2=375`, with `lcm(250,375)=750 <= 1000 = L`. Therefore the O-TWO-LCM fail-closed obstruction of [two-multirun-highp4-506.md](two-multirun-highp4-506.md) does **not** apply: a common-multiple window `L'=750` exists (Lemma WM(4) common-period premise is satisfiable for this pair).

### 4c. Explicit winding-invariant weight and WM(5) certificate (this witness)

Consider weight `v = (v_0,v_A,v_C,v_G,v_T) = (-3, 2, 17, -11, 1)`.
For `p1=250`, `n1=(52,73,60,65)` and `p2=375`, `n2=(106,101,81,87)`:
`A_{v,1} = -3*250 + 2*52 + 17*73 + (-11)*60 + 1*65 = 0`,
`A_{v,2} = -3*375 + 2*106 + 17*101 + (-11)*81 + 1*87 = 0`.
With `h=5600`, `f(S)=(1428,1462,1341,1369)`,
`D_v = -3*5600 + 2*1428 + 17*1462 + (-11)*1341 + 1*1369 = -2472 != 0` [exact arithmetic, verifier [C]].

The trivial invariant `(-1,1,1,1,1)` also has `A=0` but `D_v=0` (transparency: not every invariant weight is informative). The existence of `v` above rules out O-TWO-BAL for this concrete witness.

WM(1) winding identity is checked on 200 random decompositions for this `v` [verifier [C]].

For `L'=750` (a common multiple of both periods), geometric maximal-block containment gives `Nbad_geom = 4898` bad starts out of `5600` (702 good starts: 351 inside `[1400,2500)` and 351 inside `[3000,4100)`). The computed spatial variance is `Vsp(v,S,750) = 0.13311590712018256...` and `Vsig(v) = (|2|+|17|+|11|+|1|)^2 = 961`.
The WM(5) margin inequality holds:
`L' * Vsp(v,S,L') = 99.83693034013692 <= 5,872,463,424 = D_v^2 * Vsig(v)`.
The looser geometric upper bound `L'*(D_v^2/h^2 + 4*Vsig*Nbad_geom/h) = 2,521,741.5... <= D_v^2*Vsig(v)` also holds [numerical, verifier [C]].

**Conclusion (this witness only).** On this concrete high-period multi-run witness the WM algebraic route is not blocked by O-TWO-LCM and not blocked by O-TWO-BAL; the explicit `v,L'=750` satisfies the WM(1),(4),(5) hypotheses/margin on the stated geometric certificate. This is a concrete certified-subclass instance for the WM meter, not a general theorem.

### 4d. Remaining fail-closed gap (not closed)

This does **not** give a `G_S`-computable or read-data-computable certificate: choosing `v,L'` and certifying `D_v!=0`, `Nbad/Vsp` from `G_S` alone remains open (O-WMC-LAYOUT / certification gap in [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md)). It also does not decide Common/singleton-fibre membership beyond the reported rr_analysis/dmin facts, does not close R_TWO/XREP-RM, and does not extend to other witnesses.

## 5. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold).
- No C_506/singleton-fibre certification beyond the reported dmin and rr_analysis facts.
- No `G_S`-computable certification of `D_v!=0` or `Nbad/Vsp`; no algorithm for choosing `v,L'`.
- No treatment of other noise rates, `h==L`, or non-admissible-L' methods.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp12.py](verify_506_two_multirun_highp12.py) (standard library, `python3 -I`).
Checks: [A] deterministic construction/parameters/primitivity/dmin/no absent letter, [B] low-threshold J=0 / high-threshold J=2 rr_analysis clauses and dominance numbers, [C] lcm admissibility, explicit winding-invariant `v` with `A_{v,1}=A_{v,2}=0` and `D_v!=0`, trivial invariant `D_v==0` transparency, WM(1) random-decomposition identity, `Nbad_geom`/`Vsp`/WM(5) and geometric upper bound for `L'=750`, [D] local link targets.
`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: one concrete TWO weighted multi-run/high-period boundary case not yet on optimal-noisy, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000,h=5600`, `p1=250`, `p2=375`, `dmin=108`) with J=0 at low threshold and J=2 at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). Unlike highp4, `lcm(250,375)=750<=L` is admissible; explicit winding-invariant `v=(-3,2,17,-11,1)` has `A_{v,1}=A_{v,2}=0`, `D_v=-2472!=0`, and WM(5) passes for `L'=750` (`Nbad_geom=4898`, `Vsp=0.1331159...`, `L'*Vsp <= D_v^2*Vsig`), giving a concrete WM-certified subclass instance on this witness. The G_S-computable certification / layout-independence gap (O-WMC-LAYOUT) remains fail-closed.
- Epistemic class: [proved] WM(1) identity algebra / lcm arithmetic; [numerical] witness construction, dmin, rr_analysis clause values, explicit v/D_v, Vsp/Nbad_geom, WM(5) inequalities. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp12.py` (OK); `--mutate` exits 1.
- Failed approaches: no closure attempted; G_S-computable certification / layout-independence remains fail-closed (O-WMC-LAYOUT) even though this witness is lcm-admissible and WM(5)-certified for an explicit weight.
- Recommended next packet: a `G_S`-computable test/certificate for choosing an admissible winding-invariant weight and bounding `Nbad/Vsp` from graph/layout data on an lcm-admissible TWO high-period case (or an explicit impossibility/obstruction witness for that computation).
