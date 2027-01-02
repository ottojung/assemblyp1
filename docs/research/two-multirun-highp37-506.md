# TWO high-period/multi-run boundary case: admissible-lcm WM(5) certified witness, period pair (300,450) with degenerate (p,A) minor (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives only one concrete boundary case and its WM obstruction/certification status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction. The case is built on the existing TWO/XREP-RM notes, not a repeat of them.

The remaining gap addressed here is the admissible-lcm 2:3 high-period period pair `(300,450)` (`k=150`, `lcm=900 <= L`), which is not covered by the certified witnesses in highp11-highp33/highp36 (which cover `(250,375),(252,378),(260,390),(330,495),(256,384),(264,396),(266,399),(254,381),(258,387),(262,393),(268,402),(270,405),(272,408),(274,411),(276,414),(278,417),(280,420),(282,423),(284,426),(286,429),(288,432),(290,435)`). It also exhibits a small structural wrinkle absent from the cited 2:3 witnesses: the `(p,n_A)` minor is degenerate, so the row-space test and nullspace basis must use a different non-degenerate minor.

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-506.md](two-weighted-multirun-meter-506.md), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md) (candidate), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO` decomposition), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [two-multirun-highp31-506.md](two-multirun-highp31-506.md) / [two-multirun-highp33-506.md](two-multirun-highp33-506.md) (previous certified admissible-lcm 2:3 witnesses in this series), [two-multirun-highp36-506.md](two-multirun-highp36-506.md) (admissible-lcm but O-TWO-BAL boundary), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=5500`, `k_S(h,L)=38`.
- `P300` is the first primitive length-300 word from `Random(50630)`.
- `P450` is the first primitive length-450 word from `Random(100000)`.
- `S = filler1[0:1300] + P300^inf[0:1100) + filler2[0:500] + P450^inf[0:1100) + filler3[0:1500]`, where `filler1,filler2,filler3` are `Random(12345/23456/34567)` words.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=5500`.
- `P300` has letter counts `(A,C,G,T)=(74,79,78,69)`; `P450` has `(111,105,112,122)`. Both run words use all four letters.
- Planted runs are exactly `[1300,2400)` for `P300` and `[2900,4000)` for `P450`, lengths 1100.
- `dmin(S,1000)=150` (witness shift 300, start 1111), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(5500,1000)=38` [numerical, verifier [B]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 300 and 450 are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[300,450]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`. Dominance numbers: `Omega = 5315/6748`, `Dp=3374`, `Ptot=750`, and `Omega + Ptot/(2*Dp) <= 23`.

Thus the witness is a **two-run high-period boundary case** with an admissible 2:3 period pair: J jumps `0 -> 2` across the low/high threshold boundary, with both classes in the high-period range.

## 4. WM status (admissible-lcm, explicit certified subclass instance)

### 4a. Not in R_TWO / not a closure

`R_TWO(L)` ([xreprm-remaining-506.md](xreprm-remaining-506.md)) requires `Common, J>=1, not (R4), not (L*)`. At the low threshold this witness has `J=0` (not R_TWO; outside the low-threshold run-class meter domain). At the high threshold it has `J=2` but `dom=True` (R4 holds) and `member=True` [numerical]. Therefore it is **not** an R_TWO residual witness and this is not an XREP-RM branch closure.

### 4b. LCM is admissible (contrast to highp34 O-TWO-LCM obstruction)

The two run periods are `p1=300`, `p2=450`, with `lcm(300,450)=900 <= 1000 = L`. Therefore the O-TWO-LCM fail-closed obstruction of [two-meter-506.md](two-meter-506.md) / [two-multirun-highp34-506.md](two-multirun-highp34-506.md) does **not** apply: a common-multiple window `L'=900` exists.

### 4c. Not O-TWO-BAL (nonzero winding-invariant D_v exists), degenerate (p,A) minor

Let `M` be the 2x5 class-coefficient matrix with rows `(p_j, n_{j,A}, n_{j,C}, n_{j,G}, n_{j,T})` and let `(h,f)=(h,f_A,f_C,f_G,f_T)=(5500,1401,1371,1379,1349)`. The 2x2 minor on columns `(p,n_A)` is `0` (degenerate on this witness), so that minor cannot be used for the row-space test or for the nullspace pivot. The minor on columns `(p,n_C)` is `-4050 != 0`, and the rational combination matching the `(p,n_C)` coordinates fails at the `A`, `G` and `T` coordinates, so `(h,f) notin row(M)` [exact, verifier [C]]. Therefore O-TWO-BAL ([two-meter-506.md](two-meter-506.md), [two-multirun-highp36-506.md](two-multirun-highp36-506.md) contrast) does **not** apply.

Explicit independent integer nullspace vectors for the winding-invariant constraints `A_{v,1}=A_{v,2}=0` (built from the non-degenerate `(p,n_C)` pivot):
`v^(1)=(-37,150,0,0,0)`, `v^(2)=(-329,0,-750,2025,0)`, `v^(3)=(-2393,0,5550,0,4050)`,
and all three have `D_v != 0` on this witness [exact, verifier [C]].

Named explicit weight:
`v = v^(1) = (-37,150,0,0,0)`,
with `A_{v,1}=A_{v,2}=0` and `D_v = 6650 != 0`, `Vsig(v)=(|150|)^2 = 22500` [exact arithmetic, verifier [C]]. The WM(1) winding identity is checked on 200 random integer decompositions.

### 4d. WM(5) margin passes (explicit certified subclass on this witness)

Choose `L'=lcm(p1,p2)=900` (a positive common multiple of both run periods, `L'<=L`). The direct spatial-variance computation over all cyclic starts of `S` gives
`Vsp(v,S,900) = 226813 / 217800` (exact rational) and
`L' * Vsp(v,S,L') = 226813 / 242 <= 995006250000 = D_v^2 * Vsig(v)` [exact, verifier [D]].

A conservative geometric Nbad bound using only the two planted length-1100 blocks also passes. Each block contributes `1100-900+1 = 201` good starts: `Nbad_geom <= 5500 - 2*201 = 5098`, and
`L' * (D_v^2/h^2 + 4*Vsig*Nbad_geom/h) = 9084795201 / 121 <= 995006250000 = D_v^2 * Vsig(v)` [exact, verifier [D]].

All three independent integer nullspace vectors pass WM(5) on this witness (exact rational check, verifier [D]).

**Certified subclass (this concrete witness only).** On this explicit witness, the WM candidate has an admissible `(v,L')` satisfying the Lemma WM hypotheses checked here: `A_{v,j}=0` for both classes, `D_v != 0`, `L'` is a common multiple of the run periods, and the WM(5) margin holds (by direct Vsp and by the conservative geometric bound). This is a concrete certified-subclass witness for the WM meter route on this admissible-lcm period pair.

**Fail-closed remains (general).** This does **not** give a `G_S`-computable certification, does **not** certify the R_TWO family, does **not** select `v`/`L'` from graph/read data, and does **not** prove that every admissible-lcm (or 2:3 high-period) TWO case is WM-certified. The general certification/layout-independence problem remains fail-closed/open (O-WMC-LAYOUT).

## 5. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold: dom holds).
- No C_506/singleton-fibre certification beyond the reported dmin and rr_analysis facts (c506 not requested in rr_analysis here).
- No `G_S`-computable selection/certification of `v,L'`, no Nbad/Vsp certification from graph data alone.
- No claim that every admissible-lcm high-period multi-run case passes WM(5).
- No treatment of other noise rates, `h==L`, or non-admissible-L' methods.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp37.py](verify_506_two_multirun_highp37.py) (standard library, `python3 -I`).
Checks: [A] deterministic construction/parameters/primitivity/dmin/no absent letter, [B] low-threshold J=0 / high-threshold J=2 rr_analysis clauses and dominance numbers, [C] admissible lcm, degenerate `(p,A)` minor, non-degenerate `(p,C)` minor, row-space non-membership (`(h,f) notin row(M)`), explicit winding-invariant nullspace vectors with `D_v!=0`, WM(1) identity, [D] WM(5) direct Vsp pass and conservative geometric Nbad bound pass for named weight and all three nullspace vectors, [E] local link targets.
`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: one concrete TWO weighted multi-run/high-period gap not yet certified on `origin/optimal-noisy`, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000,h=5500`, `p1=300`, `p2=450`, `lcm=900`, `dmin=150`) with J=0 at low threshold and J=2 at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). Unlike highp34, `lcm(300,450)=900<=L` is admissible; unlike highp36, `(h,f) notin row(M)` (not O-TWO-BAL), although the `(p,n_A)` minor is degenerate and the row-space test/basis use the non-degenerate `(p,n_C)` minor. Explicit independent integer nullspace vectors all have `D_v!=0` and WM(5) passes for the named weight `v=(-37,150,0,0,0)` (direct Vsp and conservative Nbad bound) and for all three nullspace vectors. This is a concrete WM certified-subclass witness on this admissible-lcm period pair; `G_S`-computable/general certification remains fail-closed (O-WMC-LAYOUT).
- Epistemic class: [proved] WM(1) identity algebra / lcm arithmetic / row-space criterion; [numerical/exact rational] witness construction, dmin, rr_analysis clause values, explicit v/D_v/Vsp/WM(5) inequalities. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp37.py` (PASS); `--mutate` exits 1.
- Failed approaches: no closure attempted; this packet certifies one more admissible-lcm 2:3 high-period boundary witness. The stronger recommended gap (an admissible-lcm case with `(h,f) notin row(M)` but WM(5) failing for available winding-invariant weights, or a `G_S`-computable WM(5) test) remains open.
- Recommended next packet: a high-period multi-run admissible-lcm case where `(h,f) notin row(M)` but WM(5) fails for the available winding-invariant weights (a genuine direct-Vsp fail-closed boundary, checked with rigorous Vsp computation), or a `G_S`-computable test for the WM(5) margin on this subclass.
- Branch and commit: `506-s51-two-multirun-highp37-20270102`, commit `6f0e04f79e7ef1df7bc85f9c294ffaf53449a233` (this packet).
