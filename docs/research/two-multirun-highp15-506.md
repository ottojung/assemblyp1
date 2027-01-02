# TWO high-period/multi-run boundary case: tight-lcm admissible WM(5) certified witness, period pair (330,495) (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives only one concrete boundary case and its WM obstruction/certification status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction. The case is built on the existing TWO/XREP-RM notes, not a repeat of them.

The remaining gap addressed here is a **tight-lcm admissible** boundary: a high-period two-run period pair whose common multiple is admissible but only barely (`lcm = L-10`), so the WM(4) common-period window exists with minimal slack and the geometric good-window count is correspondingly small. This is distinct from the certified admissible-lcm cases in highp11-highp14 (whose lcms 750/756/780 have larger slack).

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-506.md](two-weighted-multirun-meter-506.md), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md) (candidate), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO` decomposition), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [two-multirun-highp2-506.md](two-multirun-highp2-506.md) (O-TWO-BAL), [two-multirun-highp3-506.md](two-multirun-highp3-506.md) / [two-multirun-highp4-506.md](two-multirun-highp4-506.md) (lcm fail-closed), [two-multirun-highp9-506.md](two-multirun-highp9-506.md) (admissible-lcm / Nbad-Vsp obstruction, proxy check), [two-multirun-highp11-506.md](two-multirun-highp11-506.md) / [two-multirun-highp12-506.md](two-multirun-highp12-506.md) / [two-multirun-highp13-506.md](two-multirun-highp13-506.md) / [two-multirun-highp14-506.md](two-multirun-highp14-506.md) (admissible-lcm certified subclass witnesses), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=5500`, `k_S(h,L)=38`.
- `P330` is the first primitive length-330 word from `Random(50642)`.
- `P495` is the first primitive length-495 word from `Random(99991)`.
- `S = filler1[0:1300] + P330^inf[0:1100) + filler2[0:500] + P495^inf[0:1100) + filler3[0:1500]`, where `filler1,filler2,filler3` are `Random(12345/23456/34567)` words.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=5500`.
- `P330` has letter counts `(A,C,G,T)=(95,90,73,72)`; `P495` has `(113,122,139,121)`. Both run words use all four letters.
- Planted runs are exactly `[1300,2400)` for `P330` and `[2900,4000)` for `P495`, lengths 1100.
- `dmin(S,1000)=167` (witness shift 330, start 1094), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(5500,1000)=38` [numerical, verifier [B]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 330 and 495 are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[330,495]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`, `c506=None` (not requested). Dominance numbers: `Omega = 5315/6746`, `Dp=3373`, `Ptot=825`, and `Omega + Ptot/(2*Dp) <= 23`.

Thus the witness is a **two-run high-period boundary case** with a tight-lcm admissible period pair: J jumps `0 -> 2` across the low/high threshold boundary, with both classes in the high-period range.

## 4. WM status (tight-lcm admissible, explicit certified subclass instance)

### 4a. Not in R_TWO / not a closure

`R_TWO(L)` ([xreprm-remaining-506.md](xreprm-remaining-506.md)) requires `Common, J>=1, not (R4), not (L*)`. At the low threshold this witness has `J=0` (not R_TWO; outside the low-threshold run-class meter domain). At the high threshold it has `J=2` but `dom=True` (R4 holds) and `member=True` [numerical]. Therefore it is **not** an R_TWO residual witness and this is not an XREP-RM branch closure.

### 4b. LCM is admissible but tight (contrast to highp4/highp8/highp10)

The two run periods are `p1=330`, `p2=495`, with `lcm(330,495)=990 <= 1000 = L`. The slack is only `L-lcm = 10` (and no smaller common multiple exists below 990). Therefore the O-TWO-LCM fail-closed obstruction of [two-meter-506.md](two-meter-506.md) / [two-multirun-highp4-506.md](two-multirun-highp4-506.md) does **not** apply: a common-multiple window `L'=990` exists, but it is a tight admissible boundary (the next common multiple would be 1980 > L).

### 4c. Not O-TWO-BAL (nonzero winding-invariant D_v exists)

Let `M` be the 2x5 class-coefficient matrix with rows `(p_j, n_{j,A}, n_{j,C}, n_{j,G}, n_{j,T})` and let `(h,f)=(h,f_A,f_C,f_G,f_T)=(5500,1432,1394,1370,1304)`. The row-space certificate gives `(h,f) notin row(M)` [exact, verifier [C]] (the rational combination matching the first two coordinates fails at the C coordinate). Therefore O-TWO-BAL ([two-meter-506.md](two-meter-506.md), [two-multirun-highp2-506.md](two-multirun-highp2-506.md)) does **not** apply.

An explicit integer nullspace basis for the winding-invariant constraints `A_{v,1}=A_{v,2}=0` is
`v^(1)=(-284,-858,1947,0,0)`, `v^(2)=(-28,55,0,55,0)`, `v^(3)=(-3359,4290,0,0,9735)`,
and all three have `D_v != 0` on this witness [exact, verifier [C]].

Named explicit weight:
`v = v^(2) = (-28, 55, 0, 55, 0)`,
with `A_{v,1}=A_{v,2}=0` and `D_v = 110 != 0`, `Vsig(v)=(|55|+|0|+|55|+|0|)^2=12100` [exact arithmetic, verifier [C]]. The WM(1) winding identity is checked on 200 random integer decompositions.

### 4d. WM(5) margin passes (explicit certified subclass on this tight-lcm witness)

Choose `L'=lcm(p1,p2)=990` (the unique admissible common multiple of both run periods in `{1,...,L}`; the tight-lcm boundary). The direct spatial-variance computation over all cyclic starts of `S` gives
`Vsp(v,S,990) = 46157 / 185625` (exact rational) and
`L' * Vsp(v,S,L') = 92314 / 375 <= 146,410,000 = D_v^2 * Vsig(v)` [exact, verifier [D]].

A conservative geometric Nbad bound using only the two planted length-1100 blocks also passes. Because `L'=990` is tight, each block contributes only `1100-990+1 = 111` good starts (much fewer than in highp11-highp14): `Nbad_geom <= 5500 - 2*111 = 5278`, and
`L' * (D_v^2/h^2 + 4*Vsig*Nbad_geom/h) = 11,495,484,099 / 250 <= D_v^2 * Vsig(v)` [exact, verifier [D]].

All three integer nullspace-basis weights pass WM(5) on this witness (exact rational check, verifier [D]).

**Certified subclass (this concrete witness only).** On this explicit tight-lcm witness, the WM candidate has an admissible `(v,L')` satisfying the Lemma WM hypotheses checked here: `A_{v,j}=0` for both classes, `D_v != 0`, `L'` is the (unique) common multiple of the run periods in `{1,...,L}`, and the WM(5) margin holds (by direct Vsp and by the conservative geometric bound). This is a concrete certified-subclass witness for the WM meter route on a tight-lcm admissible period pair.

**Fail-closed remains (general).** This does **not** give a `G_S`-computable certification, does **not** certify the R_TWO family, does **not** select `v`/`L'` from graph/read data, and does **not** prove that every admissible-lcm (or tight-lcm) TWO/high-period case is WM-certified. The general certification/layout-independence problem remains fail-closed/open (O-WMC-LAYOUT).

## 5. What this does not show

- No closure of TWO, no closure of the high-period class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`.
- No claim that this witness is in `R_TWO` (it is not, at the checked high threshold: dom holds).
- No C_506/singleton-fibre certification beyond the reported dmin and rr_analysis facts (c506 not requested in rr_analysis here).
- No `G_S`-computable selection/certification of `v,L'`, no Nbad/Vsp certification from graph data alone.
- No claim that every admissible-lcm or tight-lcm high-period multi-run case passes WM(5).
- No treatment of other noise rates, `h==L`, or non-admissible-L' methods.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp15.py](verify_506_two_multirun_highp15.py) (standard library, `python3 -I`).
Checks: [A] deterministic construction/parameters/primitivity/dmin/no absent letter, [B] low-threshold J=0 / high-threshold J=2 rr_analysis clauses and dominance numbers, [C] admissible tight lcm (slack 10, no smaller common multiple), row-space non-membership (`(h,f) notin row(M)`), explicit winding-invariant basis weights with `D_v!=0`, WM(1) identity, [D] WM(5) direct Vsp pass and conservative geometric Nbad bound pass for named weight and all three basis weights, [E] local link targets.
`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: one concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000,h=5500`, `p1=330`, `p2=495`, `lcm=990`, tight slack `L-lcm=10`, `dmin=167`) with J=0 at low threshold and J=2 at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). Unlike highp4/highp8/highp10, `lcm(330,495)=990<=L` is admissible (tight boundary, unique common multiple in `{1,..,L}`) and `(h,f) notin row(M)` (not O-TWO-BAL); explicit integer nullspace-basis winding-invariant weights all have `D_v!=0` and WM(5) passes for the named weight `v=(-28,55,0,55,0)` (direct Vsp and conservative Nbad bound, with only 111 good starts per planted block) and for all three basis weights. This is a concrete WM certified-subclass witness on this tight-lcm admissible period pair; `G_S`-computable/general certification remains fail-closed (O-WMC-LAYOUT).
- Epistemic class: [proved] WM(1) identity algebra / lcm arithmetic / row-space criterion; [numerical/exact rational] witness construction, dmin, rr_analysis clause values, explicit v/D_v/Vsp/WM(5) inequalities. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp15.py` (OK); `--mutate` exits 1.
- Failed approaches: no closure attempted; the WM route is not blocked by O-TWO-LCM or O-TWO-BAL on this case but only a witness-level WM(5) certificate is given (general/G_S-computable certification fail-closed).
- Recommended next packet: a high-period multi-run admissible-lcm case where `(h,f) notin row(M)` but WM(5) fails for the available winding-invariant weights (a genuine direct-Vsp/Nbad fail-closed boundary, checked with the rigorous Vsp computation), or a `G_S`-computable test for the WM(5) margin on this subclass.
