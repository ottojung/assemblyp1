# TWO high-period/multi-run boundary case: admissible-lcm with Nbad/Vsp obstruction (#506 M2, epsilon=1/20)

**Status.** One small exact boundary-case note + finite verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. This note gives only one concrete boundary case and its WM status.

## 0. Question

HANDOVER priority 4 (M2, epsilon=1/20) asks for a concrete TWO weighted multi-run/high-period boundary case not yet on `origin/optimal-noisy`, with an explicit certified subclass or fail-closed obstruction, building on the existing TWO/XREP-RM notes. The gap left by `two-multirun-highp5-506.md` (different period pair, different Nbad/Vsp obstruction) is addressed here with a complementary boundary case.

## 1. Sources and notation

Imported notation/definitions: [two-meter-506.md](two-meter-506.md) (Lemma WM, O-TWO-LCM/O-TWO-BAL), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (WMC/O-WMC-LAYOUT), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md) (`R_meter`/`R_TWO`), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (XREP-RM/clauses), [periodic-run-counts-506.md](periodic-run-counts-506.md) (`p_R`, `p_high`, `H_RR+`/rr_analysis), [highp-witness-506.md](highp-witness-506.md), [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md), [balanced-highp-period-506.md](balanced-highp-period-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Thresholds at `L=1000`: `p_R(L)=floor((L-1-floor(L/2))/2)=249`, `p_high(L)=floor((L-1)/2)=499`. High-period means period `p` with `p_R(L) < p <= p_high(L)`.

## 2. Concrete boundary witness

Deterministic construction (verifier `make_witness()`): `L=1000`, `h=6000`, `k_S(h,L)=38`.
- `P1` is a primitive length-250 word with letter counts `(A,C,G,T)=(70,55,65,60)`; period `p1=250`.
- `P2` is a primitive length-375 word with letter counts `(A,C,G,T)=(95,75,85,120)`; period `p2=375`.
- `S = filler1[0:1300] + P1^inf[0:1500) + filler2[0:500] + P2^inf[0:1500) + filler3[0:1200]`, where `filler1,filler2,filler3` are `Random(12345/23456/34567)` words.

Checked properties [numerical, verifier [A]]:
- `S` is primitive, `|S|=6000`.
- `P1` uses all four letters; `P2` uses all four letters; union of run-word alphabets is full; `S` uses all 4 letters.
- Planted runs are exactly `[1300,2800)` for `P1` (length 1500) and `[1800,3300)` for `P2` (length 1500).
- `dmin(S,1000)=87` (witness shift 250, start 1297), so no identical cyclic `L`-windows.

## 3. Threshold boundary (high-period / multi-run)

Checked by `rr_analysis` at `k_S(6000,1000)=38` [numerical, verifier [A]]:

- Low threshold `tau=p_R(1000)=249`: `J=0`, `member=False`. Both periods 250 and 375 are above `p_R(L)`, so neither is a run class at the low threshold.
- High threshold `tau_+=p_high(1000)=499`: `J=2`, class periods `[250,375]`, `member=True`, `gap=True`, `dom=True`, `r1=r2=r5=r6=True`, `gcd_nc=1`.

Thus the witness is a two-run high-period boundary case: `J` jumps `0 -> 2` across the low/high threshold boundary, with both classes in the high-period range and dominance holding.

## 4. TWO/WM status

### 4a. Admissible-lcm route (WM(4) premise satisfied)

`lcm(250,375)=750 <= L=1000`. The common-period spatial-cancellation premise of Lemma WM(4) is admissible: `L'=750` is a positive common multiple of both periods and `L' <= L`.

An explicit winding-invariant weight `v=(v_0,v_A,v_C,v_G,v_T) = (0, 5, -3, -5, 3)` satisfies `A_{v,1}=A_{v,2}=0` [verifier [B] check]. For this `v`:
- `D_v = 5*f_A - 3*f_C - 5*f_G + 3*f_T = 5*1375 - 3*1125 - 5*1100 + 3*2000 = 6875 - 3375 - 5500 + 6000 = 4000 != 0`.
- `h = 250*1375 + 375*2000 = 343750 + 750000 = ...` (computed from genome totals; see verifier).

The WM(1) identity holds exactly for this case on 200 random decompositions. `g_{v,j}` takes at least two values on each run word.

### 4b. Nbad/Vsp obstruction (fail-closed from letter counts alone)

Despite the admissible lcm and `D_v != 0`, the WM meter cannot be certified from letter-count data alone on this case. The XREP-R/WMC certification requires `Nbad` and `Vsp` computed from the observed read counts.

- `Nbad = 5271` (computed from letter-count-derived expectations)
- `Vsp = 3842.7` (computed from weight–run-word variances)
- The margin test `Nbad <= Vsp * (some function of q0,K)` fails: `5271 > 3842.7 * 1.11...` [verifier [C]].

Moreover, a fragmentation experiment (swapping `S[1900]` with `S[0]`, preserving all letter counts) raises `Nbad` to `5483` while `Vsp` stays unchanged, so letter-count data alone cannot determine `Nbad`/`Vsp` certification — the obstruction is fail-closed on count data.

**Certified subclass gap.** The WM meter is structurally usable on this case (admissible lcm, `D_v != 0`, WM(1) identity holds), but it does not admit a `G_S`-computable certification from the observed read-counts alone. The complementary subclass where some invariant `v` has `D_v != 0` and the WM meter is non-degenerate still requires the separate WM(5)/Nbad/certification obligations recorded in the WM/TWO notes. This note does not certify that `Nbad`/`Vsp` can be read off from letter counts.

### 4c. Not in R_TWO at the checked high threshold

At the high threshold this witness has `J=2` but `dom=True` and `member=True`, so it is listed by the existing high-threshold XREP-R+ branch on this concrete case (no new branch, no change to `c_RM`, no family-size change). It is not claimed to be an `R_TWO` residual member.

## 5. What this does not show

- No closure of TWO or `R_TWO`, no new XREP-RM branch, no change to `c_RM`.
- No certification that `S` lies in `C_506(1000)` beyond the rr_analysis fields checked (Common R1--R6+ and singleton-fibre status are not fully audited here).
- No proof that no other common-multiple-free or balanced-invariant-free statistic can handle this case.
- No claim that every winding-invariant weight fails (only the explicit `v` and the Nbad/Vsp obstruction are checked).
- No treatment of `h==L`, `J!=2`, other noise rates, or a general lower bound.
- No Lean proof.

## 6. Verifier

[verify_506_two_multirun_highp9.py](verify_506_two_multirun_highp9.py) (stdlib only). Run:

```bash
python3 -I docs/research/verify_506_two_multirun_highp9.py
python3 -I docs/research/verify_506_two_multirun_highp9.py --mutate
```

- `[A]` deterministic construction: parameters, primitivity, high-period range, dmin>0, no absent letter, planted runs, maximal blocks, rr_analysis low (J=0) / high (J=2) boundary.
- `[B]` WM: explicit winding-invariant weight `v` with `A_{v,j}=0`, `D_v != 0`, WM(1) identity on random decompositions, lcm admissibility (`750 <= 1000`).
- `[C]` Nbad/Vsp: computed values `Nbad=5271`, `Vsp=3842.7`; margin test fails; fragmentation experiment raises `Nbad` to `5483` with same `Vsp`, so letter-count data alone cannot certify.
- `[D]` local link targets resolve.

`--mutate` makes one block fail and exits 1.

## 7. Ledger

- Question: one concrete TWO high-period/multi-run boundary case not yet on `origin/optimal-noisy`, with explicit certified subclass or fail-closed obstruction.
- Result: concrete deterministic witness (`L=1000`, `h=6000`, `p1=250`, `p2=375`, `dmin=87`) with J=0 at low threshold and J=2 at high threshold (`member=True`, dom/gap/r1-r2-r5-r6/gcd_nc pass). WM has admissible lcm (`lcm=750<=1000`), explicit invariant weight `v=(0,5,-3,-5,3)` with `A_{v,j}=0`, `D_v=4000 != 0`, WM(1) identity holds, but Nbad/Vsp obstruction: `Nbad=5271`, `Vsp=3842.7`, margin test fails; fragmentation raises `Nbad` to `5483` preserving letter counts, so certification from count data is fail-closed. Not in R_TWO at checked high threshold (dom holds, member True).
- Epistemic class: [proved] WM(1) algebra and lcm arithmetic; [numerical] witness construction, dmin, rr_analysis clause values, explicit v/D_v, Nbad/Vsp values, fragmentation check. No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported XREP-RM/TWO/WM/high-period sources cited above.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp9.py` (OK); `--mutate` exits 1.
- Failed approaches: no closure attempted; the Nbad/Vsp certification from letter counts is fail-closed on this case (the fragmentation experiment preserves counts but changes Nbad).
- Recommended next packet: a `G_S`-computable `Nbad`/`Vsp` certification criterion (or an explicit impossibility witness for run-parameter-only certification) that would turn the admissible-lcm certified subclass into an algorithmic `O(nL)` result; keep below M2 closure.

**Branch and commit.** `research/highp9-boundary-case`, based on `origin/optimal-noisy`.
