# Audit: TWO high-period/multi-run boundary case lcm fail-closed obstruction (#506, M2)

**Verdict: PASS (scoped).**

Audit target (independent; no merge; no M2 closure claim):
- note: `docs/research/two-multirun-highp3-506.md`
- verifier: `docs/research/verify_506_two_multirun_highp3.py`
- source commit: `1a1f698b0bec6c95e09084b6f8e7cf38c6de8544` (`research: TWO multirun/high-period followup3 (#506 M2)`, branch `two-multirun-highp3-506-packet` in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/repo`)

Base for this audit branch: `origin/optimal-noisy` tip `6950bc2d8330e6d2e8afdcc24540fa6d97369f6a` (>= `3fc2ac915a`).

## Scope check

The audited note stays inside the #506 M2 scope lock: epsilon exactly `1/20`
symmetric substitution, primitive circular singleton own-length L-spectrum fibre
truths of unknown length `h >= L >= 2`, branching permitted, `n` iid
uniform-start oriented reads of common length `L`, estimator receives neither
`h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise
rates, no fixed-`L` extension, no heterogeneous read lengths, no closure claim.

The note explicitly states "No closure claim for milestone 2", "fail-closed
obstruction", "not a proof that no other statistic works, and not an M2 closure
claim", "No closure of TWO or `R_TWO`, no new XREP-RM branch, no change to
`c_RM`", and "Common and singleton-fibre status are not audited". No forbidden
closure/general-lower-bound claim was found.

## What was checked

1. **Original verifier run (as audited).** Copied the audited note/verifier from
   commit `1a1f698b0` into a temp dir with the referenced base docs and ran:
   `python3 -I verify_506_two_multirun_highp3.py` => PASS (`A_structure`,
   `B_winding_invariant`, `C_lcm_obstruction`, `D_no_common_multiple`,
   `L_links`). `--mutate` fails (assertion in `A_structure` mutation guard), as
   expected.

2. **Independent recomputation (this audit script).**
   `docs/research/verify_506_two_multirun_highp3_audit.py` independently
   reconstructs `S3HP = P1^24 + R1 + P2^17 + R2 + P3^5 + R3` and checks:
   - structure: `|S3HP|=330`, `L=60`, primitive; `P1="AACAC"` (p=5, A3C2),
     `P2="AAGGAAG"` (p=7, A4G3), `P3="CCTTCCTTCCT"` (p=11, C6T5) primitive;
     residuals lengths/values `13/11/12` as stated; run mass 294, residual 36,
     `36 < h/4`; run-word alphabet union `{A,C,G,T}` and all letters occur.
   - counts: `f=(f_A,f_C,f_G,f_T)=(148,86,61,35)`, sum 330.
   - winding equations: `A_{v*,1}=3*30+2*(-45)=0`,
     `A_{v*,2}=4*30+3*(-40)=0`, `A_{v*,3}=6*(-45)+5*54=0` for
     `v*=(v0,v_A,v_C,v_G,v_T)=(0,30,-45,-40,54)`.
   - `D_{v*}=30*148 - 45*86 - 40*61 + 54*35 = 4440 - 3870 - 2440 + 1890 = 20 != 0`.
   - mean identity (algebraic, `v0=0` case of WM(2)): `E Z_{v*}=q0*sum_b v_b + (K-q0)*D_{v*}/h`.
   - `g_{v*,j}` non-constant on every class (`{30,-45}`, `{30,-40}`, `{-45,54}`).
   - lcm(5,7,11)=385 > 60; no common multiple <= 60; each period has a multiple <= 60.
   - for every `L' in 1..60`, at least one non-dividing class has nonzero phase
     fluctuation for `v*` (exhaustive finite check).
   - boundary witnesses: `L'=55` divides 5,11 not 7,
     `Fluc_{2,v*}(55)=8/11=0.727272...`, `Fluc_{1,v*}(55)=Fluc_{3,v*}(55)=0`;
     `L'=35` divides 5,7 not 11, `Fluc_{3,v*}(35)=108/35=3.085714...`;
     `L'=56` divides 7 not 5,11, `Fluc_{1,v*}(56)=45/56=0.803571...`,
     `Fluc_{3,v*}(56)=54/56=0.964285...`.

3. **Scope/wording check.** The audited note's overclaim guard strings are
   present (fail-closed, no closure, not M2 closure, no other statistic works,
   singleton-fibre not audited, no new XREP-RM branch / no change to c_RM as
   disclaimers).

## Non-blocking observations

- The note imports `Vsp, Nbad` notation but does not use them; harmless.
- "Dominance-proxy consistent with R4-failure pressure" is explicitly hedged as
  a proxy and not a certified R4/full `D_RM` Common-clause audit; acceptable.
- The note correctly frames the result as a fail-closed obstruction to applying
  WM(4) as stated on this concrete case, not as impossibility for all
  statistics/weights.

## Verdict

**PASS.** The audited note's mathematical claims and boundary-witness values are
reproduced by the original verifier and by an independent audit verifier. The
claim is appropriately scoped (explicit fail-closed obstruction, no M2/TWO/R_TWO
closure, no C_506/R_TWO certification, no general lower bound).

## Evidence

- Audited source: commit `1a1f698b0` (`two-multirun-highp3-506-packet`).
- Original verifier: `python3 -I docs/research/verify_506_two_multirun_highp3.py` PASS; `--mutate` fails.
- Audit verifier: `python3 -I docs/research/verify_506_two_multirun_highp3_audit.py --note /tmp/opencode/two-multirun-highp3-506.md` PASS; `--mutate` fails.
