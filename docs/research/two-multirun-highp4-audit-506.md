# Audit: TWO multirun/high-period followup4 (#506 M2)

**Verdict: PASS (scoped).**

Audit target (independent; no merge; no M2 closure claim):
- note: `docs/research/two-multirun-highp4-506.md`
- verifier: `docs/research/verify_506_two_multirun_highp4.py`
- source commit: `9d33460844fcec8f1c39676510df21d2a5d8ff4e`
  (`research: TWO multirun/high-period followup4 (#506 M2)`,
  branch `research/506-s51-two-multirun-highp4-20261231`)
- audit branch base: `origin/optimal-noisy` tip
  `6950bc2d8330e6d2e8afdcc24540fa6d97369f6a` (>= `5a6b0bbf14`)

## Scope check

The audited note stays inside the #506 M2 scope lock: epsilon exactly `1/20`
symmetric substitution, primitive circular singleton own-length L-spectrum fibre
truths of unknown length `h >= L >= 2`, branching permitted, `n` iid
uniform-start oriented reads of common length `L`, estimator receives neither
`h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. The note
gives only one concrete boundary case and its WM obstruction/certification
status. No other noise rates, no fixed-`L` extension, no heterogeneous read
lengths, no closure claim.

The note explicitly states "No closure claim for milestone 2",
"fail-closed obstruction", "not a proof that no other statistic works, and
not an M2 closure claim", "No closure of TWO, no closure of the high-period
class, no new XREP-RM branch, no change to `c_RM`/`R_struct`/`R_meter`",
and "No C_506/singleton-fibre certification beyond the reported dmin and
rr_analysis facts (c506 not requested in rr_analysis here)". No forbidden
closure/general-lower-bound claim was found.

## What was checked

1. **Original verifier run (as audited).** Copied the audited note/verifier
   from commit `9d3346084` into a staging tree with the base docs and ran:
   `python3 -I verify_506_two_multirun_highp4.py` => PASS with 255 checks
   (`A_structure`, `B_low_high_threshold`, `C_wm_identity_lcm`,
   `D_links`). `--mutate` fails (assertions in blocks A/B/C/D), as expected.

2. **Independent recomputation (this audit script).**
   `docs/research/verify_506_two_multirun_highp4_audit.py` independently
   reconstructs `S` from the same seeded generators and checks:
   - construction: `h=5600`, `L=1000`, `P251` primitive length 251 with
     counts `(A,C,G,T)=(53,60,78,60)`, `P300` primitive length 300 with
     counts `(71,83,82,64)`; `S` primitive; planted runs exactly
     `[1400,2500)` and `[3000,4100)`; run-word alphabets cover all four
     letters; `dmin=109` at shift `251`, start `1393` (so no identical
     cyclic `L`-windows).
   - high-period range: `p_R(1000)=249`, `p_high(1000)=499`; both
     `251` and `300` lie in `(249, 499]`.
   - boundary: `k_S(5600,1000)=38`; low threshold `J=0`, `member=False`;
     high threshold `J=2`, `member=True`, `gap=True`, `dom=True`,
     `r1=r2=r5=r6=True`, `gcd_nc=1`, class periods `[251,300]`,
     `Omega=586264/871221`, `Dp=3471`, `Ptot=551`, and
     `Omega + Ptot/(2*Dp) <= 23`; `c506` not requested.
   - WM identity: explicit weight
     `v=(v0,v_A,v_C,v_G,v_T)=(-2,8,-2,11,-11)` satisfies
     `A_{v,1}=A_{v,2}=0` with `D_v=-1120 != 0`; the WM(1) winding
     identity is rechecked on 200 random decompositions.
   - O-TWO-LCM obstruction: `lcm(251,300)=75300 > 1000=L`; no common
     multiple in `{1,...,L}`; each period has an admissible multiple
     (`753`, `900`).

3. **Scope/wording check.** The audited note's overclaim guard strings are
   present (fail-closed, no closure, not M2 closure, no other statistic
   works, singleton-fibre not certified, no new XREP-RM branch / no change
   to `c_RM` as disclaimers).

## Non-blocking observations

- The original verifier's block A does not assert the exact `P251`/`P300`
  counts stated in the note; the independent audit verifier does, and they
  match: `(53,60,78,60)` and `(71,83,82,64)`.
- The note's section 4c structural cap observation (`L+p2-1=1299`,
  planted length `1100`, `dmin=109`) is a construction-shape note, not a
  general theorem; it is consistent with the reported `dmin` but is not a
  certified `C_506` result.
- "Certified subclass" language in section 4a is a concrete-case statement
  backed by `rr_analysis` `member=True` on this witness; it is not a general
  certification and the note hedges accordingly.

## Verdict

**PASS.** The audited note's mathematical claims and boundary-witness values
are reproduced by the original verifier and by an independent audit verifier.
The claim is appropriately scoped (explicit fail-closed obstruction to the
WM common-multiple route, no M2/TWO/R_TWO closure, no C_506/singleton-fibre
certification, no general lower bound).

## Ledger

- Question: independent audit of the TWO multirun/high-period followup4 packet
  (one concrete boundary witness + WM LCM fail-closed obstruction).
- Result: PASS (scoped). Original verifier 255 checks; independent audit
  verifier 254 checks; mutation guards fail as expected.
- Epistemic class: [proved] WM(1) algebraic identity and lcm arithmetic;
  [numerical] witness construction, dmin, rr_analysis clause values,
  explicit v/D_v. No closure claim, no Lean proof.
- Assumptions: #506 M2 scope lock; imported XREP-RM/TWO/WM/high-period
  sources cited in the audited note.
- Evidence: `python3 -I docs/research/verify_506_two_multirun_highp4.py`
  (255 OK, `--mutate` exits 1);
  `python3 -I docs/research/verify_506_two_multirun_highp4_audit.py`
  (254 OK, `--mutate` exits 1).
- Failed approaches: none; the WM common-multiple route is fail-closed on
  this case (O-TWO-LCM), which the note states as an obstruction rather
  than an impossibility.
- Recommended next packet: a high-period multi-run case where the WM lcm is
  admissible but `D_v`/`Nbad` certification fails from `G_S` alone (or
  succeeds on a certified subclass), stated as a boundary case with a
  verifier.
- Branch: `audit/506-s51-two-multirun-highp4-20261231`
