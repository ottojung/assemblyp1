# Audit: BAL pair-meter HIGH-P followup (letter-balanced high-period family) (#506, M2)

**Status.** Independent audit note (not Lean-checked). 2026-12-31.
Scope: milestone 2 only (`epsilon=1/20`), no closure claim.

## Audited packet

- Branch: `research/506-s51-bal-pairmeter-highp-followup-20261231`
- Tip: `c46e24644d009751dd0e44658fba2ca168046c31` ("research: BAL pair-meter HIGH-P followup (#506 M2)")
- Files:
  - `docs/research/bal-pairmeter-highp-followup-506.md`
  - `docs/research/verify_506_bal_pairmeter_highp_followup.py`
- Base (as claimed / inspected): `origin/optimal-noisy` (packet note states "written on `origin/optimal-noisy` in a fresh worktree").

## Scope-lock check

PASS. The packet states the M2 scope lock explicitly (Section 0): `epsilon=1/20` only, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. It makes no other-noise-rate, no fixed-L-extension, no closure, no Lean, and no `c_RM/R_struct/R_meter` change claim. Consistent with [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## What was checked

Packet verifier run (from extracted packet files with `origin/optimal-noisy` dependencies):

- `python3 -I docs/research/verify_506_bal_pairmeter_highp_followup.py` -> `OK: 108 checks passed (5 blocks: A B C D E)`
- `python3 -I docs/research/verify_506_bal_pairmeter_highp_followup.py --mutate` -> `OK: mutation checks: all 5 blocks caught (A-E)`

Independent audit verifier:

- `python3 -I docs/research/verify_506_bal_pairmeter_highp_followup_audit.py` -> `OK: 147 checks passed (5 blocks: A B C D E)`
- `python3 -I docs/research/verify_506_bal_pairmeter_highp_followup_audit.py --mutate` -> `OK: mutation checks: all 5 blocks caught (A-E)`

Independent reproduction confirmed (against existing audited helpers `verify_506_periodic_run_counts.py`, `verify_506_highp_witness.py` on `origin/optimal-noisy`):

1. **W-LB-HP instance (Section 3 / Block A).** `S=AACAACAAAACC` (`h=12`, primitive), `P=AAC` (`p=3`, primitive), `k=4`, `L=7`. High-period range check `p_R(7)=1 < 3 <= p_high(7)=3` holds. Letter counts `f_A=8,f_C=4,f_G=f_T=0`, `n_A=2,n_C=1` give `delta_A=delta_C=delta_G=delta_T=0` (letter-balanced). Pair counts `f_AA=5,f_AC=3,f_CA=3,f_CC=1`, `n_AA=n_AC=n_CA=1,n_CC=0` give `delta_AA=+3, delta_AC=-3, delta_CA=-3, delta_CC=+3` and others zero (pair-unbalanced). Contiguous `P`-run from position 0 has length 8 `>= L-1=6`.
2. **rr_analysis classification (Section 3).** `rr_analysis(S,7,3,kS(12,7))` gives `c506=True, J=1, member=False`, with `r1=False (r1_viol=3), gap=False, krmu_all=False`, and `r2=r5=r6=r7=dom=min_kmer_nonrun=U=True`; period-3 class `AAC` has `p=3,nwin=3,G=8,T=1,gap=False,rs=[3,9],longs=[(11,2,9)]`, top-level `maxrun=2`. This matches the note's claim (including "maxrun=2"; see minor note below).
3. **Route-D algebra / mean identity (Section 3 / Block B).** `m = p*floor((L-1)/p)=6`. Inverse-channel unbiasedness holds for all letters. Deterministic mean identity `(1/h)sum_s (1/m)sum_{c<m} 1[S[s+c,s+c+2)=q] = f_q/h` holds for `AA,CC,AC` by exhaustive enumeration. `p <= h/4` is equality (`3<=3`), `4p/11 < p/2`. Precision threshold `|delta_AA|/(3*h^2)=1/144`. Exact spatial variances give `m*V_AA=7/72 <= 9 = delta_AA^2` and `m*V_CC=1/24 <= 9`. Bernstein formula (failure probability `2^{-12}`, same formula shape as Lemma PM(6) / bal-meter) gives `B_D(AA)=204920`, `B_D(CC)=201460` (finite; no budget comparison claimed).
4. **HIGH-P circulation family (Section 4 / Block C).** Using actual HIGH-P witness (`L=1000,h=5100,p=300,k=17`, `P` from `verify_506_highp_witness.make_highp()`): circulation `d(AA)=+1,d(AC)=-1,d(CA)=-1,d(CC)=+1` is conserved (in/out zero, sum zero). `f'_q = k*n_q + d_q` has sum `h`, is nonnegative, Eulerian, and connected (all 16 pairs present; `n_q>0` for all pairs). Letter balance is preserved (`delta'_b=0`) and pair deltas are `delta'_AA=delta'_CC=300`, `delta'_AC=delta'_CA=-300`, others zero.
5. **Fail-closed checks (Section 4 / Block D).** `P^17` has length 5100, is non-primitive, and `rr_analysis` reports `c506=False`; its pair counts are exactly `17*n_q` (balanced-pair). The packet correctly does not claim a C_506/run/variance realization for the circulation family.

## Labels / epistemic discipline

PASS. The note labels claims as `[proved finite/algebraic]`, `[numerical]`, `[numerical, verifier]`, `[imported/open]`, and `[judgement]` in the ledger and uses inline status qualifiers in the body. It distinguishes the algebraic/Eulerian count object from a realized `C_506`/run/variance witness. It does not promote the finite instance or the circulation family to a theorem or closure.

## Overclaim / closure check

PASS. The note explicitly states: "No new theorem, no new branch, no change to `c_RM`/`R_struct`/`R_meter`, no Lean proof, no milestone-2 completion claim" (header/Section 0/Section 5/ledger). It also states "no HIGH-P-parameter C_506 LB-HP witness and no closure of the balanced/letter-balanced high-period class" and "no budget comparison claimed against `c_B h^4/L` beyond the formula evaluation". No closure language found.

## Minor non-blocking notes

1. **`maxrun=2` wording is slightly ambiguous.** Section 3 reports "period-3 class present (`p=3, nwin=3, maxrun=2`)". This matches the top-level `rr_analysis` field `maxrun=2`, but the run length in letters is `G=8` (also correctly reported as "run length 8 >= L-1=6"). A reader could confuse `maxrun=2` with letter length. Not mathematically wrong, but could be clarified as "top-level maxrun=2 periods / G=8 letters".
2. **Bernstein counts not printed/pinned by packet verifier.** The note says "explicit finite sufficient counts `B_D(AA), B_D(CC)` (small-h instance; see verifier output)" but the packet verifier only bounds them (`>0` and `<10^7`) and does not print/pin values. The independent audit pins `B_D(AA)=204920`, `B_D(CC)=201460` (with `LN8192`, failure probability `2^{-12}`).
3. **Packet verifier Block D has a vacuous `ok(True, ...)` marker.** This does not invalidate the real checks (P^17 non-primitive, not C_506, balanced-pair counts), but it is not evidence of the textual fail-closed claim.

## Verdict

**PASS (audit).** The packet's scoped finite/algebraic claims checked here reproduce, the fail-closed boundaries are stated, and no M2 closure/overclaim is made. The issues above are minor presentation/verifier-tightening items, not mathematical errors.

## Ledger

- Question: Independent audit of packet `research/506-s51-bal-pairmeter-highp-followup-20261231` (c46e24644), M2 only.
- Result: PASS. Packet verifier and independent audit verifier both pass; key finite claims (W-LB-HP counts/rr_analysis, route-D mean/margin/variance/Bernstein, HIGH-P circulation algebra, P^17 fail-closed) reproduced.
- Epistemic class: audit of finite/numerical/algebraic checks plus textual scope/label review; no new theorem and no M2 closure claim.
- Assumptions: M2 scope lock (`joint-input-linear-goal-506.md`); existing audited helpers on `origin/optimal-noisy` (`verify_506_periodic_run_counts.py`, `verify_506_highp_witness.py`); packet inspected from c46e24644.
- Evidence: `docs/research/verify_506_bal_pairmeter_highp_followup.py` (packet, 108 checks, mutate 5/5 caught); `docs/research/verify_506_bal_pairmeter_highp_followup_audit.py` (audit, 147 checks, mutate 5/5 caught).
- Failed approaches: none (audit only).
- Recommended next packet: if this line continues, either construct a realized HIGH-P-parameter LB-HP `C_506` instance satisfying run-class and variance conditions, or prove an obstruction from run-class/`C_506` constraints for letter-balanced pair-unbalanced high-period candidates; keep separate from the balanced-pair (`delta_q=0`) case.
