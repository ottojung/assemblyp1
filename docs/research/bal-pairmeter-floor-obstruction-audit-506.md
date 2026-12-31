# Independent audit: BAL pair-meter Bernstein floor obstruction (#506 M2, epsilon=1/20)

**Status.** Independent audit note (no closure claim for milestone 2).

**Audited object.** Commit `ab94ae17a1eef2b302fdca420f58f94f35e1268a`
(`research: BAL pair-meter variance-floor obstruction (#506 M2)`),
files `docs/research/bal-pairmeter-floor-obstruction-506.md` and
`docs/research/verify_506_bal_pairmeter_floor_obstruction.py` (291 lines).
This merge-prep packet co-locates the source note/verifier and this audit.

**Scope lock (inherited).** Exactly epsilon = 1/20 symmetric substitution,
primitive circular singleton own-length L-spectrum fibre truths of unknown
length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads
of common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter Lemma-CMB Bernstein-certificate question is in
scope.

## Verdict

**PASS (defensible as a narrow obstruction/certified-threshold note).** No M2
closure, no new XREP-RM branch, no change to `c_RM` or any open label.

## Checks performed

1. **Source verifier / mutate (source packet).** Ran
   `python3 -I docs/research/verify_506_bal_pairmeter_floor_obstruction.py`
   on the source packet: `OK` (A-E/L blocks). Ran `--mutate`: exit 1,
   `OK: mutation checks caught (A,B,C,D,L)`.
2. **Independent recomputation.** The audit verifier
   `docs/research/verify_506_bal_pairmeter_floor_obstruction_audit.py`
   recomputes constants and the floor/Bernstein algebra from first principles
   (stdlib only, no import of the audited verifier). It confirms:
   - `rho=3307/3136`, `R=59/56`, `c_B=1/52500`, `ln(8192)=13*ln(2)`;
   - `m=p*floor((L-1)/p)=998` for `L=1000,p=2`;
   - `H_floor(L,p)=18*ln(8192)*L/(m*c_B)=8,532,377.8689...`, simplified
     sufficient infeasibility condition `h <= 18*ln(8192)/c_B=8,515,313.1132...`
     since `m < L`;
   - BAL floor term `18*ln(8192)*h^3/m = 20,315,185,402.18...` vs budget
     `c_B*h^4/L = 11,904,761.9048...`, ratio `1,706.4756...` (matches the
     note's 1706.48x).
3. **Bernstein formula structure.** For route-A pair set Q, Lemma CMB gives
   variance bound `3*V2(Q)/m + V_Q`, `V_Q <= f_Q^2/(h*m)`, target
   `t=f_Q/(3*h^2)`, range `M=|Q|*R^2+1`; Bernstein count
   `ceil((2*sigma^2/t^2 + 2*M/(3*t))*ln(8192))` expands to the audited
   `Bpair(Q)` formula exactly. The `18*h^3/m` floor is the spatial-variance
   contribution after `f_Q^2` cancellation and is independent of `Q,f_Q`.
4. **AA/CC/AA+CC values.** Independent recomputation gives
   `Bpair(AA)=Bpair(CC)=2,025,514,118,961` (exact ceil match). For AA+CC with
   the note's stated `V2=1.113044125` this gives `522,109,839,818`; the source
   chain reports `522,109,840,041` (a ~223-read difference consistent with a
   more precise V2 rounded to 9 decimals). This is immaterial: the obstruction
   uses the signal-independent floor term alone, which already exceeds budget
   by 1706.48x for every route-A pair/combined set.
5. **Threshold condition.** The floor condition (i) is necessary and the
   real-valued signal/range condition (ii) is equivalent to the pre-ceil
   certificate being within budget; the integer `ceil` can move the boundary
   by at most 1 read, which is negligible here and does not affect the
   obstruction (which uses a strict 1706x floor violation). The audited note's
   "if and only if" is defensible as the algebraic threshold condition.
6. **Scope/claim hygiene.** The note explicitly disambiguates BAL
   (XREP-RM balanced-letter dominant-run witness family) from B=L balanced
   equal-composition residual; states "No closure claim for milestone 2";
   limits the obstruction to the Lemma-CMB Bernstein certificate form; and
   does not claim a general lower bound, no-statistic impossibility, route-D
   closure, or Lean proof.
7. **Repo checks.** `python3 scripts/check-research-docs.py` passes in this
   worktree.

## Residual risk / non-claims

- Not a proof that BAL is unreadable at budget `c_B*h^4/L`; only the stated
  Lemma-CMB Bernstein certificate form is obstructed.
- No route-D floor analysis is claimed (note correctly scopes to route-A).
- No Lean formalization.
- No M2 closure.

## Evidence

- Audited source: commit `ab94ae17a` (`research: BAL pair-meter variance-floor obstruction (#506 M2)`).
- Source verifier: `python3 -I docs/research/verify_506_bal_pairmeter_floor_obstruction.py` (`OK`, `--mutate` exit 1).
- Independent audit verifier:
  `python3 -I docs/research/verify_506_bal_pairmeter_floor_obstruction_audit.py`
  (`--mutate` exits 1).
