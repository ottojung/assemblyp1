# Audit: HIGH-P route-D certified subclass note/verifier (#506 M2, exactly `epsilon=1/20`)

Status: audit note (no closure claim). 2026-12-31.
Scope: independent audit of commit `bdbf2fc22` ("Add HIGH-P route-D certified
subclass note and verifier (#506 M2)") in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup3_506`
(branch `research/506-s51-highp-followup3-20261231`).

Audited artifacts:
- `docs/research/highp-route-d-certified-subclass-506.md`
- `docs/research/verify_506_highp_route_d_certified_subclass.py`

## Checks run

- `python3 -I docs/research/verify_506_highp_route_d_certified_subclass.py`
  -> `OK: 70 checks passed (4 blocks: A B C D)` (exit 0).
- `python3 -I docs/research/verify_506_highp_route_d_certified_subclass.py --mutate`
  -> `MUTATION: 4/4 blocks caught` (exit 1, repo convention).
- `python3 -I docs/research/verify_506_bal_highp.py` -> OK (27 checks).
- `python3 -I docs/research/verify_506_bal_highp.py --mutate` -> 4/4 caught (exit 1).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- Independent recomputation (this audit verifier) of all numerical/algebraic claims.

## Claim-by-claim audit

1. **Definition HP-Dcert(L) (scoped).** Defensible. It is an explicit subclass
   definition (HIGH-P regime, J=1, `p_R(L) < p <= floor((L-1)/2)`, `p <= h/4`,
   some pair with `delta_q != 0` and `m V_q <= delta_q^2`). No closure claim.

2. **Proposition 1 (route-D certification).** Defensible as a direct
   instantiation of Lemma PM(6) in `bal-meter-506.md` (read at commit source):
   PM(6) assumes `J=1, delta_q != 0, p <= h/4, m V_q <= delta_q^2` and gives
   the same margin `|h^-h| <= 4p/11 < p/2` and winding recovery by rounding.
   The Bernstein read-count formula
   `B_D(q)=ceil((54*rho^2*h^4/(m*delta_q^2) + 18*V_q*h^4/delta_q^2 + 2*(R^2+1)*h^2/|delta_q|)*ln(8192))`
   matches the Bernstein derivation used in BAL-PM(3) with precision
   `|delta_q|/(3h^2)`, variance bound `3*rho^2/m + V_q`, and range bound
   `R^2+1` (failure probability `2^{-12}`, ln(8192)). Independently recomputed.

3. **Proposition 2 (HIGH-P witness membership/cost).** Defensible numerical
   witness fact. Independently recomputed: `L=1000,h=5100,p=300,m=900`,
   `p_R(1000)=249 < 300 <= 499`, `p<=h/4=1275`, high-threshold `J=1` period 300
   (via `verify_506_periodic_run_counts` on the canonical HIGH-P witness),
   `q=CC: f=347, n=29, delta=-43800 != 0`, `m*V_CC <= delta_CC^2`,
   `B_D(CC)=244896 <= 12,886,097.14 = c_B*h^4/L` (`c_B=1/52500`). All 16 pairs
   satisfy the route-D condition on this witness (checked; consistent with
   `verify_506_bal_highp.py`). Labeled [numerical] / witness membership only.

4. **Proposition 3 (pure-periodic pair/letter balance).** Defensible algebra.
   For `S=P^{h/p}` every cyclic pair/letter window repeats `h/p` times, giving
   `f_q=(h/p)n_q`, `delta_q=0` (and letter analogue). Route D fails because
   delta is zero; route A is non-informative when `n_q==0` implies `f_q==0`.
   Independently recomputed on `P^{17}` for all 16 pairs and 4 letters.

5. **Scope/cost/caveats.** Defensible. The note explicitly states: not
   Lean-checked; no proof a purely periodic HIGH-P-regime truth exists in
   `C_506(L)`; no claim that all-`delta_q==0` implies pure periodicity; no
   structural/list-completeness claim; no XREP-RM branch; no M2 closure.

## Minor caveat (non-blocking)

- The Assumptions line calls `bal-meter-506.md` an "imported audited result";
  bal-meter's own header states "research note; not audited; not Lean-checked"
  (it is verifier-backed). This is wording-level only: the cited PM(6)
  statement/proof is present and the audit confirms the instantiation.

## Verdict

**PASS (defensible).** The claims are mathematically/numerically supported at
the stated scope, the original verifier passes and its mutation mode exits 1,
and the note keeps scope/cost/non-closure caveats explicit. No M2 closure claim.
