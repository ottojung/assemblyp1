# Independent audit: HIGH-P route-D certified subclass (#506 M2, epsilon=1/20)

**Status.** Independent audit note (research review). 2026-12-31, on
`research/506-s51-highp-followup2-audit-20261231` (based on `origin/optimal-noisy`),
auditing commit `f7e1cdd354f073f8570d375a1bff215a80060447` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup2_506`
("Add HIGH-P route-D certified subclass note and verifier (#506 M2)").
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No M2 closure claim. No Lean claim.

## Audited artifacts

- [highp-routed-certified-subclass-506.md](highp-routed-certified-subclass-506.md)
- [verify_506_highp_routed_subclass.py](verify_506_highp_routed_subclass.py)

## Verdict

**PASS (defensible as a small exact checked subclass note).** The HP-RD
definition, Lemma-PM(6) specialization, margin, Bernstein cost formula,
universal V_q<=1 sufficient condition, four-member family checks, and the
balanced-complement obstruction identity are mathematically defensible at the
stated scope. The audited verifier passes (`OK: 406 checks passed (5 blocks: A B C D E)`)
and `--mutate` exits 1 after catching all 5 blocks. No M2 closure is claimed.

Non-blocking repair notes are recorded below; they do not invalidate the stated
claims.

## Checks performed

1. **Original verifier / mutation.** Ran
   `python3 -I docs/research/verify_506_highp_routed_subclass.py` (PASS, 406 checks,
   5 blocks A-E) and
   `python3 -I docs/research/verify_506_highp_routed_subclass.py --mutate`
   (exit 1, `MUTATION: 5/5 blocks caught`).
2. **Dependency verifiers.** Ran
   `python3 -I docs/research/verify_506_bal_highp.py` (PASS, 27 checks) as the
   canonical HIGH-P witness dependency.
3. **Docs integrity.** Ran `python3 scripts/check-research-docs.py` (PASS).
4. **Independent recomputation.** Independently recomputed (standard library,
   same audited helpers) the canonical witness and all four family members:
   `h=5100,p=300,m=900`, `p_R(1000)=249`, `p_high(1000)=499`, all members
   primitive and length 5100, canonical `seed50642` equals `VHP.make_highp()`.
   For CC on canonical member: `fq=347,nq=29,delta=-43800,Vq=0.00018003670952767423`,
   matching the note. Best route-D pairs/costs reproduced exactly:
   seed50642 CC delta=-43800 Vq=0.00018003670952767423 B=244896;
   seed50643 CC delta=-41400 Vq=0.00026354071795748306 B=278073;
   seed50644 CC delta=-33300 Vq=0.00011580665555982823 B=407961;
   seed50645 CC delta=-45900 Vq=0.0002755541031227302 B=228960.
5. **Formula audit.** Confirmed Lemma-PM(6) route-D margin condition
   (`J=1, delta_q!=0, p<=h/4, m*V_q<=delta_q^2 => |h^-h| <= 4p/11 < p/2`, winding
   recovery) is stated consistently with [bal-meter-506.md](bal-meter-506.md).
   Confirmed Bernstein cost formula matches the Lemma-PM(2) variance/range bound:
   `eps=|delta_q|/(3h^2)`, `P(|Z-EZ|>=eps) <= 2*exp(-N*eps^2/(2*(3*rho^2/m+V_q)+2*(R^2+1)*eps/3))`,
   giving the coded `54*rho^2*h^4/(m*delta_q^2) + 18*V_q*h^4/delta_q^2 + 2*(R^2+1)*h^2/|delta_q|`
   times `ln(8192)` for failure probability <= 2^{-12}. This matches
   [verify_506_bal_highp.py](verify_506_bal_highp.py).
6. **Scope/cost audit.** `c_B=1/52500`, budget `c_B*h^4/L = 12,886,097.142857...`
   (note states 12,886,097.14), all family costs are far below budget. The note
   does not claim M2 closure, does not change c_RM/R_struct/R_meter, does not
   add XREP-RM, and frames the balanced complement as a sharp open obstruction/
   residue.
7. **Balanced-complement audit.** The identity `delta_q = p*f_q - n_q*h == 0 iff
   f_q=(h/p)*n_q` is algebraically immediate from the definition. The canonical
   witness is non-balanced (all delta_q != 0, independently confirmed). The small
   balanced analog `S=ACAACAAACAAC, P=AAC, L in {7,8}` is balanced and a J=1
   H_RR+ member per the verifier/rr_analysis, but is outside the HIGH-P parameter
   range for L=1000 (p=3 not in (249,499]) as stated.

## Non-blocking repair notes

- **R1 (proof-text justification).** The corollary states `V_q(S) <= 1 (since
  d_{q,s} := cnt_q(s,m)/m - n_q/p lies in [-1,1])`. The bound `V_q <= 1` is
  correct, but its direct reason is that `cnt_q(s,m)/m in [0,1]` and
  `f_q/h in [0,1]`, hence `(cnt_q(s,m)/m - f_q/h) in [-1,1]`; this is a different
  centered quantity than `d_{q,s}` (they differ by `delta_q/(p*h)`). The verifier
  checks `V_q <= 1` directly and checks sample `d_{q,s}` ranges separately, so the
  checked claim is safe; only the prose justification is slightly misnamed.
- **R2 (table pinning).** The note table gives exact best-pair/cost rows for
  seeds 50643-50645 and says they are "computed by the verifier and are part of the
  checked evidence"; the verifier computes them but only pins the canonical 50642
  row as named assertions. The values are independently reproduced here.
- **R3 (primitivity assertion).** Definition HP-RD requires a primitive circular
  `S in C_506(L)`. The verifier checks C_506/membership/J/R1 but does not
  explicitly assert `VPR.is_prim(S)` for the four family members. All four are
  primitive (independently checked).
- **R4 (wording).** "Computed by the verifier" for 50643-50645 could be read as
  "pinned by verifier assertions"; "computed by the verifier run" would be more
  precise.

## Scope confirmation

- No M2 closure claimed.
- No "no larger obstruction" claim beyond the stated balanced-complement residue.
- No Lean claim.
- No change to H_RM/R_struct/R_meter/c_RM/list-completeness map.
- Balanced HIGH-P-parameter obstruction remains open (no construction, no
  impossibility proof), as stated.

## Audit verdict

**PASS.** The audited note/verifier are defensible as a small exact checked
HP-RD subclass/certificate artifact at epsilon=1/20, with the non-blocking
repair notes above.
