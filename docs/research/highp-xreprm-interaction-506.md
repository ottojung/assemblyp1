# HIGH-P interaction with the XREP-RM residual (#506, M2)

Status: exact checked step; no new theorem or closure claim; not Lean-checked.
2026-12-28, built on
[bal-highp-506.md](bal-highp-506.md) (BAL pair meter on HIGH-P; audit PASS,
no repairs) and [xreprm-remaining-506.md](xreprm-remaining-506.md)
(XREP-RM residual decomposition; audit PASS, no repairs). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels:
[proved] for direct finite computation or direct consequence of cited
audited definitions; [numerical] for witness arithmetic. Links relative to
`docs/research/`.

## 0. Question

Is the HIGH-P witness in the XREP-RM residual
`R_struct(L)` or `R_meter(L)`? Does the BAL pair meter on HIGH-P move it out
of `R_meter`?

## 1. Facts imported

From [highp-witness-506.md](highp-witness-506.md) and
[verify_506_highp_witness.py](verify_506_highp_witness.py) [proved]:

- HIGH-P: `L=1000`, `h=5100`, `rng=random.Random(50642)`, 4000 base letters,
  `P` first primitive word of length 300,
  `S = base[:2000] + P^inf[0,1100) + base[2000:]`.
- Low threshold `tau = p_R(1000) = 249`: `J=0`, (R1) fails.
- High threshold `tau_+ = floor((L-1)/2) = 499`: member of `H_RR+(1000)`,
  `r7=True`, `J=1`, one run class of period `p=300`.

From [bal-highp-506.md](bal-highp-506.md) and
[verify_506_bal_highp.py](verify_506_bal_highp.py) [numerical]:

- `P` contains every contiguous pair (`n_q >= 12` for all 16), so Lemma PM
  route A never applies.
- Every pair has `delta_q != 0` and satisfies `m V_q <= delta_q^2`
  (`m=900`), so route D applies to all 16 pairs.
- Cheapest pair `CC`: `|delta_CC| = 43800`,
  `B_D(CC) = 244896 <= c_B h^4/L = 12886097.14`.

## 2. Residual membership (Lemma RES)

Lemma RES ([xreprm-remaining-506.md](xreprm-remaining-506.md) §2) gives, for
`S in D_RM(L)`:

`D_RM(L) \ H_RM(L) = R_struct(L) union R_meter(L)`,

where `R_struct := {S : not (R1 and R2 and R3M and R5 and R6+)}` and
`R_meter := {S : Common, J>=1, not (R4), not (L*)}`.  `R_meter` splits into
`R_BAL` (J=1, no absent letter, not (L*)) and `R_TWO` (J>=2, no absent
letter).

**(a) Low threshold (`tau = 249`).** HIGH-P has `J=0` and (R1) fails, so
`not Common` holds.  By Lemma RES, HIGH-P is in `R_struct(L)`.  It is not in
`R_meter` (which requires `Common` and `J>=1`).

**(b) High threshold (`tau_+ = 499`).** HIGH-P has `J=1` and route D applies
(`delta_CC = -43800 != 0`, `m V_CC <= delta_CC^2`, `p=300 <= h/4`), so
`(L*)` holds for HIGH-P.  Therefore:

- HIGH-P is **not** in `R_BAL` (which requires `not (L*)`).
- HIGH-P is **not** in `R_TWO` (which requires `J>=2`).
- Hence HIGH-P is **not** in `R_meter` (which is `R_BAL union R_TWO`).

If HIGH-P satisfied `Common` and `(R4)` failed, it would still lie in
`H_RMm` (not in the residual) because `(L*)` holds.

## 3. What this step does not claim

- No change to `c_RM`, no new proposer, no new family-size count.
- No closure of BAL, TWO, SHADOW, SAMECTX, (R5), (R6+), `h=L`, or
  high-period instances.
- No Lean proof. No milestone-2 completion claim.
- The (R4) status of HIGH-P at the high threshold is not determined here;
  only `(L*)` is checked.

## 4. Verifier

[verify_506_highp_xreprm.py](verify_506_highp_xreprm.py) (standard library,
`python3 -I`). Checks: [A] low-threshold classification (J=0, R1 fails);
[B] high-threshold classification (J=1) plus route-D applicability
(delta_CC != 0, m V_CC <= delta_CC^2, p <= h/4); [C] Boolean
residual-membership consequences (not R_BAL, not R_TWO, not R_meter, in
R_struct at low threshold); [D] local link targets exist. Run:
`python3 -I docs/research/verify_506_highp_xreprm.py`. Mutation:
`python3 -I docs/research/verify_506_highp_xreprm.py --mutate`.

## Ledger

- Question: Is HIGH-P in `R_struct` or `R_meter`? Does the BAL pair meter on
  HIGH-P move it out of `R_meter`?
- Result: At low threshold, HIGH-P is in `R_struct` ((R1) fails). At high
  threshold, HIGH-P has `J=1` and route D applies, so `(L*)` holds; hence
  HIGH-P is not in `R_BAL`, not in `R_TWO`, and not in `R_meter`. The BAL
  pair meter on HIGH-P does not change its residual status at the low
  threshold (where (R1) fails), but would place it in `H_RMm` at the high
  threshold if `Common` held.
- Epistemic class: [proved] low-threshold classification and Boolean residual
  membership; [numerical] route-D applicability (delta_CC, condition).
  No closure claim.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  imported audited results of [highp-witness-506.md](highp-witness-506.md),
  [bal-highp-506.md](bal-highp-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md).
- Evidence: [verify_506_highp_xreprm.py](verify_506_highp_xreprm.py) (OK,
  `--mutate` fails).
- Failed approaches: none (exact checked step only).
- Recommended next packet: determine (R4) status of HIGH-P at high threshold,
  or extend the BAL meter to the balanced case; either remains below M2
  closure.
