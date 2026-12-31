# Independent audit: B=L log-close E2 S-profile SEP* certificate (#506 M2)

Status: **independent audit note (PASS, defensible small certificate/obstruction)**. Session 51, 2026-12-31, branch `research/506-s51-bl-logclose-e2-next-audit-20261231`, based on `origin/optimal-noisy`. No M2 closure claim. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`, `B = L`, primitive circular singleton own-length-`L` truths, uniform constant-factor target; no other noise rate).

## Audited object

- Commit: `aac973f4be036d658ac41d5f82d3f5bb52fc4999` (`research/506-s51-bl-logclose-e2-next-20261231`, in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/bl_logclose_e2_next_506`).
- Note: `docs/research/bl-logclose-e2-sprofile-certificate-506.md` (audited as in that commit).
- Verifier: `docs/research/verify_506_bl_logclose_e2_sprofile.py` (audited as in that commit).

I did not modify the audited note/verifier.

## Claim / scope

For fixed primitive `S in P_L` and `m>=1`, the note defines
`B_m(S) := sum_{rho=0}^{L-1} f^{max(m, D_S(rho)-m)}`, `f=(sqrt(57)+1)/30`,
and proves: any length-`L` circular `g` with best-alignment distance
`d(g,S)=m` satisfies `e_rho(g,S) >= max(m, D_S(rho)-m)` for every `rho`,
hence `beta(g,S) <= B_m(S)`. Consequences (E2, `m=2`): `B_2(S) <= 0.40`
certifies every two-mutation rival in `E2(S)` as SEP* (cheap majority-vote
contest route, imported); conversely any non-SEP* E2 rival forces
`B_2(S) > 0.40`. Bounded-mutation form stated for general `m`.

The note explicitly does **not** claim: Family I empty, `B_2(S)<=0.40` for
all relevant `S`, exclusion of non-SEP* E2 rivals, `m>=3` treatment, B=L
residual closure, M2 closure, general lower bound, or Lean proof.

## Verification

- Original verifier (from audited commit): `python3 -I docs/research/verify_506_bl_logclose_e2_sprofile.py` -> `OK (11465268 checks, e2_checks=2336, cert_hits=2095, obstruction_hits=3, mutate=False)`.
- Original mutation: `python3 -I docs/research/verify_506_bl_logclose_e2_sprofile.py --mutate` -> `MUTATION FAIL (395486 failures, 11465509 checks)`, exit 1.
- Independent audit verifier: [verify_506_bl_logclose_e2_sprofile_audit.py](verify_506_bl_logclose_e2_sprofile_audit.py) (stdlib only; does not import original). It re-derives the pointwise triangle inequality `D_S(rho) <= e_rho(g,S) + mm(g,S)`, the best-alignment normalization, the `B_m` formula, beta, and the certificate/obstruction directions on exhaustive small `L` and sampled larger `L`; it includes a crafted non-identity best-alignment case and a crafted high-self-distance (`B_2>0.40`) obstruction case. `python3 -I docs/research/verify_506_bl_logclose_e2_sprofile_audit.py` -> `OK (10067963 checks, e2_count=87130, cert_count=74602, obst_count=43, mutate=False)`.
- Independent mutation: `python3 -I docs/research/verify_506_bl_logclose_e2_sprofile_audit.py --mutate` -> `MUTATION FAIL (261057 failures, 10015379 checks)`, exit 1.

## Math check

The core lemma is correct. For best-aligned `g` (`mm(g,S)=d(g,S)=m`),
cyclic Hamming triangle inequality gives
`D_S(rho)=mm(S,rot_rho S) <= mm(S,rot_rho g)+mm(rot_rho g,rot_rho S)=e_rho(g,S)+m`,
so `e_rho(g,S) >= D_S(rho)-m`; together with `e_rho(g,S)>=m` this yields
`e_rho(g,S)>=max(m,D_S(rho)-m)`. Since `0<f<1`, `x|->f^x` is decreasing,
hence `beta(g,S)=sum_rho f^{e_rho(g,S)} <= B_m(S)`. Proposition (a)-(c) are
immediate (direct implication / contrapositive / same argument).

Constants: `f=(sqrt(57)+1)/30 = 0.28499448...`, `f^2 = 0.08122185...`,
`ln(1/f)=1.25527... >= 1.255` (matches note). `D_S(0)=0` gives the `f^m`
term; primitivity implies `S != rot_rho S` for `rho!=0`, and Hamming
distance 1 is impossible for two equal-multiset strings, so `D_S(rho)>=2`.

## Findings (non-blocking)

- **F1 (naming, minor).** The note cites "Lemma C / SEP*-TOUR route" from
  `tournament-bl-sep-506.md`; that file states `SEP` / Corollary V / Lemma C
  (majority vote). The note's `SEP*` is a local beta-certificate name with an
  equivalent threshold consequence (`beta <= 0.40` is inside the cheap-vote
  regime). The mathematical implication is safe; naming is slightly drifted.
- **F2 (float sanity).** Both verifiers use floating point (with 1e-12
  tolerances), which is adequate for the stated "finite verifier sanity
  checks; not Lean-checked" status and the small exponents/lengths tested.
- **F3 (sampling).** The original verifier's random obstruction hits are few
  (3) though present; the obstruction is logically the contrapositive and the
  audit verifier adds a forced `B_2>0.40` case.

No fatal error found.

## Verdict

**PASS (defensible).** The E2 S-profile bound/certificate/obstruction is
mathematically correct, scope is explicit, and the original verifier/mutation
behave as claimed. The result is a small B=L log-close subclass
certificate/obstruction only; it does not close the B=L residual or
milestone 2.
