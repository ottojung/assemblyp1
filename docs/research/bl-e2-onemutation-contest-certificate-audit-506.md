# Independent audit: B=L E2(L) one-mutation contest certificate/obstruction (#506 M2, exactly epsilon=1/20)

Audit target: commit `e9a99a2278ae8006835d3b8dfc3f6d6465e77756` (`research: E2(L) one-mutation contest certificate/obstruction (#506 M2)`) in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_logclose_e2_contest_506`.

Audited files:
- `docs/research/bl-e2-onemutation-contest-certificate-506.md`
- `docs/research/verify_506_bl_e2_onemutation_contest_certificate.py`

Independent audit artifacts (this worktree):
- `docs/research/bl-e2-onemutation-contest-certificate-audit-506.md`
- `docs/research/verify_506_bl_e2_onemutation_contest_certificate_audit.py`

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`, `B=L`, primitive non-rotation circular words, unknown `h>=L>=2`, no closure claim). This audit does **not** claim milestone 2 completion, no general lower bound, and no result outside `epsilon=1/20`.

## Checks run

- Original verifier: `python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate.py` — PASS (exit 0), in source worktree.
- Original mutation: `python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate.py --mutate` — FAIL as expected (exit 1, `MUTATION FAIL`).
- Independent audit verifier: `python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate_audit.py` — PASS (exit 0).
- Independent audit mutation: `python3 -I docs/research/verify_506_bl_e2_onemutation_contest_certificate_audit.py --mutate` — FAIL as expected (exit 1, `MUTATION FAIL`).
- `python3 scripts/check-research-docs.py` — PASS.

## Claim-by-claim audit

1. **Scope/epistemic labeling — PASS.**
   The note is explicitly labeled "small exact research note (one proved certificate subclass + one explicit obstruction/witness); not Lean-checked; no milestone 2 closure claim". Section 4 and the ledger repeat: no E2(L) closure, no U_BL closure, no lower bound, no milestone 2 completion. This matches the actual content.

2. **Imported constants/formulas — PASS.**
   Independently recomputed: `f=(sqrt(57)+1)/30 = 0.2849944811756917...`, `ln(1/f)=1.2552855... >= 1.255`, `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255`. The note's displayed values (f=0.28499..., ln(1/f)>=1.255, d_log/d2_log formulas) match. The V2 Chernoff parameter gives `Pr[sum X_j <= 0] <= f^{e}` for the alignment-difference walk with `P(+1)=19/20, P(-1)=1/60, P(0)=1/30` (the standard V2 step); this is the same constant used by tournament-bl-sep-506.md.

3. **Proposition 2(a) V2 beta union bound — PASS (faithful import/use).**
   The note cites tournament-bl-sep-506.md Lemma V2 proof. That proof contains the per-rotation Chernoff bound `Pr[sum_{j in E_theta} X_j <= 0] <= f^{e_theta}` and unions over rotations. The audited note uses the unsimplified union `sum_theta f^{e_theta}=beta(g,S)` (without the separation simplification `f^d + L f^{tau-d}`). This is a faithful weakening/reading of the V2 proof step. Under truth S, `e_theta = mm(rot_theta g, rot_{phi}S)` so the sum is `beta(g,S)`; under truth g, roles swap and by symmetry `beta(S,g)=beta(g,S)`. The min-distance vote with ties to S is covered because the bad event is `min_rho mm(Y,rot_rho S) <= min_rho mm(Y,rot_rho g)` (<= includes ties), which is exactly the V2 `sum <= 0` event. Conservative for the S-truth case. Correct.

4. **Proposition 2(b) Hoeffding majority certificate — PASS.**
   For independent Bernoulli indicators with success probability >= `1/2+gamma`, Hoeffding gives `Pr[majority wrong] <= exp(-2*gamma^2*m)`. The threshold `m >= ln(4k/delta)/(2*gamma^2)` yields `<= delta/(4k)`. The O(L^2 log(k/delta)/gamma^2) contest cost is `m * O(L^2)` per pair. Standard and correctly scoped (contest, not a U_BL closure).

5. **W1 witness (Proposition 2(c)) — PASS.**
   `S="GGATGCATGCAT"`, `g="GAATGCATGCAT"`, `L=12`, both primitive, non-rotations. Alignment profile is `[1,2,2,10,10,10,12,12,12,12,12,12]`, so `e_(1)=1 < d_log(12)=2.7101...`, `e_(2)=2 < d2_log(12)=3.6340...`; hence W1 is in `E_2^1(12)`. `beta(W1)=0.4474505...`, which is > 0.405 (named SEP* threshold, as stated) and < 0.5, so the V2-beta certificate applies with margin `gamma=0.052549...`. Best alignment is unique (distance 1 at rotation 0 only) and the mutation is unique at position 1. All numbers match.

6. **W2 obstruction witness (Proposition 2(d)) — PASS.**
   `S="CCTCCCCC"`, `g="CCACCCCC"`, `L=8`, both primitive, non-rotations, one mutation at position 2. Profile `[1,2,2,2,2,2,2,2]`, `e_(1)=1 < d_log(8)=2.3870...`, `e_(2)=2 < d2_log(8)=3.2739...`; hence `W2 in E_2^1(8)`. `beta(W2)=f+7*f^2=0.8535475... > 1/2`. This is a real certificate obstruction for the V2-beta route (the bound is vacuous), not a claim that the actual vote fails. The note states this distinction explicitly.

7. **D1 S-side bound (Proposition 3(a)) — PASS.**
   D1 aligns to S only (`argmin_rho mm(Y, rot_rho S)`, ties to smallest rho). Under truth S, misalignment `rho(Y)!=phi` implies some `s!=0` has `mm(Y,rot_{phi+s}S) <= mm(Y,rot_phi S)` (tie included, conservative). The pair distance is `D_S(s)=mm(S,rot_s S)`, so the V2 Chernoff step gives probability <= `f^{D_S(s)}`; union over `s!=0` gives `P(rho!=phi) <= sum_{s!=0} f^{D_S(s)}`. Conditioned on correct alignment, the mutation position read is correct with prob 0.95, wrong with prob 1/60, abstain (half-vote) with prob 2/60, so conditional error contribution is `1/60 + (1/2)*(2/60)=1/30`. Therefore `Err_D1(S) <= P(rho!=phi) + 1/30 <= sum_{s!=0} f^{D_S(s)} + 1/30`. This is a valid upper bound.

8. **D1 W1/W2 arithmetic (Proposition 3(b)(c)) — PASS.**
   W1: `D_S` sorted nonzero self-distances `[2,2,11,11,11,11,11,11,12,12,12]`, sum `2*f^2 + 6*f^11 + 3*f^12 = 0.1624506...`, bound `0.1957839... < 1/2`. W2: all seven nonzero self-distances are 2, sum `7*f^2 = 0.5685530...`, bound `0.6018863... > 1/2`. The obstruction is correctly described as a certificate/bound failure, not an actual-contest failure. Empirical Monte Carlo sanity is reported as sanity only.

9. **Minor provenance/notation caveats — NON-BLOCKING.**
   - The note cites `bl-balanced-logclose-contest-residual-506.md` (origin/optimal-noisy tip dbd0b9b76) for E2(L)/W1 context; that filename is not present in this `origin/optimal-noisy` worktree snapshot. The mathematical definitions needed (E2(L), d_log, d2_log, W1) are restated in the audited note and independently checked here, so the audit is still defensible.
   - The note uses `e_(1)` in most places but writes `e_0=1` once in the D1 definition paragraph; this is a minor notation inconsistency and does not affect the claim.
   - "SEP*" is named but not defined in the audited note; the numeric condition `beta>0.405` is explicit and is what the verifier checks.

## Verdict

**PASS (defensible).** The audited note makes a small, correctly scoped certificate/obstruction claim: the imported V2 beta union bound certifies the min-distance majority contest on the named one-mutation subclass when `beta<1/2` (W1 witness), and W2 is an explicit E2^1(8) witness where both the V2-beta certificate and the D1 S-side alignment-identification bound fail as certificates. The computations check out, the original verifier passes and its mutation fails, and the scope disclaimers are explicit. No milestone 2 closure, no U_BL closure, and no general lower bound is claimed or supported.
