# Audit: B=L E2(L) two-mutation contest certificate/obstruction (#506 M2, exactly `epsilon=1/20`)

**Audit target:** commit `a4070cf5d44ab7fc764e9e0fc9dc28012fdd9840` (`research: E2(L) two-mutation contest certificate/obstruction (#506 M2)`) in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/bl_e2_twomutation_506`, files:
- `docs/research/bl-e2-twomutation-contest-certificate-506.md`
- `docs/research/verify_506_bl_e2_twomutation_contest_certificate.py`

**Verdict: PASS (defensible as a narrow certificate/obstruction note).** No M2 closure claim, no general lower bound, no U_BL/E2(L) closure claim.

## Checks performed

1. **Original verifier + mutation (source worktree).**
   - `python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate.py` -> `OK` (A-D).
   - `python3 -I docs/research/verify_506_bl_e2_twomutation_contest_certificate.py --mutate` -> `MUTATION FAIL`, exit code 1.

2. **Independent arithmetic recomputation** (this audit verifier).
   - `F=(sqrt(57)+1)/30 = 0.28499448117569165`, `ln(1/F)=1.2552854631967958 >= 1.255`.
   - `d_log(L)=ln(L/0.40)/1.255`, `d2_log(L)=ln((L-1)/0.115)/1.255` (matches note/verifier).
   - W3: `S="TGTGTGTGCG"`, `g="TGTGTGTTTG"`, `L=10`, both primitive, not rotations. Profile `[2,2,2,2,2,9,9,9,9,10]`, so `e_(1)=2 < d_log(10)=2.5648`, `e_(2)=2 < d2_log(10)=3.4741`; hence in `E_2^2(10)`. `beta = 5*F^2 + 4*F^9 + F^10 = 0.40616241844954964` (in `(0.405,0.5)`). Two mutation positions at best alignment `r=0` are `[7,8]`. Best alignment is not unique (`r=0,2,4,6,8` tie at distance 2) — the note correctly disclaims uniqueness and uses "any best alignment".
   - W4: `S="CAAAAAAAAAAAAAAAAA"`, `g="GGAAAAAAAAAAAAAAAA"`, `L=18`, both primitive, not rotations. Profile `[2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]`, so `e_(1)=2 < d_log(18)=3.0332`, `e_(2)=2 < d2_log(18)=3.9809`; hence in `E_2^2(18)`. `beta = 2*F^2 + 16*F^3 = 0.5328081922256447 > 1/2`. Two mutation positions at `r=0` are `[0,1]`. Best alignment not unique (`r=0,1` tie).
   - Margin arithmetic: `gamma = 0.5-beta(W3)=0.09383758155045036`, `2*gamma^2=0.017610983422474843`, so `m >= ln(4k/delta)/0.01761` matches the note.

3. **Imported-claim sanity (source consistency).**
   - The V2 beta-union form used in (a) is a direct relaxation of `tournament-bl-sep-506.md` Lemma V2: V2 proves `Pr[sum_{j in E_theta} X_j <= 0] <= f^{e_theta}` per rotation and unions over rotations; without the separation lower bound this is exactly `sum_theta f^{e_theta}=beta(g,S)`. The note states this as "read without the separation simplification" — mathematically sound.
   - Hoeffding majority-vote bound is standard and matches Lemma C form (`exp(-2*gamma^2*m)`).
   - Vote/cost model (`O(L^2)`, ties to S) is consistent with tournament-bl-sep-506.md.

4. **Scope/cost audit.**
   - Scope is explicitly narrow: "one proved certificate subclass + one explicit obstruction/witness; not Lean-checked; no milestone 2 closure claim." The note also states "Does not give a fast contest for all of E2^2(L), does not close E2(L), does not close U_BL, and does not prove any general lower bound or milestone 2 completion." This is appropriate.
   - The W4 obstruction is correctly labeled as a certificate obstruction (V2-beta bound fails), not an actual vote-failure claim.
   - Cost claim `O(m L^2)=O(L^2 log(k/delta)/gamma^2)` matches m and per-vote cost.

## Caveats (non-blocking)

- **C1 (provenance/citation):** the note cites `bl-e2-onemutation-contest-certificate-506.md` as "merged on optimal-noisy" and `bl-balanced-logclose-contest-residual-506.md` as "origin/optimal-noisy", but neither file is present in this audit worktree (`origin/optimal-noisy` base) nor in the source worktree. The note is self-contained for the formulas/definitions it uses (`E_2(L)`, `d_log`, `d2_log`, profile/beta), so the mathematical claims are checkable; the citation is locally unverifiable.
- **C2 (SEP* naming):** "SEP*-certified (beta>0.405)" is used as a contrast label but SEP* is not defined in this note or in the locally available tournament-bl-sep note. The actual verified condition is `beta(W3)>0.405` and `beta(W3)<0.5`; this is unambiguous.
- **C3 (Monte Carlo is sanity only):** verifier check [D] is an empirical sanity bound (`err <= beta+0.10` and `<0.20` on two fixed witnesses, N=4000). The note labels it "sanity only" — correct.

## Audit conclusion

The mathematical/computational claims audited are correct and the scope is appropriately narrow. PASS for the stated certificate/obstruction claim only; not a milestone 2 closure, not a general lower bound, not a U_BL/E2(L) closure.
