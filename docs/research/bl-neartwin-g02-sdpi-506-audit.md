# Audit: `B > L` near-twin g0=2 (L > 2.2e9) two-block — SDPI/Hellinger decomposition / obstruction (506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Audited branch `research/506-s51-bl-neartwin-g02-sdpi-20261229` at commit `c82bb34a600cbb7221583d4988ba39bb1e8329d5` ("Add M2 g0=2 SDPI/Hellinger obstruction note (#506)"). Audit branch: `research/506-s51-bl-neartwin-g02-sdpi-audit-20261229` (based on the audited commit). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setup / commands run

- `git fetch origin research/506-s51-bl-neartwin-g02-sdpi-20261229` (fetched).
- `git rev-parse FETCH_HEAD` = `c82bb34a600cbb7221583d4988ba39bb1e8329d5` (matches requested commit).
- `git switch -c research/506-s51-bl-neartwin-g02-sdpi-audit-20261229 FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi.py` → `OK` (table matched note).
- `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi.py --mutate` → `MUTATION FAIL`, exit 1 (TV-sufficient mutation caught).
- `python3 scripts/check-research-docs.py` → `research documentation integrity checks passed`.

## 2. Files audited

- `docs/research/bl-neartwin-g02-sdpi-506.md`
- `docs/research/verify_506_bl_neartwin_g02_sdpi.py`

Read for context (not modified): `docs/research/joint-input-linear-goal-506.md`, `docs/research/bl-neartwin-g02-largeB-506.md`, `docs/research/bl-neartwin-g02-channel-506.md`, `docs/research/bl-neartwin-g02-channel2-506.md`.

## 3. Checklist

| Check | Result | Notes |
|---|---|---|
| Scope lock (`epsilon=1/20` only, fixed regime/family/target) | PASS | Note states exactly `epsilon=1/20`, `lambda=14/15`, `K=lambda I+(1-lambda)Pi`, near-twin threshold `D_B(q_S,q_g) < kappa*L/B^3`, g0=2 two-block singleton-fibre family, unknown `B>=L>=2`; no other noise rates. |
| Constants | PASS | `lambda=1-4*eps/3=14/15`; `eta=P(out in {A,C}|src in {A,C})=58/60=29/30`; BSC crossover `delta=1/58` (57/58 vs 1/58 conditioned on visible); `mu=1-2delta=28/29`. Verifier also checks 4-ary per-coordinate BC `(sqrt(57)+1)/30` and `kappa` formula. |
| Erasure+BSC decomposition (Sec. 2) | PASS | For A/C source, visibility indicator `J` is source-independent with `P(i in J)=eta`; conditioned on visible, A/C channel is `BSC_{1/58}`; conditioned on `{G,T}` output is uniform on `{G,T}` independent of source. Therefore `(J,Z_J,R_{J^c})` is sufficient with `R_{J^c}` source-independent given `J`, giving the stated exact mixture identities `BC/H^2/TV(q_S,q_g)=E_J BC/H^2/TV(BSC_delta^{⊗J}p_{S|J},BSC_delta^{⊗J}p_{g|J})`. Verifier checks BC/H2/TV identities by exact 4-ary enumeration vs subset/BSC mixture for `(L,B)=(3,24),(4,24),(4,32)`. |
| Hellinger/TV lower-bound packaging (Sec. 3) | PASS | With `H^2=2-2BC in [0,2]`, `D_B=-ln(1-H^2/2) >= H^2/2`. Also `TV^2 <= 1-BC^2 = (1-BC)(1+BC) <= 2(1-BC)=H^2`, hence `H^2/2 >= TV^2/2`. Jensen gives `E_J TV(...)^2 >= (E_J TV(...))^2 = TV(q_S,q_g)^2/2`; A-count projection is a valid further data-processing lower bound. |
| D / TV / D_B scaling (Sec. 4) | PASS (repaired wording) | `TV(p_S,p_g)=(8L-8)/prod ~ 8L/B^2` from the D formula (`(4L-12 + 4L+4 + 8L-8)/2 = 8L-8`). Verifier confirms `D_B/TV^2` is `Theta(B/L)` and asymptotically `B/(16L)` (within 1% for `L=1000, B=10^6,10^7,10^8`), hence `D_B(p_S,p_g) ~ 4L/B^3`. The TV-only route gives `D_B(q) >= TV(q)^2/2`; even perfect TV preservation gives only `D_B(q) >= TV(p)^2/2 ~ (8L/B)D_B(p)`, a vanishing certifiable fraction. R-001 repaired a sign/wording error and a garbled crossing number in this paragraph. |
| Obstruction B / rho_k formula (Sec. 5) | PASS | Cites channel2 Fourier/L2 identity: `B_0=0`, `||K^{⊗L}D||_2^2 = sum_{k>=1} rho_k B_k`, `rho_k=((1+lambda^2)/2)^{L-k}(lambda^2)^k`, envelope `[lambda^{2L}, ((1+lambda^2)/2)^{L-1}lambda^2]` for `k>=1` (since `lambda^2 < (1+lambda^2)/2`). This is consistent with channel2 and is used only as a structural obstruction (explicitly not a proof that no signal-specific bound exists). |
| Small-L exact table (Sec. 6) | PASS | Reproduced by verifier: `(3,24),(4,24),(4,32),(5,40)` give the note's `D_B(clean/noisy/Acount)` and `TV(clean/noisy)` values; decomposition identity check passes on `L=3,4`; ordering `D_B(A-count) <= D_B(full) <= D_B(clean)`, `TV(noisy) <= TV(clean)`, `D_B(noisy) >= TV(noisy)^2/2`, `D_B(noisy) >= H2/2`. |
| No closure / no near-twin certificate | PASS | Note explicitly states: no uniform constant-factor lower bound, no proof such bound is false for this family, no proof/refutation of near-twin inequality for g0=2 family above crossing, no large-L/large-B Hellinger preservation theorem, no confirmed residual member, no closure of `B>L` residual, no closure of milestone 2, no general lower bound, no other noise rate, no Lean claim. |
| Verifier / mutation / docs checks | PASS | `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi.py` = `OK`; `--mutate` = `MUTATION FAIL` (exit 1); `python3 scripts/check-research-docs.py` = pass. |

## 4. Independent spot checks

- Recomputed erasure/BSC equivalence: for A/C source, BC of full 4-ary K marginals is `(sqrt(57)+1)/30 = 0.284983...`; erasure+BSC gives `eta*2*sqrt(57/58*1/58) + (1-eta)*1 = (29/30)*(sqrt(57)/29) + 1/30 = (sqrt(57)+1)/30` (same). Verifier checks the same identity.
- Recomputed crossing fraction: `8*L/B_cross = 8*kappa/6.1952 = 1.291366*kappa = 4.0842e-9` for `L=3e9` (`B_cross=6.1952*L/kappa=5.8761e18`, `2^62 < B_cross < 2^63`).
- Recomputed TV for `(L,B)=(3,24)`: `prod=22*18=396`, `TV=(8*3-8)/396=16/396=4/99=0.040404...` (matches table).

## 5. Repairs

- R-001 (wording/sign, repaired): Section 4 originally wrote `D_B(q_S,q_g)/D_B(p_S,p_g) <= TV(p_S,p_g)^2/(2 D_B(p_S,p_g)) ~ 8L/B` as if the TV route gave an upper bound on the actual ratio; it actually gives a lower-bound certificate of at most `(8L/B)*D_B(p_S,p_g)` (a vanishing certifiable fraction), while the actual ratio is not bounded above by this argument. The same paragraph also contained a garbled crossing number (`~4.9e-8*kappa`-scale). Repaired to state the certifiable-fraction meaning and the correct crossing value `8*kappa/6.1952 ~ 1.29*kappa ~ 4.08e-9`. The mathematical obstruction is unchanged and remains supported by the verifier's `tv_bound_ratio ~ 8L/B` check.

No other claim/constant/scope repair was needed.

## 6. Verdict

**PASS with repairs (R-001).**

The audited note's proved claims (erasure+BSC decomposition and BC/H2/TV identities, Hellinger/TV lower-bound packaging, TV-to-D_B scaling obstruction for the g0=2 family) are mathematically consistent with the stated model and are supported by the deterministic verifier and mutation check. The repaired wording fixes a sign/clarity error in the TV-route obstruction paragraph and a garbled crossing number; it does not change the obstruction or add any closure claim. The note keeps the scope lock (`epsilon=1/20` only) and makes no near-twin closure/certificate claim.

## 7. Ledger

- **Question:** Independently audit `research/506-s51-bl-neartwin-g02-sdpi-20261229` commit `c82bb34a600cbb7221583d4988ba39bb1e8329d5` (g0=2 erasure+BSC SDPI/Hellinger decomposition/obstruction note, `epsilon=1/20`).
- **Result:** Audit passes with one wording repair (R-001). Verifier and mutation check ran as claimed; core decomposition/inequality/scaling claims reproduced; no closure/near-twin certificate claim found.
- **Epistemic class:** audit / independent check of a small exact research note. No new theorem, no closure.
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family as stated; natural-log `D_B`; Hellinger convention `H^2=2-2BC`.
- **Evidence:** commands listed above (`verify_506_bl_neartwin_g02_sdpi.py` OK; `--mutate` exit 1; `scripts/check-research-docs.py` pass); manual recomputation of BC equivalence, crossing fraction, and TV example.
- **Failed approaches:** none needed beyond R-001 wording/number repair.
- **Recommended next packet:** follow the note's own recommendation only if still on-scope for milestone 2: seek a signal-specific (not modewise-universal) lower bound on `H^2(BSC_delta^{⊗J}p_{S|J},p_{g|J})` or on `D_B(q_S,q_g)` for this explicit two-block difference `D` (e.g. control BC directly on the 2L-point support via retained-coordinate/collision structure), aiming for a `c*L/B^3` scale; or prove a matching upper bound showing channel contraction can beat `kappa/4` on this family. Do not claim closure without such a proof.
- **Branch / commit:** `research/506-s51-bl-neartwin-g02-sdpi-audit-20261229` / (this audit commit).
