# Audit: proof hygiene constants / K_M packet (#506, M2, exactly `epsilon = 1/20`)

Status: **independent audit note; PASS with minor repairs (no closure claim).** 2026-12-31, auditing packet commit `092fa721f121d5ef9dfe294d1b15b9f672d99448` (`research/506-s51-proof-hygiene-constants-km-20261231`) against `origin/optimal-noisy` base `6950bc2d8` / tip `733e913d0500cb778632bbd930d8daa9b1807419` (read-only context). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit does not change any merged theorem, does not claim milestone 2, and does not consider other noise rates.

## Audited packet

- Note: `docs/research/proof-hygiene-constants-km-506.md` (packet commit `092fa721f`).
- Verifier: `docs/research/verify_506_proof_hygiene_constants_km.py` (packet commit `092fa721f`).
- Packet claim: explicit algebraic constants for the separated/bounded-ambiguity/gap-marker rows cited in [list-completeness-map-506.md](list-completeness-map-506.md), and a quantified `K_M` modular-operation bound from [tournament-bgl-506.md](tournament-bgl-506.md) Lemma M / Guard M, at exactly `epsilon=1/20`.

## Checks performed

1. **Packet verifier run (reproduced).** Extracted `verify_506_proof_hygiene_constants_km.py` from `092fa721f` and ran:
   - `python3 -I /tmp/verify_506_proof_hygiene_constants_km.py` -> `OK: 216349 checks passed (A-E)`.
   - `python3 -I /tmp/verify_506_proof_hygiene_constants_km.py --mutate` -> forced failure detected (`MUTATION DETECTED (216350 checks, 1 fails including forced)`), exit 0 as designed.
2. **Scope lock.** Confirmed [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is present and unchanged in meaning (epsilon=1/20 only, no other rates, no closure claim). Packet note cites scope lock and states no milestone-2/closure claim. No forbidden overclaim phrases found.
3. **Source-anchor constant match (manual + audit verifier).**
   - Separated length certificate ([separated-length-certificate-506.md](separated-length-certificate-506.md)): source states `m = 2^18 L^3`, `g = t+2`, guard `(m+1)g <= n1`, `n1 = floor(n/2)`; packet uses these exactly. The algebraic ceiling `2*(2^18+1/8)*(5/3)=873813.75 <= 873814` is correct. The second-block guard domination (`(m+1)g >= 97*h_hat*(u+2+b_{h_hat})`) matches the source's stated stronger form.
   - Bounded-ambiguity length certificate ([bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)): source states `Q <= 6`, `C_Q = 2^28 (Q+1)^2`, `m = C_Q L^3`, `g = t+2`, guard `(m+1)g <= floor(n/2)`; packet matches. The Q=1..6 table values (C_Q, C_alg, c_q ranges) recompute exactly.
   - Gap-elimination markers ([gap-elimination-markers-506.md](gap-elimination-markers-506.md)): source states `m_j=512 R^2 L^2(t+j+8)`, `R=8`, `V=90R^2+100`, `m=2^14 V L^3`, `g=t+4`, `m_rec = 512 R4^2 L^2 (t+ceil(log2(8L))+8)`, `R4=16`, `K=4+16 s_max+64 binom(s_max,2)`. Packet coefficients match (`32768`, `V=5860`, `96010240`, `131072`). Budget totals recompute.
   - Tournament BGL / Lemma M ([tournament-bgl-506.md](tournament-bgl-506.md)): source states `K_M h^4` cost, `need = 2h + h ceil(log2 h) + 1`, `X <= 8(h log2 h + 2h) + 64`, at most `3h + 20` primes for `h <= 20000`, and explicitly says `K_M` is not quantified. Packet's quantified modular-op bound is consistent with this source argument and is honestly marked as checked to `h<=20000` / model-dependent (`C_word(c0)` left symbolic).
   - List-completeness map ([list-completeness-map-506.md](list-completeness-map-506.md)): the three cited rows exist with the cited statuses (`about 2^20/c_B` separated session-45 audit row; `absolute` bounded-ambiguity session-45 audit row; `absolute (n >= C L^3 t, paid by X5(2))` gap-elimination session-46 review row). Packet's comparison to `2^20/c_B` is numerically directionally right (873814 < 1048576).
   - c_B / X5(2): `v5=45472/855`, `c_B = ln 2 / (684*v5)`, numeric range `1.9e-5 < c_B < 1.91e-5` match [tournament-bgl-506.md](tournament-bgl-506.md) and the cited X5(2) formula.
4. **Independent audit verifier.** [verify_506_proof_hygiene_constants_km_audit.py](verify_506_proof_hygiene_constants_km_audit.py) rechecks the algebraic constants, source anchors, scope/no-closure markers, and independently recomputes the Lemma M finite bound to `h<=20000`.

## Verdict

**PASS (minor repairs, non-blocking).**

The packet's extracted constants match the cited source notes, the packet verifier passes, scope is locked to #506 M2 epsilon=1/20, and there is no milestone-closure or overclaim.

## Minor repairs (non-blocking)

- **R-PHKM-A1 (wording precision).** The note states `N_mod(h) <= ... <= 33*h^4 for every h >= 2 (checked for 2 <= h <= 20000 ...)` and concludes `K_M <= 33*C_word(c0) uniformly in h>=2`. The evidence provided is a finite check to `h=20000` plus the source asymptotic argument; the note should say "checked for `2 <= h <= 20000`; asymptotically O(h^4) by the cited source argument" or give the asymptotic upper bound explicitly. This does not affect the reported 20000-range evidence or the model-dependent `C_word(c0)` caveat.
- **R-PHKM-A2 (citation label).** "row 29 / LC-K" is an informal handover label; the list-completeness map has no literal row 29. The actual source is explicit and correct (tournament-bgl Lemma M / Guard M; list-completeness-map §3.6 context). Consider replacing "row 29 / LC-K" with "Guard M / Lemma M (tournament-bgl; LC-K context)".
- **R-PHKM-A3 (verifier scope note).** The packet verifier checks the gap-marker selection/recurrence algebra on finite L ranges (`L<=499`/`300`) and the bounded-ambiguity/separated guards on finite ranges (`L<=199`/`499`), while the note states the resulting formulas generally. The algebra is straightforward and the finite checks are consistent; a short "finite witness, algebraic bound" note in the verifier header would make the evidence class explicit.

## Evidence

- `python3 -I /tmp/verify_506_proof_hygiene_constants_km.py` (packet verifier, extracted from 092fa721f): PASS, 216349 checks.
- `python3 -I /tmp/verify_506_proof_hygiene_constants_km.py --mutate`: mutation detected.
- `python3 -I docs/research/verify_506_proof_hygiene_constants_km_audit.py`: PASS.
- Manual source-anchor comparison as listed above.

## Ledger

- Question: Is the 092fa721f proof-hygiene constants/K_M packet (#506 M2, epsilon=1/20) mathematically consistent with cited source notes, scope-locked, and non-overclaiming?
- Result: PASS with minor non-blocking wording/citation/evidence-scope repairs (R-PHKM-A1..A3). Constants and formulas match the cited separated/bounded-ambiguity/gap-marker/tournament-bgl sources; packet verifier passes and mutation detects.
- Epistemic class: independent audit of a research proof-hygiene note; finite verifier recomputation + source-anchor comparison. Not a Lean proof, not milestone closure.
- Assumptions: scope lock in joint-input-linear-goal-506.md; cited source notes on origin/optimal-noisy (6950bc2d8/733e913d0 context) are the intended references; packet verifier executed as extracted from commit 092fa721f.
- Evidence: commands above; audit verifier in this directory.
- Failed approaches: none needed; no source-note re-proof attempted.
- Recommended next packet: apply R-PHKM-A1..A3 as a small hygiene follow-up if desired; optionally replace the map's judgemental/absolute row entries with these explicit constants (separate audited edit, per packet recommendation). No M2 closure claim.
