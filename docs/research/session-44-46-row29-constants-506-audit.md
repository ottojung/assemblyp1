# Audit: session-44/46-row29 explicit constants hygiene note (#506 M2)

Status: independent audit note (proof-hygiene), not Lean-checked. 2026-12-31.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, M2 only). No M2 closure claim.

Audited commit: `20e306c3c862fe9e897da39218a3418d5cd23363` (`docs: record
explicit constants for rows 44-46 and row 29 (#506 M2)`), on worktree
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/constants_hygiene_506`.

Audited files:
- `docs/research/session-44-46-row29-constants-506.md`
- `docs/research/verify_506_session_44_46_row29_constants.py`

Source notes checked against (all present on `origin/optimal-noisy` /
this worktree):
- `docs/research/medium-and-dominant-runs-506.md` (Theorem RM / Proposition
  SC-RM / §3.2, audited PASS R-MD-1..R-MD-5)
- `docs/research/full-length-marker-proposer-506.md` (Theorem FM /
  Proposition RB / §4/§8, audited PASS R-FM-1..R-FM-7)
- `docs/research/monotone-lap-cq-506.md` (R-MLC-1 explicit C_Q)
- `docs/research/monotone-lap-certificate-506.md` (row 29 source)
- `docs/research/const-rows-44-46-506.md` (prior extraction)
- `docs/research/list-completeness-map-v2-506.md` (row 29/44-46 table)

## Verdict

**PASS (defensible as a proof-hygiene constant record).** The committed note
consolidates already-audited explicit constants without claiming new theorem
closure, label change, or M2 closure. The arithmetic identities/formulas it
states match the cited source notes/verifiers. The original verifier passes and
its `--mutate` suite detects all 13 mutants. No M2 closure claim is made.

## Checks performed

1. **Original verifier:** `python3 -I docs/research/verify_506_session_44_46_row29_constants.py` -> `OK`.
2. **Original mutation suite:** `python3 -I docs/research/verify_506_session_44_46_row29_constants.py --mutate` -> all 13/13 mutants detected.
3. **Source cross-check (rows 44-45):** matched `medium-and-dominant-runs-506.md`
   lines for Theorem RM / Proposition SC-RM: `c_RM = 6 x 10^10`; exact max
   `5.77500 x 10^10` at `(L,j,k)=(404,1,30)` (`h_min=405`, `k=k_S=30`); ratio
   `1.0819` to XREP-R (`5.775005e10/5.33806e10 = 1.0818546...`, arithmetic
   exact); majorant `G(42)=1.468 x 10^10` for `H>=12800`; tail below `2 x 10^-7`
   at `k=400`; meter ` (2/3)*52500*16*4*36*rho*0.6932*14 = 8.25 x 10^8`
   (`rho=3307/3136`, precise 8.25268464e8); block failure
   `2^-9 + 2*2^-12 = 10*2^-12`; amplification `(40/4096)^(g/2) <= 2^(-1.66*u)`;
   time `O(nL+L)`.
4. **Source cross-check (row 46):** matched `full-length-marker-proposer-506.md`
   Theorem FM / Proposition RB / §8: `c_FM = 1.25 x 10^12`; exact max
   `1.2070 x 10^12` at `L=414`; majorant `M(2 x 10^5)=7.42 x 10^10`, term form
   `a (ln L)^j (ln ln L)^i L^(-q)`, `q>=0.77`, `j<=6`, decreasing when
   `q ln L > j+1`; block failure `2^-12 + 2^-12 + 2^-11 = 2^-10`;
   amplification `2^g*2^(-5g) <= 2^(-2u)`; `R(46)=80.941... <= 89.8`; time
   `O(nL+L)`, at most `3 nL`.
5. **Source cross-check (row 29):** matched `monotone-lap-cq-506.md` formula
   `K_Q := 8*Q^2*16^Q + 2`, `C_Q(Q) := 160000*K_Q`; derivation guards
   Bernstein `C>=122880`, short-pattern Chebyshev `C >= 458752*K_Q/3`,
   large-gap `C >= 28672/3`. Representative values Q=1,2,4,6 arithmetic checked.
6. **Map-v2 cross-check:** row 29 displayed as `absolute` (matches note's
   "map-v2 table still displays `absolute`"); rows 44/45 show `6 x 10^10`;
   row 46 shows `1.25 x 10^12`.
7. **Scope:** note states "No M2 closure claim" and limits itself to constant
   consolidation; no leaf labels/status rows changed.

## Findings

### R-C44529-1 (low, source-display typo, not a defect in audited commit)

`monotone-lap-cq-506.md` displays `C_Q(4)=1,342,177,280,000`, but the formula
gives `C_Q(4)=160000*(8*4^2*16^4+2)=160000*8,388,610=1,342,177,600,000` (delta
`+320,000`, i.e. the source dropped the `+2` in `K_Q(4)`). The audited commit
records the correct value `1,342,177,600,000`; its verifier also asserts the
correct value. This is a pre-existing display typo in the cited source note,
not introduced by commit 20e306c3c.

### R-C44529-2 (low, hygiene limitation already disclosed)

The original verifier (block F/G) checks source-file existence and note token
presence but does not mechanically recompute row 44/46 maxima/majorants from the
source formulas (it records/imports them, as declared). The note labels these as
`[numerical, source verifier ...]` / imported, which is honest. The independent
audit verifier below adds direct arithmetic cross-checks for the constants and
formulas stated in the note but likewise does not rerun the source D/E
searches.

## Non-claims

- No M2 closure claim.
- No claim that the source numerical maxima/majorants were independently
  rederived from scratch here (they are source-audited and cross-checked by
  value/formula).
- No claim about rows 19-24 beyond the note's explicit "outside this packet's
  extraction target" record.
- No Lean formalization claim.

## Verification

```sh
python3 -I docs/research/verify_506_session_44_46_row29_constants.py
python3 -I docs/research/verify_506_session_44_46_row29_constants.py --mutate
python3 -I docs/research/verify_506_session_44_46_row29_constants_audit.py
python3 -I docs/research/verify_506_session_44_46_row29_constants_audit.py --mutate
python3 scripts/check-research-docs.py
```
