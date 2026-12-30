# Audit: BL-balanced O3 three-block witness certificate (#506 M2, `epsilon = 1/20`)

Status: **independent audit note; PASS after repairs.** No closure claim.
2026-12-30, written against `origin/optimal-noisy` (audit branch
`research/506-s51-bl-balanced-o3-witness-cert-audit-20261230`).

Audited target (research packet):
`bl-balanced-o3-witness-cert-506.md` and
`verify_506_bl_balanced_o3_witness_cert.py`, commit `2f249a1bd`
(`research/506-s51-bl-balanced-o3-witness-cert-20261230` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_witness_cert_506`).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
exactly `epsilon=1/20`.

## Verdict

| # | Check | Verdict |
|---|---|---|
| 1 | Parameters/scope: O3a/O3b (`S_50661`,`S_50662`), `L=1000`, `h=7000`, `k_S=39`, `b=13`, cols `100,450,800`, anchors `2000,3500,5000`, `epsilon=1/20` | **PASS** |
| 2 | Finite witness claims: primitive, `c(F_i)=1`, one-column near-copy differences with cyclic advance, `c(F_i^(j))=1`, min contiguous `k_S`-mer count `=3`, `c(P_i)=1=c(F_i)` with same anchor | **PASS** (after R-O3WC-1) |
| 3 | Exhaustive two-block non-certificate check over `D_full` (`d>=k+1`) gives minimum count `2` for both instances; no contiguous `k_S`-mer certificate | **PASS** |
| 4 | Placement/cost counts and fixed-span arithmetic | **PASS** (after R-O3WC-2) |
| 5 | Scope/non-claims explicit: no complete O3 family, no lower bound, no M2 closure, no other noise rates, no complete proposer | **PASS** |
| 6 | Original verifier + independent audit verifier pass; `--mutate` caught by both | **PASS** |

**Overall verdict: PASS after repairs R-O3WC-1, R-O3WC-2.** The finite witness is
defensible for the two explicit instances only. No complete O3 family, no lower
bound, and no milestone-2 closure is claimed or implied.

## R-O3WC-1 (moderate): anchor identity / absolute offsets

The original note described `P_i` as blocks `F_i[94,107), F_i[444,457),
F_i[794,807)` but then gave "equivalent" natural offsets `(0,350,700)` relative
to start `94`; the original verifier used the normalized offsets
`(0,350,700)`. This normalized pattern has count 1 but its cyclic anchor is
`94`, not `0`, so it certifies window `O3i[94,1093)` rather than
`F_i = O3i[0,999)`. The original verifier checked only count equality
`c(P)=c(F)=1`, not anchor identity.

Repair (applied in the audited packet, commit `506da8089` (this chain; synced from audited packet)):
use absolute window offsets `(94,444,794)` for the sub-pattern of `F_i`,
clarify the note, and add an explicit anchor-identity check in the verifier.
Independent check confirms `P_0` anchors = `F` anchors = `{0}` for both
instances.

## R-O3WC-2 (minor): D_full count boundary

The note stated two-block full-family totals `C(962,2)=462241` / `961` per end,
which corresponds to nonnegative gaps (`d>=k`, adjacent blocks allowed). The
exhaustive verifier and `D_full(k)={k+1,...,lambda}` use strict gaps
(`d>=k+1`), giving `C(961,2)=461280` total / `960` placements ending at window
end `lambda`. The adjacent `d==k` cases are contiguous `k`-mers, already
covered by the min-`k`-mer check (`>=3`), so the exhaustion is still complete
for `D_full`. Repair (commit `8504a9143` in this chain (synced from audited packet)):
align note and verifier counts with `D_full` and state the boundary.

## Independent checks performed

- Reconstructed `O3a/O3b` independently from seeds `50661/50662` with the note's
  deterministic construction; confirmed `klog(7000)=39` by power witnesses
  (`5^39 <= 4^39*7000 < 5^40`).
- Confirmed primitivity, `c(F_i)=1`, `c(P_i)=1`, and anchor identity
  (`{0}`) by naive anchor scan and independent bitmask count.
- Confirmed each near-copy differs from `F_i` only at its variant column by the
  one-step cyclic `A,C,G,T` advance and has count 1.
- Confirmed min contiguous `k_S`-mer count is 3 (bitmask, with naive spot
  checks).
- Exhaustive two-block check over all `D_full` members (`d=k+1..lambda`,
  `s=0..lambda-d`, 461280 members): minimum count 2 for both instances; minimum
  witness spot-checked by naive anchor comparison.
- Confirmed combinatorial identities and fixed-span counts
  (`d1=363`, `d2=713`, `287` offsets, `287 <= L`).
- Confirmed scope/non-claim phrases and relative links resolve.

## Scope / non-claims (unchanged)

This audit does not claim a complete O3 family, a length-blind affine proposer,
a full M2 algorithm, any other noise rate, any lower bound, or milestone-2
completion. It only audits the two explicit finite witness instances.

## Evidence

- Original verifier (repaired): `python3 -I docs/research/verify_506_bl_balanced_o3_witness_cert.py` (OK) and `--mutate` (4/4 caught).
- Independent audit verifier: `python3 -I docs/research/verify_506_bl_balanced_o3_witness_cert_audit.py` (OK) and `--mutate` (5/5 caught).
- `python3 scripts/check-research-docs.py` passes.

## Files

- Audited: `docs/research/bl-balanced-o3-witness-cert-506.md`
- Audited verifier: `docs/research/verify_506_bl_balanced_o3_witness_cert.py`
- Audit note: `docs/research/bl-balanced-o3-witness-cert-audit-506.md`
- Audit verifier: `docs/research/verify_506_bl_balanced_o3_witness_cert_audit.py`
