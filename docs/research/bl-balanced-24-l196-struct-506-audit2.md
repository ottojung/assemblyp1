# Independent audit 2 of the balanced (2,4) L>=196 D=4/5/6 structural note (#506 milestone 2)

Verdict: **PASS**

Status: **independent audit/confirmation**, session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l196-struct-audit2-20261229`, based on
`origin/research/506-s51-bl-balanced-24-l196-struct-audit-20261229` at
`eadf9f9344b0bbafc80f0c3e9ac2009102297518` (verified by
`git fetch origin research/506-s51-bl-balanced-24-l196-struct-audit-20261229`
then `git rev-parse FETCH_HEAD`). The audited research objects are the note
and verifier introduced by `8cd5ffdf5777ca32125fc432070ec4d70445f947` and
audited by `eadf9f9`:
`docs/research/bl-balanced-24-l196-struct-506.md` (280 lines) and
`docs/research/verify_506_bl_balanced_24_l196_struct.py` (644 lines).
This audit confirms the existing audit note
`docs/research/bl-balanced-24-l196-struct-506-audit.md`; I did not edit the
audited note or verifier.

Scope lock (unchanged):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2 only). Exactly
`epsilon = 1/20` symmetric substitution. Primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length
`L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. No other noise rates, no general lower bound, no milestone
completion claim.

## Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Branch/commit identity | PASS | FETCH_HEAD = `eadf9f9344b0bbafc80f0c3e9ac2009102297518` as requested; audited note commit is `8cd5ffdf`. |
| 2 | (2,4) intersection table / D=4,5,6 constraints | PASS | Independently re-derived: `D=e1+e2-2k+s=6-2k+s`, `0<=s<=k<=2`, balanced floor `D>=4` gives exactly `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`; excluded `(2,0,2),(2,1,3)` correct. |
| 3 | Cycle-partition extension D=4/5/6 | PASS | Partitions into parts >=2 are `{(4),(2,2)}`, `{(5),(3,2)}`, `{(6),(4,2),(3,3),(2,2,2)}`; matches note and verifier. |
| 4 | DNA D=5 realizability / binary caveat direction | PASS | Independent spot check: `w=TTAGTTGT`, `h=1`, `D=5`, partition `(5)`. D=5 is not parity-forbidden over DNA (`|A|>=3`); binary evenness is a separate true statement and is not used as a DNA obstruction. |
| 5 | Balance+composition stated as necessary, non-excluding | PASS | Note correctly says necessary modular/integer constraint; does not exclude listed partitions; no hidden exclusion claim. |
| 6 | No closure / no nonexistence claim | PASS | Status/§4/§5/ledger explicitly state no witness, no nonexistence/closure, no BAL-BL-SEP/O1/O2/O3/C-e2/milestone-2 closure, no general lower bound, no other noise rates. |
| 7 | O1/L_cp caveat preserved | PASS | §4 and ledger state "O1/`L_cp` residual obligations remain separate"; consistent with scope lock. |
| 8 | Phi / 4k threshold arithmetic | PASS | Independent check: `Phi(192,2,4)=0.39787735586995360257216512921315428427797816135680005613460621932379493727886518`, `Phi(196,2,4)=0.40447434548598176791754650066403267829959241959318601192730409764740590949282682`, `Phi(200,2,4)=0.41107133510200993326292787211491107232120667782957196772000197597101688170678847`; `b49=Phi(192,2,4)`, `b50=Phi(196,2,4)`, and `Phi(196,2,4)-b49>0` (tail term). |
| 9 | Original verifier pass | PASS | `python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py` => `OK (43585028 checks)`. |
| 10 | Mutation check | PASS | `python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py --mutate` => `MUTATION FAIL (1 bad case): D=5 was treated as parity-forbidden over DNA alphabet`, exit 1. |
| 11 | Research-docs integrity | PASS | `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`. |
| 12 | Existing audit note findings confirmed | PASS | Prior audit's F1-F3 are real but minor/non-fatal: F1 informal "Lemma 1" label for d2next floor fact (fact present, label not found); F2 ambiguous `(2,2)` token in §5 (could mean partition or row); F3 audited note ledger placeholder `Commit: (this commit)`. No mathematical correction required. |

## Explicit verdict

**Verdict: PASS.** The audited (2,4) `L>=196` `D=4/5/6` structural note and
its verifier are mathematically consistent at the stated finite/structural
level, scope-compliant (`epsilon=1/20` only), and make no closure or
nonexistence claim. The existing audit note's PASS conclusion and minor
F1-F3 findings are confirmed. No repairs applied.

## Repairs

None. (No R-... repair IDs issued; F1-F3 are minor editorial issues in the
audited note and do not affect the structural claims.)

## Evidence

Commands run in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_24_l196_struct_audit2`:

- `git fetch origin research/506-s51-bl-balanced-24-l196-struct-audit-20261229`
- `git rev-parse FETCH_HEAD` => `eadf9f9344b0bbafc80f0c3e9ac2009102297518`
- `git switch -c research/506-s51-bl-balanced-24-l196-struct-audit2-20261229 FETCH_HEAD`
- `python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py` => `OK (43585028 checks)`
- `python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py --mutate` => exit 1, `MUTATION FAIL (1 bad case): D=5 was treated as parity-forbidden over DNA alphabet`
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`
- Independent Python spot checks confirmed Phi(192/196/200,2,4), b49/b50, D=5 witness/partition, and (2,4) (k,s,D) table.

## Ledger

- **Question:** Is the existing audit of `research/506-s51-bl-balanced-24-l196-struct-audit-20261229` (commit `eadf9f9344b0bbafc80f0c3e9ac2009102297518`, auditing 24-l196-struct note/verifier at `8cd5ffdf`) correct, and does it carry an explicit PASS/FAIL verdict?
- **Result:** Confirmed PASS. The original audit's conclusions are correct; the note/verifier pass the requested checks; independent spot checks agree. This audit2 adds an explicit `Verdict: PASS` line.
- **Epistemic class:** [proved] for intersection table/cycle-partition enumeration; [proved/witnessed] for D=5 DNA witness and Phi/4k arithmetic spot checks; [finite evidence] for verifier execution (43,585,028 checks) and mutation exit behavior; [judgement] for overall audit verdict.
- **Assumptions:** Scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive pairs; imported balanced-floor/triangle/Phi/family facts as cited by the audited note.
- **Evidence:** Verifier + mutation + research-docs check outputs above; independent arithmetic/spot checks; existing audit note `docs/research/bl-balanced-24-l196-struct-506-audit.md`.
- **Failed approaches:** None needed; no mathematical repair required.
- **Recommended next packet:** Only if this line continues: target an explicit balanced (2,4) realization/obstruction for unobserved rows `(1,1,5)` or `(2,2,4)`, or a proof-level argument separating those rows; keep O1/`L_cp` and `L>=200` 4k-threshold realizability separate.
- **Branch:** `research/506-s51-bl-balanced-24-l196-struct-audit2-20261229`
- **Commit:** (this commit)
