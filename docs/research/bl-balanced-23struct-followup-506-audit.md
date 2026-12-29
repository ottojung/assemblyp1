# Audit: `B = L` balanced `(2,3)` transposition follow-up (exactly `epsilon = 1/20`)

**Audit target:** commit `60ceed833495fde2f4f9f86b074a6199ce650b8d`
(`research/506-s51-bl-balanced-23struct-followup-20261229`,
"506: B=L (2,3) transposition follow-up (adjustment constraint + search)").
**Audit branch:** `research/506-s51-bl-balanced-23struct-followup-audit-20261229`
(based on the target commit). **Auditor:** Iceman Free (OpenCode).
**Date:** 2026-12-29.

Scope lock (audited against):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) —
exactly `epsilon = 1/20`, `B = L >= 4` (`4 | L`), primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rates, no
general lower bounds, no milestone completion claim.

## Files in target commit

- `docs/research/bl-balanced-23followup-506.md` (225 lines)
- `docs/research/verify_506_bl_balanced_23followup.py` (595 lines, stdlib only)

Naming note (non-blocking): the task prompt named the files as
`bl-balanced-23struct-followup-506.md` / `verify_506_bl_balanced_23struct_followup.py`,
but the actual commit uses `bl-balanced-23followup-506.md` /
`verify_506_bl_balanced_23followup.py` (missing `struct`/underscore in
the note name). The audit follows the actual committed files; this audit
note uses the task-requested filename.

## Checks run

| Check | Command | Result |
|---|---|---|
| Verifier | `python3 -I docs/research/verify_506_bl_balanced_23followup.py` | `OK (450 checks)` exit 0 |
| Mutation | `python3 -I docs/research/verify_506_bl_balanced_23followup.py --mutate` | `MUTATION FAIL (1 bad cases): wrong D_S adjustment accepted` exit 1 |
| Research-doc integrity | `python3 scripts/check-research-docs.py` | `research documentation integrity checks passed` exit 0 |

Independent spot-check (stdlib, same formulas, reproduced in audit session):
- Exhaustive `L=8` canonical balanced-primitive transposition search:
  192 `(2,3)` hits, structures `(0,0,5):96`, `(1,1,4):96`, one distinct
  profile `(2,3,6,7,7,7,8,8)`, one distinct beta `0.1054506118`.
  Matches note.
- Sampled `L=12` (`n_S=120`, seed `1201`, screened): 2 hits,
  `(1,1,4)` beta `0.1050665856` profile `[2,3,6,7,10,11,11,11,11,12,12,12]`,
  `(0,0,5)` beta `0.1045775339` profile `[2,3,7,8,10,10,11,11,11,11,12,12]`;
  max beta `0.1050665856`. Matches note.

## Checklist

- [x] **Scope lock / epsilon:** title and body state "exactly `epsilon = 1/20`";
  scope lock linked to `joint-input-linear-goal-506.md`; no other noise rates.
- [x] **No witness/closure claim:** status says "no non-`SEP*` witness found;
  not Lean-checked; no milestone 2 closure claim". Section 4 explicitly
  disclaims witness/existence proof/C-e2/BAL-BL-SEP/O1 closure/milestone 2
  closure/general lower bound/other rates/Lean. Ledger consistent.
- [x] **O1/L_cp caveat present and correct:** Section 0 states O1 is the
  `B=L` contest-residual obstruction and that non-`SEP*` alone is not
  residual membership; O1 still requires `L > L_cp(C,k)` and
  residual-menu/singleton-fibre context. Section 3 repeats the full
  obligation list and the "non-`SEP*` alone is not residual membership"
  caveat. Matches `bl-balanced-residual-506.md` as cited.
- [x] **Search ranges/claims match verifier:** exhaustive `L=8` canonical
  balanced-primitive `S` (all transpositions) reported as 192 hits,
  96/96 structures, beta `0.1054506118` — confirmed by verifier output
  and independent spot-check. Sampled larger-`L` table matches verifier
  output exactly (`L=12: 120 S, 2 hits, (1,1,4),(0,0,5)`;
  `L=16: 60,0`; `L=20: 60,0`; `L=60: 20,0`; `L=72: 15,0`).
  Max `L=12` beta `0.1050665856` confirmed.
- [x] **Adjustment-constraint claim (Section 1) is mathematically sound:**
  for a transposition at `i!=j`, `rot_delta g` differs from `rot_delta S`
  only at `p_i=(i-delta)%L, p_j=(j-delta)%L`, giving
  `e_delta = D_S(delta) + d(p_i)+d(p_j)`, `d(p) in {-1,0,1}`.
  With `D_S(delta)>=4` (balanced floor, primitive `S`, `delta!=0`) this
  yields `e_delta>=2` and the enumerated `e_delta==3`/`==2` cases.
  Verifier check D exhaustively enumerates the integer cases (45 case
  triples + 2 set-equality checks = 47 checks) consistent with the claim.
- [x] **Structure formulas consistent with 23struct:** feasible `(2,3)`
  set `{(0,0,5),(1,1,4)}` and `(3,3)` set
  `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` are hard-coded and checked in
  verifier A and match the cited 23struct note.
- [x] **Phi thresholds cited correctly:** `Phi(56,2,3) > 0.40` not claimed;
  verifier asserts `Phi(56,2,3) <= 0.40` and `Phi(60,2,3) > 0.40`,
  matching "certifies ... through L=56; first Phi-uncertified (2,3)
  length is L=60".
- [x] **Pinned `m=39` regression present:** verifier E checks
  `(e1,e2)=(2,2)`, `D_g(4)=4`, `D=4`, `(k,s)=(0,0)`, beta > 0.40.
- [x] **No overclaim on sampled search:** note labels sampled ranges as
  "negative evidence only", states it does not prove absence at `L>=60`,
  does not cover non-transposition realizations, and does not prove
  absence for larger structured families. Consistent.
- [x] **Epistemic classes separated:** proved (adjustment constraint,
  integer case split, O1-composition caveat) vs numerical/finite search
  evidence are labeled distinctly in sections and ledger.
- [x] **Docs integrity:** `scripts/check-research-docs.py` passes.

## Minor observations (non-blocking, no repair)

- `o1_obligations()` is defined in the verifier but never called (dead
  code). It does not affect pass/fail.
- Check C prints but does not `fail()` on a hypothetical non-`SEP*` hit
  (unlike check B). The actual sampled result contains no such hit;
  adding a fail would be a defensive hardening, not a claim correction.
- Section 2b contains a slightly muddled parenthetical about
  non-transposition distance-2 realizations ("impossible for equal
  composition? no: ..."). The final conclusion is correct (distance 2
  with preserved composition is a transposition up to rotation), but the
  prose is confusing. No mathematical claim is wrong.
- Verifier check D confirms the integer case enumeration but does not
  empirically re-check the `e_delta = D_S(delta)+d(p_i)+d(p_j)`
  identity on concrete transposition examples; checks B/C do confirm the
  resulting structure/beta/profile properties on real hits.
- Note/commit metadata line `Commit: (this commit)` is a placeholder.

## Repairs

None.

## Verdict

**PASS.**

The committed note and verifier are within the #506 scope lock, make no
witness/closure/general-lower-bound/other-rate claim, include the
required O1/`L_cp`/residual-menu caveat, and their stated search ranges
and numeric claims are reproduced by the verifier and an independent
spot-check. The mutation hook fails as expected.

## Ledger

**Question:** Is commit `60ceed833495fde2f4f9f86b074a6199ce650b8d`
(`bl-balanced-23followup-506` note + verifier) mathematically/scopingly
sound as a finite research artifact?

**Result:** PASS. Verifier `OK (450 checks)`, mutation exit 1
(`wrong D_S adjustment accepted`), docs check pass. Exhaustive `L=8`
and sampled `L=12/16/20/60/72` claims reproduced; adjustment-case
enumeration and O1/L_cp caveats verified.

**Epistemic class:** audit of a proved-combinatorial + finite-search note.
This audit does not promote any claim to Lean-checked status and does
not close milestone 2.

**Assumptions:** scope lock in `joint-input-linear-goal-506.md`;
`epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre; balanced equal-composition transposition subclass as
stated.

**Evidence:** target commit `60ceed833495fde2f4f9f86b074a6199ce650b8d`;
`python3 -I docs/research/verify_506_bl_balanced_23followup.py` (`OK (450 checks)`);
`--mutate` exit 1; `python3 scripts/check-research-docs.py` pass;
independent spot-check reproducing `L=8` 192-hit/96-96/beta/profile and
`L=12` 2-hit structures/betas.

**Failed approaches:** none needed (no repairs).

**Recommended next packet:** follow the note's own recommendation only if
it stays inside #506: either a faster/larger sampled transposition
screen at `L>=60` with explicit O1-obligation reporting for any hit, or a
constructive `(3,3)`/larger-`e2` family attempt; do not treat non-`SEP*`
alone as residual membership.

**Branch:** `research/506-s51-bl-balanced-23struct-followup-audit-20261229`
**Commit:** (this audit commit)
