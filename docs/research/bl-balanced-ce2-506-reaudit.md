# Re-audit: repaired B=L balanced C-e2 certificate clarification (M2, #506)

**Verdict: PASS.**

Re-audit of the repaired C-e2 certificate clarification packet on
`origin/repair-bl-balanced-ce2-s51` at `f0671995` ("Repair B=L balanced C-e2
note (R-CE2-1..R-CE2-5, #506)"). Prior audit:
`docs/research/bl-balanced-ce2-506-audit.md` on
`origin/research/506-s51-audit-bl-balanced-ce2-20261228` (`f7d496b0`), which
returned PASS with minor repairs R-CE2-1..R-CE2-5.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, `n` iid uniform-start oriented
reads of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rates. No milestone 2
closure claim.

## Files audited

- `docs/research/bl-balanced-ce2-506.md` (at `f0671995`)
- `docs/research/verify_506_bl_balanced_ce2.py` (at `f0671995`)

Target commit attribution/signature (reported, not re-signed by this audit):
`f0671995`, author/committer `Otto Jung <otto.jung@vauplace.com>`,
`G?=U`, signing key `1BEDDF96D7B1BA2B`,
trailer `Co-authored-by: Iceman Free (OpenCode) <noreply@opencode.ai>`.
Base commit on target branch: `ca1a55c2` (original packet, audited previously).

## 1. R-CE2-1..R-CE2-5 applied correctly

**PASS.**

- **R-CE2-1 (premise-vs-implication wording):** applied. Section 2 title is now
  "The C-e2 premise is not universal (explicit obstruction/witness)";
  Proposition 2 states "the C-e2 premise fails on explicit balanced pairs";
  body states "They fail the C-e2 premise only..."; O-Ce2-universal states
  "The C-e2 premise is not universal..." and clarifies "the implication is
  correct but not always applicable"; ledger states "witnesses where the C-e2
  premise fails..." and "C-e2 is sufficient but its premise is not universal".
  The proved implication (Proposition 1) is unchanged and still clearly stated.
  No remaining "C-e2 fails/is false as a universal statement" ambiguity in the
  note.
- **R-CE2-2 (verifier [D] transparency, e1=1 conservative):** applied in note §3
  ("Verifier [D] fixes `e_(1)=1`, which is conservative for this non-forcing
  claim because larger `e_(1)` makes `S_lip` larger and the condition easier to
  satisfy") and in verifier [D] comment ("We fix e1=1 conservatively: larger e1
  makes S_lip larger, so satisfiability is easier"). Correct: for fixed m,D,L,
  `S_lip(m,e1,D;L)` is nondecreasing in `e1`, so satisfiability at `e1=1` implies
  satisfiability for any larger `e1`.
- **R-CE2-3 (prose/verifier parity for scan counts/maxima):** applied. Verifier
  now tracks `max_beta_ce2_fail` and pins: L=4 `ce2_fail == 3`,
  `max_beta_ce2_fail == 0.17563768783325967` (exact); L=8 `ce2_fail8 == 510`,
  `max_beta_ce2_fail8 == 0.16925829957720137` (exact); L=12
  `ce2_fail12 == 0` and `min_e2_12 >= 4`. Note §2/C/E updated to match: L=4
  "3 canonical pairs where the C-e2 premise fails ... max beta among
  premise-failing pairs 0.17564"; L=8 "510 canonical pairs where the C-e2
  premise fails ... max beta among premise-failing pairs 0.16926, attained at a
  pair with `e_2=2`, profile `[2,2,4,8,8,8,8,8]`; the explicit witness above has
  `e_2=2`, beta 0.16369". The pinned L=8 maximum matches the stated profile
  exactly (`beta([2,2,4,8,8,8,8,8]) = 0.16925829957720137`); the explicit
  witness profile gives `beta([2,2,6,6,8,8,8,8]) = 0.1636894291480105`. Both
  are premise-failing (`e_2=2 < d2_log(8)=3.273`).
- **R-CE2-4 (orbit-sum phrasing):** applied. §3 now reads "satisfiable with `D`
  as small as 1 or 2 for every divisor orbit size `m|L`..." (clear).
- **R-CE2-5 (derived-vs-imported wording):** applied. §3 now reads "Orbit-sum
  necessary condition (derived from imported orbit Lipschitz and balanced sum
  identity)"; the derivation is given inline and is algebraically correct.

No repair was misapplied.

## 2. Certificate/obstruction still correct; no scope drift/closure claim

**PASS.**

- Proposition 1 (C-e2 sufficiency) remains correct: for a non-rotation pair
  `e_(1)>=1`, decreasing `f^x`, `e_(j)>=e_(2)`,
  `beta <= f^{e_(1)} + (L-1) f^{e_(2)} <= f + (L-1) f^{d2_log(L)}` and
  `f^{d2_log(L)} = exp(-ln(1/f)*ln((L-1)/0.115)/1.255) <= 0.115/(L-1)` since
  `ln(1/f) >= 1.255`; hence `beta <= f + 0.115 < 0.40`.
- Proposition 2 witnesses remain correct (values independently recomputed):
  `f=0.284994481...`, `d2_log(4)=2.59816`, `d2_log(8)=3.27315`,
  `beta([2,2,4,4])=0.17563768783325967`,
  `beta([2,2,6,6,8,8,8,8])=0.1636894291480105`.
- Orbit-sum obstruction remains a non-forcing argument only (satisfiable small
  `D` exists for checked cases), not a closure claim.
- No scope drift: `epsilon=1/20` only, B=L balanced residual / C-e2 only, no
  other noise rates, no threshold/label changes.
- No closure claim: status line and §5 explicitly keep BAL-BL-SEP, B=L residual,
  Family I, and milestone 2 open; "not Lean-checked; no milestone 2 closure
  claim".

## 3. Verifier run and non-vacuity

**PASS.**

Run from target-branch file (extracted from `f0671995`):

```text
python3 -I /tmp/opencode/verify_506_bl_balanced_ce2.py
OK (48149 checks)
```

Mutation:

```text
python3 -I /tmp/opencode/verify_506_bl_balanced_ce2.py --mutate
FAIL 4/48149
 - A C-e2 algebra bound<0.40 L=8 bound=1.040857617481915
 - B beta <= 0.40 L=8 beta=0.41
 - C L=4 no beta>0.40 1
 - D orbit-sum satisfiable L=8 m=8 target=48 Dmax=5
```

Non-vacuity: [A] checks constants/identities and C-e2/C-e1 algebra over 10 `L`
values; [B] checks both explicit witnesses (primitivity, balance, rotation,
profile, beta, sum identity, Q, compositions); [C] exhaustive balanced
canonical-rep scans (L=4: 15 pairs, 3 premise-failing, max beta among them
0.17563768783325967; L=8: 48516 pairs, 510 premise-failing, max beta among them
0.16925829957720137) plus deterministic L=12 sample (19900 pairs, 0
premise-failing, min `e_2=4`); [D] orbit-sum satisfiability for 7 `L` values
across all divisor orbit sizes with `e1=1` fixed conservatively; [E]
synthetic/profile contrapositive and exhaustive L=8 contrapositive consistency.
The +3 check-count increase over the prior audit (48146 -> 48149) corresponds to
the R-CE2-3 parity pins.

## 4. `check-research-docs.py`

**PASS.**

```text
python3 scripts/check-research-docs.py
research documentation integrity checks passed
```

Also passed when the two target files were temporarily placed into
`docs/research/` on a clean `origin/optimal-noisy` worktree (files removed
afterward).

## Remaining repairs

None blocking. One very minor residual (non-blocking, not required):

- **R-CE2-6 (very minor, docstring wording):** verifier module docstring line 8
  still says "find C-e2 failures..." while the repaired note/check messages use
  "C-e2 premise failures". Harmless and consistent in meaning, but could be
  aligned if the file is touched again.

## Ledger

**Question:** Re-audit the repaired B=L balanced C-e2 certificate clarification
packet (`origin/repair-bl-balanced-ce2-s51`, `f0671995`) and confirm R-CE2-1..5.

**Result:** PASS. R-CE2-1..R-CE2-5 are applied correctly. The C-e2 sufficiency
proof, explicit premise-failure witnesses, and orbit-sum non-forcing obstruction
remain mathematically correct and within scope. No closure claim and no scope
drift.

**Epistemic class:** audit (review of repaired proved elementary implication,
explicit finite witnesses, and finite/arithmetic checks). No new theorem claim.

**Assumptions:** scope lock in `joint-input-linear-goal-506.md`; audit performed
against target files extracted from `origin/repair-bl-balanced-ce2-s51`
(`f0671995`); local execution on `marceline-dev`.

**Evidence:** `python3 -I /tmp/opencode/verify_506_bl_balanced_ce2.py` -> `OK
(48149 checks)`; `--mutate` -> `FAIL 4/48149` (expected); independent value
recomputation (`d2_log(4/8)`, witness betas, L=8 max-premise-failure profile);
`python3 scripts/check-research-docs.py` -> pass (including with target files
present).

**Failed approaches:** none (audit only).

**Recommended next packet:** proceed to the next Family-I balanced residual packet
(search for an actual balanced non-SEP* witness, or prove a stronger full-profile
certificate beyond the 2-term C-e2 truncation). If the C-e2 files are touched
again, optionally align the verifier docstring "C-e2 failures" -> "C-e2 premise
failures" (R-CE2-6).

**Branch:** `research/506-s51-reaudit-bl-balanced-ce2-20261228`
**Commit:** (this audit commit)
