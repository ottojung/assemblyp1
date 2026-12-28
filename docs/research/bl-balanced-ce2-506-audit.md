# Audit: B=L balanced C-e2 certificate clarification (M2, #506)

**Verdict: PASS (with minor repairs R-CE2-1..R-CE2-5).**

Audit of target branch `origin/packet-506-bl-balanced-ce2-s51` at `ca1a55c2`
("Add B=L balanced C-e2 certificate clarification (M2, #506)"), audited on
`research/506-s51-audit-bl-balanced-ce2-20261228` (based on `origin/optimal-noisy`).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, `n` iid uniform-start oriented
reads of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rates. No milestone 2
closure claim.

## Files audited

- `docs/research/bl-balanced-ce2-506.md` (117 lines on target)
- `docs/research/verify_506_bl_balanced_ce2.py` (305 lines on target)

Target commit attribution/signature (reported, not re-signed by this audit):
`ca1a55c2`, author/committer `Otto Jung <otto.jung@vauplace.com>`, `G?=U`,
signing key `1BEDDF96D7B1BA2B`, trailer
`Co-authored-by: Iceman Free (OpenCode) <noreply@opencode.ai>`.

## Checklist

### 1. C-e2 certificate/obstruction stated correctly and consistent with source notes

**PASS.**

- C-e2 is stated as: for a non-rotation pair,
  `e_(2)(g,S) >= d2_log(L) => beta(g,S) <= 0.40`, with
  `d2_log(L)=ln((L-1)/0.115)/1.255` (note §0/§1). This matches
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md) §3 certificate
  (C-e2): `e_(2)(g,S) >= d2_log(L)` sufficient for a non-rotation pair,
  `beta <= f^{e_(1)} + (L-1) f^{e_(2)} <= f + 0.115 < 0.40`.
- It is consistent with [bl-logclose-profile-506.md](bl-logclose-profile-506.md)
  §2(3)/§3 direct contrapositive: if `e_(2) >= d2_log(L)` then
  `beta <= f^{e_(1)} + (L-1) f^{e_(2)} < 0.285 + 0.115 = 0.40`.
- Proposition 1 proof is elementary and correct: `e_(1)>=1` for non-rotations,
  `f^x` decreasing, `f^{d2_log(L)} <= 0.115/(L-1)` follows from
  `ln(1/f) >= 1.255` (since `f^{d2_log(L)} = exp(-ln(1/f)*ln((L-1)/0.115)/1.255)
  <= exp(-ln((L-1)/0.115)) = 0.115/(L-1)`), hence
  `beta <= f + (L-1)*f^{d2_log(L)} <= f + 0.115 < 0.40`.
- The obstruction direction is correctly framed as "sufficient but not
  necessary / cannot close BAL-BL-SEP by itself", not as a refutation of
  BAL-BL-SEP. This is consistent with residual O1/O2/O3 remaining open.
- The orbit-sum necessary condition in §3 is algebraically correct: for balanced
  pairs `sum e_rho = 3L^2/4`; orbit sum <= `S_lip(m,e1,D;L)` and off-orbit sum
  <= `(L-m)L`, so `S_lip >= 3L^2/4 - (L-m)L = mL - L^2/4`. Its use as a
  non-forcing obstruction (satisfiable for small D) is a valid proof-route
  obstruction, not a closure claim.

### 2. Sufficient condition/witness clearly labeled and justified

**PASS.**

- Proposition 1 is labeled `[proved]` with explicit proof.
- Proposition 2 is labeled `[proved by finite witness]` with two explicit
  balanced primitive non-rotation witnesses:
  - `L=4`, `g=ACGT`, `S=ATGC`, profile `[2,2,4,4]`, `e_2=2 < 2.5988`,
    `beta=0.1756377 <= 0.40`, sum 12, `Q=4`.
  - `L=8`, `g=AACGTTCG`, `S=ACGATCGT`, profile `[2,2,6,6,8,8,8,8]`,
    `e_2=2 < 3.2739`, `beta=0.1636894 <= 0.40`, sum 48, `Q=16`.
  Independently recomputed values match (`f=0.284994481...`, `d2_log(4)=2.59816`,
  `d2_log(8)=3.27315`, `beta(L=4)=0.1756377`, `beta(L=8)=0.1636894`).
- §4 separates sufficient conditions (C-e2, integer form, C-e1) from open items
  (O-Ce2-universal, O1, O-structure) and labels them clearly.

### 3. Verifier run and non-vacuity

**PASS.**

Run from target-branch file (identical bytes extracted from `ca1a55c2`):

```text
python3 -I /tmp/opencode/verify_506_bl_balanced_ce2.py
OK (48146 checks)
```

Mutation:

```text
python3 -I /tmp/opencode/verify_506_bl_balanced_ce2.py --mutate
FAIL 4/48146
 - A C-e2 algebra bound<0.40 L=8 bound=1.040857617481915
 - B beta <= 0.40 L=8 beta=0.41
 - C L=4 no beta>0.40 1
 - D orbit-sum satisfiable L=8 m=8 target=48 Dmax=5
```

Non-vacuity: [A] checks constants/identities over 10 L values;
[B] checks both explicit witnesses including primitivity, balance, rotation,
profile, beta, sum identity, Q and compositions; [C] exhaustive balanced
canonical-rep scans (L=4: 15 pairs, 3 C-e2-failing, 0 beta>0.40; L=8: 48516
pairs, 510 C-e2-failing, 0 beta>0.40) plus deterministic L=12 sample (19900
pairs, min e2=4); [D] checks orbit-sum satisfiability for 7 L values across all
divisor orbit sizes; [E] synthetic/profile contrapositive checks. The scan
sizes and mutation failure make the pass non-vacuous.

### 4. No closure claim / no scope drift

**PASS.**

Status line: "small exact research note (clarification + explicit
obstruction/witness + finite checks); not Lean-checked; no milestone 2 closure
claim." §5 explicitly disclaims closure of BAL-BL-SEP, B=L residual, Family I,
milestone 2, general lower bounds, and Lean-checked status. Scope-lock sentence
is present and matches the controlling plan (`epsilon=1/20` only). No other
noise rates, no changed thresholds/labels.

### 5. `check-research-docs.py`

**PASS.**

```text
python3 scripts/check-research-docs.py
research documentation integrity checks passed
```

Also passed after temporarily placing the two target files into `docs/research/`
on a clean `origin/optimal-noisy` worktree (files removed afterward).

## Repairs

- **R-CE2-1 (minor, wording):** "C-e2 fails..." / "C-e2 is false as a universal
  statement..." is ambiguous because Proposition 1 proves the C-e2 implication.
  What fails is the C-e2 *premise* (`e_2 >= d2_log(L)`) for some balanced pairs,
  not the implication. Suggested rewording: "the C-e2 premise fails on..." /
  "C-e2 is not universally applicable..." / "C-e2 does not hold universally as a
  premise...". This is a clarity issue only; the mathematical content is correct.
- **R-CE2-2 (minor, verifier transparency):** Verifier [D] fixes `e1=1` when
  searching for a satisfiable small `D`. This is conservative for the stated
  non-forcing claim (larger `e1` makes `S_lip` larger, hence easier to satisfy),
  but the note should mention this choice or the verifier should comment it.
- **R-CE2-3 (minor, prose/verifier parity):** The note states "L=4: 3 C-e2-failing
  canonical pairs..." and "max beta among failing pairs 0.17564" / "worst C-e2
  failure has `e_2=2`, beta 0.16369" for L=8, but the verifier checks only
  `ce2_fail > 0` for L=4 and does not pin those max-beta-among-failures values.
  The exact L=8 failure count is pinned (510). Consider pinning the L=4 count
  and the stated maxima.
- **R-CE2-4 (minor, phrasing):** §3 says "satisfiable even with very small `D`
  (in particular `D>=2` or `D>=1`)..." which reads oddly; intended meaning is
  "satisfiable for `D` as small as 1 (or 2)". Suggested: "satisfiable with
  `D` as small as 1 or 2".
- **R-CE2-5 (minor, provenance wording):** §3 calls the orbit-sum condition an
  "imported form"; it is a straightforward consequence of imported Lipschitz/orbit
  facts plus the balanced sum identity, derived inline in the note. "Derived
  from imported orbit Lipschitz and balanced sum identity" would be more precise.

No blocking repair required.

## Ledger

**Question:** Independent audit of `packet-506-bl-balanced-ce2-s51` (C-e2
certificate/obstruction clarification for the B=L balanced residual).

**Result:** PASS with minor repairs R-CE2-1..R-CE2-5. The C-e2 sufficiency proof
is correct and consistent with bl-balanced-residual-506 and
bl-logclose-profile-506. The two explicit balanced witnesses are valid and
correctly show the C-e2 premise is not universal while beta remains <=0.40. The
orbit-sum non-forcing argument is algebraically correct as a proof-route
obstruction. Verifier is non-vacuous and mutation-sensitive; no closure/scope
drift found.

**Epistemic class:** audit (review of proved elementary implication, explicit
finite witnesses, and finite/arithmetic checks). No new theorem claim.

**Assumptions:** scope lock in `joint-input-linear-goal-506.md`; audit performed
against target files extracted from `origin/packet-506-bl-balanced-ce2-s51`
(`ca1a55c2`); local execution on `marceline-dev`.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_ce2.py` -> `OK
(48146 checks)`; `--mutate` -> `FAIL 4/48146` (expected); independent value
recomputation for constants/witnesses; `python3 scripts/check-research-docs.py`
-> pass (including with target files present).

**Failed approaches:** none (audit only).

**Recommended next packet:** if the note is touched again, apply R-CE2-1
(clarify "premise fails / not universally applicable" vs "implication fails")
and optionally pin the L=4 failure count / max-beta-among-failures in the
verifier; otherwise proceed to the next Family-I balanced residual packet
(search for an actual balanced non-SEP* witness or prove a stronger full-profile
certificate).

**Branch:** `research/506-s51-audit-bl-balanced-ce2-20261228`
**Commit:** (this audit commit)
