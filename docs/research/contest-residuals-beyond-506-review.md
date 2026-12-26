# Independent audit: contest-residuals-beyond-506 note (#506, exactly `epsilon = 1/20`)

Status: independent audit of
`origin/research/506-s51-contestresid2-20261225` (content commit
`d57c471b8ea5d234011b99a8658a0140897a5f56`, ledger-fill tip
`2c6b22d1977c50a046c7708124aa18bfe31bb573`), files:
`docs/research/contest-residuals-beyond-506.md`
(sha256 `4df299dde2846d14e74f476f9ae7d2658b4d4fb0d215f402ab7048db66b26cf6`)
and
`docs/research/verify_506_contest_residuals_beyond.py`
(sha256 `ebb1d747007dc3fd93f2b353d6e17041f8b24365b7557cc389ecd1540c2785a5`).
Audit branch/worktree: `research/506-s51-contestbeyondaudit-20261226` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/contestbeyondaudit`,
based on `origin/optimal-noisy` (`1fe7df28`), which is an ancestor of the
target branch. Not Lean-checked.

**Overall verdict: PASS with minor findings (no mathematical error found; no
repairs required to the target note/verifier).**

## 1. Scope / merge-cleanliness

- `git merge-base --is-ancestor origin/optimal-noisy origin/research/506-s51-contestresid2-20261225`: yes.
- `git diff --name-only origin/optimal-noisy..origin/research/506-s51-contestresid2-20261225`:
  only the note and the verifier (the two files above). Clean.
- Note status is explicit: "small exact research note (obstruction statement);
  not Lean-checked; no milestone 2 closure claim." §4 restates "No claim that
  U_BL or the near-twin residual is empty. No claim of milestone 2 completion.
  No general lower bound..." No leaf label changed. Scope lock cited.

## 2. Constants / formulas cross-check (against audited sources)

Checked against the audited source notes on `origin/optimal-noisy`:
`list-completeness-map-v2-506.md` (LO-CP/L_cp/R(k)/tau_*),
`tournament-bl-logsep-506.md` + review (Lemma S, beta/SEP*, d_log, tau_*),
`near-twin-residual-506.md` + review R-NR-1..8 (Theorem R), and
`contest-residuals-506-review.md` (consolidated review of the two sub-notes).

| Item | Note value | Source / check | Verdict |
|---|---|---:|---|
| `R(k)` | `4.02/ln 2 + 42 + 6 log2 k` | map v2 §0/§A; verifier [A] | match |
| `L_cp(C,k)` | `(1-10^-6)(1-1/C)*C/R(k)` | map v2 §4 LO-CP; verifier [A] | match |
| `tau_*(L)` | `ceil((ln(2.5L)+ln(8.7L))/1.255)` | logsep §1; verifier [B][C] | match |
| `d_log(L)` | `ln(L/0.40)/1.255` | Lemma S (logsep §3); verifier [B][D] | match |
| beta thresholds | SEP* `beta^ <= 0.405` implies `beta <= 0.41`; not SEP* implies `beta > 0.40` | logsep §2 Def (SEP*); note uses `beta^>0.405 => beta(g,S)>0.40` | match |
| Theorem R (1) | `g0 < sqrt(L/5.5e8)`, quotients `> sqrt(5.5e8*L) > 5.5e8` | near-twin-residual Theorem R(1) | match |
| `g0=1` regime | `g0=1` whenever `L < 2.2e9` (since sqrt(2.2e9/5.5e8)=2) | near-twin-residual R(1); verifier [E] | match |
| Theorem R (2) | `k(S,g) <= g0` | Theorem R(2)/Lemma K | match |
| Theorem R (3) | `N=L-k+1 > L(1-2e-9)`; `beta(f_*) > 2.1e7*g0^2*(1-2e-9)-1 >= 2.09e7` | Theorem R(3); R(2)=>L>=5.5e8 so `1/sqrt(5.5e8*L)<=1.818e-9<2e-9` | match (see finding F1) |
| Theorem R (4),(5) | spread-out / low short-range complexity | Theorem R(4),(5) | match |
| Corollary N1 | equal `(L-1)`-law => `g0>=L`, R2 fails | near-twin-residual Cor N1 | match |
| Near-twin constants | `U < G0` (`U<81000`, `G0=0.0111*3e14`), `a0=25486781130667`, `kappa=3.163e-9`, one-`C` exponent constant `0.205` | near-twin-residual [G]/§4; verifier [F] | match |

## 3. Residual conjunction check

- **(I) B=L log-close rivals (§2.1):** matches bl-contest-residual-506 Proposition
  / contest-residuals-506-review itemization: cheap-phase exclusion
  `L > L_cp(C,k)`; not `tau_*(L)`-separated; some non-rotation rival `g in P_L`
  with not-SEP* (`beta^>0.405 => beta>0.40`); LO-F guards
  `4^L(L+1) > n` and no `B'>L` with `n >= C N*(B',L,delta)`; and for every such
  rival Lemma S gives `d(g,S) < d_log(L)` and both `S,g` `O(ln L)`-near-periodic
  (self-distance `< tau_*(L)`). Conjunction is necessary-condition only, as stated.
- **(II) B>L near-twin Theorem R (§2.2):** matches Theorem R(1)-(5) verbatim in
  meaning; imports R1-R3 context. Stated as necessary conditions for a residual
  near-twin, not as a failure certificate.
- **§2.3 closures:** equal `(L-1)`-window-law pairs (Cor N1), Theorem P / one-C
  pairs (Cor F'), and two-region model (judgement only) are all labeled
  consistently with sources.
- **§3 composition:** "composition of imported audited statements; no new proof"
  is accurate; no new closure is claimed.

## 4. Verifier / finite checks

Ran (from target-branch copy, `python3 -I`):

- `python3 -I /tmp/opencode/verify_506.py` -> `OK: 70747 checks passed` (exit 0).
- `python3 -I /tmp/opencode/verify_506.py --mutate` -> `MUTATION FAIL` (exit 1).
- `python3 scripts/check-research-docs.py` on the audit worktree -> `research documentation integrity checks passed` (exit 0).

Coverage matches the note's §5 list [A]-[G]. The Lemma S finite witness [D]
exercises exhaustive small `L` (3,4) and sampled `L` (6,8,12) with random and
periodic-background mutants, checking only pairs with `beta_upper > 0.40`; this
is a finite sanity witness, not a proof (the proof is the imported Lemma S).

## 5. Findings

- **F1 (minor, no repair required):** Verifier [E] checks
  `(k_worst-1)/L < 2e-9` with `k_worst=floor(g0_bound)` on a fixed L grid; this
  passes but is weaker than the note's symbolic implication (which needs the R2
  hypothesis `L>=5.5e8*g0^2`). The symbolic implication is correct:
  `k<=g0<sqrt(L/5.5e8)` and `L>5.5e8` give `(k-1)/L < 1/sqrt(5.5e8*L) <=
  1/sqrt(5.5e8*5.5e8) < 1.82e-9 < 2e-9`. No claim is false.
- **F2 (minor, no repair required):** Verifier [F] contains
  `check(L * (L * L) ** 2 / (L + 1) ** 4 < 5.5e8 or True, "F N1 arithmetic placeholder")`,
  which is a no-op. It does not support any claim; Corollary N1 is imported and
  proved in the source note. Cosmetic only.
- **F3 (ledger nuance, no repair required):** The note's ledger records
  `Commit: d57c471b` (the content commit that added the two files) while the
  branch tip is `2c6b22d1`, a follow-up commit that filled that hash in place of
  `(to be filled after commit)`. This is the repo's normal fill-in pattern and
  is transparent from git history; the recorded hash identifies the content.

No mathematical/sign/error found. No scope overclaim found.

## 6. Evidence

- Target files inspected from `origin/research/506-s51-contestresid2-20261225`.
- Source notes inspected on `origin/optimal-noisy`: `bl-contest-residual-506.md`,
  `bl-contest-residual-506-review.md`, `near-twin-residual-506.md`,
  `near-twin-residual-506-review.md`, `contest-residuals-506-review.md`,
  `list-completeness-map-v2-506.md`, `length-ordered-tournament-506.md`,
  `uniform-near-twin-contest-506.md`, `tournament-bl-logsep-506.md`.
- Commands run:
  - `python3 -I /tmp/opencode/verify_506.py` -> `OK: 70747 checks passed`
  - `python3 -I /tmp/opencode/verify_506.py --mutate` -> `MUTATION FAIL` (exit 1)
  - `python3 scripts/check-research-docs.py` -> pass
  - merge-cleanliness/name-only diff as recorded above.

## Ledger

**Question:** Is contest-residuals-beyond-506.md an accurate, scope-safe
consolidation of the audited B=L log-close-rivals and B>L near-twin residual
obstructions at exactly `epsilon=1/20`?

**Result:** PASS with minor findings (F1-F3). The residual conjunction (I)/(II),
constants (`R(k)`, `L_cp`, `tau_*`, `d_log`, beta 0.40/0.405, Theorem R
constants, `g0=1` for `L<2.2e9`), scope labels, and merge-cleanliness all check
out against the cited audited sources. Verifier runs pass (`OK: 70747 checks`,
mutation fails). No milestone-2 closure, no general lower bound, and no residual
member is claimed.

**Epistemic class:** independent audit record (review note); not Lean-checked.

**Assumptions:** scope lock `joint-input-linear-goal-506.md`; exact
`epsilon=1/20`; imported audited notes/reviews named above; no new mathematical
claim.

**Evidence:** commands/hashes listed in §4/§6; target diff is note+verifier only.

**Failed approaches:** none (audit only).

**Recommended next packet:** close the spread case (Phi-kept inequality or
enlarged menu) and the `gcd=1` single-letter-contrast target for
`L < 2.2e9`, per the note's own recommendation; optionally clean F2's no-op in a
follow-up edit packet (not required for correctness).

**Branch:** `research/506-s51-contestbeyondaudit-20261226`
**Commit:** 1449446a56cd6fada139f5a1aea0fe3ae6294178
