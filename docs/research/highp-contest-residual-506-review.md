# Independent audit: HIGH-P near-twin contest residual (#506)

Audit target: branch `origin/research/506-s51-highpcontest-20261225` at
`a8f1780c08632e455a7196f45a163ce9393e279d`, audited on top of
`origin/optimal-noisy` (merge base `fe033c59`). Audit performed from scratch;
auditor is not the author. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(epsilon = 1/20 only, primitive circular singleton-fibre truths, branching
permitted, no milestone-2 closure claim).

## Read inputs

- `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/HANDOVER.md`
- `docs/research/joint-input-linear-goal-506.md`
- `docs/research/highp-contest-residual-506.md` + `verify_506_highp_contest_residual.py`
- `docs/research/periodic-run-counts-506.md`
- `docs/research/near-twin-narrow-506.md`
- `docs/research/tournament-bgl-506.md`
- `docs/research/list-completeness-map-v2-506.md`
- supporting: `near-twin-residual-506.md`, `uniform-near-twin-contest-506.md`,
  `blgt-contest-residual-506.md`, `highp-witness-506.md`,
  `medium-and-dominant-runs-506.md`

## Verdicts

1. **Statement / proof / obstruction correct and scoped: PASS with repair R-HPC-1.**
   The note is a composition/contrapositive of already audited statements
   (tournament-bgl TOUR2/TOUR2'/TOUR3, near-twin-narrow same-length exclusion
   and Guard T, uniform-near-twin-contest TOUR5 residual class (R1)-(R3),
   near-twin-residual Theorem R, blgt-contest-residual, periodic-run-counts
   Proposition HI, highp-witness). Each of (a)-(d), (f) is a legitimate
   contrapositive/composition; (e) is explicitly labelled judgement and (f)
   cites Corollary N1. Constants match the imported notes:
   `kappa = 3.163e-9`, `G0 = 3.33e12`, `Q_B = 2.1e7`,
   `Q_LC = 1.26e11`, `5.5e8`, `G0/kappa = 1.053e21`,
   `(98/225)/kappa = 1.377e8`. The HIGH-P witness parameters agree with
   `highp-witness-506.md` (`L = 1000, h = 5100, p = 300, p_R = 249,
   floor((L-1)/2) = 499, dmin = 149`). The residual is not claimed empty
   and milestone 2 is not claimed.

   Repair R-HPC-1 (low, provenance/labels): §1 and §2.4 attributed the
   high-threshold `+` instances `XREP-RMs+` / `XREP-RMm+` to "Proposition HI"
   of `periodic-run-counts-506.md`. Those `+` instances are in fact
   Proposition HI' of `medium-and-dominant-runs-506.md` (which carries the
   `XREP-RMs` / `XREP-RMm` branches at threshold `floor((L-1)/2)` with (R7));
   `periodic-run-counts-506.md` Proposition HI is the plain high-threshold
   `XREP-R+` instance. The attribution is corrected in §1 and §2.4; the
   mathematics and constants are unchanged.

2. **Rerun verifier + `--mutate`: PASS.**
   `python3 -I docs/research/verify_506_highp_contest_residual.py` prints
   `OK: 29 checks passed (5 blocks: A=constants, B=Guard-T, C=Theorem-R,
   D=HIGH-P witness, E=composition)` (exit 0).
   `python3 -I docs/research/verify_506_highp_contest_residual.py --mutate`
   prints `MUTATION: 5/5 blocks caught` (exit 1). Re-run after R-HPC-1: same.

3. **Arithmetic checked: PASS.**
   Constants, Guard-T failure form `4^L L > 1.286e10 B^3`
   (`L > 1.5 log2 B + 16.8 - 0.5 log2 L`), Theorem R bounds
   (`g0 < sqrt(L/5.5e8)`, `g0 = 1` for `L < 2.2e9`,
   `N/L > 1 - 2e-9`, `beta(f_*) >= 2.09e7`,
   quotient `> sqrt(5.5e8 L)`), HIGH-P witness facts, and the same-length
   exclusion vs. near-twin threshold are all consistent with the imported
   notes and the verifier. `scripts/check-research-docs.py` passes.

4. **No closure / milestone-2 claim: PASS.**
   The note states "not Lean-checked; no milestone 2 closure claim", records
   §3(e) as judgement, and §5 lists what it does not claim. No `axiom`,
   `sorry`, or `admit` is introduced. No general lower bound beyond the
   imported residual class is claimed.

## Merge-tree

`git merge-tree $(git merge-base HEAD origin/optimal-noisy) HEAD origin/optimal-noisy`
is clean (exit 0, no conflicts).

## Repairs applied

- R-HPC-1 (low): corrected the attribution of the high-threshold `+`
  instances in §1 and §2.4 from "Proposition HI" (periodic-run-counts) to
  "Proposition HI'" (medium-and-dominant-runs), with a cross-reference to
  the plain `XREP-R+` instance (Proposition HI). No mathematical change.

## Overall for merge into `optimal-noisy`: **PASS with repairs (R-HPC-1 applied)**
