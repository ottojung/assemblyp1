# Independent audit: `B > L` near-twin g0=1 witness search 2 (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `origin/research/506-s51-bl-neartwin-g01-witness2-20261229` @ `cc40e621`.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths, unknown length, `B > L >= 2`, near-twin residual regime, no
closure claim).

## Files audited

- `docs/research/bl-neartwin-g01-witness2-506.md`
- `docs/research/verify_506_bl_neartwin_g01_witness2.py`

Reference notes checked for consistency:
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Checklist

1. **Witness search 2 mathematically correct and consistent with
   bl-neartwin-g01-506 / bl-neartwin-g01-witness-506 /
   bl-neartwin-residual-506?** PASS (no repair required).
2. **Sufficient conditions/witnesses clearly labeled?** PASS.
3. **Verifier run and non-vacuous?** PASS (`python3 -I
   docs/research/verify_506_bl_neartwin_g01_witness2.py` prints `OK`;
   `--mutate` prints `MUTATION FAIL`, exit 1).
4. **No closure claim / no scope drift?** PASS.
5. **`python3 scripts/check-research-docs.py` passes?** PASS.

## Verdict

**PASS.** No `R-BLNTGW2-*` repairs are required. The target note's new
obstruction is a correct inequality chain from the imported, audited
bounds R1, the near-twin upper bound, and the trivial `lcm^2 <= B^4` for
`g0 = 1`, and it is consistent with the cited g0=1/k=1 sufficient
conditions and the residual necessary conditions. The verifier is
deterministic, stdlib-only, non-vacuous, and its mutation guard fires.

## Mathematical review

### Regime and constants

The note fixes exactly `epsilon = 1/20` and the standard constants
`C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`,
`kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`,
`Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`, matching
[bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) and
[bl-neartwin-g01-506.md](bl-neartwin-g01-506.md). The residual regime is
the `B > L`, `g in C_B` near-twin regime of residual §1/§4, and the
subcase requires `5.5 x 10^8 < L < 2.2 x 10^9`, which is exactly the range
in which R2 forces `g0 = 1` (and hence `k = 1` by Lemma K). Scope is fixed
to the near-twin residual; no other noise rate or milestone closure is
claimed.

### Imported sufficient condition and trivial bounds

The witness2 note builds on [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
§5(c), the near-twin two-point sufficient condition

> `1 + Dmax <= Q_LC * B^3 / (kappa * lcm^2)`   (C)

with `Dmax = max(Drift_S(L), Drift_g(L))`. For a near-twin pair, if (C)
holds then `(1 + Dmax) * Gamma < Q_LC * L`, and since
`beta_{f_*} <= Dmax`, the two-point target
`(1 + beta_{lcm D_1}) * Gamma <= Q_LC * L` holds, so the pair is certified
by Lemma 3.3 / Cor A and is not in `R_{B>L}`.

The target note's trivial bounds are correct:
- `lcm(|S|, |g|) <= |S| |g| <= B^2` under `g0 = 1` (coprime lengths) and
  `|S|, |g| <= B`, hence `lcm^2 <= B^4`. Correct.
- `Drift_T(L) <= L` (remark (i) of bl-neartwin-g01-506 §4), and
  `beta_T(f_*) <= Drift_T(L)` (Cauchy-Schwarz, proved). Hence
  `Dmax <= L` and `1 + Dmax <= L + 1`. Correct.

### New obstruction proposition

The proposition states: any residual pair in the g0=1,k=1 subcase must
satisfy

> `B > G0 / (kappa * L)`.   (NEW)

Proof check. Since `g` is a near-twin,
`D_B(q_S, q_g) < kappa * L / B^3`. Since `g0 = 1`,
`lcm^2 <= B^4`. Therefore

> `Gamma = D_B * lcm^2 < (kappa * L / B^3) * B^4 = kappa * L * B`.

R1 gives `Gamma > G0`, so `G0 < Gamma < kappa * L * B`, hence
`B > G0/(kappa * L)`. The chain is valid; strictness is preserved because
the near-twin bound is strict and `lcm^2 <= B^4` is non-strict, so the
product is strictly less than `kappa * L * B`.

### Consequences and discharge of the band

- The discharge claim follows by contrapositive: if `B <= G0/(kappa * L)`
  then the pair cannot be residual. In particular the band
  `Q_LC/(kappa*(L+1)) < B <= G0/(kappa*L)` is discharged. Combined with
  [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md), which
  discharged `B <= Q_LC/(kappa*(L+1))`, the only remaining possible residual
  regime is `B > G0/(kappa*L)` (with `B > L`,
  `5.5 x 10^8 < L < 2.2 x 10^9`). Correct, because the new bound dominates
  the prior one.
- Ordering `G0/(kappa*L) > Q_LC/(kappa*(L+1))` for every `L > 0`:
  equivalent to `G0*(L+1) > Q_LC*L`, i.e.
  `0.0111*(L+1) > 4.2 x 10^-4 * L`, i.e.
  `0.01068*L > -0.0111`, which holds. Verified independently for
  `L in {550000001, 1000000000, 2199999999}`.
- `G0/(kappa*L) > L` throughout the g0=1 range, because
  `G0 > kappa * L^2` (at `L = 2.2 x 10^9`,
  `kappa * L^2 ~ 1.53 x 10^10 < G0 = 3.33 x 10^12`), so the surviving
  regime is nonempty above `L`. Verified independently.
- Numerical range: `G0/(kappa*L)` runs from roughly `4.8 x 10^11`
  (at `L ~ 2.2 x 10^9`) to roughly `1.9 x 10^12`
  (at `L ~ 5.5 x 10^8`). Consistent with the note.

### Consistency with residual necessary conditions

The witness2 note imports the residual §4 necessary conditions
(R1 `Gamma > G0`, R2 `L*lcm^2/B^4 > 5.5 x 10^8`, R3-spread
`beta(f_*) > 2.09 x 10^7`, and the spread-out difference condition) and
states that a witness must satisfy all of them plus g0=1,k=1 and the
singleton-fibre/near-twin constraints. This matches
[bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §4 and §5. The
note does not assert that any such witness exists; it records that none was
constructed. Consistent. The new obstruction is compatible with R1: it uses
R1 as a hypothesis and derives a necessary lower bound on `B`.

### Labeling of sufficient conditions vs. witnesses

- (NEW) is explicitly labeled a proved obstruction (necessary condition on
  `B`), not a sufficient condition or a witness. The Proposition is labeled
  `[proved]` and its proof is given.
- The note's ledger records epistemic class as "proved obstruction
  (inequality chain using imported audited bounds R1, near-twin upper bound,
  and trivial `lcm^2 <= B^4`) + finite sanity check", not a general proof or
  witness. Clear.
- The small sampled finite search is labeled "sanity check only", matching
  the repository rule that a finite search is evidence only with proved
  completeness.
- The note's "What this does not discharge" and §4 "What remains open"
  explicitly state that pairs with `B > G0/(kappa*L)` remain possible
  witnesses, that no witness was constructed, and that there is no closure of
  the `B > L` residual, milestone 2, or general lower bound. No scope drift
  toward other noise rates or milestones is present.

### What the note does not claim

The note explicitly states: no proof of the target for g0=1,k=1 pairs with
`B > G0/(kappa*L)`; no witness/counterexample satisfying all residual §4
necessary conditions; no closure of the `B > L` residual, milestone 2, or
general lower bound; no Lean-checked statement. No scope drift is present.

## Verifier

Command: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness2.py`
Output: `OK` (exit 0).

Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness2.py --mutate`
Output: `MUTATION FAIL` (exit 1).

Independent re-run (2026-12-29): `OK`; `--mutate` -> `MUTATION FAIL` (exit 1).

Coverage (from source): pinned constants (`C`, `kappa`, `Q_LC`, `Q_B`,
`G0`); g0=1 forcing for `L < 2.2 x 10^9`; `N = L` when `k = 1`; trivial
bound `lcm^2 <= B^4` on 200 random triples; `Drift_T(L) <= L` on 200 random
words; Cauchy-Schwarz `beta_T(f) <= Drift_T(L)` on 300 random
words/contrasts; B^4/two-point sufficient-condition algebra; `Q_LC/kappa`
threshold; the new obstruction chain and `B > G0/(kappa*L)` on 300 random
`(L, B)` pairs with `B > G0/(kappa*L)`; `B0 = G0/(kappa*L) > L` and
`B0 > Q_LC/(kappa*(L+1))` for the g0=1 range; the prior sub-regime
obstruction chain (reprise) on 200 random `(L, B)` pairs; the
`g0 = 1 => k = 1` obstruction arithmetic; R2 arithmetic; and a small-range
sanity search (no B^4 violation). The mutation guard breaks `G0` and is
caught.

`python3 scripts/check-research-docs.py`: passed.

## Repairs

None required. No `R-BLNTGW2-*` repair is issued by this audit.

## Ledger

**Question:** Audit the g0=1 witness search 2 packet
(`B > L` near-twin, `g0 = 1`, `k = 1`, `L < 2.2 x 10^9`) for mathematical
correctness, consistency with the cited g0=1 / residual notes, verifier
non-vacuity, and absence of closure/scope drift.

**Result:** PASS. The new obstruction `B > G0/(kappa*L)` is a correct,
non-vacuous consequence of R1, near-twin-ness, and the trivial
`lcm^2 <= B^4` for `g0 = 1`. It discharges
`B <= G0/(kappa*L)` (and hence the band above the prior witness
obstruction), leaving `B > G0/(kappa*L)` as the only possible residual
regime. Pairs with larger `B` remain open witnesses; no closure or scope
drift is claimed.

**Epistemic class:** audit of a proved obstruction (inequality chain) plus a
finite sanity check. Not a proof of the target in general; not a witness;
not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon = 1/20`; `B > L >= 2`; `5.5 x 10^8 < L < 2.2 x 10^9`; g0=1,k=1;
near-twin hypothesis where used; imported audited lemmas cited in the target
note §2.

**Evidence:** target verifier `OK`, `--mutate` -> `MUTATION FAIL` (exit 1);
`scripts/check-research-docs.py` passed; independent arithmetic checks of
`B0 > L`, `B0 > Q_LC/(kappa*(L+1))`, and the obstruction boundary.

**Failed approaches:** none new (this audit does not attempt closure).

**Recommended next packet:** attack the remaining g0=1,k=1 pairs with
`B > G0/(kappa*L)` (construct a witness or prove a stronger obstruction
using the spread-out difference condition, singleton-fibre constraints, or
R2); separately handle `g0 >= 2` (requires `L >= 2.2 x 10^9`) using the
general-k drift formula.

**Branch:** `research/506-s51-bl-neartwin-g01-witness2-audit-20261229`
**Commit:** (this commit)