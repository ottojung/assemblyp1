# Independent audit: `B > L` near-twin g0=1 witness search/obstruction (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `origin/research/506-s51-bl-neartwin-g01-witness-20261229` @ `8c7fea35`.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths, unknown length, `B > L >= 2`, near-twin residual regime, no
closure claim).

## Files audited

- `docs/research/bl-neartwin-g01-witness-506.md`
- `docs/research/verify_506_bl_neartwin_g01_witness.py`

Reference notes checked for consistency:
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)

## Checklist

1. **Witness search/obstruction mathematically correct and consistent with
   bl-neartwin-g01-506 / bl-neartwin-residual-506 /
   contest-residual-certificate-506?** PASS (no repair required).
2. **Sufficient conditions/witnesses clearly labeled?** PASS.
3. **Verifier run and non-vacuous?** PASS (`python3 -I
   docs/research/verify_506_bl_neartwin_g01_witness.py` prints `OK`;
   `--mutate` prints `MUTATION FAIL`, exit 1).
4. **No closure claim / no scope drift?** PASS.
5. **`python3 scripts/check-research-docs.py` passes?** PASS.

## Verdict

**PASS.** No `R-BLNTGW-*` repairs are required. The target note's
sub-regime obstruction is a correct inequality chain from imported,
audited bounds and trivial bounds, and it is consistent with the cited
g0=1/k=1 sufficient conditions and the residual necessary conditions. The
verifier is deterministic, stdlib-only, non-vacuous, and its mutation guard
fires.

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

### Imported sufficient condition (C)

The witness note recalls from
[bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) §5(c) the near-twin
two-point sufficient condition

> `1 + Dmax <= Q_LC * B^3 / (kappa * lcm^2)`   (C)

where `Dmax = max(Drift_S(L), Drift_g(L))`. This is the `k = 1, N = L`
specialization of the general-k condition in
[bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md) §5(c),
`1 + Dmax_J <= Q_LC * B^3 * N/(kappa * L * lcm^2)`, with `N = L`; the
factor `N/L` cancels. If (C) holds for a near-twin pair, then
`(1 + Dmax) * Gamma < Q_LC * L` (using `Gamma < kappa * L * lcm^2 / B^3`),
and since `beta_{f_*} <= Dmax`, the two-point target
`(1 + beta_{lcm D_1}) * Gamma <= Q_LC * L` holds, so the pair is certified
by Lemma 3.3 / Cor A and is not in `R_{B>L}`. The witness note's statement
of (C) and its discharge consequence are therefore correct.

### Trivial bounds

- `lcm(|S|, |g|) <= |S| |g| <= B^2` under `g0 = 1` (coprime lengths) and
  `|S|, |g| <= B`, hence `lcm^2 <= B^4`. Correct.
- `Drift_T(L) <= L` (remark (i) of bl-neartwin-g01-506 §4), and
  `beta_T(f_*) <= Drift_T(L)` (Cauchy-Schwarz, proved). Hence
  `Dmax <= L` and `1 + Dmax <= L + 1`. Correct.

### Obstruction proposition

The proposition states: in the sub-regime

> `B <= Q_LC / (kappa * (L + 1))`   (SUB)

with `B > L` and `5.5 x 10^8 < L < 2.2 x 10^9`, every g0=1,k=1 near-twin
pair is discharged by (C); no witness exists there.

Proof check. Suppose (F) (the failure of (C)) holds:

> `1 + Dmax > Q_LC * B^3 / (kappa * lcm^2)`.   (F)

Since `Dmax <= L`, we have `1 + Dmax <= L + 1`, so (F) implies

> `Q_LC * B^3 / (kappa * lcm^2) < L + 1`,
> i.e. `lcm^2 > Q_LC * B^3 / (kappa * (L + 1))`.

Together with `lcm^2 <= B^4` this gives

> `B^4 >= lcm^2 > Q_LC * B^3 / (kappa * (L + 1))`,
> i.e. `B > Q_LC / (kappa * (L + 1))`,

contradicting (SUB). Hence (F) cannot hold, so (C) holds (with `<=`), and
the pair is discharged. The chain is valid; the strict/non-strict endpoints
are handled correctly (`(F)` is strict `>`, so its negation is `<=`, matching
(C)).

### Consequences and nonemptiness

- The discharge claim in (SUB) follows directly and applies to all g0=1,k=1
  near-twin pairs with `B > L` in the stated `L`-range; pairs already
  excluded by the residual list (non-near-twins, R2 failures, etc.) are not
  affected. Correct.
- Nonemptiness of (SUB): for `L` in the g0=1 range, `B0 = Q_LC/(kappa*(L+1))`
  ranges from about `1.8 x 10^10` (at `L ~ 2.2 x 10^9`) to about
  `7.2 x 10^10` (at `L ~ 5.5 x 10^8`), all larger than `L`, so there are
  integers `B` with `L < B <= B0`. Independently verified
  (`B0 > L` for `L in {550000001, 1000000000, 2199999999}`).
- The note correctly states that pairs with `B > Q_LC/(kappa*(L+1))` remain
  possible witnesses and are the next target; it does not claim discharge
  there.

### Consistency with residual necessary conditions

The witness note imports the residual §4 necessary conditions
(R1 `Gamma > G0`, R2 `L*lcm^2/B^4 > 5.5 x 10^8`, R3-spread
`beta(f_*) > 2.09 x 10^7`, and the spread-out difference condition) and
states that a witness must satisfy all of them plus g0=1,k=1 and the
singleton-fibre/near-twin constraints. This matches
[bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §4 and §5. The
note does not assert that any such witness exists; it records that none was
constructed. Consistent.

### Labeling of sufficient conditions vs. witnesses

- (C) is explicitly labeled a sufficient condition (discharge), (F) its
  failure, and (SUB) the sub-regime. The Proposition is labeled `[proved]`
  and its proof is given.
- The small sampled finite search is labeled "sanity check only; far below
  the residual regime, not evidence", matching the repository rule that a
  finite search is evidence only with proved completeness.
- The note's ledger records epistemic class as "proved obstruction ... +
  finite sanity check", not a general proof or witness. Clear.

### What the note does not claim

The note explicitly states: no proof of the target for g0=1,k=1 pairs with
`B > Q_LC/(kappa*(L+1))`; no witness/counterexample satisfying all residual
§4 necessary conditions; no closure of the `B > L` residual, milestone 2, or
general lower bound; no Lean-checked statement. No scope drift toward other
noise rates or milestones is present.

## Verifier

Command: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness.py`
Output: `OK` (exit 0).

Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_witness.py --mutate`
Output: `MUTATION FAIL` (exit 1).

Independent re-run (2026-12-29): `OK`; `--mutate` -> `MUTATION FAIL` (exit 1).

Coverage (from source): pinned constants (`C`, `kappa`, `Q_LC`, `Q_B`,
`G0`); g0=1 forcing for `L < 2.2 x 10^9`; `N = L` when `k = 1`; trivial
bound `lcm^2 <= B^4` on 200 random triples; `Drift_T(L) <= L` on 200 random
words; Cauchy-Schwarz `beta_T(f) <= Drift_T(L)` on 300 random
words/contrasts; B^4/two-point sufficient-condition algebra; `Q_LC/kappa`
threshold; the sub-regime obstruction chain on 200 random `(L, B)` pairs;
sub-regime nonemptiness for three `L` values; the `g0=1 => k=1` obstruction
arithmetic; R2 arithmetic; and a small-range sanity search (no B^4
violation). The mutation guard breaks `Q_LC` and is caught.

`python3 scripts/check-research-docs.py`: passed.

## Repairs

None required. No `R-BLNTGW-*` repair is issued by this audit.

## Ledger

**Question:** Audit the g0=1 witness search/obstruction packet
(`B > L` near-twin, `g0 = 1`, `k = 1`, `L < 2.2 x 10^9`) for mathematical
correctness, consistency with the cited g0=1 / residual notes, verifier
non-vacuity, and absence of closure/scope drift.

**Result:** PASS. The sub-regime obstruction
`B <= Q_LC/(kappa*(L+1))` is a correct, non-vacuous proof that (C) holds
there, using only the imported audited drift bound, the near-twin upper
bound, and the trivial `lcm^2 <= B^4`. Pairs with larger `B` remain open
witnesses; no closure or scope drift is claimed.

**Epistemic class:** audit of a proved obstruction (inequality chain) plus a
finite sanity check. Not a proof of the target in general; not a witness;
not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon = 1/20`; `B > L >= 2`; `5.5 x 10^8 < L < 2.2 x 10^9`; g0=1,k=1;
near-twin hypothesis where used; imported audited lemmas cited in the target
note §2.

**Evidence:** target verifier `OK`, `--mutate` -> `MUTATION FAIL` (exit 1);
`scripts/check-research-docs.py` passed; independent arithmetic checks of
`B0 > L` and the obstruction boundary.

**Failed approaches:** none new (this audit does not attempt closure).

**Recommended next packet:** attack the remaining g0=1,k=1 pairs with
`B > Q_LC/(kappa*(L+1))` (construct a witness or prove a stronger
obstruction using the spread-out difference condition or singleton-fibre
constraints); separately handle `g0 >= 2` (requires `L >= 2.2 x 10^9`)
using the general-k drift formula.

**Branch:** `research/506-s51-bl-neartwin-g01-witness-audit-20261229`
**Commit:** (this commit)