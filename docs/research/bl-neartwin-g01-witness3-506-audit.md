# Independent audit: `B > L` near-twin g0=1, k=1 witness search 3 (#506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `origin/research/506-s51-bl-neartwin-g01-witness3-20261229` @ `d278f3667647428ad7fc9caca4bedd2d578f5619` (audit branch based on the target branch).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths, unknown length, `B > L >= 2`, near-twin residual regime, no
closure claim).

## Files audited

- `docs/research/bl-neartwin-g01-witness3-506.md` @ `d278f366`
- `docs/research/verify_506_bl_neartwin_g01_witness3.py` @ `d278f366`

Reference notes checked for consistency:
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-witness-506.md](bl-neartwin-g01-witness-506.md)
- [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [gcd1-neartwin-marginal-obstruction-506.md](gcd1-neartwin-marginal-obstruction-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Checklist

1. **Target note's new mathematical claim correct?** **FAIL.** The central
   Proposition in §3 uses a reversed inequality and is false as stated.
   Details below.
2. **Labels (proved/open/conjecture/witness/sanity check) accurate?** **FAIL**
   on the central claim: §3 labels the false constant-bound obstruction
   `[proved]`, and §4/§5 describe finite searches and prior checks that the
   verifier does not perform. The no-witness/no-closure caveats themselves are
   present and accurate.
3. **Cross-references and consistency with merged notes?** **PASS** for link
   existence and imported constants/conditions (constants, R1, R2,
   near-twin upper bound, witness and witness2 results match the merged
   notes); **FAIL** for the claimed strengthening of witness2 and for the §5
   claim that the verifier checks the prior obstructions. The witness2
   obstruction itself is quoted correctly.
4. **Scope lock `epsilon = 1/20` and no milestone-closure claim?** **PASS.**
   Noise rate is fixed at `1/20`, constants are the standard ones, the target
   is the `g0=1,k=1` near-twin subcase, and the note explicitly disclaims
   closure of the `B>L` residual, milestone 2, and general lower bounds.
5. **Verifier runs, non-vacuity, mutation?** **PARTIAL / FAIL on the key
   point.** `python3 -I docs/research/verify_506_bl_neartwin_g01_witness3.py`
   prints `OK` (exit 0); `--mutate` prints `MUTATION FAIL` (exit 1). However
   the verifier never checks the invalid product inequality: its
   "OBSTR" block only samples `B` in a range far below the threshold and
   checks the boundary identity `B <= B0 => G0 >= kappa*5.5e8*B`; the
   mutation breaks `Q_LC` and is caught by the literal constant check. The
   claimed large-`L` sampled search in note §4 is absent. The finite checks
   are deterministic and non-vacuous only for the elementary identities they
   actually test, not for the central proposition.
6. **`python3 scripts/check-research-docs.py` passes?** **PASS** (before and
   after repairs).

## Mathematical review: invalid central proposition

The target note §3 asserts:

> If `B <= G0/(kappa*5.5*10^8)`, then R1, R2 and the near-twin upper bound
> cannot be simultaneously satisfied.

The proof states `lcm^2 > 5.5*10^8*B^4/L` from R2 and then writes

> `G0 < Gamma = D_B * lcm^2 < (kappa*L/B^3) * (5.5*10^8*B^4/L) = kappa*5.5*10^8*B`.

The second inequality is invalid. R2 supplies a **lower** bound on `lcm^2`;
an upper bound on `Gamma = D_B lcm^2` requires an upper bound on `lcm^2`
(and `D_B`). The only valid upper bound from these hypotheses is the
trivial `lcm^2 <= B^4`, which yields

> `Gamma < (kappa*L/B^3) * B^4 = kappa*L*B`,

so R1 gives only `B > G0/(kappa*L)`, exactly the prior witness2 obstruction
in [bl-neartwin-g01-witness2-506-audit.md](bl-neartwin-g01-witness2-506-audit.md).
There is no constant-bound strengthening.

The three explicit conditions are in fact compatible in the claimed
obstructed band. Finite arithmetic countermodel (not a genomic witness):
take `L = 10^9`, `B = 1.5*10^12 <= G0/(kappa*5.5*10^8) ~ 1.914*10^12`,
`h = B`, `h' = B - 1` (coprime, so `g0 = 1` and `lcm = B(B-1)`), and
`D_B = 7.9746698212*10^-37`, midway between
`G0/lcm^2 ~ 6.578*10^-37` and `kappa*L/B^3 ~ 9.372*10^-37`. Then:
- `L*lcm^2/B^4 ~ 10^9 > 5.5*10^8` (R2);
- `Gamma = D_B*lcm^2 ~ 4.037*10^12 > G0 = 3.33*10^12` (R1);
- `D_B < kappa*L/B^3` (near-twin upper bound).

Thus the claimed incompatibility of the three conditions is false. This does
not construct a genomic witness satisfying all §4 necessary conditions
(including (R3-spread) and singleton-fibre membership), which remains open;
it refutes the proof and proposition as stated.

## Verifier review

Command run on target commit:
- `python3 -I docs/research/verify_506_bl_neartwin_g01_witness3.py` -> `OK`
- `python3 -I docs/research/verify_506_bl_neartwin_g01_witness3.py --mutate` -> `MUTATION FAIL` (exit 1), as documented.

Findings:
- The verifier prints `OK` because it does not test the invalid inequality.
  The sample `B` values in lines 132-145 are around `L + 10^6`, hundreds of
  orders of magnitude below the boundary, and the asserted check merely
  restates the definition of `B_max`; it does not instantiate R1/R2/near-twin
  and could not detect the reversed step.
- §5 of the target note says the verifier checks the prior sub-regime
  obstruction and the witness2 obstruction; it checks neither (those blocks
  from the earlier verifier were not carried over).
- §4 of the target note claims a finite sampled search over coprime length
  pairs with `L in {5.5e8, 1e9, 2.2e9}` and `B` in the respective regimes;
  the script only performs a tiny-word sanity search (`h,h' <= 9`) and
  boundary constant checks.
- `--mutate` breaks `Q_LC` and is caught by the literal `Q_LC` constant check
  (and `Q_LC/kappa` ratio check), not by the obstruction algebra.

## Verdict

**FAIL** (on the audited target commit `d278f366`). The central new
proposition is mathematically false, and the verifier does not establish it.
The scope lock, no-closure caveats, constants, and cross-links are otherwise
consistent. Repairs R-BLNTGW3-1..R-BLNTGW3-3 below are applied on this audit
branch to retract the false claim and correct the note and verifier; they do
not convert the target commit's result into a proved obstruction.

## Repairs applied

- **R-BLNTGW3-1 (retraction/correctness):** Replaced
  [bl-neartwin-g01-witness3-506.md](bl-neartwin-g01-witness3-506.md) §3 with
  the corrected analysis: the original inequality chain is invalid, the
  constant-bound obstruction is retracted, the only valid consequence is the
  prior `B > G0/(kappa*L)` witness2 bound, and the explicit arithmetic
  countermodel above shows the three conditions can coexist in the retracted
  band. Updated the status, consequences, open problems, ledger, and
  recommended next packet accordingly; no closure claim added.
- **R-BLNTGW3-2 (verifier):** Revised
  [verify_506_bl_neartwin_g01_witness3.py](verify_506_bl_neartwin_g01_witness3.py)
  to (i) check the prior witness sub-regime algebra and the witness2
  obstruction `B > G0/(kappa*L)` on sampled parameters, (ii) check the
  countermodel to the retracted constant-bound claim, and (iii) keep the
  constants, `g0=1`/`N=L`, trivial-bound, Cauchy-Schwarz drift, B^4 algebra,
  and tiny-word sanity checks. The false "OBSTR implies contradiction" block
  was removed. `--mutate` is still caught (`MUTATION FAIL`, exit 1).
- **R-BLNTGW3-3 (documentation/evidence):** Corrected §4/§5 descriptions of
  the sampled search and verifier coverage to match what the script actually
  checks; removed the unsupported large-`L` search claim; added the audit
  cross-reference and corrected the ledger/evidence entries.

## Ledger

**Question:** Independently audit the saved proposer branch
`research/506-s51-bl-neartwin-g01-witness3-20261229` @ `d278f366` (note and
finite verifier claiming a constant-bound obstruction `B <=
G0/(kappa*5.5*10^8)` in the `g0=1,k=1` near-twin subcase, #506 M2, exactly
`epsilon=1/20`).

**Result:** FAIL on the audited target commit. The central `[proved]`
constant-bound obstruction is false: the proof uses R2's lower bound on
`lcm^2` as if it were an upper bound; correcting it returns only the prior
`B > G0/(kappa*L)` witness2 bound, and an explicit arithmetic parameter triple
inside the retracted band satisfies R1, R2 and the near-twin upper bound.
Repairs R-BLNTGW3-1..R-BLNTGW3-3 retract the false claim, repair the verifier,
and align the note with the actual checks. No witness, no closure of the
`B>L` residual, no milestone 2 closure, and no general lower bound remain
claimed.

**Epistemic class:** independent audit + elementary refutation/countermodel
of the claimed inequality chain + finite arithmetic verifier. Not Lean-checked;
not a proof of the target; not a genomic witness.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon = 1/20`; `B > L >= 2`; `5.5*10^8 < L < 2.2*10^9`; `g0=1`, `k=1`;
near-twin hypothesis; R1/R2 as in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md);
imported audited statements from the cited merged notes.

**Evidence:** target verifier at `d278f366`: `OK` (exit 0), `--mutate` ->
`MUTATION FAIL` (exit 1); repaired verifier on this branch: `OK` (exit 0),
`--mutate` -> `MUTATION FAIL` (exit 1); independent countermodel arithmetic
in the mathematical review above; `python3 scripts/check-research-docs.py`
passes before and after repairs.

**Failed approaches:** the target's R2-lower-bound argument (invalid
inequality direction); the verifier never tested the central product
inequality; no explicit genomic witness satisfying all §4 necessary conditions
was found or constructed.

**Recommended next packet:** attack the actual remaining `g0=1,k=1` regime
`B > G0/(kappa*L)` (`5.5*10^8 < L < 2.2*10^9`) using (R3-spread), the
spread-out difference condition, or singleton-fibre constraints, or construct
an explicit witness satisfying all §4 conditions; separately handle
`g0 >= 2` (`L >= 2.2*10^9`) using the general-k drift formula. Do not revisit
the retracted constant-bound obstruction without a valid upper bound on
`lcm^2` tighter than `B^4`.

**Branch:** `research/506-s51-bl-neartwin-g01-witness3-audit-20261229`
**Commit:** (this commit)
