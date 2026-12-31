# HIGH-P period family: explicit certificate/obstruction split (epsilon=1/20, #506 M2)

**Status.** Small exact finite-checked note (not audited, not Lean-checked).
2026-12-30, written on `research/506-s51-bl-balanced-highp-family-20261230`
based on `origin/optimal-noisy`. Builds on
[highp-witness-506.md](highp-witness-506.md),
[bal-highp-506.md](bal-highp-506.md),
[m2-highp-followup-506.md](m2-highp-followup-506.md),
[balanced-highp-period-506.md](balanced-highp-period-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md),
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md),
[bl-balanced-mapv3-status-506.md](bl-balanced-mapv3-status-506.md).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only, exactly `epsilon = 1/20`). No new theorem, no new XREP-RM
branch, no change to `c_RM`/`R_struct`/`R_meter`/family counts, no Lean proof,
and no milestone-2 completion claim.

## 0. Question

The HIGH-P follow-up notes certify the single explicit witness
(`p=300`, `L=1000`, `h=5100`) by route D and record the low-threshold
structural obstruction `(R1)`. This note gives one small finite family follow-up:
an explicit parametric HIGH-P family (same construction, varying the planted
period `p`) with the exact per-member certificate/obstruction split, including
cost and what remains. It does not claim the family is exhaustive and does not
close the HIGH-P class.

## 1. Explicit family `HP(p)`

Fix `L=1000`, `h=5100`, `seed=50642`, `base_len=4000`, `run_len=1100`,
`start=2000`. For a period `p`, define `HP(p)` by the deterministic
construction of [highp-witness-506.md](highp-witness-506.md) §1 with planted
period `p` instead of `300`:

1. `rng = random.Random(seed)`; draw `base` of `base_len` letters from `ACGT`.
2. Continue the same `rng` and let `P` be the first primitive word of length
   `p` drawn as `rng.choice("ACGT")`.
3. `S = base[:start] + P^inf[0,run_len) + base[start:]`.

The checked family is

`Pset = {260, 300, 340, 380, 420, 460, 499}`,

all in the high-period range `p_R(L)=249 < p <= p_high(L)=499`, with
`p_R(L)=floor((L-1-floor(L/2))/2)` and `p_high(L)=floor((L-1)/2)`
([periodic-run-counts-506.md](periodic-run-counts-506.md), imported).

## 2. Finite checked facts

The verifier
[verify_506_highp_period_family.py](verify_506_highp_period_family.py)
(standard library, `python3 -I`) checks the following for every `p in Pset`.

### 2.1 Construction / low-threshold structural obstruction (all members)

For every checked `p`: `P` is primitive, `S` is primitive, `S in C_506(1000)`.
At the low threshold `tau = p_R(1000)=249`, `rr_analysis` gives `J=0` and
`(R1)=False`, while `(R2)`, `(R3M/gap)`, `(R5)`, `(R6+)` hold. Thus the
low-threshold obstruction is structural `(R1)` for every checked member (the
planted period exceeds `p_R(L)`), matching the single-witness conclusion of
[m2-highp-followup-506.md](m2-highp-followup-506.md).

### 2.2 High-threshold common membership and R7 split (finite)

At the high threshold `tau_+ = p_high(1000)=499`, every checked member has
`J=1`, a unique detected run class of period `p`, and satisfies the common
membership clauses checked by `rr_analysis` (`member=True`, `r1,r2,gap,r5,r6,dom,c506`).

The extra high-threshold clause `(R7)` (every phase `floor(L/2)`-mer of every
run class occurs more often than the least count `c*` of a non-run window;
Proposition HI / `rr_analysis`) splits the family:

| `p` | low threshold | high-threshold common member | `R7` | unique run period |
| ---: | --- | --- | --- | ---: |
| 260 | `J=0`, `R1` fails | yes (`J=1`, `r1,r2,R3M,r5,r6,R4`) | true | 260 |
| 300 | `J=0`, `R1` fails | yes | true | 300 |
| 340 | `J=0`, `R1` fails | yes | **false** | 340 |
| 380 | `J=0`, `R1` fails | yes | **false** | 380 |
| 420 | `J=0`, `R1` fails | yes | **false** | 420 |
| 460 | `J=0`, `R1` fails | yes | **false** | 460 |
| 499 | `J=0`, `R1` fails | yes | **false** | 499 |

This is a finite family observation, not a theorem about all high periods.
It shows that H_RR+ (R7-including high-threshold instance) covers `p=260,300`
in this family but not the checked larger-period members; the common H_RR
clauses still hold for all checked members.

### 2.3 Pair route-D certificate candidate (all checked members)

For every checked `p`, with `m = p * floor((L-1)/p)`, all 16 contiguous pairs
have `n_q > 0`, all `delta_q = p f_q - n_q h != 0`, and the route-D
spatial-variance condition `m V_q <= delta_q^2` holds for all 16 pairs.
Therefore Lemma PM route D (imported, [bal-meter-506.md](bal-meter-506.md))
is applicable as a certificate candidate to every checked member, at the
high-threshold J=1 run class. The cheapest pair and Bernstein read count are:

| `p` | `m` | cheapest pair | `|delta_q|` | `B_D` (reads) | budget `c_B h^4/L` | within budget |
| ---: | ---: | --- | ---: | ---: | ---: | --- |
| 260 | 780 | `CC` | 41340 | 313044 | 12886097.14 | yes |
| 300 | 900 | `CC` | 43800 | 244896 | 12886097.14 | yes |
| 340 | 680 | `CC` | 54400 | 208960 | 12886097.14 | yes |
| 380 | 760 | `CC` | 56840 | 173371 | 12886097.14 | yes |
| 420 | 840 | `CC` | 59100 | 146996 | 12886097.14 | yes |
| 460 | 920 | `CC` | 53160 | 164292 | 12886097.14 | yes |
| 499 | 998 | `GA` | 53023 | 153135 | 12886097.14 | yes |

(`c_B >= 1/52500` as used in the BAL/HIGH-P meter notes; the check uses that
budget value.)

## 3. Obstruction / candidate statement

- **Certificate candidate (finite/imported).** For this explicit family, the
  pair route-D meter certifies `h` at budget on a nonzero-delta pair for every
  checked member. This extends the single-witness route-D certification to a
  7-member high-period family.
- **Structural obstruction (finite).** For every checked member, low-threshold
  XREP-RM common structure fails only through `(R1)` (`J=0` at `tau=p_R(L)`),
  so the low-threshold obstruction is structural, not metrical.
- **High-threshold R7 obstruction (finite).** For `p>=340` in this checked
  family, common H_RR clauses hold but `(R7)` fails; hence these members are
  not covered by the H_RR+ (R7) high-threshold instance as currently stated.
  This is an obstruction to that specific high-threshold route, not a proof of
  non-membership in every possible branch.
- **Balanced-delta obstruction remains open.** Route D requires some
  `delta_q != 0` (and the variance condition). No balanced high-period
  `C_506` instance (`delta_q==0` for all relevant pairs) is constructed or ruled
  out here; see [balanced-highp-period-506.md](balanced-highp-period-506.md).

## 4. What remains

- Prove or construct a balanced high-period truth (`delta_q == 0` on all pairs)
  in `C_506` with a high-period run class, or prove impossibility.
- Determine whether the R7 failure for larger `p` in this family is an artefact
  of this construction or a general high-period phenomenon, and whether a
  different high-threshold/common clause can absorb it.
- Extend from this finite family to a general high-period class argument
  (no closure claim here).
- Any XREP-RM branch addition / `c_RM` change would require the ordinary
  audited proof path; none is made here.

## 5. Verifier and evidence

Verifier:
[verify_506_highp_period_family.py](verify_506_highp_period_family.py).
Run:

```bash
python3 -I docs/research/verify_506_highp_period_family.py
python3 -I docs/research/verify_506_highp_period_family.py --mutate
python3 scripts/check-research-docs.py
```

The verifier is standard-library only; it imports the existing checked helpers
`verify_506_periodic_run_counts.py` and uses the same deterministic construction
as `verify_506_highp_witness.py`.

## 6. Ledger

**Question.** Give one small explicit HIGH-P family/certificate candidate or
obstruction follow-up for #506 M2, with cost and what remains.

**Result.** For the explicit family `HP(p)`, `p in {260,300,340,380,420,460,499}`
at `L=1000,h=5100`, every checked member is primitive and in `C_506(1000)`, has
low-threshold `J=0` with `(R1)` failing (structural obstruction), has
high-threshold common H_RR membership with `J=1`, and is route-D
pair-certified by a nonzero-delta pair with cost `146996..313044 <= 12886097.14`
(budget). The extra high-threshold clause `(R7)` holds for `p=260,300` and fails
for `p=340,380,420,460,499` in this family (finite obstruction to that R7 route).
Balanced-delta high-period instances remain open.

**Epistemic class.** [proved]: imported Lemma PM / rr_analysis clause meanings.
[numerical/finite-checked]: all family-member computations, costs, and R7 split.
[judgement]: interpretation as certificate candidate / obstruction boundary. No
closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited/checked results cited above; deterministic construction as stated.

**Evidence.** `verify_506_highp_period_family.py` (default and `--mutate`);
`scripts/check-research-docs.py`.

**Failed approaches.** None beyond the finite family check; no general proof is
attempted.

**Recommended next packet.** (a) explain or generalize the R7 failure for larger
high periods; (b) construct/rule out balanced-delta high-period `C_506`
instances; (c) give a budget-feasible criterion not depending on R7 for this
family. All below M2 closure.

**Branch and commit.** `research/506-s51-bl-balanced-highp-family-20261230`
(this commit).
