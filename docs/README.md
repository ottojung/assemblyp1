# Documentation

## Current scientific answer

- [Problem and answer](open-problem.md) — the 2016 question and Theorem 3.1.
- [Verification index](verification.md) — exact formal statements and proof status.
- [Main Lean results](../AssemblyP1/MainResults.lean) — short explicit signatures.
- [Paper](../paper/) and [presentations](../slides/).

## Current algorithmic research

- The [four-milestone plan](research/joint-input-linear-goal-506.md) and
  [issue #506](https://github.com/ottojung/assemblyp1/issues/506) track
  input-linear, minimax-competitive reconstruction for clean reads and
  for reads with 5% substitution noise.
- The [clean milestone verification](research/clean-operational-minimax-506.md)
  records the Lean theorems for the completed clean case. The 5% algorithm,
  its Lean formalization, and integration of both results into the
  manuscript remain open.

## Earlier algorithmic research

- [Uniform assembly complexity](uniform-assembly.md) — fixed-rate hardness, input-linear estimators and statistical guarantees.
- [Parameterized exact ML](fixed-length-algorithms.md) — secondary fixed-L algorithm and explicit parameter dependence.

## Maintainer material

The [intent records](intent-records/) specify the owner's current requirements.
[Formalization plan](formalization-plan.md), [research orchestration](research-orchestration.md),
[worker guides](skills/) and [signature enforcement](signed-commits-enforcement.md)
are operational documents, not scientific conclusions or a queue of mandatory
new research. The [historical archive](../archive/) is separate; its notes may
be superseded.
