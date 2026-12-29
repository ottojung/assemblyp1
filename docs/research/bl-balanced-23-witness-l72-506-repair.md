# Repair: `B = L` balanced `(2,3)` transposition witness at `L>=72` verifier/note (milestone 2, exactly `epsilon = 1/20`)

Status: **small repair note (R-001 fixed, R-002 clarified; no mathematical claim changed; not Lean-checked; no milestone 2 closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-balanced-23-witness-l72-repair-20261229`, based on source `research/506-s51-bl-balanced-23-witness-l72-20261229` @ `477ab6d8d7eeccd7e91f0beb6bbe4c3a18e7b93d`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly `epsilon = 1/20`).

## Audit

Audited by `bl-balanced-23-witness-l72-506-audit.md` (audit branch `research/506-s51-bl-balanced-23-witness-l72-audit-20261229`, audit commit `89206b5c2008a0d28af2ca2a9b9f22965fa2a5eb`). Verdict: PASS with repairs.

## Repairs applied

- **R-001 (fixed).** `verify_506_bl_balanced_23_witness_l72.py --mutate` was tautological (hardcoded comparison, did not exercise the real screen). Repaired by parameterizing `screened_23_hits_for_S(..., ds_guard=5)` and making `--mutate` run the real screen on the known W72-14 `D_S(1)==5` source with `ds_guard=4` (wrong, too strict). The real screen finds the `(2,3)` witness; the mutated screen wrongly rejects it, so mutation exits 1 with `MUTATION FAIL (1 bad cases): wrong D_S<=4 screen rejected a real D_S==5 (2,3) witness (W72-14 S)`.
- **R-002 (clarified).** Note wording now states that the 5-run generator enumerates the family while the B search caps it as recorded by the verifier, and that the `(2,2)` `D_S(2)=4` family is deterministic-seed RNG-sampled.

No mathematical claim was changed. The explicit W72-05/W72-14 witnesses, search counts/structures/max beta, and negative-evidence-only conclusion are unchanged.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py` -> `OK (1692 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_23_witness_l72.py --mutate` -> `MUTATION FAIL (1 bad cases): wrong D_S<=4 screen rejected a real D_S==5 (2,3) witness (W72-14 S)`, exit 1.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Ledger

**Question:** Repair R-001/R-002 from the session-51 audit of the balanced `(2,3)` `L>=72` witness packet.

**Result:** R-001 fixed by wiring mutation into the real `screened_23_hits_for_S` path (wrong `ds_guard=4` rejects the real W72-14 `D_S==5` witness). R-002 clarified in note wording (5-run family enumerated then capped by search; `(2,2)` family deterministic-seed sampled). No mathematical claim changed.

**Epistemic class:** verifier/wording repair; underlying claim remains explicit finite witnesses + finite screened search evidence (not Lean-checked).

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon=1/20`; `B=L>=4`, `4|L`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed.

**Evidence:** commands above.

**Failed approaches:** none.

**Recommended next packet:** as in source note (larger D4/D5 constructive search / multi-cycle decompositions / other `(e1,e2)` families), keeping O1 residual obligations explicit.

**Branch:** `research/506-s51-bl-balanced-23-witness-l72-repair-20261229`
**Commit:** (this commit)
