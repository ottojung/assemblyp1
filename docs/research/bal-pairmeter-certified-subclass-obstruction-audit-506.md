# BAL pair-meter certified subclass/obstruction audit (M2, exactly `epsilon=1/20`)

**Status.** Audited; PASS with repair R-PMCS-1. Not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy` in worktree `research/506-s51-bal-followup5-audit-20261231`.
Audits [bal-pairmeter-certified-subclass-obstruction-506.md](bal-pairmeter-certified-subclass-obstruction-506.md)
and [verify_506_bal_pairmeter_certified_subclass_obstruction.py](verify_506_bal_pairmeter_certified_subclass_obstruction.py).

**Scope lock.** Exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only this M2 BAL
meter question is in scope.

## 0. Question

Does the proposer note give a defensible certified BAL subclass/family and a sharp
near-alternating obstruction for the Lemma-PM/Lemma-CMB Bernstein certificate form,
with correct constants, scope, and cost discipline, and without M2 closure?

## 1. Result

PASS with repair R-PMCS-1.

1. The BAL structural identity (Section 1 of the proposer note) is verified
   exhaustively for small even `h` and valid `k`: `f_AA = f_CC = h/2 - k`,
   `f_AC = f_CA = k`, `delta_AC + delta_CA = 4k - 2h`, pure alternation iff
   `k = h/2`.
2. The certified subclass (regular blocky family `k=1`, route-D AC+CA) is
   verified independently: the Bernstein certificate is within `c_B*h^4/L` at the
   witness and large scales, with the exact regular-family spatial variance
   `V_sp = 2.408...e-7` at `(h,L)=(5000,1000)`. Ratio `0.297` at witness scale.
3. The sharp near-alternating obstruction is verified: the Lemma-CMB leading-term
   lower bound forces `f_Q >= 5054.3...` for any route-A certificate to meet the
   budget; at `h=5000` every non-pure BAL-balanced A/C instance has
   `f_{AA}+f_{CC} <= 4998 < 5054.3`, so route-A is obstructed throughout the
   mass range. Witness `k=2487`, `f_Q=26`, ratio `>= 37,789.9`.
4. The split is nonempty on both sides: small `k` route-D certified, all `k`
   route-A obstructed at the witness scale.
5. Scope, no-closure markers, and local links are present; the proposer verifier
   runs and its `--mutate` exits 1.

## 2. Repair R-PMCS-1 (numerical)

The proposer note stated `V_sp = 2.004...e-7` and `Bpair_D(AC+CA) = 3,539,808`
at the witness scale. The exact regular-family value is `V_sp = 2.408...e-7`,
giving `Bpair_D(AC+CA) = 3,539,849`. The proposer verifier already uses the
exact value, so the proposer's pass/fail conclusions and ratios are unchanged;
only the printed note constants were off. The audit copy of the proposer note
has been corrected.

## 3. Scope and cost

- The note treats only the J=1, p=2, P=AC, over-{A,C}, letter-balanced BAL form;
  larger alphabets/periods, below-threshold nonzero-delta BAL, and `J>=2` are
  explicitly out of scope. Scope statement present and consistent with the
  joint-input-linear scope lock.
- No XREP-RM branch, no change to `c_B`, family size, or open-set labels, no
  BAL/TWO/SHADOW/SAMECTX/HIGH-P/`R_struct`/`U(a)`/`U(b)` closure, no M2 closure,
  no Lean proof.
- Cost: the certificate is a sample-complexity (Bernstein read count) statement;
  it does not by itself establish an `O(nL)` algorithm, and the note does not
  claim one. Runtime analysis remains a separate obligation.

## 4. What the audit does not establish

- No proof that the blocky certified subclass extends to arbitrary BAL instances.
- No proof that every pair-indicator-average certificate has the matching
  obstruction in the middle regime.
- No M2 closure; no Lean verification.

## 5. Verifier

[verify_506_bal_pairmeter_certified_subclass_obstruction_audit.py](verify_506_bal_pairmeter_certified_subclass_obstruction_audit.py)
(stdlib, `python3 -I`) checks blocks A-J:
- [A] channel identities (independent);
- [B] BAL structural identity (exhaustive small `h`);
- [C] certified subclass corrected values and decreasing ratios;
- [D] near-alternating obstruction threshold and witness ratio;
- [E] split non-emptiness on both sides;
- [F] scope/no-closure markers in the proposer note;
- [G] proposer verifier runs and `--mutate` exits 1;
- [H] local links resolve;
- [I] corrected note constants;
- [J] audit `--mutate` exits 1.

Run:
```bash
python3 -I docs/research/verify_506_bal_pairmeter_certified_subclass_obstruction_audit.py
python3 -I docs/research/verify_506_bal_pairmeter_certified_subclass_obstruction_audit.py --mutate
python3 scripts/check-research-docs.py
```

## 6. Ledger

- Question: independent audit of the BAL pair-meter certified subclass/obstruction
  note (#506 M2, exactly `epsilon=1/20`).
- Result: PASS with repair R-PMCS-1. Structural identity, certified blocky
  subclass (within budget at witness/large scales), and sharp near-alternating
  obstruction are defensible; proposer verifier passes and mutates correctly.
- Epistemic class: proved identities/bounds and finite numerical certificate
  checks; one numerical repair to the proposer note.
- Assumptions: scope lock; `epsilon=1/20`; J=1 p=2 P=AC A/C letter-balanced BAL form;
  `c_B = 1/52500` as used throughout the M2 BAL notes.
- Evidence: this note; audit verifier; proposer note and verifier.
- What this does NOT claim: no XREP-RM branch, no BAL closure, no M2 closure,
  no Lean proof.