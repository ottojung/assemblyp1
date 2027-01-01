# BAL pair-meter boundary7: balanced non-simple-cycle obstruction and simple-cycle certified subclass (#506, M2)

**Status.** Exact small checked step (finite obstruction + certified subclass).
No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter gap below is in scope.

## 0. Question

[bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md) proves
Lemma SC-PB: for a *simple-cycle* run word `P` (every letter of `P` distinct),
pair-balance (`delta_q = 0` for every contiguous pair `q`) forces the truth to
be purely `P`-periodic, so no non-pure balanced witness exists in that
subclass. It leaves open the *non-simple-cycle* case: for a primitive run word
with a repeated letter, can all `delta_q` vanish on a non-pure `J=1` truth,
defeating both route A and route D of the BAL pair meter?

This note gives one small exact step: an explicit non-pure balanced witness
with a non-simple run word, plus a finite verification that the simple-cycle
subclass is indeed balanced-implies-pure. It does not construct a member of
`C_506(L)` and does not close any residual class.

## 1. Sources

- [bal-meter-506.md](bal-meter-506.md) (Lemma PM; Proposition BAL-PM/BAL-OB;
  audit PASS with repair R-BALM-1).
- [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md)
  (Lemma SC-PB, simple-cycle pair-balance; non-simple gap).
- [bal-highp-506.md](bal-highp-506.md) (HIGH-P witness and open balanced
  high-period case).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
  lock).

## 2. Setup

Use Lemma PM notation [imported]. For `J=1`, run word `P` of period `p | h`,
truth `S` of length `h`, and contiguous pair `q`,
`f_q := c_S(q)`, `n_q := c_{P^inf}(q)`, `delta_q := p f_q - n_q h`.
Route A needs an absent pair (`n_q = 0`, `f_q >= 1`); route D needs
`delta_q != 0` (and the spatial-variance condition). If every `delta_q = 0`
and no pair is absent, neither route applies: fail-closed for the pair meter.

## 3. Certified subclass: simple-cycle run words

**Proposition B7-SC (certified subclass).** [proved, finite-checked]

If `P` is a simple cycle (all letters of `P` distinct, equivalently in/out
degree 1 at every vertex) and `S` uses only letters of `P`, then
`delta_q = 0` for all pairs `q` implies `S` is a rotation of `P^{h/p}`.
Hence no non-pure `J=1` truth is balanced in this subclass, and the pair meter
never faces an all-zero `delta` obstruction there. This is the
`p=2, P=ab` instance of Proposition BAL-OB generalized by Lemma SC-PB.

*Finite check.* For `P = AB` (`p=2`) and `h=6`, exhaustive enumeration of
all `2^6 = 64` binary circular words confirms that every balanced word is a
rotation of `(AB)^3`. (Verifier block B.)

## 4. Fail-closed obstruction: non-simple balanced witness

**Witness B7-W.** [finite-checked]

| quantity | value |
|---|---|
| truth `S` | `ABAAAB` |
| run word `P` | `ABA` |
| length `h` | 6 |
| period `p` | 3 |
| `h/p` | 2 |

`S` is primitive and is not a rotation of `P^2 = ABAABA`; `P` is
non-simple (letter `A` repeats). The cyclic pair counts are
`f_AA = f_AB = f_BA = 2`, all other `f_q = 0`; the phase counts of `P` are
`n_AA = n_AB = n_BA = 1`, all other `n_q = 0`. Consequently

`delta_q = 3 * f_q - n_q * 6 = 0` for every pair `q` in `{A,C,G,T}^2`.

So:

1. **Route A inapplicable:** every pair with `f_q >= 1` has `n_q = 1`; there
   is no absent pair.
2. **Route D inapplicable:** every `delta_q = 0`, so there is no nonzero
   winding-free signal and the spatial-variance condition is moot.

Thus the BAL pair meter is fail-closed on this witness: no contiguous-pair
route A and no contiguous-pair route D certificate exists. (Verifier blocks
A, C.)

*Scope of the obstruction.* This is one explicit non-pure balanced witness for a
non-simple run word. It does not imply that every non-simple run word admits a
balanced non-pure truth, nor does it close the high-period balanced case; it
shows the simple-cycle hypothesis in Lemma SC-PB is necessary. It is not a
general lower bound and gives no `c_B h^4/L` comparison.

## 5. What this does not show

- No closure of BAL or of the high-period balanced case.
- No new XREP-RM branch and no change to `c_RM`.
- No claim about `r >= 3` gram meters (those are a separate boundary).
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary7.py](verify_506_bal_pairmeter_boundary7.py)
(stdlib, `python3 -I`). Blocks: [A] witness construction, counts, deltas,
primitivity, non-purity, non-simple run word; [B] simple-cycle certified
subclass finite check over `2^6` words; [C] fail-closed constants (`max
|delta| = 0`, zero route-A pairs). The script exits 1 on any failed
assertion.

## 7. Ledger

- Question: is the simple-cycle hypothesis in Lemma SC-PB necessary, and is
  there a non-pure balanced witness defeating the BAL pair meter?
- Result: yes. `S = ABAAAB` with run word `P = ABA` (`p=3`, `h=6`) is
  primitive, non-pure, non-simple, and has `delta_q = 0` for all 16 pairs with
  no absent pair, so both pair-meter routes are fail-closed. The simple-cycle
  subclass (`P = AB`, `p=2`) is certified balanced-implies-pure by exhaustive
  check of `2^6` words.
- Epistemic class: proved algebraic lemma (imported) plus finite witness
  arithmetic and exhaustive enumeration.
- Assumptions: scope lock of #506 M2; imported Lemma PM and Lemma SC-PB.
- Evidence: this note and
  `python3 -I docs/research/verify_506_bal_pairmeter_boundary7.py`.
- Failed approaches: none new; this records a boundary, not an algorithm.
- Recommended next packet: either extend the certified subclass to a larger
  family of run words (e.g. non-simple cycles with a single repeated letter)
  with an explicit balanced/non-balanced classification, or move to a
  non-pair-indicator statistic for BAL with an explicit budget comparison.
- Branch/commit: `research/506-bal-pairmeter-boundary7-506` (see final
  commit).