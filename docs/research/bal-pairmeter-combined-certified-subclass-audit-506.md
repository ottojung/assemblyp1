# Independent audit: bal-pairmeter-combined-certified-subclass-506

Audit target: `docs/research/bal-pairmeter-combined-certified-subclass-506.md`
Target verifier: `docs/research/verify_506_bal_pairmeter_combined_certified_subclass.py`
Independent verifier: `docs/research/verify_506_bal_pairmeter_combined_certified_subclass_audit.py`
Branch: `research/506-s51-bl-balanced-bal-followup6-audit-20261231` (base `origin/optimal-noisy`)
Scope lock: #506 milestone 2, exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing/output. Only the BAL (pair meter) residual
inside XREP-RM / BL-balanced is in scope.

This audit does **not** claim milestone 2 completion, no general lower bound, and
no result outside `epsilon = 1/20`.

## Checks run

- `python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass.py` — PASS (exit 0).
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass.py --mutate` — FAIL as expected (exit 1: 7/7 blocks caught).
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass_audit.py` — PASS (exit 0).
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_certified_subclass_audit.py --mutate` — FAIL as expected (exit 1: 8/8 blocks caught).
- `python3 scripts/check-research-docs.py` — PASS.

## Per-item verdicts

1. **BAL-AC family and realization identities — PASS.**
   `S_{w,t} = A^{t+1} C^{t+1} (AC)^{w-t-1}` has length `h = 2w`, letter counts
   `N_A = N_C = w` (balanced), and cyclic pair counts `f_AA = f_CC = t`,
   `f_AC = f_CA = w - t`, for `1 <= t <= w-1`. The independent verifier checks
   these identities (including combinatorial sum) for several `(w,t)` and
   circular primitivity for small cases. The run word over `{A,C}` is
   `(AC)^{w-t}` (cyclic), so the absent pair set is `Q = {AA,CC}` as claimed.

2. **Channel constants and `V2({AA,CC})` — PASS.**
   Independent recomputation gives `V2({AA,CC}) = 1.1130441254945858...`
   (worst true pair `r = (A,A)`), matching the note and the aa-exact-boundary
   note. `V2({AA}) = rho^2 = 1.1120294319...` and the combined value is larger,
   so the combination is a mild V2 gain (about 0.09%).

3. **Combined Bpair formula and BAL witness — PASS.**
   For `h = 5000, L = 1000, t = 13` (`f_Q = 26`), the formula reproduces
   `Bpair({AA,CC}) = 522,109,840,041` against budget `11,904,761.905`
   (ratio `43,857.23`), i.e. obstructed, exactly as stated.

4. **Leading-term necessary threshold — PASS.**
   `T_nec = sqrt(54 * V2 * ln(8192) / c_B) = 5332.33...`, so the integer
   necessary condition is `f_Q >= 5333`, i.e. `t >= 2667`. The derivation
   (drop the two nonnegative Bernstein terms, use `m <= L`) is valid.

5. **Spatial obstruction — PASS.**
   `H_spat = 18 * ln(8192) * 1000 / (998 * c_B) = 8,532,378` (approx.) for
   `L = 1000, m = 998`. For `h < H_spat` the spatial term alone exceeds
   budget, so no `t` can certify. Independent verifier confirms `t_suff` is
   `None` at `h = 8,000,000` and `8,500,000`.

6. **Combinatorial small-h obstruction — PASS (with note).**
   Since `f_Q = 2t <= h - 2`, the channel condition is impossible when
   `h <= 5332` (indeed up to `h <= 5335` given the evenness of `f_Q`, but the
   stated `h <= 5332` is a valid, slightly conservative subset). BAL
   `h = 5000` is covered. No theorem-breaking looseness.

7. **Sufficient threshold scan — PASS.**
   Independent direct scan reproduces `T_comb(9,000,000, 1000) = 11709` and
   `T_comb(10,000,000, 1000) = 6967`, with boundary checks (the value at
   `t-1` exceeds budget). Monotonicity of Bpair in `t` holds (Bpair decreases
   as `f_Q` grows), so the least `t` is well defined and all larger `t` pass.

8. **Concrete certified witnesses — PASS.**
   `t = 6967` at `(10^7, 1000)` gives `Bpair <= budget` with positive margin
   `3,999,604,759,330,816`. The additional witness `t = 13927` also passes
   (ratio about `0.89`). Both are feasible (`t <= w - 1 = 4,999,999`).

9. **Scope and no-closure discipline — PASS.**
   The note states no closure of BAL, R_BAL, XREP-RM, or milestone 2, no claim
   about non-Lemma-CMB statistics, and no Lean proof. Consistent with the
   scope lock.

## Repairs applied (to the audited note/verifier)

- **R-1 (note sourcing, low):** removed the reference to a nonexistent
  `bal-pairmeter-certified-subclass-506.md`; the BAL-AC family is now stated to
  be introduced here, adapted from the AC-balanced binary J=1 class of
  `bal-pairmeter-aa-exact-boundary-506.md`. The link target (aa-exact-boundary)
  is unchanged and exists.
- **R-2 (note provenance, low):** relabeled `t = 13927` from "the singleton-AA
  certified-subclass witness" to "an additional passing witness", since no prior
  note defines it as such. The numerical passing fact is retained and verified.
- **R-3 (note wording, low):** proof line "Count letters and boundaries as in
  the certified-subclass note" changed to "Count letters and boundaries directly."
- **R-4 (note section 0, low):** rewrote the opening paragraph to describe the
  actual relationship between the two prior notes and this one.

No mathematical theorem statement was changed. No verifier numerical expected
value was changed. The audited verifier still passes (exit 0) and its `--mutate`
still exits 1 (7/7).

## Residual risks / not audited as closure

- The BAL-AC family is a constructed subclass; the note does not claim it
  exhausts BAL-like instances above the floor.
- The certified subclass requires `h >= H_spat ~ 8.53e6`, far above realistic
  genome sizes; for smaller `h` the Lemma-PM certificate is impossible
  regardless of `t`. This is a certificate-form obstruction, not a general
  lower bound.
- No Lean proof; the result is research-level arithmetic.
- No claim about route D, larger alphabets, or non-BAL families.

## Overall

**PASS with repairs (R-1..R-4 applied in this worktree).** No theorem-breaking
mathematical error found in Proposition BAL-COMBINED-CERT under the stated
scope. The defects were documentation/provenance (nonexistent source note,
unsupported witness label, wording), all repaired. The independent verifier
passes (exit 0) and its `--mutate` exits 1 (8/8 blocks caught).
