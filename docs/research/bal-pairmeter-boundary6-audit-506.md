# Independent audit: BAL pair-meter boundary6 (#506, M2)

**Verdict: PASS.**

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter boundary6 (BAL-AC corrected subclass) family is
in scope.

## Audited packet

- `research/506-s51-bal-pairmeter-boundary6-20261231` tip `d36ccfd42`
  ("research: BAL pair-meter boundary6 (#506 M2)"), based on
  `origin/optimal-noisy` tip `6950bc2d8`.
- Files: `docs/research/bal-pairmeter-boundary6-506.md`,
  `docs/research/verify_506_bal_pairmeter_boundary6.py`.

## Checks performed

1. **Base / scope.** Confirmed packet parent is `origin/optimal-noisy`
   (`6950bc2d8`). Scope lock matches
   `docs/research/joint-input-linear-goal-506.md` (epsilon 1/20, primitive
   circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`,
   branching, n iid uniform-start oriented reads of common length L,
   estimator receives neither h nor B, `N_A <= C N*(B,L,delta)` uniformly in
   `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`).
   No other noise rate, no closure claim.

2. **Packet verifier.** Ran
   `python3 -I docs/research/verify_506_bal_pairmeter_boundary6.py`: PASS,
   5 blocks (A B C D L), `ts=13927 tc=6967 H_SPAT=8532377.87`.
   `--mutate` caught 5/5 mutations.

3. **Independent recomputation (audit verifier).**
   `docs/research/verify_506_bal_pairmeter_boundary6_audit.py` (stdlib only)
   independently reconstructs:
   - Constants `rho=3307/3136`, `R=59/56`, `c_B=1/52500`,
     `m=998`, `L=1000`, `ln8192`.
   - Spatial floor `H_SPAT = 18*ln8192*L/(m*c_B) = 8532377.8689...`.
   - BAL-AC family identities for sample `(w,t)=(5,2),(7,3),(10,1)`:
     `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AA=n_CC=0`, `n_AC=n_CA=1`,
     `delta_AA=delta_CC=2t`, `delta_AC=delta_CA=-2t`, `h=2w`.
   - Route-A classification of `AA`: `n_AA=0`, `f_AA=t>=1`.
   - `V2({AA,CC})` exact channel calculation
     `= 1.1130441254945858` (max over actual pairs occurs at `AA`).
   - `B_single` and `B_combined` formulas and binary-search thresholds:
     at `h=10^7`, `t*_single=13927`, `T_comb=6967`, so
     `t*_single > T_comb` (strict).
   - Domination at `h in {8632378, 8732378, 10^7}`: strict
     `t*_single > T_comb` wherever both exist.
   - Obstruction: for `h = 8532372 < H_SPAT`, the spatial term alone
     exceeds the budget for the combined certificate.
   - Local link targets resolve.

4. **Formula/meaning checks.**
   - `B_single(h,t) = ln8192*(54*rho^2*h^4/(m*t^2) + 18*h^3/m
     + 2*(R^2+1)*h^2/t)` matches Lemma PM(5) route-A margin
     `f/(3h^2)` with `V2=rho^2` and range `R^2+1`.
   - `B_combined(h,t) = ln8192*(54*V2*h^4/(m*(2t)^2) + 18*h^3/m
     + 2*(2*R^2+1)*h^2/(2t))` matches Lemma CMB with `f_Q=2t`,
     `V2=1.1130441254945858`, range `2*R^2+1`.
   - Spatial obstruction equivalence:
     `18*ln8192*h^3/m > c_B*h^4/L  <=>  h < H_SPAT`. Verified.
   - Union subclass: combined threshold `6967 < 13927`, so combined
     condition `t >= T_comb` subsumes single condition `t >= t*_single`;
     union reduces to combined. Verified.

5. **Scope/overclaim.** The note states "No closure claim for milestone 2",
   frames the result as a correction of an existing certificate comparison,
   explicitly states it does not close BAL, XREP-RM, or milestone 2, and gives
   no general lower bound. The variant's invalid route-D threshold `3008` is
   correctly identified as inapplicable because `AA` is route A.
   No M2 closure claim is made.

## Minor notes (non-blocking)

- The note's Proposition (B) prose says "every t passing the combined
  certificate also passes the single certificate's budget inequality is false
  in the other direction"; the intended meaning (combined threshold is
  smaller, so combined certifies a strictly larger subclass) is clear and is
  what the verifier checks. No mathematical effect.
- Certificates first become available only for `h` slightly above `H_SPAT`
  (first combined-only at `h=8532382`; both single and combined from
  `h=8632378` in the checked scan). The subclass formula
  `{2w >= H_SPAT and t >= T_comb(2w,L)}` is to be read as requiring
  `T_comb` finite; this matches the packet's own `check_D` starting at
  `H_SPAT+100000`. Non-blocking.

## Evidence

- Packet verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary6.py`
  (PASS, 5 blocks).
- Packet verifier mutation: `--mutate` 5/5 caught.
- Audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary6_audit.py`
  (PASS).
- Audit verifier mutation: `--mutate` 5/5 caught.

## Ledger

- Question: is the BAL pair-meter boundary6 packet mathematically/arithmetically
  sound and scope-safe as a corrected BAL-AC certified-subclass comparison?
- Result: PASS. Route-A classification of `AA` (`n_AA=0`), PM(5) margin,
  spatial obstruction, corrected thresholds (`t*_single=13927`,
  `T_comb=6967` at `h=10^7`), domination, and union subclass are
  independently reproduced. The variant's route-D threshold `3008` is invalid
  for this family.
- Epistemic class: finite-checked arithmetic + proved algebraic reductions
  (as claimed by the packet).
- Assumptions: #506 M2 scope lock; imported Lemma PM/CMB/BAL-AC definitions.
- Evidence: this audit note and both verifiers above.
- Failed approaches: none (audit only; no closure attempt).
- Recommended next packet: a non-pair-indicator statistic for the obstructed
  regime `h < H_SPAT`, or a combined route-D channel if a sharper variance
  bound for `Z_AA + Z_CC` is derived. Neither closes M2.
- Branch and commit: `audit/506-s51-bal-pairmeter-boundary6-20261231`, based on
  `origin/optimal-noisy`.
