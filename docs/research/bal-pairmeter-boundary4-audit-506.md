# Independent audit: BAL pair-meter boundary4 (#506, M2)

**Verdict: PASS (minor wording note).**

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter gap is in scope.

## Audited packet

- `research/506-s51-bal-pairmeter-boundary4-20261231` tip `4a088fe85`
  ("research: BAL pair-meter boundary4 (#506 M2)"), based on
  `origin/optimal-noisy` tip `6950bc2d8`.
- Files: `docs/research/bal-pairmeter-boundary4-506.md`,
  `docs/research/verify_506_bal_pairmeter_boundary4.py`.

## Checks performed

1. **Base / scope.** Confirmed packet parent is `origin/optimal-noisy`
   (`6950bc2d8`). Scope lock in the note matches
   `docs/research/joint-input-linear-goal-506.md` (epsilon 1/20, primitive
   circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`,
   branching, n iid uniform-start oriented reads of common length L,
   estimator receives neither h nor B, `N_A <= C N*(B,L,delta)` uniformly in
   `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`).
   No other noise rate, no closure claim.

2. **Packet verifier.** Ran
   `python3 -I docs/research/verify_506_bal_pairmeter_boundary4.py` in a
   clean worktree containing the packet files: PASS, 27090 checks,
   5 blocks (A-E). `--mutate` caught 5/5 mutations (script exits 1 when all
   mutations are caught, per its own convention).

3. **Independent recomputation (audit verifier).**
   `docs/research/verify_506_bal_pairmeter_boundary4_audit.py` (stdlib only)
   independently reconstructs the BAL witness (`L=1000,h=5000,p=2,P=AC`,
   tail 25 A + 25 C shuffled by `Random(50656)`), recomputes cyclic pair
   counts and n_q values, checks channel identities, computes V2(Q) exactly
   for all 65535 nonempty pair sets, and recomputes route-D lower bounds and
   route-A sufficient counts. It confirms:
   - `f_AA=f_CC=13, f_AC=f_CA=2487`, others 0; `n_AC=n_CA=1`, others 0.
   - balanced (`delta_Q==0`) exactly 24575 sets; unbalanced 40960.
   - min route-D Bernstein lower bound = 117,384,623,737.71318 at
     `Q*={AC,AG,AT,CA,CG,CT,GA,GC,GG,GT,TA,TC,TG,TT}` (|Q*|=14, f_Q*=4974,
     n_Q*=2, delta_Q*=-52, V2=1.040340043862), ratio 9860.308394 to budget.
   - min route-A sufficient count (n_Q==0, f_Q>0) = 489,567,060,899.4668 at
     complement of {AC,CA} (delta 52, f_Q=26, V2=1.040340043862).
   - named candidates: AA/CC route-A = 2,025,514,118,961; AA+CC = 522,109,840,041;
     AC+CA route-D lower bound = 125,462,613,357.13736 (< 129,457,430,021 full
     sufficient count from bal-combined-pair-budget-506.md, as claimed).

4. **Formula/meaning checks.** Route-D lower bound is
   `B_D^lb(Q) = (2*(3*V2(Q)/m) + 2*Rrange*e/3)/e^2 * ln(8192)`,
   `e=|delta_Q|/(3*h^2)`, `Rrange=|Q|*R^2+1`, which matches the
   Bernstein-on-bounded-RV form used by Lemma CMB/PM and drops only the
   nonnegative spatial-variance term `V_Q>=0` (a valid lower bound on the
   Bernstein sufficient count). Route-A formula matches Lemma CMB with the
   proved `V_Q <= f_Q^2/(h*m)`. V2 singleton spot checks:
   `V2({AA})=rho^2=1.1120294319098813`, `V2({AA,CC})=V2({AC,CA})=1.1130441254945858`.

5. **Balanced-count structure.** Independently derived: n_Q==0,f_Q==0 gives
   4095; n_Q==1,f_Q==2500 gives 16384; n_Q==2,f_Q==5000 gives 4096; total 24575.

6. **Scope/overclaim.** Note states "No closure claim for milestone 2",
   "fail-closed obstruction for the Lemma-PM / Lemma-CMB pair-indicator-average
   certificate family on BAL", and explicitly excludes different statistics,
   different variance arguments, different proof targets, and non-BAL
   generality. No M2 closure claim.

## Minor wording note (non-blocking)

Proposition BAL-PB4 item (4) says "For the 16383 nonempty sets with
`n_Q==0` ... route A applies..." but route A (Lemma CMB) requires `f_Q>=1`;
the 4095 of these with `f_Q==0` (and `delta_Q==0`) are balanced and have no
route-A certificate. The note's minimization line is correctly restricted to
`n_Q==0, f_Q>0`, and the verifier computes route-A only when `nQ==0 and fQ>0`.
This is a wording imprecision, not a mathematical error.

## Evidence

- Packet verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary4.py` (PASS).
- Packet verifier mutation: `--mutate` 5/5 caught.
- Audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary4_audit.py` (PASS).
- Audit verifier mutation: `--mutate` 5/5 caught.

## Ledger

- Question: is the BAL pair-meter boundary4 packet mathematically/arithmetically
  sound and scope-safe as a fail-closed obstruction?
- Result: PASS (minor wording note). The exhaustive 65535-set boundary, minima,
  named-candidate values, and budget comparison are independently reproduced.
- Epistemic class: finite-checked exhaustive witness computation + proved
  algebraic lower-bound form (as claimed by the packet).
- Assumptions: #506 M2 scope lock; imported Lemma PM/CMB/BAL witness definitions.
- Evidence: this audit note and both verifiers above.
- Failed approaches: none (audit only; no closure attempt).
- Recommended next packet: a non-pair-indicator-average statistic for BAL (or a
  proof that a broader natural class has the same leading obstruction), with an
  explicit budget comparison; keep separate from TWO/SHADOW/HIGH-P.
- Branch and commit: see final response (this audit packet).
