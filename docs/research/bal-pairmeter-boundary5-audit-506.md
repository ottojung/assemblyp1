# Independent audit: BAL pair-meter boundary5 (#506, M2)

**Verdict: PASS.**

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive
circular singleton own-length L-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 BAL pair-meter boundary5 family is in scope.

## Audited packet

- `research/506-bal-pairmeter-boundary5-20261231` tip `f4c57d531`
  ("research: BAL pair-meter boundary5 (#506 M2)"), based on
  `origin/optimal-noisy` tip `6950bc2d8`.
- Files: `docs/research/bal-pairmeter-boundary5-506.md`,
  `docs/research/verify_506_bal_pairmeter_boundary5.py`.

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
   `python3 -I docs/research/verify_506_bal_pairmeter_boundary5.py` against
   the packet files checked out from its branch: PASS, 498 checks, 6 blocks
   (A-E,L). `--mutate` caught 5/5 mutations (script exits 1 by convention
   when all mutations are caught).

3. **Independent recomputation (audit verifier).**
   `docs/research/verify_506_bal_pairmeter_boundary5_audit.py` (stdlib only)
   independently reconstructs the BAL witness (`L=1000,h=5000,p=2,P=AC`,
   tail 25 A + 25 C shuffled by `Random(50656)`), recomputes cyclic pair
   counts and `n_q` values, checks channel identities, computes `V2(Q)`
   exactly for all 65535 nonempty pair sets, recomputes the PM(6)-uniform
   full Bernstein sufficient count `Bpair(Q)` and the PM(5) conservative
   route-A count for `AA`. It confirms:
   - `f_AA=f_CC=13, f_AC=f_CA=2487`, others 0; `n_AC=n_CA=1`, others 0.
   - balanced (`delta_Q==0`) exactly 24575 sets; unbalanced 40960.
   - min PM(6)-uniform `Bpair` = `121,379,440,402` at the 14-pair
     complement of `{AC,CA}` (and symmetrically the 14-pair complement of
     `{AA,CC}`), `delta=+/-52`, `V2=1.040340043862`, ratio
     `10195.873` to budget.
   - min by `|delta|=26`: `464,013,454,274`.
   - named PM(6)-uniform values: `AA=505,355,862,361`,
     `AC=505,311,898,441`, `AA+CC=129,457,430,021`,
     `AC+CA=129,457,430,021`, `comp(AA,CC)=121,379,440,402`,
     `comp(AC,CA)=121,379,440,402`.
   - PM(5) conservative route-A count for `AA` = `2,025,514,118,961`.
   - every unbalanced set has `Bpair > budget = 11,904,761.904761903`.

4. **Formula/meaning checks.** `Bpair(Q)` is the full Bernstein sufficient
   count
   `(2*(3*V2/m + V_sp) + 2*Rrange*e/3)/e^2 * ln(8192)`,
   `e=|delta_Q|/(3*h^2)`, `Rrange=|Q|*R^2+1`, `R=59/56`, dropping nothing
   (it includes the spatial variance term `V_sp`). The leading-term lower bound
   `Bpair >= 54*V2*ln(8192)*h^4/(L*delta_Q^2)` is a valid lower bound
   (dropping nonnegative `V_sp` and the range term and using `m<L`).
   `V2` spot checks: `V2({AA})=rho^2=1.1120294319098813`,
   `V2({AA,CC})=V2({AC,CA})=1.1130441254945858`,
   `V2(comp of {AA,CC})=1.0403400438619326`.
   Complement identity: `G_Q + G_{Q^c}=1` and `delta_{Q^c}=-delta_Q` for the
   actual complement, verified on BAL for `Q={AA,CC}`.

5. **Structural balanced-count.** Independently derived:
   `n_Q==0` (16383 sets): balanced iff `f_Q==0` (4095, AA/CC absent);
   `n_Q==1` (32768 sets): balanced iff `f_Q==2500` (16384);
   `n_Q==2` (16384 sets): balanced iff `f_Q==5000` (4096);
   total balanced 24575, matching the packet.

6. **Scope/overclaim.** The note states "No closure claim for milestone 2",
   frames the result as a "fail-closed obstruction for the Lemma-CMB
   pair-indicator-average family on BAL", and explicitly excludes different
   statistics, different variance/range bounds, non-Bernstein arguments,
   different precision targets, longer-pattern meters, and non-BAL generality.
   No M2 closure claim is made.

## Minor notes (non-blocking)

- The packet's prose says the 14-pair complement indicator has a "larger range
  term" than `AC+CA`; since `Rrange` depends only on `|Q|`, the 14-pair
  complement indeed has a larger range term than the 2-pair set `AC+CA`, so
  this is consistent. The V2 improvement (1.040340 vs 1.113044) dominates,
  as the packet states.
- The PM(5) count is 4x the PM(6) count only in the leading term; the full
  ceil'd counts differ slightly, and the packet reports the exact PM(5) value
  `2,025,514,118,961`, which the audit reproduces.

## Evidence

- Packet verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary5.py` (PASS, 498 checks).
- Packet verifier mutation: `--mutate` 5/5 caught.
- Audit verifier: `python3 -I docs/research/verify_506_bal_pairmeter_boundary5_audit.py` (PASS).
- Audit verifier mutation: `--mutate` 5/5 caught.

## Ledger

- Question: is the BAL pair-meter boundary5 packet mathematically/arithmetically
  sound and scope-safe as a fail-closed obstruction?
- Result: PASS. The exhaustive 65535-set boundary, minima, named-candidate
  values, PM(5) conservative count, and budget comparison are independently
  reproduced.
- Epistemic class: finite-checked exhaustive witness computation + proved
  algebraic lower-bound form (as claimed by the packet).
- Assumptions: #506 M2 scope lock; imported Lemma PM/CMB/BAL witness
  definitions.
- Evidence: this audit note and both verifiers above.
- Failed approaches: none (audit only; no closure attempt).
- Recommended next packet: a non-pair-indicator-average statistic for BAL (or a
  proof that a broader natural class has the same leading obstruction), with
  an explicit budget comparison; keep separate from TWO/SHADOW/HIGH-P.
- Branch and commit: see final response (this audit packet).