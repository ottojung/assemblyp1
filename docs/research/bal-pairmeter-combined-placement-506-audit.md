# Audit: BAL pair-meter placement-independent certified subclass (#506 M2, epsilon=1/20)

**Target.** `research/506-s51-bl-bal-followup8-audit-20261231` @ commit `9e656590a` (worktree `blbalanced_bal_followup8_506`): "Add BAL pair-meter placement-independent certified subclass note and verifier (#506 M2)" — files `docs/research/bal-pairmeter-combined-placement-506.md` and `docs/research/verify_506_bal_pairmeter_combined_placement.py`.
**Audit branch.** `research/506-s51-bl-bal-followup8-audit-20261231` (this worktree), based on `origin/optimal-noisy`.
**Scope lock.** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. No other noise rates. No milestone closure claim.

**Verdict: PASS (with repairs R-PI-1, R-PI-2).** No XREP-RM/M2 closure claim is supported or made. The core mathematical identity (Lemma PI universal spatial bound) is correct; the placement-independence conclusion is valid within the route-A certified subclass. One over-broad "any arrangement" wording was repaired (R-PI-1). The verifier passes and catches the intended mutations.

## 1. Mathematical correctness

**Model (epsilon=1/20).** As in [bal-meter-506.md](bal-meter-506.md): symmetric substitution channel `K(a|a)=19/20`, `K(b|a)=1/60`, inverse channel `M` with match `59/56` / mismatch `-1/56`, `rho=3307/3136`, `R=59/56`. Unchanged and correct.

**Lemma PI (universal spatial bound).** [proved algebra] For a set `Q` of pairs absent from every run word, `f_Q >= 1`, and any circular word `S` of length `h` with those counts, `cnt_Q(s,m) <= f_Q` (a window cannot contain more occurrences than exist) and `sum_s cnt_Q(s,m) = m f_Q` (each occurrence lies in exactly `m` windows). Hence `sum_s cnt_Q(s,m)^2 <= f_Q * sum_s cnt_Q(s,m) = m f_Q^2`, and expanding

`V_Q = (1/h) sum_s (cnt_Q(s,m)/m - f_Q/h)^2 = sum_s cnt_Q(s,m)^2/(h m^2) - f_Q^2/h^2 <= f_Q^2/(h m) - f_Q^2/h^2 <= f_Q^2/(h m)`.

The bound uses only `f_Q`, `h`, `m`; it does not use the arrangement of the `Q`-occurrences. Verified independently on three examples (alternating dense, clustered, and the note's [B] example) and by the algebra above. PASS.

**Placement-independence of the combined certificate.** Lemma CMB (combined certified-subclass note) gives, for route-A `Q`, `Bpair(Q) = ceil((54*V2(Q)*h^4/(m*f_Q^2) + 18*h^3/m + 2*(|Q|*R^2+1)*h^2/f_Q)*ln(8192))` with `V2({AA,CC}) = 1.1130441254945858`, `|Q|=2`, `f_Q=2t`. `V2(Q)` is a finite channel evaluation independent of the genome arrangement; the spatial term uses only the universal bound `V_Q <= f_Q^2/(h m)`. Thus, among words with the same run word `P=AC` (so `AA,CC` remain route-A absent) and the same counts, the certificate and threshold `T_comb` depend only on `(h,t)`. PASS, subject to R-PI-1 (route-A absence / run structure must be stated).

**Thresholds (finite arithmetic).** At `(h,L) = (10^7, 1000)`, `m = 998`:
- `T_comb = 6967`: `Bpair(6966) = 190480216341907505152 > budget 190476190476190449664`; `Bpair(6967) = 190472190871431118848 <= budget` (margin `3999604759330816`). Verified.
- Leading-term necessary: `f_Q = 2t >= sqrt(54*V2*ln(8192)/c_B) = 5332.331...`, so `t >= 2667` (`2*2666 = 5332 < 5332.331`, `2*2667 = 5334 >= 5332.331`). Verified.
- Spatial necessary: `h >= H_spat = 18*ln(8192)*L/(m*c_B) = 8,532,377.869...`, i.e. `8,532,378`. Verified.
- Combinatorial: `f_Q = 2t <= h-2` (since `t <= w-1 = h/2 - 1`), so impossible for `h <= 5332`. Verified.

**Scope.** No closure claim for BAL, R_BAL, XREP-RM, or milestone 2. No Lean proof. No new noise rate. PASS.

## 2. Cost

The placement note does not change the meter or its cost: the combined AA+CC route-A meter is the same `O(L)`-per-read / `O(nL)`-total procedure as in the combined certified-subclass note (one pass over `m <= L-1` pair positions per read, O(1) working memory). The universal bound is an algebraic inequality and adds no runtime. Consistent with the scope lock. PASS.

## 3. Verifier

Ran on the target content:
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_placement.py` -> `OK: bal-pairmeter-combined-placement checks passed` (exit 0).
- `python3 -I docs/research/verify_506_bal_pairmeter_combined_placement.py --mutate` -> `MUTATION: A constants, B vq bound, C threshold, D obstruction, L links caught` (exit 1).

Independent audit verifier (this packet): `docs/research/verify_506_bal_pairmeter_combined_placement_audit.py` (stdlib, `python3 -I`):
- recomputes the Lemma PI bound on three independent small arrangements and checks the algebra;
- recomputes `Bpair`/budget and the `6966/6967` boundary;
- recomputes the leading-term `nec` boundary (`2*2666 < nec <= 2*2667`);
- recomputes `H_spat`;
- checks the proposer verifier passes and that `--mutate` exits 1 (black-box);
- checks local links and no-closure markers;
- checks `scripts/check-research-docs.py`.
- `--mutate` (audit's own semantic mutations) exits 1.

## 4. Scope/claims

- No closure claim: stated in note sections 4 and 6 and in the verifier [L] marker. PASS.
- No Lean/axiom/sorry: no Lean files touched. PASS.
- Only epsilon = 1/20. PASS.
- Citation `bal-pairmeter-aa-exact-boundary-506.md (merged packet)` is a merged-packet reference, not a repository file; the note already marks it parenthetically. Non-blocking (R-PI-3).

## 5. Docs/merge hygiene

- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- Relative links in the note (`bal-pairmeter-combined-certified-subclass-506.md`, `bal-meter-506.md`, `joint-input-linear-goal-506.md`) resolve; the verifier [L] block checks them.

## 6. Repairs applied (this audit branch)

- **R-PI-1 (scope wording, applied to target note).** Section 3 of `bal-pairmeter-combined-placement-506.md` said "every BAL-AC word (any arrangement)" without stating the route-A precondition. Repaired to require the same single dominant run word `P=AC` (period `p=2`) with `AA,CC` absent from every run word, primitivity, and the singleton-`L`-spectrum fibre conditions; placement-independence is among such words (placement of the `AA`/`CC` occurrences in the tail). No mathematical claim changed.
- **R-PI-2 (verifier boundary, recorded).** The proposer verifier [D] checks only `2*2666 < nec`. The complementary boundary `2*2667 >= nec` and the `H_spat` numeric are verified here (audit verifier) and recorded; recommend adding them to the packet verifier. No claim changed.
- **R-PI-3 (citation, non-blocking).** `bal-pairmeter-aa-exact-boundary-506.md` is a merged-packet citation, not a repository file. Already parenthetical; no change.

## Evidence

- Target note: [bal-pairmeter-combined-placement-506.md](bal-pairmeter-combined-placement-506.md)
- Target verifier: [verify_506_bal_pairmeter_combined_placement.py](verify_506_bal_pairmeter_combined_placement.py)
- Audit verifier: [verify_506_bal_pairmeter_combined_placement_audit.py](verify_506_bal_pairmeter_combined_placement_audit.py)
- Cited context: [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md), [bal-meter-506.md](bal-meter-506.md), [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- Commands: `python3 -I docs/research/verify_506_bal_pairmeter_combined_placement.py`; `... --mutate`; `python3 -I docs/research/verify_506_bal_pairmeter_combined_placement_audit.py`; `... --mutate`; `python3 scripts/check-research-docs.py`.
