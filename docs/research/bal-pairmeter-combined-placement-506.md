# BAL pair-meter combined certificate: placement-independent certified subclass (#506 M2, epsilon=1/20)

**Status.** Small exact note + verifier. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the BAL (pair meter) residual inside XREP-RM / BL-balanced is in scope.

## 0. Question

The combined AA+CC certified subclass certifies a BAL-AC instance by the route-A combined pair meter whenever `h >= H_spat` and `t >= T_comb(h,L)`. That note fixes the arrangement `S_{w,t}=A^{t+1}C^{t+1}(AC)^{w-t-1}`. This note makes explicit that the certificate is in fact placement-independent: the spatial variance bound `V_Q <= f_Q^2/(h*m)` (Lemma PM(5)) is universal for route-A absent pairs, so the combined certificate depends only on the counts `(h,t)`, not on the arrangement of the `AA`/`CC` occurrences. Consequently the certified subclass and the sharp threshold `T_comb` apply to every BAL-AC word with those counts.

## 1. Sources

- [bal-pairmeter-combined-certified-subclass-506.md](bal-pairmeter-combined-certified-subclass-506.md)
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM(5))
- bal-pairmeter-aa-exact-boundary-506.md (merged packet)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## 2. Placement-independent variance bound

**Lemma PI (universal spatial bound).** [proved algebra] Let `Q` be a set of pairs absent from every run word with total count `f_Q >= 1`. For any circular word `S` of length `h` with those counts, for any start `s` and window length `m`,

`cnt_Q(s,m) <= f_Q` (a window cannot contain more occurrences than exist),

and hence, using `sum_s cnt_Q(s,m) = m f_Q`,

`V_Q := (1/h) sum_s (cnt_Q(s,m)/m - f_Q/h)^2 <= f_Q^2/(h*m)`.

The bound is independent of the arrangement of the `Q`-occurrences. The leading `54*V2(Q)*h^4/(m*f_Q^2)` term is likewise arrangement-independent.

*Proof.* `cnt_Q(s,m) <= f_Q` gives `sum_s cnt_Q(s,m)^2 <= f_Q * sum_s cnt_Q(s,m) = m f_Q^2`. Expanding `V_Q` and substituting yields the bound. QED.

## 3. Certified subclass (placement-independent)

Let `S` be a BAL-AC word in the sense of the certified-subclass note with a single dominant run word `P=AC` (period `p=2`), so `AA` and `CC` are absent from every run word (route-A absence `n_{AA}=n_{CC}=0`), length `h=2w`, letter balance `N_A=N_C=w`, and absent-pair counts `f_AA=f_CC=t` (so `f_Q=2t` for `Q={AA,CC}`), `1 <= t <= w-1`. The placement of the `AA`/`CC` occurrences inside the non-cycle (tail) structure may vary; the certificate uses only `f_Q`, `h`, `L`, `m`, and the universal bound of Lemma PI, and is therefore placement-independent among such words. In particular, at `(h,L)=(10^7,1000)`:

`T_comb = 6967`, so every such BAL-AC word (same run word `P=AC`, any placement of the `AA`/`CC` occurrences in the tail), subject to the primitivity and singleton-`L`-spectrum fibre conditions of the scope lock, with `w=5*10^6` and `6967 <= t <= 5*10^6-1` is certified by the combined AA+CC route-A meter.

The sharp obstruction is unchanged: if `t < 2667` (leading term) or `h < H_spat = 8,532,378` (spatial term) or `h <= 5332` (combinatorial), no such word can make the combined certificate meet budget, because the obstruction terms do not depend on placement.

## 4. What this does not claim

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that arrangement never matters for other statistics; only for the Lemma-PM/Lemma-CMB pair-indicator certificate considered here.
- No Lean proof.

## 5. Verifier

[verify_506_bal_pairmeter_combined_placement.py](verify_506_bal_pairmeter_combined_placement.py) (stdlib, `python3 -I`). Checks: [A] constants; [B] universal `V_Q` bound algebra on a small example; [C] placement-independent threshold at `(10^7,1000)`: `t=6966` fails, `t=6967` passes with margin; [D] sharp obstruction `t=2666` fails leading term; [L] local links and no-closure markers. `--mutate` makes one block fail and exits 1.

## 6. Ledger

- Question: make the placement-independence of the combined AA+CC certified subclass explicit (#506 M2, epsilon=1/20).
- Result: the universal bound `V_Q <= f_Q^2/(h*m)` (Lemma PI) makes the combined certificate arrangement-independent; the certified subclass and threshold `T_comb` (e.g. `6967` at `(10^7,1000)`) and the sharp obstruction (`t<2667`, `h<H_spat`, `h<=5332`) apply to every BAL-AC word with the stated counts.
- Epistemic class: proved algebra + finite arithmetic.
- Assumptions: scope lock; imported Lemma PM/CMB; BAL-AC counts.
- Evidence: this note and verifier.
- What this does NOT claim: no M2 closure; no general lower bound beyond the Lemma-PM/Lemma-CMB certificate form.
