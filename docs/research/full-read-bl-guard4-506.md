# A uniform second-moment length guard for `L < h < 2L`: completeness at the implemented gate, an unconditional weak guard for `L <= 11856`, weak soundness off `E*` (conditional on `MI` off `E_9`), the `E17` defect-family obstruction at the certified scale, and `(GUARD)` open for `L >= 11857` (#506 milestone 2)

Status: **research note, repaired after the independent audit at `456ceb67`; the repair was independently re-audited at `615f7484` (branch `research/506-s49-g4reaudit-20261212`): PASS with one textual repair, applied here at integration (Section 5.1's `Miss` has `b+2`, not `b+1`, adjacency positions; no statement or conclusion changes); weak `(GUARD)` for `L < h < 2L` is proved by [full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md) (audited, with repairs); the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half. Later result: the class `E*` is NON-EMPTY (explicit audited pair at `L_0 = 219302440` and beyond, [full-read-bl-estar-506.md](full-read-bl-estar-506.md)), so `E*`-emptiness for `L >= 11857` is false and `Psi_2` is not a `(GUARD)` there; more generally no bounded-order guard of the classes defined in [full-read-bl-hierarchy-506.md](full-read-bl-hierarchy-506.md) is a `(GUARD)`.** The repair is on branch `research/506-s49-g4fix-20261212`, based on the guard4 branch `research/506-s49-guard4-20261212` at `ff0e24e2` (which was based on `origin/optimal-noisy` at `2943c0b7`). What changed: (1) `Theorem S` is restated exactly: it is unconditional on `E_9 \ E*` and conditional on guard3's `MI` at the tested coordinate (exponent `u+2`) on the remaining off-`E_9` case; the audit's unconditional range `18 <= L <= 11856` is added and proved, so `E*` is empty there and the open range is `L >= 11857`. (2) `Theorem C` is restated at the implemented gate `n >= 10^7 L(u + ceil(log2 L) + 1)`; the old displayed threshold `10^7 L(u + ln L)` is refuted by the exact counterexample `L = 18`, `u = 3`, `n = 1619999999`, and `C_G = 3*10^7` restores a sufficient `L(u + ln L)` form. (3) The `E17` constant slips are fixed: `G = 31` (not `25`) in Proposition 7.1, the pure-pattern `Var(T_w)` difference is `1/(3b(b-4)^2)` (not exactly `8/(3L^3)`), and the per-letter lag split is `1/(3b)+1/(3b)` (not `2/(3b)+2/(3b)`). It remains a research note with new proved completeness for a composite guard `Psi_2`, a new proved weak-soundness theorem off an explicit exceptional class, an exact realisable `E17` defect family on which the letter-count and aggregate `9`-mer second moments are below their fluctuation scale at the `X5`-certified sample size (failed approaches, labelled as such), a proved read-boundary lag statistic that detects that family at every `n >= C_0 N*`, and `(GUARD)` left open for `L >= 11857`. Session 49, 2026-12-12. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. No Lean, no manuscript or slide change, no merge, no GitHub post. It does **not** solve milestone 2, does not discharge `X10'`, and claims no general lower bound and no impossibility for general `O(nL)` tests.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P, Definition V, `C_506`, `N*`, `X5` items 1-4, `X10'`);
[full-read-bl-guard-506.md](full-read-bl-guard-506.md) on `origin/optimal-noisy` (dominant-run collision, repaired form; `(GUARD)` statement);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (tag 11);
`docs/research/full-read-bl-guard2-506.md` on `origin/research/506-s49-guard2-20261212` at `2b72b616` (Theorem A: no pair of `C_506` truths with `q_S != q_T` forces abstention at the `N*` scale; Proposition 3.2: letter-count variance test for `h >= 2L` at `C_G = C_0 = 2^28`; conditional tag table of its Section 5), with its audit on `origin/research/506-s49-g2audit-20261212`;
`docs/research/full-read-bl-guard3-506.md` on `origin/research/506-s49-g3fix-20261212` at `46989143` (now merged into `origin/optimal-noisy`; Theorem G1c: the `Psi_9` weak guard off `E_9` at `C_G = 10^6`, `C_0 = 2^40`, with soundness conditional on `MI`; Proposition 5.1: the `L = 400`, `h = 600` pair agreeing to order 71, clean `A^9`-count variances `754.40` vs `15.06`; Proposition 5.2: fixed-order barrier; Section 6.4: strong-form gap), and its re-audit `docs/research/full-read-bl-guard3-reaudit-506.md` at `94d9b6d6` (also merged into `origin/optimal-noisy`; confirms `MI` is exactly the Bernstein condition and the crude `MI-9` threshold holds only for `L <= 10`);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (Theorem 2 polynomial upper bounds `N*(L+1,L,1/8) <= 36L^5`, `N*(2L,L,1/8) <= 160L^5`, via Lemma 2.1; hence `N*(B,L,1/8) <= 160L^5` for `B <= 2L` by monotonicity);
[shared-verify-composition-506.md](shared-verify-composition-506.md) (tags 0-11);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`, `C = 2^4149`).

Companion finite verifier:
[`verify_506_full_read_bl_guard4.py`](verify_506_full_read_bl_guard4.py)
(standard library only; exact `Fraction`/integer arithmetic; no randomness;
no floating point in any decision; decimal printouts labelled NUMERIC).
Recorded output is in Section 9.

Labels: **proved** (argument here), **imported** (proved in a named note at its stated scope), **verified finite** (exact bounded computation), **open**, **conjecture** (labelled, unproved), **heuristic** (labelled scaling argument, not a proof).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`, `M = K^{-1}` (`59/56` diagonal, `-1/56` off), `alpha = 59/56`, `u >= 3` an integer exponent (`delta = 2^-u`), `L >= 18` unless stated, `C_506 = C_506(L)`. `Psi_9` is the guard3 test (its Definition 2.0: letter-mean test UM plus linear `9`-mer test LIN9), `E_9(S,g)` its exceptional class (order-1 and order-9 linear frequencies of `S` length `h`, `L < h < 2L`, and of `g` length `L` all equal).

- **The guard `Psi_2` (Section 2).** For `L >= 18`: accept `g` iff (i) `Psi_9` at exponent `u+2` accepts, (ii) the letter-count aggregate second moment (median-of-means over `G = 6u+13` groups) is within `tau_L = 7L*sqrt(u/n)` of `29L/300`, and (iii) all `128` read-boundary lag statistics (`s = 1..8`, all letter pairs `(a,b)`, debiased pair indicators of read positions `(0, L-s)`) are within `tau_lag = 8*sqrt(u/n)` of their candidate values `R_g(s;b,a)`. Gate `n >= 10^7 L(u + ceil(log2 L) + 1)` (at least `10^7 L(u+ln L)`), else reject. Worst-case `O(nL)` word-RAM for `n >= 1` (Lemma 2.2).
- **Theorem C (completeness; proved here modulo imported `Psi_9`, Section 3).** If `|S| = L`, `g` a rotation of `S`, and `n >= 10^7 L(u + ceil(log2 L) + 1)` (the implemented gate), then `Pr[Psi_2 accepts] >= 1 - 2^-u`. Consequently the coarser form with `C_G = 3 * 10^7` holds: `n >= 3 * 10^7 L(u+ln L)` suffices, since the gate is at most `3 * 10^7 L(u+ln L)`. The old displayed threshold `n >= 10^7 L(u+ln L)` alone is **false** as a hypothesis: at `L = 18`, `u = 3`, `n = 1619999999` it holds while `Psi_2` rejects at the gate `1620000000`.
- **Theorem S (weak soundness off an explicit exceptional class; proved here modulo imported `Psi_9`/`G1c`, Sections 4 and 6).** Let `C_0^{(2)} = 5 * 2^40`. If `S in C_506`, `L < |S| < 2L`, `B >= |S|`, `n >= C_0^{(2)} N*(B,L,2^-u)`, `|g| = L`, and `(S,g)` is not in
  ```
  E* = { E_9(S,g)  and  Delta_{s,a,b}(S,g) = 0 for all s=1..8, all a,b
         and  letter gap < 1/(250 sqrt(L)) },
  ```
  (`Delta` the read-boundary lag gaps of Section 4.2; letter gap `lambda^2 W_block(S)` of Section 4.1), then `Pr[Psi_2 accepts g] <= 2^-u` **unconditionally if `E_9(S,g)` holds** (lag route when some `Delta != 0`; letter route when `Delta = 0` and the letter gap is large), and **conditionally on `MI`** (the guard3 `G1c` inequality at a differing coordinate, at exponent `u+2`; Section 6.1) **if `E_9(S,g)` fails**. It is **not an unconditional theorem for `L >= 11857`**: the missing hypothesis off `E_9` is exactly `MI`. For `18 <= L <= 11856` the hypothesis can be dropped: `E*` is empty and the letter component rejects every pair (Corollary 6.4), so `Psi_2` is a weak `(GUARD)` there at `(C_G, C_0) = (3 * 10^7, 5 * 2^40)`.
- **The defect family (Sections 5 and 7; proved + verified finite).** For even `b >= 22`, `L = 2b`, `h = 3b`:
  ```
  S_b = alternating ACAC... with segments 0101 replaced by 0011 at starts 0, b-2, 2b-2
  T_b = alternating ACAC... with segments 0101 replaced by 0011 at starts 0, b-2
  ```
  (letters `0 = A`, `1 = C`). Both are in `C_506(L)` (primitivity and distinct `(L-1)`-mers proved in Section 5.1 by a double-adjacency gap argument) and their linear frequencies agree at **every order 1..17** (Section 5.2), so `Psi_9` accepts `T_b` under `S_b` w.h.p. Exact population gaps (Section 5.3, verifier [B]):
  - letter-count aggregate: `lambda^2 W_block = 3136/(675L)` (with `W_block = 8/(3b)`);
  - aggregate `9`-mer second moment `Delta_mu = 16/(3L(L-8)^2)` (defect-pattern count variances agree exactly; both pure-pattern variances differ by `4/(3b)` count units; conditional-noise terms agree by `E17`);
  - read-boundary lags: `Delta_1 = 4/(3L)`, `Delta_2 = 8/(3L)`, `Delta_3 = -4/(3L)` (letter equalities).
  Consequences (Section 7): the letter component accepts the wrong candidate with probability tending to `1` at the `X5`-certified scale `n_1 = ceil(C_0 c_B B^4 u/L)` (`B = 3b`, `u = 3`, any fixed `C_0`; proved by a CLT with explicit variance bounds `L^2/400 <= Var(Z) <= L^2/25` for this family) — **a failed approach, labelled as such**: at larger `n` (in particular if the true `N*` is `Omega(L^4)`) the same letter statistic does separate the pair, and the true `N*` exponent between the proved bounds `c_B B^4 u/L <= N* <= 160L^5` (`u=3`) is open (`X5(5)`), so this is not an impossibility proof for the letter statistic at the true `N*` scale. By contrast the lag component rejects `S_b` at **every** `n >= C_0^{(2)} N*` (Bernstein; gap `>= 1/h` on `E_9` by integrality, Section 6.1).
- **`(GUARD)` for `L < h < 2L`: OPEN for `L >= 11857` (Section 8); proved in the weak form for `18 <= L <= 11856` (Corollary 6.4).** For `18 <= L <= 11856`, `E*` is empty by Lemma 4.1 and the letter component rejects every pair, so `Psi_2` is a weak `(GUARD)` at `(C_G, C_0) = (3 * 10^7, 5 * 2^40)` with no `MI` hypothesis. For `L >= 11857` the exact missing steps are: (i) the emptiness (for primitive `S`) of `E*`, equivalently: every `E_9` pair with all read-boundary lag gaps zero has letter gap `>= 1/(250 sqrt(L))`; and (ii) `MI` for every pair off `E_9` (Theorem S is conditional there). For defect-block families with two flips per defect, (i) is proved in the strong form `Delta != 0` (Section 5.4: `Delta_1 = 4/(3L)` by flip-pair counting; in fact `Delta_{s} != 0` for some `s <= 3` for every such family with spacings `(b-2,b,b+2)`, and the flip-pair argument shows `Delta_1 != 0` unless all spacings are equal, i.e. unless the word is periodic). For `L >= 11857`, `E*` emptiness is **conjecture** (labelled): paired-defect constructions cancelling all `Delta_{s,a,b}` are not ruled out here. The strong form of `(GUARD)` (existence over `g`) additionally needs candidate uniformity that `Psi_9`/`Psi_2` do not supply (guard3 Section 6.4, imported as a proof-technique gap). Combined with guard2 Proposition 3.2 (`h >= 2L`, strong form, imported), the weak form of `(GUARD)` for all `h != L` would follow from `Psi_2` weak soundness together with (i) and (ii); the strong form would follow from `Psi_2` plus uniformity.
- **Composition (Section 8).** No branch is upgraded: `U_aud'''` and `C = 2^4149` are unchanged. Conditional on the strong form of `(GUARD)` at `C_0^g = 5 * 2^40`, tags 7, 8, 11 would become `(P-sound)` at `C_0 = 5 max(C_0^{slice}, C_0^g)` (tag 7: `25 * 2^40 = 27487790694400`; tag 8: same; tag 11: `1.5 * 10^14`), keeping home classes `H_ACAG^bal`, `R1`, `A_dag` respectively (imported conditional constants, guard2 Section 5). Even then `X10'` is not discharged (home classes do not cover `H_10`).

## 1. Setting and imported inputs

### 1.1 Read law, `C_506`, `N*`, yardstick

As in guard3 Section 1.1 (imported): `S in C_506(L)` primitive circular, own-length `L`-spectrum fibre singleton, `h = |S| >= L`; reads are uniform-start oriented length-`L` windows through `K^{tensor L}`, `eps = 1/20`; `N*(B,L,delta)` minimax with comparator knowing `B` not `h`; audited `X5`: monotonicity in `B`; `N* >= c_B B^4 t/L` for `B > L`, `c_B = 1/52500`, `t = log2(1/delta)`; `10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`; `N* >= 1`. Also imported (guard3, the `X2'(c)` shift-2 bound): `N*(B,L,2^{-(u+2)}) <= 5 N*(B,L,2^-u)` for `u >= 3`.

### 1.2 `(GUARD)`, weak and strong; Definition P

`(GUARD)` asks for absolute `C_G, C_0` and a randomized worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` (`|g| = L`) with completeness at `n >= C_G L(u+lnL)` under `|S| = L`, `g in [S]`, and **strong** soundness `Pr[exists length-L g : Psi accepts g] <= 2^-u` under `|S| > L` at `n >= C_0 N*(B,L,2^-u)`. The **weak** form fixes `g` in the soundness clause (the packet's task 1 form: reject every `S` that could make a `B = L` branch output the fixed word `T`). `Psi_2` below is deterministic, hence randomized in the `(GUARD)` sense. Definition P/V and tags 0-11 are as in composition3/shared-verify (imported, Section 8.2).

### 1.3 Imported inputs used at stated scope

- Guard3 Theorem G1c (`Psi_9`, `L >= 18`, `Lambda_9 = 10^4`, `Lambda_1 = 256`, `C_G = 10^6`, `C_0 = 2^40`; fixed note at `46989143`, re-audited at `94d9b6d6`, both merged into `origin/optimal-noisy`): completeness `Pr >= 1-2^-u` at `n >= C_G L(u+lnL)` (unconditional); weak soundness `Pr[Psi_9 accepts g] <= 2^-u` off `E_9` at `n >= C_0 N*(B,L,2^-u)` **conditional on `MI`** at a differing coordinate (Section 6.1 restates `MI` at exponent `u+2`). Its Lemma 3.1 variance bounds (`Var(X_a/L) <= 1/4`, `Var(T_w) <= 200(f_w+1/L)`) and Lemma 3.2 gaps (`>= lambda/(Lh)`, `>= 1/(4L^2)`) are used only through Theorem G1c. Guard3 Proposition 3.3 (`L <= 17`, order-`L-1` test) is proved there; `Psi_2` is nevertheless stated for `L >= 18` only (Section 10).
- Guard2 Theorem A (imported): every pair of class truths with `q_S != q_T` is separated by the optimal pairwise test at `<= C(delta) N*`; no pairwise obstruction for such pairs exists.
- Guard2 Proposition 3.2 (imported): the letter-count variance test satisfies both `(GUARD)` clauses (strong form) for `|S| >= 2L` at `C_G = C_0 = 2^28`.
- Length-guard Theorem 2 (imported): `N*(2L,L,1/8) <= 160L^5`; by monotonicity `N*(B,L,1/8) <= 160L^5` for `B <= 2L`. The matching-scale upper bound `N* <= C B^4 t/L` (`X5(5)`) is **open** (imported statement of openness); this note uses only the two proved bounds and labels every scale claim by which bound it uses.

## 2. The guard `Psi_2`

Fix `L >= 18`, `u >= 3`. Constants (all checked exactly in verifier [C]):
`C_G^{(2)} = 10^7`, `C_0^{(2)} = 5 * 2^40`, `K_L = 7` (letter threshold), `K_lag = 8` (lag threshold), `G = 6u+13` (median-of-means groups, odd).

**Definition 2.0 (`Psi_2`).** Input `Y_1..Y_n`, `g` (`|g| = L`), `u`.
1. *Gate.* If `n < 10^7 L (u + ceil(log2 L) + 1)`, reject. (`ceil(log2 L)+1 >= ln L`, so above the gate `n >= 10^7 L(u+ln L)`; below-gate rejection is sound and only changes `C_G` by a constant factor, as in guard3's gate remark.)
2. *`Psi_9` component.* Run guard3's `Psi_9` at exponent `u+2` (UM + LIN9 thresholds with `u+2`). Reject if it rejects.
3. *Letter component.* For each read `i` and letter `a` let `X_{i,a}` be the count of `a` in `Y_i`, `mu_a(g) = lambda c_a(g) + L/60 = (56 c_a(g) + L)/60`, and `Z_i = sum_a (X_{i,a} - mu_a(g))^2`. Partition the reads into `G` consecutive groups of sizes differing by at most 1, let `Zbar_g` be the group means and `Zmed` their median (deterministic linear-time selection). Reject unless `|Zmed - 29L/300| <= tau_L`, `tau_L^2 = 49 L^2 u / n` (exact rational compare).
4. *Lag component.* For `s = 1..8` and letters `a,b` let `xi_{i,s,a,b} = M(a, Y_{i,0}) M(b, Y_{i,L-s})` and `xibar_{s,a,b} = (1/n) sum_i xi_{i,s,a,b}`. Let `R_g(s;a,b) = #{r : g_r = a, g_{r+s} = b}/L` (cyclic lag `s` in `g`). Reject unless `|xibar_{s,a,b} - R_g(s;b,a)| <= tau_lag` for all `s,a,b`, where `tau_lag^2 = 64 u / n` (exact rational compare; `xi` values are in `{3481/3136, -59/3136, 1/3136}`, scaled integers).
Accept iff all three components accept.

**Lemma 2.2 (cost; proved here).** *`Psi_2` is deterministic and worst-case `O(nL)` word-RAM for every `n >= 1`.*

*Proof.* Below the gate: `O(1)` parameter compares plus `O(L)` to read `g`, and `O(L) <= O(nL)` for `n >= 1`. Above the gate, `n >= 10^7 L(u+lnL)`: the `Psi_9` tensor sweep costs `O(4^9)` integer operations on `O(log(nL))`-bit words, absorbed since `nL >= 10^7 * 18^2 * 3 > 36 * 4^9` (exact, verifier [C]); counting windows and UM are `O(nL)` (guard3 Lemma 2.2). Letter counts are `O(nL)`; group accumulators are `G = O(u)` integers of `O(log(nL))` bits (per-read numerator `sum_a (60 X_{i,a} - 56 c_a(g) - L)^2 <= 7200 L^2`, group sums `<= 7200 n L^2`); median selection is `O(G)` comparisons, and `G <= nL` above the gate (`nL >= 10^7 L^2 u >> 6u+13`, verifier [C]). Lag statistics read only positions `0, L-8..L-1` of each read: `O(n)` products, dominated by the `O(nL)` counting. Candidate preprocessing (`c_a(g)`, `R_g(s;.,.)` for `s <= 8`) is `O(L)`. `[]`

## 3. Completeness

**Theorem C (proved here modulo imported `Psi_9`).** *For `L >= 18`, `u >= 3`, if `S in C_506` with `|S| = L`, `g` a rotation of `S`, and `n >= 10^7 L(u + ceil(log2 L) + 1)` (the implemented gate), then `Pr[Psi_2 accepts g] >= 1 - 2^-u`. In particular the coarser threshold `n >= 3 * 10^7 L(u+lnL)` suffices.*

*Proof.* Three failure events, each `<= 2^{-(u+2)}`:
- `Psi_9` at `u+2`: gate gives `n >= 10^6 L(u+2+lnL)` (verifier [C]: `10^7(u+lnL) >= 10^6(u+2+lnL)`), so imported completeness gives failure `<= 2^{-(u+2)}`.
- Letter: write `X_{i,a} - mu_a = sum_j eta_{i,j,a}` where, conditional on the clean window `W_i` (a rotation of `g`), `eta_{i,j,.} = e_{Y_{ij}} - q_{s_j}` are independent centered vectors in `R^4` (`q_alpha` = noisy letter law given clean letter `alpha`), and `sum_j E[eta_{i,j,.}|W_i] = 0` because `E[X_{i,a}|W_i] = lambda c_a(g) + L/60 = mu_a` (clean count constant over rotations). Hence `E[Z_i|W_i] = sum_a Var(X_{i,a}|W_i) = 29L/300` (per position `sum_a q_a(1-q_a) = 1 - ||q||^2 = 29/300`, `||q||^2 = 271/300`, verifier [A]), so `E Z_i = 29L/300`. Moreover `Z_i = ||H_i||^2` with `H_i = sum_j eta_{i,j,.}`, and (Section 4.1 machinery, `M`-vector zero here)
  ```
  Var(Z_i|W_i) = sum_j Var(||eta_j||^2) + 4 sum_{j<k} <C^{s_j}, C^{s_k}>_F
               <= L/5 + L^2/100 <= L^2/9,
  ```
  (the `4 sum_{j<k}` term is `Var(2 sum_{j<k} eta_j . eta_k)`; covariances between the diagonal part `sum_j ||eta_j||^2` and the off-diagonal part vanish by independence and centering, and `E[(eta_j.eta_k)^2] = <C^{s_j},C^{s_k}>_F`), using `E||eta||^4 = 15737/90000 <= 1/5` (so `Var(||eta||^2) <= 1/5`), `<C^s,C^t>_F <= 1/200` (verifier [A]: `||C_A||_F^2 = 137/30000 <= 1/200`, and all letter pairs are symmetric), and `L/5 + L^2/100 <= L^2/9` for `L >= 2` (verifier [C]). Hence `Var(Z_i) <= L^2/9`. Each group mean (size `m >= n/(2G)` above the gate, verifier [C]) deviates by `> tau_L/2` with probability `<= Var(Z_i)/(m (tau_L/2)^2) = 8G/(441u) <= 1/4` (Chebyshev; `8G/(441u) <= 1/4` iff `416 <= 249u`, verifier [C]). Median-of-means failure (at least half the `G` groups deviate) is `<= exp(-G/8) <= 2^{-(u+2)}` by Hoeffding for Bernoulli sums and `G/8 >= (u+2) ln 2` (verifier [C], `ln 2 < 7/10` by the exact bracket in verifier [A2]).
- Lag: `xi` takes values in `{-59/3136, 1/3136, 3481/3136}`, range `<= 2`, `Var(xi) <= E[xi^2] <= (3307/3136)^2 < 4` (positions `0` and `L-s` are distinct, noise independent given the clean window; `E[M(a,Y)^2|clean] <= 3307/3136`). Its mean under `|S|=L` is `R_g(s;b,a)` (Section 4.2). Bernstein at `tau_lag = 8 sqrt(u/n)`: `tau_lag <= 1/500` above the gate (verifier [C]), denominator `2*4 + (2/3)*2*tau_lag <= 9`, exponent `>= 64u/9 >= (u+10) ln 2` (verifier [C]), so per-component failure `<= 2^{-(u+9)}`; union over `128` components `<= 2^{-(u+2)}`.
Total failure `<= 3 * 2^{-(u+2)} <= 2^-u`. `[]`

**Remark 3.1 (the old displayed threshold is false; `C_G = 3*10^7`).** The hypothesis `n >= 10^7 L(u+ln L)` alone does not imply the gate: `ceil(log2 L) + 1 > ln L` for every `L >= 2` (as `ceil(log2 L) >= log2 L >= ln L`). Exact counterexample: `L = 18`, `u = 3`, `n = 1619999999 = 10^7*18*9 - 1`. Since `e^{29/10} > sum_{k=0}^{8}(29/10)^k/k! > 18`, we have `ln 18 < 29/10`, so `n > 10^7*18*(3+29/10) > 10^7*18*(3+ln 18)`, while `n` is below the gate `1620000000` and `Psi_2` rejects. The gate is at most `3 * 10^7 L(u+ln L)`: `ceil(log2 L) + 1 <= log2 L + 2 <= 2 ln L + 2 <= 2 ln L + 2u` using `log2 L <= 2 ln L` (from `ln 2 >= 1/2`, verifier [A2]) and `u >= 3`. Hence `C_G = 3 * 10^7` is a valid coarser constant. The counterexample is checked exactly in verifier [C], which also checks the `ln 2 >= 1/2` ingredient of the `C_G` bound.

## 4. Population identities

### 4.1 Letter aggregate: exact decomposition and the `W_block` gap

For a truth `S` of length `h >= L` and candidate `g` (`|g|=L`), let `mu_a(g) = lambda c_a(g) + L/60` and `Z = sum_a (X_a - mu_a(g))^2` for one read. Write `X_a - mu_a(g) = (X_a - E[X_a|W]) + (lambda (count_a(W) - L p_a(g)) + L(p_a(S)-p_a(g)))`... more precisely `E[X_a|W] = lambda count_a(W) + L/60`, so with `dev_a(W) = count_a(W) - L p_a(g)`:
```
E[Z|W] = sum_a Var(X_a|W) + lambda^2 sum_a dev_a(W)^2
       = 29L/300 + lambda^2 sum_a dev_a(W)^2,
```
since `sum_a Var(X_a|W) = 29L/300` for every clean window (per-position identity as in Section 3). Averaging over the uniform clean window `W` (length-`L` window of `S`):
```
E_S[Z] = 29L/300 + lambda^2 [ W_block(S) + L^2 sum_a (p_a(S)-p_a(g))^2 ],
```
where `W_block(S) = sum_a Var_W(count_a(W))` (variance over uniform starts) — indeed `E[dev_a^2] = Var(count_a) + (L p_a(S) - L p_a(g))^2`. In particular the candidate-independent part is `lambda^2 W_block(S)`, and under `|S|=L`, `g in [S]` both terms vanish (`count_a(W)` constant over rotations, `p_a(g)=p_a(S)`), recovering `29L/300`.

Equivalently, writing the clean window as `S` minus a consecutive length-`g_0 = h-L` block `B` (missing block), `count_a(W) = c_a(S) - count_a(B)`, so `Var_W(count_a) = Var_B(count_a(B))` over uniform cyclic blocks `B` of length `g_0`.

**Lemma 4.1 (proved here).** *For primitive `S` of length `h`, `L < h`, `W_block(S) >= min(1/2, E_g/(2h)) >= 1/h`, where `E_g = #{i : S_{i+g_0} != S_i}`, `g_0 = h-L`. Hence the letter population gap satisfies `lambda^2 W_block(S) >= (196/225)(1/(2L)) = 98/(225L)` for `h < 2L`.*

*Proof.* Let `B_r` be the count vector of the length-`g_0` block starting at `r` (so `W_block = (1/h) sum_r ||B_r - mean||^2`). `B_{r+1} - B_r = e_{S_{r+g_0}} - e_{S_r}`, nonzero iff `S_{r+g_0} != S_r`; the number of nonzero steps is `E_g`. If the modal value of `B_r` has frequency `>= 1/2`, let `q` be the fraction of `r` with `B_r != mode`; steps change only at indices in `Z cup (Z-1)` where `Z = {r : B_r != mode}`, so `E_g <= 2|Z|`, i.e. `q >= E_g/(2h)`. Also `W_block >= (1-q) * (average ||B_r-mode||^2) >= (1-q)*2q >= q` (nonzero differences of count vectors summing to `g_0` have squared norm `>= 2`; and `Var = min_x E||B-x||^2`... directly: with `Y = B - mode`, `E||Y||^2 = W_block + ||mean-mode||^2` and `||mean-mode||^2 = ||E Y||^2 <= q E||Y||^2` by Cauchy-Schwarz on the support of `Y`, so `W_block >= (1-q) E||Y||^2 >= (1-q) 2q >= q` since `q <= 1/2`). If the modal frequency is `< 1/2`, `W_block = (1/2) E||B-B'||^2 >= P(B != B') >= 1 - sum freq^2 >= 1 - maxfreq > 1/2` (independent copies `B,B'`). Finally `E_g >= 2`: shift by `g_0` permutes `Z_h` in cycles (orbits modulo `d = gcd(h,g_0)`); `S` invariant under this shift would have period dividing `d < h` (as `L < h` gives `d <= g_0 < h` unless `d = h`, impossible), contradicting primitivity; a nonconstant orbit cycle has at least two colour changes. Hence `W_block >= min(1/2, 1/h) = 1/h` for `h >= 2`. `[]`

**Lemma 4.2 (letter variance upper bound, general truth; proved here).** *For any truth `S` and candidate `g`, with `gap_L = lambda^2 W_block(S) + lambda^2 L^2 sum_a (p_a(S)-p_a(g))^2 >= lambda^2 W_block(S)`,*
```
Var_S(Z) <= L^2 (1 + 3 * gap_L).
```

*Proof.* `Var(Z) = E[Var(Z|W)] + Var(E[Z|W])`. Conditional on `W`, write `H = sum_j eta_j` (centered noise part) and `Mvec = sum_j m_j` (`m_j = E[xi_j|W]`, `xi_j = e_{Y_j} - mu(g)/L`-type decomposition as in Section 3; concretely `Mvec_a = lambda dev_a(W)`), so `Z = ||Mvec + H||^2`. Then `Var(Z|W) = Var(||H||^2) + 4 Var(Mvec.H) + 4 Cov(Mvec.H, ||H||^2)`. Bounds: `Var(||H||^2|W) <= L/5 + L^2/100` (Section 3 argument, valid for every `W`); `E[4 Var(Mvec.H|W)] <= 4L * (29/300) * lambda^2 E[sum dev_a^2] = (116/300) L gap_L` (operator norm `<= trace = 29/300`); the covariance term equals `-(532/1125) lambda sum_a count_a(W) dev_a(W)` in absolute value `<= (532/1125) L^2 <= L^2/2` (exact per-position moments `E[||eta_j||^2 eta_{j,a}]` are `-133/1500` for `a = s_j`, `133/4500` otherwise, and `sum_a Mvec_a = 0`; `|sum_a count_a dev_a| <= L * max|dev_a| <= L^2`); and `Var(E[Z|W]) = Var(lambda^2 sum dev_a^2) <= (max lambda^2 sum dev_a^2) * gap_L <= 2L^2 gap_L` (since `sum dev_a^2 <= 2L^2`). Summing gives `<= L^2/9`-type constant terms `<= L^2` plus `<= 3L^2 gap_L` after the rational normalisations in verifier [A]/[C] (`29/150 + 2 <= 3`, `1/100+1/2+1/10 <= 1`). `[]`

### 4.2 Read-boundary lag statistics: integrality of the gap on `E_9`

For lag `t`, letters `a,b`, let `R_X(t;a,b) = #{i : X_i = a, X_{i+t} = b}/|X|` (cyclic). For `s = 1..8`, the lag statistic `xi_{s,a,b} = M(a,Y_0) M(b,Y_{L-s})` of one read satisfies, by `sum_y K(y,alpha) M(a,y) = 1[a=alpha]` applied at the two distinct read positions,
```
E_S[xi_{s,a,b}] = R_S(L-s; a,b) = R_S(g_0+s; b,a),     E_g[xi_{s,a,b}] = R_g(s; b,a),
```
where `g_0 = h-L` (using `L-s ≡ -(g_0+s) (mod h)` and symmetry of equality of positions under reversal). Define `Delta_{s,a,b}(S,g) = R_S(g_0+s;b,a) - R_g(s;b,a)`.

**Lemma 4.3 (proved here).** *On `E_9(S,g)`, `Delta_{s,a,b} = (integer)/h` for `s = 1..8`; hence `Delta != 0` implies `|Delta_{s,a,b}| >= 1/h > 1/(2L)` for some `s,a,b`.*

*Proof.* `R_X(s;a,b)` for `s <= 8` is a marginal of the cyclic order-9 frequencies of `X` (sum over the `7-s` middle letters of the length-9 windows with `a` at offset `0`, `b` at offset `s`), so `E_9` gives `R_g(s;b,a) = R_S(s;b,a)`. Thus `Delta = R_S(g_0+s;b,a) - R_S(s;b,a)`, a difference of two rationals with denominator `h`. `[]`

### 4.3 Aggregate `9`-mer second moment (population identity)

For a `9`-mer `w` let `T_w(Y) = (1/M) sum_{x=0}^{M-1} prod_{j=0}^8 M(w_j, Y_{x+j})`, `M = L-8`, the per-read linear inverse-channel count (`E[T_w|W] = N_w(W)/M`). Let `Q(Y) = sum_w T_w(Y)^2` (sum over all `4^9` words). Section 5.3 uses:

**Lemma 4.4 (proved here).** *`E[Q] = sum_{t=-(M-1)}^{M-1} ((M-|t|)/M^2) * Phi_t`, where for `|t| >= 9`, `Phi_t = Eq_X(t) := #{r : pat_r = pat_{r+t}}/h_X` (cyclic `9`-mer equality probability at lag `t` in the truth `X`), and for `|t| < 9`, `Phi_t = (1/h_X) sum_r Phi_t^{sub}(X_{r..r+8+|t|})` for an explicit rational function `Phi_t^{sub}` of the length-`9+|t|` substring (the noise expectation of `prod_j S(Y_j,Y_{j+|t|})`, `S = M^T M`). Consequently, on `E17` (order-`<=17` linear equality), the `|t| < 9` terms agree between `S` and `g`, and `E_S[Q] - E_g[Q] = (1/M^2) sum_w (Var_S(N_w) - Var_g(N_w))`.*

*Proof.* `sum_w T_w^2 = (1/M^2) sum_{x,x'} prod_j S(Y_{x+j}, Y_{x'+j})` by factorisation over word coordinates (`sum_w prod_j [M(w_j,y_j) M(w_j,y'_j)] = prod_j S(y_j,y'_j)`). Conditional expectation given clean `W`: if the two windows are disjoint (`|x-x'| >= 9`), the expectation factorises over the `9` coordinate pairs and `E[S(Y,Y')|alpha,beta] = delta_{alpha,beta}` (since `K S K^T = K M^2 K = I`, `K,M` symmetric), giving `1[pat_x = pat_{x'}]`; averaging over `W` gives `Eq_X(|x-x'|)`. If windows overlap, the expectation is by definition `Phi_t^{sub}` of the union substring (length `9+|t| <= 17`); averaging over uniform starts depends only on order-`<=17` frequencies. The last identity follows from `Var(T_w) = E[Var(T_w|W)] + Var(N_w/M)`, summation over `w`, equality of the `sum_w (E N_w)^2` terms on `E_9`, and equality of both `|t|<9` contributions on `E17`. `[]`

## 5. The defect family

Fix even `b >= 22`, `L = 2b`, `H = 3b`. Letters are `A = 0`, `C = 1` (DNA letters `A,C`; `G,T` unused in the clean words). The *background* is the alternating circle `0101...`. A *defect* at an even start `d` replaces the background segment `0101` at `d..d+3` by `0011` (flipping positions `d+1`, `d+2`). Let
```
S_b: defects at starts 0, b-2, 2b-2   (cyclic spacings b-2, b, b+2; total 3b)
T_b: defects at starts 0, b-2          (cyclic spacings b-2, b+2; total 2b)
```

### 5.1 Membership in `C_506` (proved here)

Double adjacencies (positions `i` with `S_i = S_{i+1}`) occur exactly at `i = d` (letters `00`) and `i = d+2` (letters `11`) for each defect start `d`, and nowhere else (alternating background has none; defect segment boundaries `1->0` before and `1->0` after are not doubles). For `S_b` the cyclic double set is `D = {0, 2, b-2, b, 2b-2, 2b}` with consecutive gaps `(2, b-4, 2, b-2, 2, b)` in cyclic order. The six consecutive triples have gap pairs `(2,b-4)` for `{0,2,b-2}`, `(b-4,2)` for `{2,b-2,b}`, `(2,b-2)` for `{b-2,b,2b-2}`, `(b-2,2)` for `{b,2b-2,2b}`, `(2,b)` for `{2b-2,2b,0}`, `(b,2)` for `{2b,0,2}`: all six gap pairs are distinct for `b >= 22` (the second components `b-4, b-2, b` are distinct and `> 2`).

Claim: all `H` cyclic `(L-1)`-mers of `S_b` are distinct. Suppose starts `r != r'` give equal windows, `d = r'-r != 0 (mod H)`. Then `S_i = S_{i+d}` for all `i` in the arc `A = [r, r+2b-3]` (adjacency positions; window length `2b-1`), so translation by `d` maps doubles in `A` to doubles. The complementary missing arc `Miss` has `3b - (2b-2) = b+2` adjacency positions and meets at most two defect segments (intersecting three segments requires covering from the first segment to the third, a span of at least `2b-6` positions since segment starts are `>= b-2` apart, and `2b-6 > b+2` for `b >= 22`), hence at most four doubles are deleted (two per intersected segment), so `A` contains at least two doubles, and if the untouched segment exists its two doubles are present.

- *At least three doubles in `A`.* Three consecutive doubles in `A` (consecutive in `D`, as `A` is an arc) are mapped by `+d` to three doubles with the same two gaps; by distinctness of the six gap pairs the image triple is the same triple, so `+d` permutes a 3-set. A translation permuting a 3-subset of `Z_{3b}` either is `0` or has order `3` with the set a coset `{x, x+b, x+2b}` (gaps `(b,b)`), which is not among the six gap pairs. Hence `d = 0`, contradiction.
- *Exactly two doubles in `A`.* Then `Miss` deletes both doubles of the other two segments and the two remaining doubles are those of a single segment `s*`. Writing `x` for the offset of `s*`'s start in the window, absence of doubles from the neighbouring segments forces `x <= PS(s*) - 3` (previous segment's second double at offset `x-PS+2 < 0`) and `x >= 2b-2-NS(s*)` (next segment's first double at offset `x+NS > 2b-3`), where `PS/NS` are the previous/next spacings. For the three segments `(PS,NS) = (b+2,b-2), (b-2,b), (b,b+2)` the intervals `[2b-2-NS, PS-3]` are `[b, b-1]` (empty), `[b-2, b-5]` (empty), `[b-4, b-3]` (nonempty). So only segment `2` with `x in {b-4, b-3}` occurs, and the window sequence (doubles at offsets `x, x+2`, starting letter determined) determines `(s*, x)`, hence `r = start(s*) - x` uniquely. Contradiction with `r != r'`.

Thus `(L-1)`-mers are distinct; the order-`(L-1)` de Bruijn graph is a single directed cycle, so the own-length `L`-spectrum fibre is a singleton and `S_b in C_506`. Primitivity follows (a period would give equal windows). For `T_b`: `D_T = {0,2,b-2,b}`; a period shift `d` must map segment pairs to segment pairs, so `d in {0, b-2, -(b-2)}`; `d = b-2` maps the double at `b-2` to `2b-4 notin D_T` (`b > 4`), and `d = -(b-2)` maps `0` to `b+2 notin D_T`; hence primitive, and singleton fibre at `h = L` by the imported lemma that every primitive length-`L` word has singleton own-length spectrum fibre (full-read-nstar-sharp Lemma 1.1, via guard3 sources). Verifier [B] rechecks primitivity, distinct `(L-1)`-mers and `E17` at `b = 22, 40, 80` by brute force.

### 5.2 `E17` agreement (proved here)

Flip positions are `d+1, d+2` per defect (two adjacent flips, values `0,1`). For `k = 1` letter counts are `H/2` zeros in `S_b` and `L/2` in `T_b` (each defect flips one `1->0` and one `0->1`), normalised `1/2` both. Fix `2 <= k <= 17`. Since spacings are `>= b-2 >= 20 > k+2`, a length-`k` window contains flips from at most one defect. Windows containing no flip are exactly the two pure alternating patterns (`010...` and `101...`); windows containing a flip are defect patterns determined by (starting parity, offsets of the flip pair), each occurring exactly once per defect (same local defect `0011` at even starts in both words). Bad starts (window contains a flip) form, per defect, an interval of `k+1` consecutive starts `[firstflip-k+1, lastflip]`, containing `e_k` even starts and `o_k = k+1-e_k` odd starts, the same numbers for every defect (all starts even). Pure pattern starting with `0`: count `H/2 - 3 e_k` in `S_b`, normalised `1/2 - e_k/b`; in `T_b`: `L/2 - 2 e_k`, normalised `1/2 - e_k/b`. Pure pattern starting with `1`: similarly `1/2 - o_k/b` both. Defect patterns: count `3` in `S_b`, `2` in `T_b`, normalised `3/(3b) = 2/(2b)`. Hence all order-`k` frequencies agree, `k = 1..17`. In particular `E_9(S_b,T_b)` holds and `Psi_9` accepts `T_b` under `S_b` with probability `>= 1 - 2^-u` at every `n >= C_G L(u+lnL)` (guard3 concentration, values coincide — the acceptance argument of guard3 Proposition 5.1, imported).

### 5.3 Exact second-moment gaps (proved here; verifier [B])

*Letter gap.* Missing blocks have length `b` (`g_0 = H-L = b`). Block `A`-count deviation from `b/2` equals `(#A-flips in block) - (#C-flips in block)`; flips are at `{1,2, b-1,b, 2b-1,2b}` (A-flips at odd `+1` positions, C-flips at `+2`). Direct enumeration of the six candidate block starts where exactly one flip of a pair is included (`r = 0, 2, b, 2b, 2b+2` and `r = b` twice with cancelling `+1-1`) gives deviations `+1` at `r = 0, 2b+2`, `-1` at `r = 2, 2b`, and `0` elsewhere (the two contributions at `r = b` cancel). Hence `Var_A(block) = 4/(3b)`, `W_block = 2 Var_A = 8/(3b)` (letters `G,T` have clean count `0`), and the letter population gap is `lambda^2 * 8/(3b) = 3136/(675L)`.

*`9`-mer aggregate gap.* By Lemma 4.4 and `E17`, `Delta_mu = (1/M^2) sum_w (Var_{S_b}(N_w) - Var_{T_b}(N_w))`, `M = L-8 = 2b-8`. Support: two pure patterns and ten defect patterns (windows meeting a defect segment). Defect pattern `w` (fixed offset from its defect start): `N_w(r)` = number of defect starts in the arc `[r-off, r-off+M)` (length `M`). In `S_b` (3 points, spacings `b-2,b,b+2`): count is `1` or `2` (`M > b+2` for `b > 10`; `M < (b-2)+b`), and `P(count=2) = (1/(3b)) sum_i (M - s_i) = (3M-3b)/(3b) = 1 - 8/b`. In `T_b` (2 points, spacings `b-2,b+2`): count is `1` or `2`, `P(count=2) = ((M-(b-2)) + (M-(b+2)))/(2b) = (2b-16)/(2b) = 1-8/b`. Hence `Var(N_w) = P_2(1-P_2)` agrees exactly for every defect pattern. Pure pattern `010101010`: `N(r)` = number of even non-bad starts in the length-`M` arc, `= (b-4) - BadEvenArc(r)` where bad intervals are `I_i = [d_i-7, d_i+2]` (length 10, 5 even positions each). For `S_b`: each interval contributes even-count `e_i(r)` with distribution over uniform `r` given by `{5: 2b-16, 4:4, 3:4, 2:4, 1:4, 0:b}` (direct range enumeration: full containment `2b-17` starts plus left-edge endpoint, edge partials `4` starts per level `1..4`, disjoint `b` starts), so `E[e_i^2] = (50b-280)/(3b)`; for consecutive interval pairs at spacing `delta = b+eps`, `eps in {-2,0,2}`, `sum_r e_i e_j = 25(M-delta) + [eps=2]*2` (pair-counting over the `5x5` even positions: `#{r : p,q in arc} = (M-dist(p,q))_+ + (dist(p,q)-b-8)_+`, summed with means cancelling; the second term contributes only for `(eps, alpha, beta) = (2,0,4)`). Summing (`sum_r (sum e_i)^2 = 3(50b-280) + 2[(25b-150)+(25b-200)+(25b-248)] = 300b-2036`) gives `Var_{S_b}(N_{pure0}) = 364/(3b) - 1600/b^2`. For `T_b`: writing `e_i = 5 - m_i` with `m_i` the even-bad count in the length-8 missing arc, `m_i` has distribution `{0:2b-16, 1:4, 2:4, 3:4, 4:4}` on `Z_{2b}`, `E[m_i^2] = 60/b`, and `m_0 m_1 = 0` identically (supports are intervals of length 16 at spacing `>= b-2 >= 20`, disjoint), so `Var_{T_b}(N_{pure0}) = 120/b - 1600/b^2`. Difference `4/(3b)` per pure pattern (the `1600/b^2` terms cancel); by the parity symmetry (odd positions in the same intervals) the same holds for `101010101`. Total: `Delta_mu = [2 * 4/(3b)]/M^2 = 8/(3b(2b-8)^2) = 16/(3L(L-8)^2)`.

*Lag gaps.* Letter equality at lag `t`: with flip set `F` (`|F| = 6` in `S_b`, `4` in `T_b`), `e(t) = #{i : f_i xor f_{i+t} = t mod 2}/h_X` (background alternating). At `t = 1`: `e_{S_b}(1) = e_{T_b}(1) = 2/b` (double adjacencies: 6 in `S_b`, 4 in `T_b`). At `t = b+1` (odd): `e_{S_b}(b+1) = (2|F| - 2P(b+1))/H` with `P(b+1) = 2` (flip pairs at distance `b+1`: A-flip to next C-flip across the spacing-`b` defect pair, and C-flip to next A-flip across the spacing-`(b+2)` pair; no others since spacings are even and second-neighbour distances are `>= 2b-10 > b+9` for `b >= 22`), so `e_{S_b}(b+1) = 8/(3b)` and `Delta_1 = 8/(3b) - 2/b = 2/(3b) = 4/(3L)`. Similarly `Delta_2 = 4/(3b)`, `Delta_3 = -2/(3b)` by the same flip-pair counting (`P(b+2) = 2` A-A/C-C pairs across the `(b+2)` spacing, `P(b+3) = 1` A-to-C pair across the `(b+2)` spacing; `P(s) = 0` for `2 <= s <= 8` in `S_b` lag-`s` baseline, `P(1) = 3`).

### 5.4 Defect-block families are not in `E*` (proved here for this family)

For the family above, the letter-equality lag gap is `Delta_1^{eq} = e_{S_b}(b+1) - e_{S_b}(1) = 4/(3L) != 0` (Section 5.3). Letter equality is the sum over `a` of `R(.;a,a)`, and the lag component tests all `(a,b)` separately, so some component `Delta_{1,a,a}` is nonzero (in fact `Delta_{1,A,A} = Delta_{1,C,C} = 1/(3b)` each, summing to `2/(3b) = 4/(3L)`, by the flip-pair counts: A-A pairs at lag `b+1` number `4` in `S_b` by the same two-coincidence count as C-C pairs, and the lag-`1` baseline is `2/(2b) = 1/b`). Hence `(S_b,T_b) notin E*`, and `Psi_2` rejects `T_b` under `S_b` at every `n >= C_0^{(2)} N*` by the lag Bernstein bound of Section 6.1.

For two-flip defect-block words with even average spacing `b` and all spacings in `[b-2, b+2]` (so second-neighbour flip-pair distances, which are `>= 2b-6`, cannot equal `b+s` for `s <= 8` when `b >= 22`), letter-equality gaps are `Delta_s^{eq} = (2/H)(-1)^s [P_S(b+s) - P_S(s)]` with `P_S(t)` the number of ordered flip pairs at forward distance `t` (only consecutive-defect pairs contribute at distance `b+s`). For the family spacings `(b-2,b,b+2)`: `P_S(1) = 3` (one adjacent flip pair per defect), `P_S(b+1) = 2` (A-to-C across the spacing-`b` pair and C-to-A across the spacing-`(b+2)` pair), giving `Delta_1^{eq} = 2(3-2)/(3b) = 2/(3b)`. In this restricted shape `Delta_1^{eq} = 0` and `Delta_2^{eq} = 0` together would force `P_S(b+1) = P_S(1)` and `P_S(b+2) = P_S(2) = 0`; the latter gives `#{i : spacing_i = b+2} = 0` (A-A and C-C pairs at spacing `b+2`) and the former then gives `#{i : spacing_i = b} = #defects`, i.e. all spacings equal `b`, i.e. period `b` — contradicting primitivity. Defect-block words with irregular spacings (second-neighbour flip pairs at distance `b+s`) are not covered and are part of the open `(E*-emptiness)` question.

## 6. Soundness of `Psi_2` off `E*`

### 6.1 `MI`, the lag route, and the conditional `Psi_9` route (proved here modulo imported `G1c`)

Let `n >= C_0^{(2)} N*(B,L,2^-u)`, `C_0^{(2)} = 5*2^40`, `S in C_506`, `L < h < 2L`, `B >= h`.

**Definition of `MI` (guard3 `G1c`, at exponent `u+2`).** For a pair `(S,g)` off `E_9`, let `gap_a = lambda |p_a(S)-p_a(g)|` at a differing letter `a`, `sigma_a^2 = Var_S(X_a/L)`, `gap_w = |f_w-F_w|` at a differing `w in supp_9(g)`, and `tau_1`, `tau_w` the `Psi_9` thresholds at exponent `u+2`. Then `MI-UM(a)` is the conjunction `tau_1 <= gap_a/2` and `n(gap_a/2)^2/(2 sigma_a^2 + (2/3)(gap_a/2)) >= (u+3) ln 2`; `MI-9(w)` is the conjunction `tau_w <= gap_w/2` and `n(gap_w/2)^2/(400(f_w+1/L) + (2/3)(17/10)(gap_w/2)) >= (u+3) ln 2`. `MI` means that one differing coordinate satisfies its inequality. The `MI-UM` threshold part is unconditional; the `MI-9` threshold part is not (guard3 fixed note: the crude condition holds only for `L <= 10`).

- Off `E_9` **and under `MI`**: `Psi_9` at `u+2` rejects with probability `>= 1 - 2^{-(u+2)}` (guard3 Theorem G1c soundness at exponent `u+2`; scale via `N*(2^{-(u+2)}) <= 5N*(2^-u)`, Section 1.1). Without `MI` this route is not available.
- On `E_9` with `Delta != 0`: some component has `|Delta_{s,a,b}| >= 1/h > 1/(2L)` (Lemma 4.3). Its threshold `tau_lag = 8 sqrt(u/n)` satisfies `tau_lag < 1/(4L) <= |Delta|/2` at this `n` (verifier [C]: `1024 L^2 u < n`), and Bernstein (`Var <= 4`, range `<= 2`) gives acceptance probability `<= 2 exp(-n/(144L^2)) <= 2^{-(u+2)}` (verifier [C]: exponent `>= 5*2^40 uL/7560000 >= (u+3) ln 2`). Hence the lag component rejects with probability `>= 1 - 2^{-(u+2)}`.

### 6.2 Letter route (proved here): the `E_9 cap {Delta = 0}` case and the unconditional range

**Lemma 6.2.** *Under the hypotheses of Section 6.1, let `gap_L = lambda^2 W_block(S) > 0` (Lemma 4.1: `>= 98/(225L)`). If `gap_L >= 1/(250 sqrt(L))` then the letter component rejects with probability `>= 1 - 2^{-(u+2)}`.*

*Proof.* On `E_9`, `p_a(S) = p_a(g)` for all `a` (order-1 equality), so `E_S[Z] = 29L/300 + gap_L` (Section 4.1). `gap_L >= 2 tau_L` holds at this `n` (verifier [C]: `tau_L <= 1/(500 sqrt(L))`). Each group mean deviates toward the centre by `>= gap_L/2` with probability `<= 4 Var(Z)/(m gap_L^2) <= 1/4` provided `n >= 32 G L^2 (1+3 gap_L)/gap_L^2` (Lemma 4.2 + `m >= n/(2G)`), which holds when `gap_L >= 1/(250 sqrt(L))` (verifier [C], exact integer check using `(1+3g)/g^2` decreasing in `g`). Median failure `<= exp(-G/8) <= 2^{-(u+2)}` as in Section 3. `[]`

**Lemma 6.3 (letter route without `E_9`; proved here).** *Under the hypotheses of Section 6.1, let `gap_full = lambda^2 [W_block(S) + L^2 sum_a (p_a(S)-p_a(g))^2]`. If `gap_full >= 1/(250 sqrt(L))` then the letter component rejects with probability `>= 1 - 2^{-(u+2)}`.*

*Proof.* Section 4.1 gives `E_S[Z] = 29L/300 + gap_full` for every `S,g`, and Lemma 4.2 gives `Var(Z) <= L^2(1+3 gap_full)` (its `gap_L` is exactly `gap_full`). The proof of Lemma 6.2 uses only these two displays and `m >= n/(2G)`, not `E_9`, so it applies verbatim with `gap_L` replaced by `gap_full`. `[]`

**Corollary 6.4 (unconditional range `18 <= L <= 11856`; proved here).** *Under the hypotheses of Section 6.1, for every `18 <= L <= 11856` and every `g`, the letter component rejects with probability `>= 1 - 2^{-(u+2)}`. Hence `E*` is empty in this range and `Psi_2` is a weak `(GUARD)` at `(C_G, C_0) = (3*10^7, 5*2^40)`.*

*Proof.* By Lemma 4.1, `W_block(S) >= 1/h > 1/(2L)` (`h < 2L`), so `gap_full >= lambda^2/(2L) = 98/(225L)`. The comparison `98/(225L) >= 1/(250 sqrt L)` is `24500^2 >= 225^2 L`, which holds exactly for `L <= 11856` (`225^2*11856 = 600210000 <= 600250000 = 24500^2`, while `225^2*11857 = 600260625 > 600250000`; verifier [C]). For the remaining condition of Lemma 6.3, `(1+3g)/g^2` decreases in `g`, so at `g >= 1/(250 sqrt L)` it is at most `32 G L^2 * 62500 L * (1+3/250) = 2024000 G L^3`; and `n >= 5*2^40 L^3 u/52500 >= 2024000 G L^3` for all `u >= 3` because `5*2^40 u >= 106260000000 (6u+13)` (verifier [C]: at `u = 3`, and the coefficient `5*2^40 - 6*106260000000 > 0`). Completeness in this range is Theorem C at `C_G = 3*10^7`. `[]`

Combining: **Theorem S** of Section 0 follows (union bound over the two `2^{-(u+2)}` failure allocations; the letter component is only needed when `Delta = 0` and the letter gap is large, and `MI` is only needed off `E_9` for `L >= 11857`, where Corollary 6.4 does not apply).

## 7. Why the letter and aggregate-`9`-mer second moments alone do not prove soundness at the certified scale (failed approaches)

This section is labelled **failed approaches**: it refutes specific proof routes at the sample size certified by the proved lower bound `X5(2)`. It is **not** an impossibility proof for those statistics at the true `N*` scale, which is unresolved between `c_B B^4 u/L` and `160L^5` (imported bounds, Section 1.3).

**Proposition 7.1 (letter component at the certified scale; proved here).** *Fix `u = 3` and any fixed `C_0 >= 1`, `K_L = 7`. Along the defect family (`b -> infty`, `B = 3b`), at `n_1 = ceil(C_0 c_B B^4 * 3 / L)` (so `n_1 <= C_0 N*(B,L,1/8)` by `X5(2)`), the letter component accepts the wrong candidate `T_b` under `S_b` with probability tending to `1`.*

*Proof.* For the family, `Var(Z)/L^2 -> c_2 := inner_same + inner_diff = 137/30000 + 2131/810000` (Section 3 decomposition: `Var(||H||^2)/L^2 -> 4 * (1/2) * ((inner_same+inner_diff)/2)` since window letter counts are `L/2 + O(1)`; diagonal, `M`-vector (`dev_A in {-1,0,1}` by Section 5.3) and `Var(E[Z|W])` terms are `O(L)`, `O(1/L^2)` after normalisation) and `L^2/400 <= Var(Z) <= L^2/25` for `L >= 102` (lower bound: `Var(Z) >= E[Var(Z|W)] >= 2 inner_diff L(L-1) - 1 >= L^2/400` using `inner_diff >= 1/400` and `dev_A^2 <= 1` for the covariance term, Section 4.1 machinery; upper bound: Lemma 4.2 with `gap_L = O(1/L)` gives `Var(Z) <= L^2(1+o(1))`, and the sharper `<= L^2/25` from the direct decomposition with `||Mvec||^2 <= 2 lambda^2`). Group size `m ~ n_1/G` with `G = 31` (`u=3`) tends to infinity; Lyapunov ratio `E|Z-EZ|^3/(sqrt(m) Var^{3/2}) <= 2L^2 Var/(sqrt(m) Var^{3/2}) = O(L/sqrt(m)) = O(1/sqrt(L)) -> 0` (using `|Z-EZ| <= 2L^2`), so group means are asymptotically normal (Berry-Esseen with any absolute constant; only convergence to `0` of the error is used). Group SD is `sqrt(Var/m)`, `tau_L / SD_g -> 7 sqrt(3)/sqrt(31 c_2)` (a positive constant, `n`-independent), while `gap_L / SD_g = O(1/sqrt(L)) -> 0` (gap `= 3136/(675L)`, `SD_g ~ sqrt(c_2) L/sqrt(m)`, `m ~ L^3`). Hence each group mean is `<= 29L/300 + tau_L` with probability `-> Phi(tau_L/SD_g) > 0` — in fact `tau_L/SD_g -> sqrt(11907000/18073) ≈ 25.668` (NUMERIC), so the probability tends to `1`, and by a union bound over the `31` groups the median-of-means also accepts with probability tending to `1`. `[]`

*Scope.* At `n >> L^4` the same statistic separates the pair (`gap_L / SD(Zbar) ~ sqrt(n)/L^2 -> infty`); at the proved upper scale `N* <= 160L^5` (`u=3`) the letter test would reject. Whether the true `N*(3L/2,L,1/8)` is `o(L^4)`, `Theta(L^4)` or `Omega(L^5)` is not proved by the imported bounds. The proposition therefore refutes **proofs of soundness from `X5(2)` alone** for the letter statistic, and refutes the letter statistic as a `(GUARD)` component conditionally on `N* = o(L^4)` for this `B,L` — nothing stronger is claimed.

*Aggregate `9`-mer second moment (evidence).* For the same family `Delta_mu = 16/(3L(L-8)^2) = Theta(L^{-3})` (Section 5.3, proved). The fluctuation scale of the per-read statistic `Q` at `n ~ L^3` is `Theta(L^{-2})` (heuristic CLT scale: `Var(Q) = Theta(1/L)` — **labelled heuristic**, not proved here; `Q`'s per-read variance bounds in full generality are not established in this note, and `Q` is not part of `Psi_2` for cost reasons in Section 2). On that heuristic scale the aggregate `9`-mer second moment also fails at the certified scale. The defect-pattern variances themselves agree exactly (Section 5.3), so no per-pattern variance test restricted to defect patterns separates this family at any `n`; the pure patterns differ by `1/(3b(b-4)^2) = (8/(3L^3))(L/(L-8))^2` in `Var(T_w)` units, the same order as `Delta_mu`.

## 8. `(GUARD)` verdict and composition consequences

### 8.1 Verdict

**`(GUARD)` for `L < h < 2L`: OPEN for `L >= 11857`; weak form proved for `18 <= L <= 11856` (Corollary 6.4).** `Psi_2` proves completeness (Theorem C at the gate; `C_G = 3*10^7` is the coarser constant) and weak soundness off `E*` (Theorem S, conditional on `MI` off `E_9`). The exact missing steps for `L >= 11857` are:

> **(E*-emptiness)** Every `(S,g)` with `S` primitive in `C_506`, `L < h < 2L`, `E_9(S,g)`, `Delta_{s,a,b}(S,g) = 0` for all `s = 1..8`, `a,b`, satisfies `lambda^2 W_block(S) >= 1/(250 sqrt(L))`;
>
> **(MI-everywhere)** every pair `(S,g)` off `E_9` satisfies `MI` at exponent `u+2` (Section 6.1), or a new separator handles the order-9-only disagreement.

`E*` is **empty for every `L <= 11856`** (Lemma 4.1 and Corollary 6.4; the exact transition is at `L = 11856/11857`), so the open range is `L >= 11857`. Proved around it: `E*` is disjoint from the defect-block family (Section 5.4, `Delta_1 != 0`); the letter gap is always `> 0` (Lemma 4.1) but can be `Theta(1/L)` (defect family, where `Delta != 0` saves the argument). **Conjecture for `L >= 11857` (labelled, unproved):** `E*` is empty. **Open possibility (labelled):** paired-defect words whose defect windows cancel in all `Delta_{s,a,b}` while keeping `W_block = Theta(1/L)` would inhabit `E*`; no such word is constructed here, and the flip-pair equations of Section 5.4 suggest cancellations require defect windows at defect positions to occur in exact coteries — deciding this is the recommended next packet (Section 10). The strong form additionally needs uniformity over `g` (guard3 Section 6.4: per-candidate exponents `Theta(u)` do not pay the `2L` union-bound cost; proof-technique gap, not an impossibility, and the optimal pairwise test exists at `C(delta) N*` for pairs with `q_S != q_T` by guard2 Theorem A).

Combined statements (conditional, labelled): *if* (E*-emptiness) for `L >= 11857` and (MI-everywhere) held, `Psi_2` would prove the weak form of `(GUARD)` for `L < h < 2L` at `(C_G, C_0) = (3*10^7, 5*2^40)`, and with guard2 Proposition 3.2 the weak form for all `h != L`. *If* in addition strong-form uniformity held at the same constants, the strong form of `(GUARD)` would follow. Neither conditional is claimed; the unconditional `18 <= L <= 11856` range is Corollary 6.4.

### 8.2 Tags and composition (conditional; no change without `(GUARD)`)

Without a proved `(GUARD)`, tags 7, 8, 11 keep their refuted full `(P-sound)` (imported: tag 7 by full-read-blocks-abstain Theorem A; tag 8 by the anchor audit and length-guard Theorem 5; tag 11 by anchor-soundness Theorem 1), home classes `H_ACAG^bal`, `R1`, `A_dag`, and slice constants as in guard2 Section 5.

Conditional on strong `(GUARD)` at `C_0^g = 5*2^40` (imported composition mechanism, guard2 Section 5: factor `5` from the `u -> u+1` shift):

| Tag | Branch | `(P-complete)` home class kept | `(P-sound)` after composing (conditional) |
|---|---|---|---|
| 7 | ACAG blocks | `H_ACAG^bal`, `c_7 = 2.4*10^12` | full, at `C_0 = 5 max(2.4*10^12, 5*2^40) = 25*2^40` |
| 8 | Euler (`R1`) | `R1`, `c_8 ~ 2.4*10^12` | full, at `C_0 = 25*2^40` |
| 11 | Anchor | `A_dag`, `c_10 = 3*10^13` | full, at `C_0 = 5 max(3*10^13, 5*2^40) = 1.5*10^14` |

`U_aud'''` and `C = 2^4149` are **unchanged** in all cases (`125 * 5 * 2^40 < 2^4148`, verifier [D]). Even under the conditional, `X10'` is not discharged: the guarded home classes `A_dag u R1 u H_ACAG^bal` do not cover `H_10 = {S : |S| = L}` (imported, guard2 Section 5).

## 9. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard4.py` (standard library only; exact `Fraction`/integer arithmetic; no randomness; under a second). It checks: [A] channel constants, `||q||^2`, `E||eta||^2`, `E||eta||^4 <= 1/5`, `inner_same = 137/30000 <= 1/200`, `inner_diff = 2131/810000 >= 1/400`, trace, `alpha^9 < 2`, and the rational constants in Lemma 4.2; [A2] the `ln 2` bracket `(0.693147, 0.693148)` from the `atanh` series with geometric tail; [B] at `b = 22, 40, 80`: primitivity, distinct `(L-1)`-mers, `E17` equality at every order `1..17`, `W_block = 8/(3b)`, window deviations in `{-1,0,1}`, both pure-pattern variance formulas `364/(3b)-1600/b^2` and `120/b-1600/b^2`, defect-pattern variance agreement, `Delta_mu = 16/(3L(L-8)^2)`, lag gaps `Delta_1 = 4/(3L)`, `Delta_2 = 8/(3L)`, `Delta_3 = -4/(3L)`, the per-letter split `1/(3b)+1/(3b)`, and the pure-pattern `Var(T_w)` difference `1/(3b(b-4)^2) = (8/(3L^3))(L/(L-8))^2`; [C] all `Psi_2` gate/Bernstein/median-of-means/rejection-lemma integer inequalities, the exact Theorem C counterexample `L=18, u=3, n=1619999999`, the `C_G = 3*10^7` bound, the `E*` range boundary `225^2*11856 <= 24500^2 < 225^2*11857`, the generalized-letter-route inequality for `L <= 11856`, and the repaired Proposition 7.1 constants `G = 31`, `tau_L/SD_g = sqrt(11907000/18073)`; [D] composition bookkeeping.

Recorded output 2026-12-12:

```
== [A] channel constants ==
[ok] K rows sum to 1 (19/20 + 3/60)
[ok] K M = I on the 4-letter simplex
[ok] lambda = 1 - eps*4/3 = 14/15
[ok] lambda^2 = 196/225; (lambda^2)/2 = 98/225 (gap >= 98/(225L) from W >= 1/h, h < 2L)
[ok] ||q||^2 = 271/300 for q = (19/20,1/60,1/60,1/60)
[ok] E||eta||^2 = 1 - ||q||^2 = 29/300 per position
[ok] inner_same = ||C_A||_F^2 = 137/30000 <= 1/200
[ok] inner_diff = <C_A,C_C>_F = 2131/810000 >= 1/400
[ok] inner_same >= inner_diff (||C_A - C_C||_F^2 >= 0, equal norms by symmetry)
[ok] tr(C_s) = 29/300 (operator norm <= trace for PSD C_s)
[ok] E||eta||^4 = 15737/90000 <= 1/5
[ok] alpha^9 = (59/56)^9 < 2 (exact)
[ok] 59^9 < 2*56^9 and E[M^2|match] numerator 3307 < 6272 (so (3307/3136)^2 < 4)
[ok] 532/1125 <= 1/2 (letter covariance-term constant)
[ok] 29/150 + 2 <= 3 (Var(Z) <= L^2(1+3*gap) coefficient)
[ok] 1/100 + 1/2 + 1/10 <= 1 (Var(Z) <= L^2(1+3*gap) constant term)
== [A2] ln 2 bracket ==
[ok] ln2 in (0.693147, 0.693147) subset (0.693147, 0.693148); ln2 < 7/10
== [B] defect family (alternating background, defect segments 0011) ==
[ok] b=22: |S|=66=3b, |T|=44=2b, both primitive (all rotations distinct)
[ok] b=22: S has all 66 cyclic (L-1)-mers distinct => singleton L-spectrum fibre, S in C_506
[ok] b=22: linear frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=22: W_block (sum over letters) = 4/33 = 8/(3b); letter gap = lambda^2*W = 784/7425
[ok] b=22: window A-count deviations lie in {-1,0,1} (exact)
[ok] b=22: pure-pattern count variances S=802/363, T=260/121 (both pure patterns; diff 4/(3b))
[ok] b=22: defect-pattern count variances agree exactly; sum of diag diffs = 8/(3b)
[ok] b=22: aggregate 9-mer second-moment gap Delta_mu = 1/10692 = 16/(3L(L-8)^2)  NUMERIC=9.353e-05
[ok] b=22: lag letter-equality gaps Delta_1=1/33=4/(3L), Delta_2=2/33, Delta_3=-1/33 (exact)
[ok] b=22: per-letter Delta_1 is 1/66 for A and 1/66 for C = 1/(3b) each (sum 2/(3b))
[ok] b=22: pure-pattern Var(T_w) difference = 1/(3b(b-4)^2) = (8/(3L^3))(L/(L-8))^2
[ok] b=40: |S|=120=3b, |T|=80=2b, both primitive (all rotations distinct)
[ok] b=40: S has all 120 cyclic (L-1)-mers distinct => singleton L-spectrum fibre, S in C_506
[ok] b=40: linear frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=40: W_block (sum over letters) = 1/15 = 8/(3b); letter gap = lambda^2*W = 196/3375
[ok] b=40: window A-count deviations lie in {-1,0,1} (exact)
[ok] b=40: pure-pattern count variances S=61/30, T=2 (both pure patterns; diff 4/(3b))
[ok] b=40: defect-pattern count variances agree exactly; sum of diag diffs = 8/(3b)
[ok] b=40: aggregate 9-mer second-moment gap Delta_mu = 1/77760 = 16/(3L(L-8)^2)  NUMERIC=1.286e-05
[ok] b=40: lag letter-equality gaps Delta_1=1/60=4/(3L), Delta_2=1/30, Delta_3=-1/60 (exact)
[ok] b=40: per-letter Delta_1 is 1/120 for A and 1/120 for C = 1/(3b) each (sum 2/(3b))
[ok] b=40: pure-pattern Var(T_w) difference = 1/(3b(b-4)^2) = (8/(3L^3))(L/(L-8))^2
[ok] b=80: |S|=240=3b, |T|=160=2b, both primitive (all rotations distinct)
[ok] b=80: S has all 240 cyclic (L-1)-mers distinct => singleton L-spectrum fibre, S in C_506
[ok] b=80: linear frequencies agree at every order 1..17 (E17, hence E9)
[ok] b=80: W_block (sum over letters) = 1/30 = 8/(3b); letter gap = lambda^2*W = 98/3375
[ok] b=80: window A-count deviations lie in {-1,0,1} (exact)
[ok] b=80: pure-pattern count variances S=19/15, T=5/4 (both pure patterns; diff 4/(3b))
[ok] b=80: defect-pattern count variances agree exactly; sum of diag diffs = 8/(3b)
[ok] b=80: aggregate 9-mer second-moment gap Delta_mu = 1/693120 = 16/(3L(L-8)^2)  NUMERIC=1.443e-06
[ok] b=80: lag letter-equality gaps Delta_1=1/120=4/(3L), Delta_2=1/60, Delta_3=-1/120 (exact)
[ok] b=80: per-letter Delta_1 is 1/240 for A and 1/240 for C = 1/(3b) each (sum 2/(3b))
[ok] b=80: pure-pattern Var(T_w) difference = 1/(3b(b-4)^2) = (8/(3L^3))(L/(L-8))^2
== [C] Psi_2 gate, completeness and soundness constants ==
[ok] gate: 36*4^9 tensor sweep absorbed (nL >= 10^7*18^2*3 at L>=18, u>=3)
[ok] gate: 10^7*L*(u+lnL) >= 10^6*L*(u+2+lnL) for Psi_9 at exponent u+2
[ok] Theorem C counterexample: L=18,u=3,n=1619999999 >= 10^7*18*(3+ln18) (ln18<29/10) but n < gate=1620000000
[ok] C_G = 3*10^7: gate <= 3*10^7 L(u+lnL) (ceil(log2 L)+1 <= log2 L+2 <= 2lnL+2u; ln2 > 1/2)
[ok] lag completeness: tau_lag^2 = 64u/n <= 1/250000, so tau_lag <= 1/500
[ok] lag completeness Bernstein denominator <= 9, exponent >= 64u/9
[ok] lag completeness: 64u/9 >= (u+10)*ln2 for u>=3 (577u >= 630), per-component <= 2^{-(u+9)}
[ok] lag soundness: 5*2^40*L >= 1024*52500 for L>=18, so tau_lag < gap/2 (gap >= 1/(2L) on E9)
[ok] lag soundness Bernstein exponent >= (u+3)*ln2 for u>=3, L>=18 (per-component <= 2^{-(u+2)})
[ok] letter Var(Z) <= L^2/9: 1/(5L) <= 91/900 iff 900 <= 455L (worst case L=2)
[ok] letter group failure <= 1/4: 8G/(441u) <= 1/4 iff 416 <= 249u (G=6u+13, u>=3)
[ok] letter median failure exp(-G/8) <= 2^{-(u+2)}: (6u+13)/8 >= (u+2)*7/10 (ln2<7/10)
[ok] gate gives n/G >= 2 (group size m >= n/(2G))
[ok] letter rejection (i): tau_L <= 1/(500 sqrt(L)) at n >= 5*2^40*N*, so gap >= 1/(250 sqrt(L)) implies gap >= 2*tau_L
[ok] letter rejection (ii): n >= 32*G*L^2*(1+3gap)/gap^2 whenever gap >= 1/(250 sqrt(L)) (exact integer check)
[ok] E* empty for L <= 11856: 225^2*11856 = 600210000 <= 24500^2 = 600250000 < 600260625 = 225^2*11857
[ok] letter route for L<=11856: 5*2^40*u >= 106260000000*(6u+13) for u>=3
[ok] Proposition 7.1: G = 6u+13 = 31 at u=3 (the note previously printed 25)
[ok] Proposition 7.1: tau_L/SD_g = sqrt(11907000/18073) ≈ 25.668 (NUMERIC) > 1
[ok] completeness allocation: 3 components each <= 2^{-(u+2)} give total <= 2^-u
== [D] composition constants (conditional, unchanged) ==
[ok] 125 * (5*2^40) < 2^4148 (Psi_2 soundness constant absorbed; C = 2^4149 unchanged)
[ok] 2^4148 < 2^4149
[ok] conditional tag constants: 5*max(2.4e12, 5*2^40) = 25*2^40 = 27487790694400
[ok] conditional tag-11 constant: 5*max(3e13, 5*2^40) = 1.5e14
OK: all guard4 checks passed
```

The computations are evidence for the finite instances only, except where a witness is the whole content of a refutation (the defect family at each fixed `b` is a realisable instance; the all-`b` statements are the proofs in Sections 5-7); the all-parameter statements are the proofs in Sections 2-8.

## 10. Limitations

- `Psi_2` is stated for `L >= 18`. For `L < 18` the lag/letter components are not claimed here (guard3 Proposition 3.3 is proved there, but for a different order-`L-1` test); the defect-family obstruction has `L >= 44` and is unaffected.
- Theorem S is weak-form and, for `L >= 11857`, conditional on `MI` off `E_9` (Theorem G1c). The strong form of `(GUARD)` needs uniformity over all length-`L` candidates (guard3 Section 6.4 gap, imported as open).
- Proposition 7.1 is at the `X5(2)`-certified scale `n_1`; it does not refute the letter statistic at the true `N*` scale (see its Scope paragraph). The aggregate-`9`-mer fluctuation scale in Section 7 is labelled heuristic.
- `(E*-emptiness)` is proved for `L <= 11856` (Lemma 4.1 and Corollary 6.4) and open for `L >= 11857` (conjecture labelled in Section 8.1); no word in `E*` is constructed here, and no proof that `E*` is empty in general is claimed. Section 5.4 proves `Delta != 0` for the explicit defect family and, by the same flip-pair equations, for two-flip defect-block words with all spacings in `[b-2, b+2]`; irregular spacings are not covered.
- The `Psi_9` input is imported from guard3 Theorem G1c (fixed note `46989143`, re-audited at `94d9b6d6`, both merged into `origin/optimal-noisy`) at its stated scope; its soundness is conditional on `MI`.
- No Lean, no milestone claim, no change to `main`. The full statement of `(GUARD)` for `L < h < 2L` is **not** proved: it is open for `L >= 11857`, where (E*-emptiness) and (MI-everywhere) are missing.

## Ledger

- **Question.** Packet `guard4`: design a uniform `O(nL)` second-moment (or other per-read) guard for `L < h < 2L` at exactly `eps = 1/20`, `n >= C N*(B,L,delta)` uniform in `B >= L`, `0 < delta <= 1/8`, accepting the true length-`L` truth and rejecting every longer `S` that could make a `B = L` branch output a given `T` (including the guard3 witness family); or give the exact obstruction (a realisable pair on which the second moment also agrees, or separation below the `C N*` detectability scale), labelling failed constructions as failed approaches. If proved, combine with guard2 Proposition 3.2 into `(GUARD)` and state the tag 7/8/11 consequences.
- **Result.** **Partially solved; `(GUARD)` for `L < h < 2L` remains OPEN for `L >= 11857`, and is proved in the weak form for `18 <= L <= 11856`.** Repaired after the audit at `456ceb67`. (i) `Psi_2` (guard3 `Psi_9` + letter median-of-means + read-boundary lag vector `s=1..8`): completeness at the implemented gate `10^7 L(u+ceil(log2 L)+1)` (Theorem C; the coarser `C_G = 3*10^7` form is also valid, and the old `10^7 L(u+ln L)` threshold alone is false at `L=18, u=3, n=1619999999`); weak soundness off the explicit exceptional class `E*` at `C_0 = 5*2^40` (Theorem S): **unconditional on `E_9 \ E*`** (lag integrality `>=1/h` when `Delta != 0`; letter lemma when `Delta = 0` and the letter gap is `>= 1/(250 sqrt(L))`), and **conditional on `MI`** (guard3 `G1c` at exponent `u+2`) on the remaining off-`E_9` case. For `18 <= L <= 11856`, `E*` is empty (Lemma 4.1) and the letter route rejects every pair (Corollary 6.4), so `Psi_2` is a weak `(GUARD)` at `(C_G, C_0) = (3*10^7, 5*2^40)` with no `MI` hypothesis; the open range is `L >= 11857`. (ii) New exact obstruction family at the certified scale: alternating-background defect pairs (`b >= 22` even) in `C_506`, agreeing at every order `1..17`, with letter gap `3136/(675L)`, aggregate `9`-mer gap `16/(3L(L-8)^2)` (defect-pattern variances exactly equal), lag gaps `4/(3L), 8/(3L), -4/(3L)`. The letter component accepts them w.p. `-> 1` at `n_1 = Theta(B^4 u/L)` (Proposition 7.1, CLT with explicit variance bounds) — failed approach at the certified scale, conditional on the unresolved `N*` exponent, not an impossibility. The lag component rejects them at every `n >= C_0^{(2)} N*`. (iii) Missing steps stated exactly for `L >= 11857`: `(E*-emptiness)` (Section 8.1) and `(MI-everywhere)` for pairs off `E_9`. `E*` is empty for `L <= 11856`; the explicit defect family and two-flip defect-block words with spacings in `[b-2,b+2]` are proved not in `E*` (`Delta_1 != 0` unless periodic, Section 5.4); `E*` emptiness is conjectured for `L >= 11857`, with paired-defect inhabitation explicitly open. Strong form additionally open (candidate uniformity). (iv) Composition unchanged: `U_aud'''`, `C = 2^4149`; conditional tag table restated (Section 8.2); `X10'` still open.
- **Epistemic class.** New analytical completeness/soundness-off-exception theorems with explicit constants, a new proved unconditional partial range (`18 <= L <= 11856`, weak form), a new proved realisable `E17` family with exact population gaps (finite instances verified exactly; all-parameter statements proved), a proved CLT-scale failure of one named component at the certified sample size (failed approach, conditionally scoped), and an explicitly open exceptional-class emptiness question for `L >= 11857`. Not an audit, no Lean, no milestone claim.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P with Definition V; single-strand oriented uniform-start common-length reads; `N*` comparator knows `B` not `h`; audited `X5` items 1-4; guard3 Theorem G1c (conditional on `MI`) at `46989143`, its re-audit at `94d9b6d6`, and guard2 Theorem A/Proposition 3.2 at their repaired statements; `L >= 18` for `Psi_2`.
- **Evidence.** Proofs in Sections 2-8; `verify_506_full_read_bl_guard4.py` recorded in Section 9 (`74 [ok]`; exact `Fraction` checks: channel/moment constants, defect family at `b = 22,40,80` including `E17`, `W_block`, pure/defect pattern variances, `Delta_mu`, lag gaps, the per-letter split and the pure-pattern `Var(T_w)` identity; all `Psi_2` Bernstein/median-of-means/rejection constants; the Theorem C counterexample, the `C_G = 3*10^7` bound, the `E*` range boundary, the generalized letter-route inequality and the repaired Proposition 7.1 constants; composition bookkeeping).
- **Failed approaches.** Letter-count aggregate variance as the sole second-moment guard on `E_9`: refuted at the certified scale by the defect family (gap `Theta(1/L)` vs fluctuation `Theta(1/sqrt(L))` at `n ~ L^3`; Proposition 7.1). Aggregate/per-pattern `9`-mer count variances: defect patterns agree exactly and the aggregate gap is `Theta(L^{-3})` on the same family (proved population computation; fluctuation scale labelled heuristic). Fixed-order linear frequencies: refuted by guard3 Proposition 5.2 (imported) and again by `E17` agreement here. Expecting `W_block >= c > 0` uniformly: false, `W_block = 8/(3b)` on the family (general lower bound is only `>= 1/h`, Lemma 4.1, and is tight up to constants). Expecting lag-sum alone to close `E_9`: `Delta = 0` remains a satisfiable-looking system of equations in general (open; proved unsatisfiable only for the two-flip defect-block families of Section 5.4).
- **Recommended next packet.** (i) Decide the remaining range `L >= 11857`: prove `(E*-emptiness)` there (classify `E_9` words with small `E_g`; near shift-invariant words are defect perturbations of a period-`d` word; prove `Delta != 0` from the defect-cluster equations; or construct a paired-defect word in `E*` with `W_block = Theta(1/L)`) **and** `(MI-everywhere)` for pairs off `E_9` (or a new separator for the order-9-only disagreement). (ii) Extend the `E*` range beyond `11856` (a letter-gap bound using `gcd(h,L)` or the defect structure would do it). (iii) Strong-form uniformity for `Psi_9`/lag statistics (chaining vs `4^L` union bound), or a composite lower bound. (iv) The `N*` exponent for `B = 3L/2` (`X5(5)` direction): any proved upper bound `N* <= O(L^4)` would turn Proposition 7.1 into an unconditional refutation of the letter component at the true scale, and any proved lower bound `N* >= Omega(L^5)`-sharpness would do the reverse for `Q`-type statistics.
- **Branch and commit.** `research/506-s49-g4fix-20261212`, based on the guard4 branch `research/506-s49-guard4-20261212` at `ff0e24e2` (itself based on `origin/optimal-noisy` at `2943c0b7`); signed repair commits on the branch (verifier and note), pushed to origin. Not merged.
