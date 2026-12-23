# Statistical core of M2 at exactly epsilon = 1/20

**Date:** 2026-12-23  
**Branch:** research/506-s50-m2stat-20261223  
**Base:** origin/optimal-noisy  
**Scope:** exactly epsilon = 1/20 symmetric substitution; primitive circular singleton own-length L-spectrum fibre truths of unknown length h >= L >= 2; branching allowed; n iid uniform-start oriented reads of common length L; estimator gets neither h nor B; target N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8; worst-case word-RAM O(nL) for n >= 1.

## 1. Main question: is the statistical target known to be reachable?

**Result: NO.** The merged notes do **not** prove the statistical target with unbounded running time. Theorem 3.1'' (composition3 §5.1) gives a *conditional* result: if X1', X2', X4, X5(items 1-4) hold and X6'-X10' are promise-certified on their full home classes with the certificate interface of Definition P and V, then the target T holds with an explicit absolute constant. The theorem is **CONDITIONAL** on the full home classes: with a branch proved only on a subclass, a truth outside it can be silently mis-decoded (Remark 3.3'').

**What is proved and audited:**
- X1' dispatch, X2' confidence conversion, X3' selector, X4 regime partition, X5 items 1-4: PROVED-AUDITED (gap map E03-E07).
- X6' (dense, R4 = {h >= K4}): (P-complete) PROVED on full home class H_6, audited (projected-dense-prefix-506.md §1, P17; dense-certified-prefix-506.md §1, P16), conditional on the audited `#550`/`#551`/`#553` imports. (P-sound) is **OPEN**.
- VERIFY_u shared certificate verifier: PROVED-AUDITED at O(nL) per tag and for the core (composition3-audit E26), but not sound by itself (the STRUCT tag accepts every spectrum-consistent word).
- O6 (H_conn): CLOSED (E24); it only feeds the E_15 part of X10'.

**What is NOT proved:**
- X7' (dense-intermediate, R3 = {K <= h < K4}): (P-sound) **OPEN** for the general regime; (P-complete) on subclasses H_7^Q at every fixed Q is PROVED-AUDITED (E31/E32), and the tag-0 branch (P-sound) at 52500 C_eff is PROVED-AUDITED (E35-E38), but the residual `lcm(varying) > 127L/128` with no arm `(A),(B),(C_Q),(E)`, union `not (D)` with `D > n/4` is exact and untouched (x7-residual/x7-tail). Part (iv) `D > n/4` is untouched.
- X8' (middle-band, R2 = {6L/5 <= h < K}): (P-sound) **OPEN**; (P-complete) on W_band and H_gamma3 is PROVED-AUDITED (E14/E15), but the residual `R2_open = R2 \ (W_band u H_gamma3)` has no branch at all.
- X9' (near-full, R1 = {L < h < 6L/5}): (P-complete) on W_R1 is PROVED-AUDITED (E17), with no (P-sound). The full R1 has no branch covering it.
- X10' (h = L, R0): (P-complete) on H_R1 slice is PROVED-AUDITED (E19/E29); guard half for |S| > L via Psi_long is PROVED-AUDITED (E20); the Psi_U guard route is REFUTED (E21); the three decoder pieces `RES \ H_R1`, `((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))`, `(NP1-home \ VC)` are OPEN; full (P-sound) for B > L is OPEN.
- **Every (P-sound) clause outside the noted slices is open.** No branch has a proved (P-sound) clause, and every (P-complete) clause is proved only on a subclass (or, for X6', on its full class but without (P-sound)).

**Conditional status of Theorem 3.1'':** The theorem gives target T only if all X1'-X10' hold on their full home classes. Currently the only open set is the five promise branches, with the P-sound half shared. A shared (P-sound) self-check (O7) would discharge the (P-sound) halves of all five at once, but no such check is known.

**Proposition 5.1'':** The proof of Theorem 3.1'' uses no cross-length (US) separation statement. It uses only X5(1) monotonicity of N* in B, X5(2) the lower bound N* >= c_B B^4 t/L for B > L, and X5(3)-X5(4) the B = L sandwich and N* >= c_= L(t+ln L). The uniform B > L upper bound N* <= C B^4 t/L (X5 item 5) is OPEN and not needed by the theorem.

**Exact obstruction to the statistical target:** The statistical target with unbounded running time is not known to be achievable. Theorem 3.1'' reduces it to proving the five branch obligations X6'-X10' on their full home classes, with both (P-complete) and (P-sound) clauses. Currently every (P-sound) clause is open, and no length-blind estimator achieving N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8 at exactly epsilon = 1/20 is known from the merged notes.

## 2. Attempted proof and exact obstruction

Since the statistical target is not already proved, the obstruction is the open (P-sound) clauses for X7'-X10' on their full home classes. The exact obstruction for each:

- **X7'**: The tag-0 arm union is not proved complete. The old "every guard fails" witness S_401 is covered by the triple arm, and the remaining J = 1 gap is exactly TB = PB1 \ A3* (triple-balanced exactly at L = 400), whose existence in C_506 is open. Part (iv) D > n/4 is untouched. The arm-union route is refuted by the explicit pair-balanced J = 1 truth covered by the triple arm (x10-o1-pair audit, item 1; S_401 in A3_ann).

- **X8'**: No positive branch on R2_open at all. The natural sub-read interface is provably impossible (r2-open Theorem 3.2, repair R1): no branch whose producer and verifier inspect per-read positions whose union has extent at most L-1 is promise-certified on a home class containing the explicit pair S, T of r2-mass Theorem 4.2. The full-read frontier needs 190-485 total reads at u = 3-5 (r2-full Theorem 3.1, audited repairs R1-R3), and the exact-window multiplicity kind is provably exponentially suboptimal at the pair (per-read KL bracketed in (7.30, 7.31) x 10^-12 at L = 400).

- **X9'**: No branch covers all of R1. One audited half exists on W_R1 (MARKext structural decoder at c_q = 5.25 x 10^14, O(nL), no (P-sound) claimed). The c = 2 all-words lag chain has LIMIT-Z proved both inclusions (audited) and E-FORCE proved in the S0-conditioned form (audited), but the short-end remainder G-k in [1, q-1], q ∤ k is the last explicit gap; c >= 3 is not started. The h = L convolution-equivalence (BLOCK-SUM <=> BIN-CORR) is a genuine open mathematical problem.

- **X10'**: Three decoder pieces missing: (RES \ H_R1), `((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))`, `(NP1-home \ VC)` slice certificate; plus full (P-sound) for B > L. The H_R1 slice and guard half (Psi_long) are closed, the Euler branch is closed, but the three remainder pieces have named obstructions. The exact-window collision at L = 2000 (two primitive words of RES \ H_R1 with identical 9-mer spectra, 10-mer multisets and all labelled pair counts at every lag, in distinct rotation classes) shows no method using those data can be (P-complete) on that piece.

- **Shared (P-sound) self-check (O7)**: No fixed O(nL) certificate self-check with a proved B-scaled separation lemma is known. Every fixed-order marginal check is blind on some in-class pair at every fixed order for reversal-invariant statistics (Theorem Blind, audited; FO-R extends this to every fixed order). The box criterion (6.1) is proved only on [4,464] u [466,600], refuted at L = 465, and open for L >= 601 and in the dense regime. Theorem Q is false in general (x10-o7-tq). The only broad positive is Psi^sharp_u's soundness at 2^203, incomplete outside the rigid B = L R1 slice.

**Failed approaches overview:**
- Treating a long partial chain as progress toward a leaf (O3's c = 2 chain, O4's (MI) chain): both are deep intermediate reductions whose success would not close the leaf.
- Treating a method obstruction as a lower bound.
- Reading the old Definition 3.1 refutations as statements about the promise interface.
- Expecting the tag-0 arm union to become complete by adding arms (the explicit witness S_401 is covered by the triple arm; the remaining gap is TB).
- Expecting a fixed-order marginal check to give the shared (P-sound) certificate (blind pairs exist at every fixed order for reversal-invariant statistics).
- Using (H-cov) outside its verified range (refuted for L >= 20000).
- Quoting (MW) at 465 or a total E43 constant the merged record does not contain.

## 3. Classification of open leaves O1-O7

**O1 (X7' on R3 = {K <= h < K4}) blocking difficulty: ALGORITHMIC**
Evidence: The tag-0 arm union is not proved complete; the arm-union route is refuted by the triple-arm witness; the decisive step is a combinatorial question (how many balance degrees separate arbitrary words) for which no fixed degree is proved complete; part (iv) D > n/4 is untouched. The (P-sound) for the tag-0 branch at 52500 C_eff is PROVED-AUDITED, but the residual and part (iv) remain.

**O2 (X8' on R2_open = R2 \ (W_band u H_gamma3)) blocking difficulty: ALGORITHMIC**
Evidence: No positive branch on R2_open at all; the natural sub-read interface is provably impossible (r2-open Theorem 3.2, repair R1); the full-read frontier needs 190-485 total reads at u = 3-5; the exact-window multiplicity kind is provably exponentially suboptimal at the pair (per-read KL in (7.30, 7.31) x 10^-12 at L = 400, needing 1.1 x 10^11 reads where 880000 suffice for the optimal test).

**O3 (X9' on R1 = {L < h < 6L/5}) blocking difficulty: STATISTICAL**
Evidence: One audited half exists on W_R1 (MARKext structural decoder, (P-complete) at c_q = 5.25 x 10^14, O(nL), no (P-sound) claimed). The c = 2 all-words lag chain has LIMIT-Z proved both inclusions and E-FORCE proved in the S0-conditioned form, but the short-end remainder G-k in [1, q-1], q ∤ k is the last explicit gap; c >= 3 is not started. The h = L convolution-equivalence (BLOCK-SUM <=> BIN-CORR) is a genuine open mathematical problem. The (P-sound) half is untouched.

**O4 (X10' decoder remainder at B = L) blocking difficulty: ALGORITHMIC**
Evidence: Three decoder pieces missing: (RES \ H_R1), `((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))`, `(NP1-home \ VC)` slice certificate; plus full (P-sound) for B > L. The H_R1 slice and guard half (Psi_long) are closed, the Euler branch is closed. The exact-window collision at L = 2000 (two primitive words of RES \ H_R1 with identical 9-mer spectra, 10-mer multisets and all labelled pair counts at every lag, in distinct rotation classes) shows no method using those data can be (P-complete) on that piece. Natural separating statistic is higher-order (order >= 4 / non-pair).

**O5 (X10' slice (P-sound) at B = L) blocking difficulty: STATISTICAL**
Evidence: Many positive slices exist (H^(15), H^(16), P \ E_16 (L >= 2000), H_SM, WIDE), but the universal statement on RES' has resisted 14 packets. The residual RES''' is exactly boxed: RES''' <= {1/3 < P <= c - 2 z_0(L) + s} with c = 2 - 2 p_loc + 1/10, s = sqrt(ln 2/(2L)), at L = 400 c - 2 z_0 + s <= 0.588869560347; the constraint box (res14) is satisfiable, so no combination of recorded inputs proves RES''' empty. Far-singleton: RES''' = {P > 1/3, Psi_0 <= s} (res8 Theorem 3.2, audited), Psi_0 > s undecided. No proof route for P > s on the band.

**O7 (shared (P-sound) certificate self-check) blocking difficulty: INTERFACE**
Evidence: The (P-sound) clause is part of the promise-certificate interface Definition P of composition3; it would disappear for an unrestricted estimator (no certificate requirement). No fixed O(nL) certificate self-check with a proved B-scaled separation lemma is known. Every fixed-order marginal check is blind on some in-class pair at every fixed order for reversal-invariant statistics (Theorem Blind, audited; FO-R extends this to every fixed order). The box criterion (6.1) is proved only on [4,464] u [466,600], refuted at L = 465, and open for L >= 601 and the dense regime. Theorem Q is false in general (x10-o7-tq). The only broad positive is Psi^sharp_u's soundness at 2^203, incomplete outside the rigid B = L R1 slice. A proof would remove the (P-sound) halves of O1-O5 in one stroke, but the fixed-check formulation itself may be false (in which case the honest outcome is per-regime soundness proofs, i.e. back to O1-O5).

## 4. Plain-words summary

The statistical target with unbounded running time is NOT KNOWN to be achievable from the merged notes. The core reduction (Theorem 3.1'') is conditional: it requires all five branch obligations (X6'-X10') to be proved on their full home classes with both error clauses and the certificate interface, but currently every (P-sound) clause is open. No length-blind estimator achieving N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8 at exactly epsilon = 1/20 is known.

What this means for the route: the O(nL) version of M2 cannot be closed first because the statistical core itself is not yet proved achievable with unbounded running time. The five promise branches each have both (P-complete) and (P-sound) halves, and all (P-sound) halves are currently unproven. The shared (P-sound) self-check (O7) would be the highest-leverage single lemma, as one proof would discharge the (P-sound) halves of all five branches at once, but no such check is known. Effort should move to proving the statistical target (e.g., the shared self-check or per-branch soundness proofs) before or alongside the algorithmic O(nL) construction.

**Ledger**

**Question:** Is the statistical target with unbounded running time known to be achievable at exactly epsilon = 1/20, and what does that mean for the route?

**Result:** NO, the statistical target is not known to be achievable. Theorem 3.1'' gives a conditional result requiring all X1'-X10' on full home classes; currently every (P-sound) clause is open; no length-blind estimator achieving the target is known from the merged notes.

**Epistemic class:** Reconciliation of audited notes. Leaf statuses are imported from the gap map and its cited notes/reviews (PROVED-AUDITED or OPEN as marked); the "how far" assessments and classifications are judgements, not claims. No new estimator, no lower bound, no Lean.

**Assumptions:** The #506 benchmark and scope lock; exactly epsilon = 1/20; single-strand oriented reads; t >= 3; the k <= 16 design cap with every call enumerated; each branch's own design constants and structural hypotheses; the audited lower bounds of X5; Definition P with Definition V as the interface.

**Evidence:** The notes and audits listed in §§1-3 at their stated commits; the proofs of §§3-5; verify_506_m2_stat_core.py (mechanical citation and exact-arithmetic checks only).

**Failed approaches:** Treating a long partial chain as progress toward a leaf (O3's c = 2 chain, O4's (MI) chain); treating a method obstruction as a lower bound; reading old Definition 3.1 refutations as statements about the promise interface; expecting the tag-0 arm union to become complete by adding arms (S_401 covered by triple arm; remaining gap is TB); expecting a fixed-order marginal check to give the shared (P-sound) certificate (blind pairs at every fixed order for reversal-invariant statistics); using (H-cov) outside its verified range; quoting (MW) at 465 or a total E43 constant the merged record does not contain.

**Recommended next packet:** Rank 1: general fixed-order blindness for O7 (a refutation-leaning packet that decides whether any fixed-order tag can be the shared self-check), with rank 2 the E-FORCE short-end remainder for O3 and rank 3 deciding TB for O1 as the best parallel bets.

**Branch and commit:** research/506-s50-m2stat-20261223, based on origin/optimal-noisy; this note and verify_506_m2_stat_core.py are committed there (signed commit, Co-authored-by per AGENTS.md).