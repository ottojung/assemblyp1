# X10 O7 width-L / order-growing boundary: FO-R blindness does not extend to full-profile checks; the remaining obligation is a B-scaled separation lemma

Status: **research boundary/clarification note; no new theorem closing O7; O7 stays OPEN.** Session 50, 2026-12-23, branch
`research/506-s50-o7widthl-20261223`, based on `origin/optimal-noisy`. It answers the rank-1 O7 packet question after foblind: identify the smallest decisive step for a non-fixed-order (order-growing-with-`L` / width-`L`) shared `(P-sound)` self-check candidate. The result is a sharp boundary lemma (option (c)): the FO-R/Span-R fixed-order blindness mechanism is exactly profile-collision blindness; it does **not** extend to width-`L`/full-profile checks, because `K` is invertible (`q_x` determines `D_L(x)`) and `C_506` is singleton-fibre, so no in-class same-length pair has equal full read law / equal `D_L`. Consequently a width-`L`/order-growing candidate is not refuted by the same blindness interface; the remaining obligation is a proved `B`-scaled statistical separation lemma uniform in `B >= L` and `0 < delta <= 1/8` at the `O(N*)` sample budget. For order-growing `R(L)`, FO-R still applies whenever `R(L) <= floor(L/8)` (sufficiently large `L`), so growth above `L/8` is necessary but not sufficient. No concrete width-`L` candidate with a proved `B`-scaled separation lemma is given (option (a) not achieved). No Lean. No milestone completion.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

## 0. Question

Identify the smallest decisive step for a non-fixed-order (order-growing-with-`L` / width-`L`) shared `(P-sound)` self-check candidate: either (a) a concrete candidate with a proved `B`-scaled separation lemma in scope, or (b) a precise obstruction showing why width-`L`/order-growing candidates fail the same P-sound interface, or (c) a sharp boundary lemma narrowing what such a candidate must satisfy.

## 1. Candidate classes (exact)

Use the scope-lock read model: alphabet `A={A,C,G,T}`, exactly `epsilon=1/20`, `K(a,a)=19/20`, `K(a,b)=1/60` (`a!=b`), uniform start, iid reads, `n` reads of common length `L`. `C_506(L)` is the class of primitive circular DNA words of length `h >= L` whose own-length `L`-spectrum fibre is a singleton (its rotation class). `D_L(x)` is the own-length `L`-window multiset/profile of `x`; `q_x` is the read law.

- **Fixed finite-order-`R` (ruled out as general route).** Queried coordinate union `U` has `|U| <= R`, with fixed `R` independent of `L,h,S,g` (the Span-R/union-`<=R` class of [x10-o7-foblind-506.md](x10-o7-foblind-506.md), R-O7FOB-1).
- **Order-growing-with-`L`.** A check family whose order/union bound is `R(L)` depending on `L` (or more generally a family whose inspected union is not bounded by a constant independent of `L`).
- **Width-`L` / full-profile.** A check whose queried information may span the whole window (union `[0,L-1]`) or is a function of the full `L`-window read information / full `D_L`-level statistic (e.g. full `L`-window spectrum, `r=L` aggregate, width-`L` studentised coordinates, full-window likelihood ratio). This is outside the Span-R fixed-order class.

A shared `(P-sound)` self-check is understood in the Definition P/V interface (composition3/shared-verify-composition): fixed, deterministic given its inputs, worst-case `O(nL)`, and `(P-sound)` for every truth `S in C_506(L)` with `|S| <= B` and every wrong candidate `g` not a rotation of `S`.

## 2. Imported audited facts

1. **FO-R / Span-R blindness (fixed finite order).** For every `L >= 32` and every `R` with `1 <= R <= L` and `2^{L-1} >= L + (L-1) N_tot(R,L)`, there is a prime-length in-class pair `S,g in C_506(L)` in distinct rotation classes with identical order-`<=R` profiles and `q_S != q_g`; every check whose queried coordinate union has size `<=R` is blind on that pair (Theorem FO-R / Theorem Span-R, [x10-o7-blind-506.md](x10-o7-blind-506.md), audit PASS R-O7BL-1--R-O7BL-3). Corollary FO-L/8 gives this for `R=floor(L/8)` when `L>=128`. ([x10-o7-foblind-506.md](x10-o7-foblind-506.md), audit PASS R-O7FOB-1, records the fixed-finite-order route consequence.)
2. **`K` invertible and `q_x` determines `D_L(x)`.** For the 4-letter symmetric channel, `K` is invertible (`M K = I`, `M(a,a)=59/56`, `M(a,b)=-1/56`) and the own-length spectrum `D_L(x)` is recovered exactly from the read law `q_x` by the inverse channel (imported audited: [b-gt-l-lemmaw2-reaudit-506.md](b-gt-l-lemmaw2-reaudit-506.md) §5 / audit item 4; also recorded in [x10-o7-blind-506.md](x10-o7-blind-506.md) §1.2). Consequently `q_x = q_y` iff `D_L(x)=D_L(y)`.
3. **`C_506` singleton fibre.** For `S in C_506(L)`, no non-rotation word of the same length has the same `D_L(S)` (definition of `C_506(L)`). Equivalently, for `S,g in C_506(L)` of the same length, `D_L(S)=D_L(g)` iff `g` is a rotation of `S`.
4. **Existing O7/E27 state.** O7 / E27 remains OPEN (gap map E27). foblind refutes only the fixed finite-order general route. sparse/berry delimit specific width-`L`/two-run statistics but do not give a uniform shared `(P-sound)` self-check.

## 3. Boundary lemma (smallest decisive step)

**Lemma 1 (FO-R blindness mechanism is profile-collision; full profile has no in-class collision).** Let `L>=2` and let `S,g in C_506(L)` have the same length `h>=L` and be in distinct rotation classes. Then `D_L(S) != D_L(g)` and therefore `q_S != q_g`.

*Proof.* If `D_L(S)=D_L(g)`, then by the singleton-fibre property of `C_506(L)` (fact 3) `g` is a rotation of `S`, contradiction. Hence `D_L(S) != D_L(g)`. Since `K` is invertible and `q_x` determines `D_L(x)` (fact 2), `D_L(S) != D_L(g)` implies `q_S != q_g`.  QED.

**Corollary 2 (width-`L`/full-profile checks are not ruled out by FO-R/Span-R blindness).** The FO-R/Span-R obstruction (fact 1) requires an in-class pair with identical order-`<=R` profiles, which yields identical transcript/output law for checks whose queried union is `<=R`. For a width-`L`/full-profile check (union `[0,L-1]` or a statistic that determines/uses the full `D_L` information), the relevant equality would be `D_L(S)=D_L(g)` (equivalently `q_S=q_g` on same-length in-class words), which is impossible for distinct-rotation `S,g in C_506(L)` by Lemma 1. Therefore the FO-R/Span-R blindness mechanism does **not** extend to width-`L`/full-profile checks. This is a refutation of the *obstruction mechanism*, not a proof of soundness.

**Corollary 3 (order-growing necessary condition from FO-R).** Let `R(L)` be an order/union bound depending on `L`. If `R(L) <= floor(L/8)` and `L >= 128`, then Corollary FO-L/8 (fact 1) gives an in-class pair blind to every union-`<=R(L)` check. Hence any order-growing-with-`L` route that remains within the Span-R/union-bounded class must satisfy `R(L) > floor(L/8)` for all sufficiently large `L` on which it is claimed; equivalently, sub-`L/8` growth is refuted by the same FO-R mechanism. This is necessary only: `R(L)>L/8` does not imply `(P-sound)`.

**Proposition 4 (the remaining obligation for width-`L`/order-growing candidates).** A width-`L`/order-growing shared `(P-sound)` self-check candidate is not blocked by profile-collision blindness (Corollaries 2--3 boundary), but it is not certified by that fact. To satisfy Definition P/V as a shared `(P-sound)` self-check in scope it must additionally provide:

- **(S1) Separation:** a statistic/test `T` (computable in worst-case `O(nL)` over the reads/certificate interface) and a threshold rule such that for every truth `S in C_506(L)`, `|S|<=B`, and every wrong candidate `g` not a rotation of `S`, `Pr_S[T accepts g] <= delta_sound` (or the branch's `2^{-u}`/composed budget) while completeness/acceptance on the true candidate is preserved as required.
- **(S2) `B`-scaled uniformity:** the bound must be uniform over all `B >= L` and `0 < delta <= 1/8` at the target budget `n >= C N*(B,L,delta)` (or the branch's stated `N_q`), with the estimator receiving neither `h` nor `B`. In particular a fixed-`B`, fixed-`L`, or non-uniform separation is insufficient.
- **(S3) Wrong-candidate quantification:** the argument must quantify over wrong candidates/generators as the P-sound interface requires (not only over a fixed pair), or reduce to a certificate check whose false-acceptance is controlled over all wrong candidates.

This is the missing "B-scaled separation lemma" shape (composition3 §7.2 item 1 / shared-verify composition §2.4 context). No such lemma is proved here.

*Evidence status of Proposition 4:* logical boundary consequence of Lemma 1 + the Definition P/V interface; it narrows the obligation but does not supply (S1)-(S3).

## 4. Decision (answer to the packet)

- **(a) Concrete width-`L`/order-growing candidate with proved `B`-scaled separation lemma:** **not found/proved here**.
- **(b) Precise obstruction showing width-`L`/order-growing candidates fail the same P-sound interface:** **No for the same blindness mechanism.** Width-`L`/full-profile candidates do not fail by FO-R/Span-R profile-collision blindness (Lemma 1, Corollary 2). Order-growing candidates fail by the same FO-R mechanism only in the sub-`L/8` regime (Corollary 3).
- **(c) Sharp boundary lemma narrowing what such a candidate must satisfy:** **Yes (this note).** The candidate must leave the fixed-order/Span-R blindness class (R(L) > L/8 necessary for union-bounded growth) and then satisfy a proved `B`-scaled statistical separation lemma (S1)-(S3) uniform in `B,L,delta` at budget `C N*`. This is the smallest decisive boundary after foblind.

## 5. What this does not claim

- No shared `(P-sound)` self-check is constructed or proved.
- No `B`-scaled separation lemma is proved.
- No width-`L` lower bound / no general lower bound is proved.
- No claim that width-`L` checks are sound; only that they are not blind by the FO-R collision mechanism.
- O7 / E27 remains **OPEN**.
- No milestone-2 completion claim. Exactly `epsilon=1/20` only.

## 6. Evidence

- Independent exact verifier: `python3 docs/research/verify_506_x10_o7_widthl.py` (prints `OK x10-o7-widthl: 8367 checks`, peak RSS about 26 MB, under 1 second). It checks exactly: `M K = I` for the 4-letter channel; inverse-channel recovery `q_x -> D_L(x)` on small cases; `C_506` same-length `D_L` equality iff rotation (exhaustive small `L,h`); the audited AACACC/AACCAC order-2 pair has equal order-`<=2` profiles but different `D_L` and different `q`; the FO-L/8 counting condition for fixed `R` and the failure of the counting condition at `R=L` for moderate `L`; and the full-order union being width-`L`.
- Consistency checks: `python3 docs/research/verify_506_m2_gap_map.py` and `python3 scripts/check-research-docs.py`.

## Ledger

- **Question:** What is the smallest decisive step for a non-fixed-order (order-growing-with-`L` / width-`L`) shared `(P-sound)` self-check candidate after fixed-order blindness: a concrete candidate with proved `B`-scaled separation, an obstruction by the same interface, or a sharp boundary lemma?
- **Result:** (c) sharp boundary lemma. Fixed finite-order/Span-R blindness is refuted as a general route by FO-R/Span-R (imported audited). That mechanism does not extend to width-`L`/full-profile checks because `K` invertible => `q_x` determines `D_L(x)` and `C_506` is singleton-fibre, so distinct in-class candidates have different `q_S != q_g`. Order-growing union-bounded checks with `R(L) <= L/8` remain FO-R-blind for large `L`. The remaining obligation for any width-`L`/order-growing shared self-check is a proved `B`-scaled statistical separation lemma (S1)-(S3) uniform in `B,L,delta` at budget `C N*`. No such candidate/lemma is proved.
- **Epistemic class:** boundary/clarification lemma proved by citation to audited results plus elementary logical consequence; finite exact sanity checks (8367 checks). No new shared self-check, no soundness proof, no lower bound.
- **Assumptions:** scope lock of joint-input-linear-goal-506.md (exactly `epsilon=1/20`, `C_506`, unknown `h,B`, `n` iid uniform-start oriented reads of common length `L`, `O(nL)` worst-case); Definition P/V shared-self-check interface; imported audited FO-R/Span-R and K-invertibility/`q_x`-determines-`D_L` facts at cited scopes.
- **Evidence:** x10-o7-foblind-506.md (PASS R-O7FOB-1), x10-o7-blind-506.md (PASS R-O7BL-1--R-O7BL-3), b-gt-l-lemmaw2-reaudit-506.md §5; verify_506_x10_o7_widthl.py; gap-map E27.
- **Failed approaches:** attempting to reuse FO-R profile-collision blindness against width-`L`/full-profile checks (wrong mechanism: full profile/read law is determined and singleton on C_506). Also any order-growing claim with `R(L) <= L/8` is still refuted by FO-R.
- **Recommended next packet:** either (a) prove a concrete `B`-scaled separation lemma for a named width-`L` candidate statistic/check (full `L`-window or likelihood-ratio style) with explicit wrong-candidate control uniform in `B,L,delta`, or (b) prove an explicit statistical indistinguishability/separation obstruction for a precisely defined width-`L` candidate class at budget `C N*` (not profile collision). Do not spend packets on fixed-order or sub-`L/8` union-bounded families.
- **Branch and commit:** `research/506-s50-o7widthl-20261223` (based on `origin/optimal-noisy`), commit recorded below.
