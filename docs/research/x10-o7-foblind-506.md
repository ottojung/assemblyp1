# X10 O7 fixed-order blindness (general route): no fixed finite-order tag can be the shared (P-sound) self-check

Status: **research reconciliation/clarification note; no new theorem beyond cited audited results; O7 stays OPEN.** Session 50, 2026-12-23, branch
`research/506-s50-o7foblind-20261223`, based on `origin/optimal-noisy`. It answers the rank-1 O7 packet question: can any fixed-order tag (fixed finite order, fixed check family independent of the hidden truth except through the read/sample interface allowed by `O(nL)`) serve as the shared `(P-sound)` self-check at exactly `epsilon = 1/20`? The answer is **no, as a general route**: for every fixed finite order `R`, there are in-class pairs at all sufficiently large `L` on which every order-`<=R` check is blind, so no fixed finite-order family can supply the shared `(P-sound)` clause uniformly over the scope-locked class. This is an imported-audited consequence of Theorem FO-R / Theorem Span-R / Theorem Marginal-q in
[x10-o7-blind-506.md](x10-o7-blind-506.md) (independent audit PASS with repairs R-O7BL-1--R-O7BL-3 in
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md)). It does **not** close O7, does **not** rule out order-growing-with-`L` or non-fixed-order checks, proves no general lower bound, and claims no milestone completion. No Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

## 0. Question

For the shared `(P-sound)` self-check at exactly `epsilon = 1/20` (gap-map leaf O7, E27), does there exist any fixed-order tag (fixed finite order, fixed check family independent of the hidden truth except through the read/sample interface allowed by `O(nL)`) that can serve as the shared self-check? Or is every fixed-order marginal check blind on some in-class pair at every fixed order for reversal-invariant statistics (extending/clarifying Theorem Blind / FO-R), making the fixed-order shared-self-check route refuted as a general route?

## 1. Exact candidate class

**Setting (scope lock).** Alphabet `A = {A,C,G,T}`, exactly `epsilon = 1/20`, `K(a,a)=19/20`, `K(a,b)=1/60` (`a != b`). A read is a uniform start `i in Z_h` followed by independent `K`-noise at the `L` positions; `n` reads are iid. `C_506(L)` is the class of primitive circular DNA words of length `h >= L` whose own-length `L`-spectrum fibre is a singleton (its rotation class). The shared self-check is a Definition-V-style certificate verifier (composition3 §3.2 / shared-verify-composition §2): fixed, deterministic given its inputs, worst-case `O(nL)`, and it must satisfy `(P-sound)` for every truth `S in C_506(L)` with `|S| <= B` and every wrong candidate `g` not a rotation of `S`.

**Order / shape.** A shape is `J subset [0,L-1]`, normalised by `0 in J`; its order is `|J|`. A coordinate is `(J,p)`, `p in A^J`. The clean profile is `P^J_x[p] = counts_J(x)[p]/h`, `counts_J(x)[p] = #{t in Z_h : (x_{t+j})_{j in J}=p}`. The order-`<=R` profile of `x` is the family `(P^J_x)_{|J|<=R}`.

**Fixed finite-order candidate class (the class ruled out).** Fix an integer `R >= 1` (the order), independent of `L,h,B,S,g` (it may be chosen before seeing the instance, but does not grow with `L`). A *fixed-order-`R` tag/check* is any check (deterministic or randomised with coins independent of the hidden truth; possibly adaptive over reads/coordinates) whose acceptance decision is a function only of:
- the candidate/certificate data allowed by Definition V / the shared-verify interface, and
- read/sample information whose queried coordinates have union `U` with `|U| <= R` (the Span-R condition). By Lemma Joint, the joint law of such coordinates depends on the hidden truth only through the order-`|U|` profile `P^U` (hence through order-`<=R` profiles when `|U|<=R`).

This includes: every fixed-shape statistic (`|J|<=R`); every check using `<=q` order-`<=r` coordinates with `q(r-1)+1 <= R` (hence union `<=R`); every per-coordinate threshold test on such coordinates; and any statistic that is a function of one order-`<=R` shape profile. It excludes checks whose queried union exceeds `R` or grows with `L` (e.g. the aggregated full `L`-window/`r=L` spectrum, width-`L` studentised checks, full-window likelihood ratios, or a statistic combining many order-`<=R` shapes whose union exceeds `R`, including the whole order-`<=R` profile family when that union is the full window).

*(Repair R-O7FOB-1, 2026-12-23, audit `o7foblindaudit`: narrowed the candidate-class wording. The original text said "equivalently..." and "or more generally ... a function of the empirical/noisy order-`<=R` profile / any order-`<=R` marginal law", which incorrectly suggested that any function of the whole order-`<=R` profile family is covered. Span-R/Lemma Joint cover checks whose queried coordinate union has size `<=R`; a whole-profile-family statistic may have union `[0,L-1]` and is not covered by FO-R/Span-R. The proposition and scope boundary below are unchanged and use only the union-`<=R` case.)*

**Blindness (for a P-sound self-check).** A check is *blind on a pair* `(S,g)` when the law of its whole transcript/output is the same under `S`-reads and under `g`-reads. For a wrong candidate `g` that is complete/accepted at truth `g` (or accepted with some probability), blindness on `(S,g)` means it is accepted with the same probability under truth `S`; therefore it cannot be `(P-sound)` against `g` at truth `S` (soundness would require acceptance probability `<=2^{-u}` while completeness gives `>=1-2^{-u}` at the same candidate, contradiction for `u>=2`).

## 2. Imported audited result (the obstruction)

The following are imported audited from [x10-o7-blind-506.md](x10-o7-blind-506.md), audit
[x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) (PASS with repairs R-O7BL-1--R-O7BL-3; O7 remains OPEN).

**Theorem FO-R (imported audited).** For every `L >= 32` and every integer `R` with `1 <= R <= L` and `2^{L-1} >= L + (L-1) N_tot(R,L)`, where `N_tot(R,L)=sum_{s=1}^{R} C(L-1,s-1)4^s`, there are a prime `h` with `2^{L-2} < h < 2^{L-1}` and DNA words `S,g` of length `h`, both in `C_506(L)`, in distinct rotation classes, with `P^J_S = P^J_g` for every shape `J` with `|J| <= R` and every pattern. Hence every order-`<=R` clean/noisy profile agrees and the read laws differ, `q_S != q_g`.

**Corollary FO-L/8 (imported audited).** For every `L >= 128`, the hypothesis holds with `R=floor(L/8)`. Hence for every fixed `r>=1` and every `L >= max(128,8r)` there is an in-class same-length pair with identical order-`<=r` profiles but different read laws.

**Theorem Span-R (imported audited).** For a Theorem-FO-R pair `(S,g)`, any check whose queried shapes always have union of at most `R` offsets has identical transcript/output law under `S`-reads and `g`-reads; in particular `Pr_S[accept]=Pr_g[accept]`. Consequence (Span-Cert): a branch that is `(P-complete)` at `g` and runs in span `<=R` is not `(P-sound)` against `g` at truth `S`.

**Theorem Marginal-q (imported audited, repaired R-O7BL-2).** For a two-batch check selecting `<=q` order-`<=r` coordinates by an arbitrary rule and testing each with a per-coordinate threshold complete for its Bernoulli average, if `q(r-1)+1 <= R` then it cannot be both complete at `S` and sound against `g` on an FO-R pair; in fact `Pr_S[accept] >= 1-2^{-u-1}` and `Pr_g[accept] >= 1-2^{-u-1}`.

**Imported context (audited).** Corollary R1 (b-gt-l-lemmaw2, repaired/audited): reversal-invariant statistics are blind on `(w, rev w)` at every order (a separate reflection-symmetry obstruction; FO-R gives profile equality, which is stronger for the inspected order). Theorem Blind (lemmaw-select, audited) is the `R=4` case.

## 3. Decision (smallest decisive step)

**Proposition (fixed finite-order route refuted as a general shared self-check; proved by cited audited results).** Fix any finite order `R >= 1` and any fixed-order-`R` check family in the class of §1. Then for every `L >= max(128,8R)` there exists a pair `S,g in C_506(L)` (same prime length `h`, distinct rotation classes, both in-class) with `q_S != q_g` and identical order-`<=R` profiles. The check is blind on `(S,g)` (Span-R / profile equality); consequently it cannot provide the shared `(P-sound)` clause of Definition P uniformly over `C_506(L)` at that `L` (and in particular cannot be a general shared `(P-sound)` self-check for all `L>=2`).

*Proof.* Take `L >= max(128,8R)`. By Corollary FO-L/8, the FO-R hypothesis holds at order `R` (indeed at `floor(L/8) >= R`), so Theorem FO-R gives `S,g in C_506(L)` of the same prime length with identical order-`<=R` profiles and `q_S != q_g`. Because the check's queried coordinate union has size `<=R` (by the §1 candidate-class condition), Lemma Joint / Theorem Span-R gives identical transcript/output law under `S` and `g`; blindness follows. Blindness contradicts simultaneous completeness at `g` and soundness against `g` at truth `S` (Span-Cert / §1). Since this holds for every fixed `R` at all sufficiently large `L`, no fixed finite-order family is a general shared `(P-sound)` self-check. QED.

**Scope of the refutation.** The refutation is of the *fixed finite-order, general-route* formulation: "fix `R` once and for all, use only order-`<=R` information, get `(P-sound)` for every `L`." It is information-theoretic (profile equality), so the `O(nL)` runtime allowance does not help a fixed-order check.

**What is NOT refuted (exact boundary).**
- Checks whose order/union grows with `L` (e.g. full `L`-window spectrum, `r=L` aggregate, width-`L` studentised coordinates, full-window likelihood ratio): not covered by FO-R/Span-R; O7 remains open for them.
- Aggregated `r`-mer spectrum over all positions at `1 <= r <= L-1` on FO-R pairs: profile-determined in the aggregate sense but the specific FO-R aggregate separation is OPEN in the cited notes (o7spec/o7prof/o7agg2 line); not used here.
- Per-regime / non-fixed-order soundness arguments (the existing branch-specific `(P-sound)` proofs): unaffected.
- Reversal-invariant checks at every order: already blind by Corollary R1 on reflection pairs (imported audited), which is a different obstruction; FO-R gives a non-reflection same-profile pair.
- The existence of some non-fixed-order shared self-check: OPEN (E27).

## 4. Classification

- **Claim (fixed finite-order shared-self-check route is refuted as a general route): proved by citation to audited results** (FO-R/Span-R/Marginal-q, audited PASS R-O7BL-1--R-O7BL-3) plus the logical consequence stated in §3.
- **Leaf O7 / E27:** **OPEN** (no shared `(P-sound)` self-check is proved; this note only rules out the fixed-finite-order general route).
- **No milestone completion, no general lower bound, no Lean.**

## 5. Evidence / checks

- Primary proof objects: [x10-o7-blind-506.md](x10-o7-blind-506.md) and its independent audit [x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) (21242 exact audit checks; original verifier 5060 checks, both reported in the audit).
- This note adds no new computation and no new verifier; it makes the route-level consequence explicit for the packet question.
- Consistency: `python3 docs/research/verify_506_m2_gap_map.py` and `python3 scripts/check-research-docs.py` pass (recorded in the packet ledger).

## Ledger

- **Question:** For the shared `(P-sound)` self-check at exactly `epsilon=1/20` (O7/E27), does there exist any fixed-order tag / fixed finite-order marginal check (fixed finite order, fixed check family independent of the hidden truth except through the read/sample interface allowed by `O(nL)`) that can serve as the shared self-check, or is the fixed-order shared-self-check route refuted as a general route?
- **Result:** Refuted as a general route for fixed finite order. For every fixed `R>=1` and every `L >= max(128,8R)`, audited Theorem FO-R gives an in-class same-length pair `S,g in C_506(L)` with identical order-`<=R` profiles but different read laws; audited Span-R/Marginal-q imply every fixed-order-`R` check in the §1 class is blind on that pair and therefore cannot supply the shared `(P-sound)` clause uniformly. The route is not refuted for order-growing-with-`L` / non-fixed-order checks.
- **Epistemic class:** proved by citation to audited results (imported audited FO-R/Span-R/Marginal-q; audit PASS R-O7BL-1--R-O7BL-3) plus an explicit logical consequence; no new theorem, no computation.
- **Assumptions:** scope lock of joint-input-linear-goal-506.md (exactly `epsilon=1/20`, `C_506`, unknown `h,B`, `n` iid uniform-start oriented reads of common length `L`, `O(nL)` worst-case); Definition P/V shared-self-check interface as in composition3/shared-verify-composition; fixed finite order `R` independent of `L,h,S,g`.
- **Evidence:** x10-o7-blind-506.md + x10-o7-blind-506-review.md (audited); gap-map O7/E27 context; this note's §1-§3 argument.
- **Failed approaches / not attempted here:** no attempt to rule out order-growing-with-`L` aggregated/full-spectrum checks (explicitly out of scope of FO-R/Span-R); no attempt to close O7; no new verifier.
- **Recommended next packet:** move O7 off the fixed-finite-order route permanently and attack the genuinely open boundary: either (a) an order-growing-with-`L` / width-`L` shared self-check candidate with a proved `B`-scaled separation lemma, or (b) per-branch `(P-sound)` proofs for the remaining X7'-X10' obligations (with O7 kept OPEN). Do not spend further packets on fixed finite-order marginal/self-check families.
- **Branch and commit:** `research/506-s50-o7foblind-20261223` (based on `origin/optimal-noisy`), commit recorded below.
