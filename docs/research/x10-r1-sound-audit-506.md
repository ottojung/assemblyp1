# Independent audit of x10-r1-sound-506.md (#506 milestone 2, exactly eps = 1/20)

Audited note: `docs/research/x10-r1-sound-506.md` (The author of this audit wrote none of the audited note.)
Companion verifier: `docs/research/verify_506_x10_r1_sound_audit.py` (exact integers/Fractions only).
Branch audited: `research/506-s50-r1sound-20261214` at `126f11e8`, based on `origin/optimal-noisy` at `721dd505`.
Audit branch: `research/506-s50-r1soundaudit-20261214`.

Scope lock honored: exactly `eps = 1/20` symmetric substitution; no other noise rate; no general lower bound; no milestone completion claimed. The audited note itself states it does **not** close leaf O3 proper and does **not** complete milestone 2; this audit preserves that framing and adds a verdict on each claimed result.

## Verdicts

| Item | Verdict | Summary |
|------|---------|---------|
| Theorem BST-GEN (general-`u` tail) | **FAIL as stated** | The Bernstein/variance/union/budget/gate machinery is sound, but the pivotal class-gap lower bound `gap_J >= (3/5)/b` is not validly established for every fixed `b >= 1`. The imported Lemma GAP's derivation contains an invalid step; using the note's own imported `P(a) <= 6` the valid crude bound supports `(3/5)/b` only for `b = 1, 2` and is non-positive for `b >= 10`. Hence success `>= 1 - 2^-u` at `n0` is unproven for general fixed `b`. |
| Theorem BRANCH-CHI | **PASS with repair** (conditional) | `(P-sound)` is unconditional at `C_0 = 2^203` for every truth `|S| <= B` (Theorem CHI) and is valid. `(P-complete)` and the `O(nL)` work bound are conditional on `H_SUM` **and** on BST-GEN; since BST-GEN is unproven for general `b`, `(P-complete)` is not achieved as stated. The tag schedule and call counting are consistent once it is clarified that `CHI_u` runs on the full `n` reads (the shared verifier's input), not on the capped `n_cap`. `h = L` is correctly stated as the slice `B = L`, explicitly disjoint from O3's open regime `{L < h < 6L/5}`. |
| Proposition B-L-CHI | **PASS** | The length-gate obstruction is correctly proved: `CHI_u` rejects every well-formed candidate of length `!= L`, deterministically. |

## 1. Method

I re-checked every arithmetic constant in the note with exact `Fraction` arithmetic
(`verify_506_x10_r1_sound_audit.py`, 27 checks, all pass) and independently re-derived
the Bernstein class-gap argument from the note's imported facts. I checked the imported
lemmas (`I-C3` mean formula, `I-VAR` variance bound, `I-CHI` Theorem CHI, `I-PEAK`,
`I-X5`, `I-P`) at their audited scope and searched the `x10-r1-*`, `composition3`,
and shared-verifier notes for contradicted merged statements (none found; see section 6).

## 2. Finding: BST-GEN has a proof gap in the class-gap bound (the hard item)

### 2.1 What the note needs

Section 2.3 bounds, for each competitor class `J != J*`,

```
Pr[X_J >= X_{J*}] <= 2 exp( -n gap_J^2 / (2(2000L + 2L gap_J/3)) )
```

and substitutes `gap_J >= 3/(5b)`, i.e. `gap_J^2 >= 9/(25 b^2)`, to get the exponent
coefficient `3/(33340 b^2 L)` and hence `899 (u + ln L)` at `n0 = C_s L (u + ln L)`,
`C_s = 10^7 b^2`. The union over `<= L` classes and the refinement then give
success `>= 1 - 2^-u` provided `gap_J >= (3/5)/b` (equivalently `gap_J >= (3/5)/b_max` since `b_max <= b`).

Everything else in Section 2 is correct:
- range `|D_r - E D_r| <= 2L`, `Var(D_r) <= 2000L` (`I-VAR`, triangle inequality);
- `sigma^2 = 2000L`, `M = 2L` in (S-BERN);
- union over `<= L` competitor classes and `<= L` refinement lags;
- `ln 2 < 7/10`, `ln L > 69/100` (`L > 5000`), `ln x <= x - 1`;
- the budget `n0 <= (4/3) C_s L (u + ln L) <= 2*10^15 b^2 N*(L,L,2^-u)` using `N* >= 10^-8 L(u+ln L)` (`I-X5`);
- `C_s = 10^7 b^2` depends only on `b` (no hidden `L`-dependence in the fixed-`b` constant).

### 2.2 The gap: Lemma GAP's derivation is invalid

The note imports Lemma GAP (bounded note `x10-r1-bounded-506.md` Section 2, "with `x` in place of `9`"):

```
gap_J = y0 d0^2 (pairsum_{J*}/b_* - pairsum_J/b_J) + d0^3/b_*.
pairsum_J/b_J <= 6   (average of P(a) over J)
gap_J >= d0^3/b_max - 6 y0 d0^2 / b_J >= d0^3/b_max - 6 y0 d0^2 / b_min
```

The step `gap_J >= d0^3/b_max - 6 y0 d0^2 / b_J` does **not** follow from
`pairsum_J/b_J <= 6`. That hypothesis gives `-y0 d0^2 pairsum_J/b_J >= -6 y0 d0^2`,
i.e.

```
gap_J >= d0^3/b_max - 6 y0 d0^2          (valid crude bound)
```

not `- 6 y0 d0^2 / b_J`. Obtaining `/ b_J` would require the separate (unproved)
sum bound `pairsum_J <= 6`; the total pair-mass over `A_x` is at most `12`, so a
single class can carry more than `6`.

### 2.3 Consequence: the claimed bound holds only for small b

From the note's own imported `P(a) <= 6`, the valid bound is

```
gap_J >= d0^3/b_max - 6 y0 d0^2 = (d0^3 - 6 y0 d0^2 b_max)/b_max,
   d0^3 = 2744/3375, 6 y0 d0^2 = 294/3375.
```

`gap_J >= (3/5)/b_max` iff `d0^3 - 6 y0 d0^2 b_max >= 3/5` iff `b_max <= 719/294`,
i.e. `b <= 2` (integer). Already at `b = 3` the valid bound gives
`gap_J >= 1862/3375 / 3 = 0.1839... < 3/15 = 0.2`, and at `b = 10` it is negative
(`-98/16875`). Exact check in `verify_506_x10_r1_sound_audit.py`.

Even the sharper R1 fact `P(a) <= 2` for competitor lags (the separation `x <= B0 < a0, c0` rules out the order-3 case, so `N_pair(s) <= 2` for `s != 0`) gives
`gap_J >= d0^3/b_max - 2 y0 d0^2`, which supports `(3/5)/b` only for `b <= 7` and
is non-positive at `b = 28`. Sharper analysis may extend the range but does **not**
establish the claimed bound for every fixed `b >= 1`.

Therefore Theorem BST-GEN's claimed conclusion — success `>= 1 - 2^-u` at
`n0 = ceil(10^7 b^2 L (u + ln L))`, gate `2*10^15 b^2`, for every fixed `b >= 1` —
is **not proved as stated**. It is validly supported (with the claimed constant)
only for `b <= 2`; with a smaller gap constant the Bernstein budget is feasible at
least through `b <= 9`, but no all-`b` argument is given. This is a real gap in the
core statistical argument, not a labeling or constant issue.

## 3. Finding: BRANCH-CHI

### 3.1 (P-sound): unconditional, valid at C_0 = 2^203

`out_q` returns a verified pair only when `CHI_u` accepts. Theorem CHI (`I-CHI`) states,
for every `B >= L`, every `S in C_506` with `|S| <= B`, every `u >= 3`, every
read-dependent wrong `g`, and `n >= 2^203 N*(B,L,2^-u)`,
`Pr[CHI_u accepts g] <= 2^-u`. The shared verifier `VERIFY_u` runs `CHI_u(g)` on the
full `n` reads (Definition V predicate on `(C, Y_1..Y_n, L)`), so at `n >= 2^203 N*`
soundness applies directly. No `H_SUM` is used. Hence `(P-sound)` holds unconditionally
with `C_0 = 2^203`, as the note says. (The note's pseudocode caps the *computation* of
`g` at `n_cap = min(n, ceil(C_s L(u+ln L)))`; `CHI_u` itself still sees all `n` reads.
This should be stated explicitly to avoid the impression that `CHI_u` is fed only
`n_cap` reads.)

For `L <= L1` the `CHI` step-0 gate rejects, so the clause is vacuous; for `L > L1`
it is Theorem CHI.

### 3.2 (P-complete): conditional on H_SUM and BST-GEN

The note already labels `(P-complete)` conditional on `H_SUM`. It additionally relies
on BST-GEN (Section 3.2 item 2, equation (S)). Since BST-GEN is unproven for general
`b` (section 2), `(P-complete)` is **not achieved as stated**; it is conditional on
`H_SUM` and on a valid BST-GEN. The peak step (`I-PEAK`) and the `CHI` completeness
argument are otherwise consistent, and the failure total `(1/16 + 1/16 + 5/8) = 3/4 <= 1`
is correct.

**Repair needed:** state `(P-complete)` as conditional on `H_SUM` *and* BST-GEN (or
restore it once BST-GEN is validly extended to all `b`). Do not claim `(P-complete)`
for every fixed `b >= 1` on the current proof.

### 3.3 Tag schedule, calls, composition constants

The new shared-verifier tag `CHI` (check `CHI_u`) is added without reassigning existing
tag numbers; every call and exponent shift (`u`, `u+2`, `u+3`) is enumerated in Section
3.3 and matches the audited Theorem CHI failure allocation
`(1/4 + 1/8 + 1/4) = 5/8` completeness and `(1/8 + 1/4) = 3/8` soundness. Work is
`O(nL)` per call (`O(L)` at `n = 0`), `k'` calls total. Composition requires
`C >= 125 * 2^203` and `C >= 125 c_q`; the `SHORT` tag-10 branch (`C_0 = 2^4096`,
`c_q = 2^4140`) dominates, so `q_s` does not change the maxima. If `k` was at cap `16`,
raise to `17` (`s = 5` unchanged). This is bookkeeping, consistent with `composition3`
Theorem 3.1'' / Proposition X3'.

### 3.4 h = L vs R1 = {L < h < 6L/5}

The note is explicit and consistent: its `R1` (3C) word family is at the operating
slice `B = L`, `h = L` (§0, §0.0), **disjoint** from `R1reg = {L < h < 6L/5}` (O3
proper). `H_q = {S in C_506 : S in R1 (3C), |S| = L}` is therefore stated at `h = L`,
the `h` the theorem covers. The note does **not** close O3 proper ("Leaf O3 proper
(R1reg) is untouched"). No inconsistency; the note's results are on the `h = L`
boundary slice, not inside O3's open regime. This should remain clearly labeled so the
note is not read as closing leaf O3.

## 4. Finding: Proposition B-L-CHI — PASS

Step 0 of `CHI_u` rejects if the encoded length is not `L`. For a well-formed
candidate the encoded length is `|g|`; a rotation of a truth `S` has length `|S|`.
If `|S| != L`, every rotation is rejected at step 0, deterministically, for every read
outcome. `(P-complete)` requires a *verified* rotation certificate, which must pass
step 0, hence must have length `L`, contradiction. Steps 2–3 are written for
length-`L` candidates (`D_9(g)`, scan `t in Z_L` mod `L`), so for `h != L` they are not
the cyclic 9-mer spectrum/triple count of `g`. The witness `S_L = A^{L-1} C` (`h = L+1`)
is rejected. No `B > L` completeness is claimed; the obstruction is exact and the
remainder is correctly left open. PASS.

## 5. Imported lemmas at audited scope

- `(I-C3)` mean formula / `P(a) <= 6` / `Delta = 98/135`: used at general anchor `x in [1,B0]`; the generalization from anchor `9` is structurally valid, but the class-gap *conclusion* imported from Lemma GAP is not validly established (section 2).
- `(I-VAR)` `Var(F_a) <= 500L`, `Var(D_r) <= 2000L`: correctly used.
- `(I-CHI)` Theorem CHI: soundness at `2^203` for every `|S| <= B`, completeness on `R1` at `h = L`; correctly used for `(P-sound)`.
- `(I-PEAK)`, `(I-X5)`, `(I-P)`: correctly used.
- `(S-BERN)` Bernstein: correctly applied.
- No `C_CCK`, Borell-TIS, or Gaussian maximum is used, as claimed.

## 6. Search for contradicted merged statements

None found. The note is consistent with:
- `x10-r1-bounded-506.md` (Theorem B-stat at `u = 3`, anchor `9`, `C_s = 10^7 b^2`): BST-GEN generalizes this but does not validly establish the all-`b` tail.
- `x10-r1-fast-506.md` / `x10-r1-fast-audit-506.md` (Theorem CHI): `(P-sound)` at `2^203`, completeness on `R1` at `h = L`; used correctly.
- `composition3-promise-506.md` (Definitions P/V, `N*`, X5, composition constants): used correctly.
- `m2-gap-map-506.md` leaf O3: the note states O3 stays OPEN and `R1reg` untouched; consistent. The note does not contradict the gap map's recorded status.

The note's claim to prove `(P-sound)` for `q_s` would be the first proved branch
`(P-sound)` (composition3 §6 notes this was open for every branch); that is an
advancement claim of this note, not a contradiction, but it rests on `(P-complete)`
depending on the unproven BST-GEN.

## 7. Exact repairs

Applied to `x10-r1-sound-506.md` (small, signed):
- R-A1: add a remark in Section 2.3 / after Lemma GAP stating that the class-gap bound `gap_J >= (3/5)/b` is validly supported by the cited derivation only for small `b` (the `/b_J` step requires `pairsum_J <= 6`, unproved; with `P(a) <= 6` the valid crude bound gives `(3/5)/b` only for `b <= 2`, positivity to `b <= 9`). The all-`b` BST-GEN claim is therefore not established by the current proof.
- R-A2: in Section 3.1/3.2, clarify that `CHI_u` is invoked by the shared verifier on the full `n` reads (not `n_cap`), so `(P-sound)` at `C_0 = 2^203` applies at `n >= 2^203 N*`; label `(P-complete)` as conditional on `H_SUM` **and** BST-GEN.
- R-A3: keep the explicit statement that `H_q` is at `h = L` (the `B = L` slice), disjoint from O3's `{L < h < 6L/5}`, and that O3 proper is not closed (already present; retained).

Not applied (not a small edit): extending BST-GEN to all fixed `b >= 1` requires a new class-gap argument (e.g. sharper pair-sum analysis covering `b <= 27` at least, or a different estimator for large classes). This is left open.

## 8. Ledger

- Question: independent audit of x10-r1-sound-506.md (gap-map leaf O3 context; exactly `eps = 1/20`): BST-GEN general-`u` tail, BRANCH-CHI promise-certified branch, B-L-CHI length obstruction.
- Result: BST-GEN FAIL as stated (class-gap proof gap; valid only `b <= 2` with claimed constant, positivity to `b <= 9`). BRANCH-CHI `(P-sound)` PASS unconditional at `2^203`; `(P-complete)` conditional on `H_SUM` + BST-GEN, not achieved for all `b`. B-L-CHI PASS. Leaf O3 proper untouched; no milestone completion.
- Epistemic class: research audit. The audited note is a research note, not independently audited before this audit; this audit is exact-arithmetic-based but not a kernel/Lean check. BST-GEN's gap is a proof gap (the claim may still be true via sharper analysis).
- Assumptions: #506 scope lock; exactly `eps = 1/20`; imported lemmas at audited scope; `H_SUM` where stated; `N*`, Definitions P/V, word-RAM model as imported.
- Evidence: `verify_506_x10_r1_sound_audit.py` (exact Fraction checks); re-derivation of the class-gap bound; `git merge-tree origin/optimal-noisy research/506-s50-r1soundaudit-20261214` clean; `scripts/check-research-docs.py` passes.
- Failed approaches: none abandoned; the BST-GEN gap is a proof insufficiency identified during this audit, not a failed construction.
- Recommended next packet: (a) close the BST-GEN class-gap for all fixed `b` (sharper pair-sum analysis or new estimator) or restrict `b`; (b) once BST-GEN is valid, `(P-complete)` for `q_s` follows conditional only on `H_SUM`; (c) `H_SUM` itself (exact `O(nL)` bounded class sums) remains the fundamental open obstruction; (d) `B > L` completeness and `X9'` on `R1reg \ W_R1` remain open.
- Branch and commit: `research/506-s50-r1soundaudit-20261214`, based on `origin/optimal-noisy` at `721dd505` (already merged into `research/506-s50-r1sound-20261214` at `126f11e8`). Signed commits (Otto Jung, GPG `-S`), co-authored-by the managed agent identity. Push to origin (verified with `git ls-remote`); no merge into `main`; no GitHub post.

## Repair record (2026-12-14, packet r1gapfix; earlier verdicts kept above)

- **Earlier verdict (unchanged):** BST-GEN **FAIL as stated** on the proof
  examined (§2.2): the merged Lemma GAP `/b_J` step needs the unproved
  `pairsum_J <= 6`.
- **Follow-up:** the *statement* is true. Lemma GAP-R of
  [x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) proves
  `gap_J >= (3/5)/b_max` for every `b` and every `x` (crude for
  `b_max <= 2`, an overlap bound `pairsum_J <= 10` for `b_max = 3`, a
  pair-mass bound for `b_max >= 4`), checked exactly in
  `verify_506_x10_r1_gap_fix.py`.
- **Consequence:** the audit's FAIL verdict applies to the proof, not to the
  conclusion; BST-GEN's gap input is restored, and `(P-complete)` of
  BRANCH-CHI is again conditional only on `H_SUM`.
- **Branch/commit:** `research/506-s50-r1gapfix-20261214`.
