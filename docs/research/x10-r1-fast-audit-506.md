# Independent audit of the fast bounded-class `R1` note before merge into `optimal-noisy` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r1fastaudit-20261213`, based on
`origin/research/506-s50-r1fast-20261213` at `5936b25d` (unaudited),
with `origin/optimal-noisy` merged in first. The audited packet is
[x10-r1-fast-506.md](x10-r1-fast-506.md) with verifier
[verify_506_x10_r1_fast.py](verify_506_x10_r1_fast.py).
**This audit wrote none of it.**

Headline: the three-way settlement survives independent checking. No
load-bearing statement is refuted:

- **Theorem LOC** (method-free low-read first-stage obstruction via
  Lemma KLREF + Fano): the KL bound, the representation counts, the
  mutual-information step and the Fano arithmetic all recompute
  exactly. The statement is exactly the `STAGE1-BLOCK(n1)` class as
  proved (repair R-F3 adds the data-processing sentence).
- **Theorem CHI** (candidate-conditioned `(P-sound)` certificate
  `CHI_u`): soundness for read-dependent wrong candidates, other
  lengths, rotations and mirrors holds at `C0 = 2^203` (integer `u`),
  `2^206` for general `delta`, uniformly in `B >= L`; completeness
  holds on **every** `R1` truth at `h = L` (any small gap), not only
  on `W_R1`. No rigidity is needed. Runtime is worst-case `O(nL)`
  including undersampled inputs.
- **Conditional assembly ASM-COND**: correctly marked conditional on
  the open computation (Goal (1)); at the slice `B = L`, `u = 3`,
  `C_s' = 4*10^7 b^2`, failure budget `20/256 <= 1/8`. Repairs R-F1,
  R-F2, R-F4 clarify the `min(n, n0')` cap, the moment-bound carry-over
  in Lemma BSTAT-X, and the `(I-PEAK)` scope.

Five repairs are recorded and applied as signed commits (Section 9);
none changes a headline constant or bound. **Leaf O3 stays OPEN**
(Section 8): the computation of the bounded class sums in `O(nL)`
outside kinds (i)–(iv) and outside the refuted first-stage shapes,
the general-`u` tail of bounded `GROW`, all `B > L` completeness for
bounded branches, `R0`/`N_rem`, and `X9'` on `R1reg \ W_R1` remain
open. Milestone 2 is not achieved. Exactly `eps = 1/20`; no other
noise rate is considered.

Companion finite verifier (this audit's own, independent):
[verify_506_x10_r1_fast_audit.py](verify_506_x10_r1_fast_audit.py)
(standard library and `fractions.Fraction` only; exact
integer/Fraction arithmetic; no floating point in any decision; no
randomness; 32 checks; exhaustive parts are labelled finite evidence
for the listed instances only).

Labels used below: **proved here** (in this audit), **imported
audited** (from a named merged note with an independent audit),
**standard** (named external theorem), **checked** (exact finite
computation in the companion verifier), **open**.

## 0. Verdict summary

| # | Packet item | Verdict |
|---|---|---|
| 1 | `CHI_u` soundness: read-dependent wrong candidates, other lengths, rotations, mirrors; constant `2^203`; uniformity in `B >= L`, `0 < delta <= 1/8`; `O(nL)` incl. undersampled | PASS (wording repair R-F5) |
| 2 | `CHI_u` completeness on every `R1` truth at `h = L` (not only `W_R1`) | PASS |
| 3 | Lemma SPEC-FORCE + Lemma TRIPLE-MEAN (no rigidity needed) | PASS |
| 4 | Lemma KLREF: exact KL bound `2^21/L` | PASS |
| 5 | Fano step + Theorem LOC scope (no broader than proved) | PASS with repair R-F3 |
| 6 | Conditional assembly ASM-COND + Lemma BSTAT-X; conditions clearly marked | PASS with repairs R-F1, R-F2, R-F4 |
| 7 | Epistemic labels | PASS with repair R-F5 (status line) |
| 8 | Gap-map leaves | PASS (O3 stays OPEN; map updated, Section 8) |

## 1. `CHI_u` soundness (item 1: PASS, hardest check)

`CHI_u` (source §0.2): family gate from the candidate's own gaps +
`Psi_long_{u+2}` + exact 9-mer spectrum agreement (front end at
exponent `u+3`) + absolute anchored-triple test at threshold
`T(L) = L/216000 + 701/1800`. I checked every wrong-candidate route:

- **Other lengths.** The encoded-length header rejects `|g| != L` in
  `O(1)` before any scan; `Psi_long` also has its own header. No
  wrong-length candidate passes.
- **Rotations of `S`.** These are the correct class, not wrong
  candidates; Theorem CHI correctly excludes them from soundness and
  includes them in completeness.
- **Mirrors.** A mirror `g` (gaps `(x,c,a)` vs truth `(x,a,c)`) is a
  rotation iff `a = c` (equal outer gaps), in which case it is in the
  correct class. Otherwise `N_3(g) = 0` (checked exhaustively at
  `L = 10000`, verifier [K7] of this audit), so the triple mean is on
  the wrong side of `T(L)`.
- **Read-dependent wrong candidates, `h > L`.** Acceptance implies
  `Psi_long_{u+2}` accepts the length-`L` candidate `g`. Imported
  strong soundness (guard-long Theorem SG-LONG + Corollary SG-ALL,
  audited PASS with repairs R-1–R-3) bounds
  `Pr[∃ length-L g : Psi_long accepts] <= 2^{-(u+2)}` at
  `n >= 2^200 N*(B,L,2^{-(u+2)})`, uniformly over `g`, hence for
  read-dependent `g`. With (I-STAB) shift `2` (factor `5`),
  `5 * 2^200 <= 2^203` (this audit [K10]) gives the claim at
  `n >= 2^203 N*(B,L,2^-u)`. The spectrum/triple steps are irrelevant
  here, as they should be.
- **Read-dependent wrong candidates, `h = L`.** On the front-end
  exact event `E_spec` (`Dhat_9 = D_9(S)`, fails `<= 2^{-(u+3)}` at
  the scale, recomputed in [K10]: `28000 * 10^8 <= 2^203`), acceptance
  gives `D_9(g) = D_9(S)`; Lemma SPEC-FORCE (Section 3 below) forces
  `S` `A`-else with exactly three `C`'s (if `S` is not of this form
  the joint event is empty). Lemma TRIPLE-MEAN then gives, for every
  gate pair `(x,a)`, `E_S[F] <= T(L) - 3/10` for wrong candidates, so
  acceptance implies a `>= 3/10` deviation at the read-dependent pair
  `(x_g, a_g)`. The union bound over `<= 2000 L` pairs with per-pair
  Bernstein `2 exp(-n/(44500L))` (variance `<= 500L` by (I-VAR),
  `|F - EF| <= L`; exponent `9/100020 >= 1/44500`, [K10]) gives
  `<= 2^{-(u+2)}` at `n >= 2^203 N*`, because
  `n/(44500L) >= K(u + ln L)` with `K = 2^203/(44500 * 10^8) >= 2`
  and `2(u + ln L) >= (u+3) ln 2 + ln 2000 + ln L` from
  `ln 2 < 7/10`, `ln 2000 < 8`, `ln L > ln 5000 > 8`, `u >= 3`
  (margin `1.3u + ln L - 10.1 >= 1.8 > 0` at `u = 3`; [K10], [K12]).
  Total `<= 2^{-(u+3)} + 2^{-(u+2)} = (3/8) 2^-u <= 2^-u`. The union
  bound is exactly what makes read-dependence harmless here.
- **Uniformity in `B >= L`.** `h > L`: the `Psi_long` scale already
  carries `N*(B,L,·)`. `h = L`: `N*(B,L,·) >= N*(L,L,·)` by
  monotonicity in `B` (I-X5), so the `2^203 N*(B,L,2^-u)` scale
  dominates the `L`-scale computations. Correct.
- **General `0 < delta <= 1/8`.** Running `CHI_{ti}`,
  `ti = ceil(max(3,t))`, gives `2^{-ti} <= delta`; the exponent shift
  `ti - t <= 1` costs a factor `<= 5` by (I-STAB), and
  `2^203 * 5 <= 2^206` ([K10]). Correct.
- **Runtime, including undersampled inputs.** Header `O(1)`; family
  gate `O(L)` scan of `g` (for `n >= 1`, `O(L) <= O(nL)`; at `n = 0`
  the gate rejects after `O(L)`); `Psi_long_{u+2}` worst-case `O(nL)`
  (imported, audited, including its below-gate `O(1) + O(L)` path);
  order-9 front end `O(nL)` (Theorem A1); triple scan `O(nL)`. Total
  worst-case `O(nL)` with an absolute constant on every input. The
  candidate-length convention (header trusted, then scan) matches the
  imported `Psi_long` runtime accounting. PASS.

One wording point (repair R-F5): the gate primitivity parenthetical
said "`a_g > 2000 >= x_g` with equality only if …"; in fact
`a_g > x_g` always. Clarified; the orbit argument (nontrivial
stabilizer of a 3-set forces equal gaps) is correct: a rotation
preserving a 3-element subset of `Z_L` has order `3` acting
transitively, or a fixed point (impossible for a nontrivial
rotation), forcing the `L/3`-coset, i.e. equal gaps.

## 2. `CHI_u` completeness on all `R1` truths at `h = L` (item 2: PASS)

Let `h = L`, `S in R1` with any small gap `x in [1,B0]` (not only
`9`), `g` a rotation of `S`. The gate passes deterministically
(gaps `(x,a0,c0)`, `a0,c0 > B0`). Three failure events, all recomputed
in [K10]–[K11] of this audit:

- `Psi_long_{u+2}`: completeness (guard-long Theorem COMP, `h = L`)
  fails `<= 2^{-(u+2)}` at `n >= 2^29 L(u+2+lnL)`; at
  `n >= 2^203 N*(L,L,2^-u)` this scale holds because
  `(u+2+lnL) <= (5/3)(u+lnL)` (as `u + lnL >= 3`) and
  `2^29 * 10^8 * 5 <= 3 * 2^57`.
- Front end: fails `<= 2^{-(u+3)}` at the same scale (Section 1).
  On `E_spec`, `Dhat_9 = D_9(S) = D_9(g)`.
- Triple: `a_g = a0` is truth-determined; Lemma TRIPLE-MEAN gives
  `E_S[F] >= T(L) + 23/54`, so failure implies deviation `> 3/10`,
  probability `<= 2 exp(-n/(44500L)) <= 2^{-(u+2)}` at the scale.

Total `(1/4 + 1/8 + 1/4) 2^-u = (5/8) 2^-u <= 2^-u`. Crucially, the
proof uses only the gate, the rotation relation, and the imported
mean-formula package — **no rigidity and no `W_R1` membership**.
`W_R1` is the `h > L` regime slice of leaf O3 proper; this
completeness clause is the `h = L` word-family `R1`, exactly as
stated. The claim "complete on every `R1` truth at `h = L`" is proved
as stated. PASS.

## 3. SPEC-FORCE and TRIPLE-MEAN (item 3: PASS)

- **SPEC-FORCE.** Windows of `g` use only `{A,C}`, hence so do the
  windows of `S` (spectrum equality), hence `S` uses only `{A,C}`
  (every position lies in a 9-window, `L >= 9`). Cyclically each
  position lies in exactly nine 9-windows, so `9|C_S| = 27`. Correct
  and tight; this audit [K6] exhaustively confirms `D_9(S) = D_9(g)`
  forces `|C_S| = 3` over all `A`-else words with `<= 4` `C`'s at
  `L = 9..12`.
- **TRIPLE-MEAN.** Distinct offsets: `a_g > B0 >= x_g` gives
  `a_g != x_g` (not needed for distinctness but harmless), and
  `x_g + a_g = L - c_g < L` with `c_g > B0 > 0` gives
  `x_g + a_g != 0`, `!= x_g`. Imported Lemma 4.1 (cand3rest §4.1,
  audited: any length-`L` three-`C` truth, distinct-offset candidate)
  gives the mean; Corollary 4.2 (`P <= 6`, primitive `A`-else `S` —
  primitivity from `C_506`, `A`-else from SPEC-FORCE) and Lemma 4.3
  (`N_3 = 1` iff rotation) are applied at their audited scopes
  (repairs R1/R4 of the cand3rest audit included). The threshold
  identity `9y0^2d0 + 6y0d0^2 + 3/10 = 701/1800` and margin
  `d0^3 - 6y0d0^2 - 3/10 = 23/54 > 3/10` recompute exactly ([K10]).
  This audit [K4]–[K5] exhaustively verifies the mean formula,
  `P <= 6`, `N_3 <= 1` iff rotation, and the two-sided separation at
  `L = 6..18`. Bernstein constants as in Section 1. PASS — and the
  absolute triple test indeed replaces `Psi^sharp`'s rigidity inside
  the spectrum class, so non-rigid mirrors are handled.
- The source verifier's [C1] census (anchor-9 instances at
  `L = 27, 30`) is consistent with, but weaker than, this audit's
  [K6]; both are finite evidence for the listed instances only. The
  all-parameter statement is the counting proof above.

## 4. Lemma KLREF (item 4: PASS)

Recomputed independently:

- `Z` values `-56/57, 56, 0` with `P0` probabilities
  `19/20, 1/60, 2/60`; `E_0 Z = 0`, `v = 45472/855` ([K1]).
- Density expansion `B_S = 1 + (3/L)ΣZ_t + (1/L)(F_9+F_a+F_{9+a})
  + (1/L)G_a`: correct (rotations identify the three linear terms,
  the three pair sums, and the one triple sum).
- `E_0[F_d^2] <= 2Lv^2`: nonzero terms need `{s,s+d} = {t,t+d}`
  (`s = t`, plus `s = t+d` only when `2d = 0`), each contributing
  `v^2`. Correct, including the `2d = 0` doubling case.
- `E_0[G_a^2] <= 3Lv^3`: nonzero terms need equal triples
  (every index exponent even; triple elements distinct since
  `2000 < a < L-2009`), and the basepoint `s` must lie in the triple
  (3 choices). Correct.
- Minkowski via `(x+y+z)^2 <= 3(x^2+y^2+z^2)` gives
  `Var_0(B_S) <= (27v + 54v^2 + 9v^3)/L <= 2^21/L` ([K1]: the exact
  Fraction is below `2^21`, with `9v^3` the dominant term).
- `KL(q_S||P0) = E_0[B log B] <= E_0[B(B-1)] = Var_0(B_S)` via
  `log t <= t-1`, `B_S > 0`, `E_0 B_S = 1`. Correct.
- This audit [K2] enumerates all reads at `L = 4,5` and confirms
  `E_0 B_S = 1`, `Var_0(B_S) <= (27v+54v^2+9v^3)/L` exactly; [K3]
  confirms the two moment bounds at `L = 6,7` by exhaustive
  `Z`-assignments. Uniformity over all anchor-9 `R1` truths holds
  (only distinctness of `{0,9,9+a}` is used). PASS.

## 5. Fano step and Theorem LOC scope (item 5: PASS with repair R-F3)

- Mutual information: `(1/R)Σ_J KL(q_J^{⊗n1}||P0^{⊗n1})
  = I(A;Y^{n1}) + KL(q̄||P0^{⊗n1}) >= I(A;Y^{n1})`, tensorization
  gives the factor `n1`, Lemma KLREF gives `<= n1·2^21/L`. Correct.
- Fano (S-FANO, stated with the `ln 2` explicit): with
  `n1 <= 2^{-27} L ln L`, `I <= (ln L)/64`; representative count
  `R >= (L-4010)/b >= √L` at `L >= 40000b^2` (this audit [K9]:
  `(L-4010)^2 >= b^2 L`, using `39800b^2 >= 4010`), so
  `ln R >= (ln L)/2` and average success
  `<= 1/32 + 2 ln2/lnL <= 1/32 + 7/15 = 239/480 < 7/8`
  (`ln2 < 7/10`, `lnL >= 3`; [K9], [K12]). Hence some `S_J` defeats
  the estimator at every total `n >= n1`. Correct.
- Scope: the theorem quantifies exactly over `STAGE1-BLOCK(n1)`
  (output lag in the first-stage block `Ĵ` with probability one;
  stage 2 otherwise unrestricted). Success requires `Ĵ = J` since
  blocks are disjoint. The statement is **no broader than proved**:
  `n1` is a predetermined read count (the class definition says
  "computed from the first `n1` reads"); arbitrary adaptive
  *computation* on those reads and arbitrary coins are covered.
  Repair R-F3 adds the explicit data-processing sentence
  `I(A;Ĵ) <= I(A;Y^{n1},coins)` and the predetermined-`n1` clause.
  A data-dependent stopping-time variant is not claimed. No general
  word-RAM lower bound is claimed, and the comparison with scoped
  `SS-FFT` (neither subsumes the other) is honest. PASS with R-F3.

## 6. Conditional assembly and Lemma BSTAT-X (item 6: PASS with repairs R-F1, R-F2, R-F4)

- **BSTAT-X adaptation.** I re-checked each `x`-dependent step
  against the audited Theorem B-stat proof (bounded note §§2–3.4,
  audit PASS with repairs R-B1–R-B8):
  (i) GAP: the common term `y0d0^2 N_pair(x)` cancels between
  normalised classes exactly as in the audited argmax repair R-T1;
  `P(a) <= 6` via Corollary 4.2 at `{0,x,x+a}`; crude bound
  `(3/5)/b_max` unchanged.
  (ii) VB: non-progression triples `{t,t+x,t+x+a}` are unique unless
  `a = x` (second forward-`x` step) or `c = L-x-a = x`, i.e.
  `a = L-2x`; the spike `a0` avoids both (`a0 > B0 >= x`;
  `a0 = L-2x` would give `c0 = x <= B0 < c0`). Correct.
  (iii) Refinement signal `Δ >= d0^3 - 6y0d0^2 = 98/135` at
  `{0,x,x+a0}`, fourth-moment union bound as in the source.
  (iv) Gaussian/Borell–TIS/CCK steps are anchor-independent.
  Constants at `C_s' = 4·10^7 b^2`: `τ_- >= 42√(lnL)` only improves
  ([K11]); Borell–TIS tail `<= 1/64` unchanged; CCK error `<= 3/128`
  under (LB2)–(LB4) with `(LB2)` giving
  `L >= 33048·C_s'·C_CCK = 132192·10^7 b^2 C_CCK` ([K11]), the other
  two `L0` terms unchanged; refinement `<= 1/256` at `b = 1` worst
  case (exact cross-multiplied check, [K11]); argmax
  `<= 1/64 + 3/128 = 5/128`; total `<= 11/256`. Gate
  `n0' <= (16/3)·10^15 b^2 N* <= 8·10^15 b^2 N*`. All confirmed.
  Repair R-F2 makes explicit that the standardised moment bounds
  (`<= 20000`, `<= 531441`, `531444`) carry over verbatim (only
  distinct offsets, `|C_S| = 3`, coefficients `1/b_J` are used) —
  this was implicit in the adaptation record.
- **Assembly.** Peak event `<= 1/256` at `n0'`:
  `(6/235)·3C_s' >= 20 > ln 1024000` ([K11], `(5/2)^20 > 1024000`).
  On the peak event `x̂ = x`; BSTAT-X gives argmax `<= 5/128`,
  refinement `<= 1/256`; `CHI_5` completeness at the fixed rotation
  `g*` fails `<= 1/32` at `n >= 5·2^203 N*(L,L,1/8)` by (I-STAB).
  Total `1/256 + 5/128 + 1/256 + 1/32 = 20/256 = 5/64 <= 1/8` ([K11]).
  Wrong-acceptance `<= 2^-5 <= 1/8` by Theorem CHI soundness at
  `u = 5`, with `c_q^wrap = max{8·10^15 b^2, 5·2^203}` also implying
  `n >= n0'` ([K11]). Repairs: R-F1 caps peak/GROW scans at
  `min(n, n0')` so the estimator is defined for all `n >= 1` with
  `O(nL)` work (the slice claim is at `n >= n0'`); R-F4 notes the
  computed-peak-equals-`Pk(S)` bound is the (I-LAG) union for any
  three-`C` truth (the remainder note states it in its collapse
  context; the per-lag margins `d0^2 > 2/5` on `Pk` and `0` off `Pk`
  give the same bound for `R1` truths).
- **Marking.** Theorem ASM-COND is explicitly conditional ("Assume
  an exact `O(nL)` computation … (Goal (1); open)"), slice-only
  (`B = L`, `u = 3`), with `B > L` completeness and the general-`u`
  tail listed open. The conditions are clearly marked. PASS with
  R-F1, R-F2, R-F4.

## 7. Epistemic labels (item 7: PASS with repair R-F5)

The label scheme (*proved here / imported audited / standard /
verified finite / context / open / heuristic*) is used consistently:
Theorem LOC and Lemma KLREF *proved here*; Theorem CHI *proved here
modulo §1 imports* (each import row matches the audited scope I
verified in Sections 1–3); Lemma BSTAT-X as an *adaptation* with
points listed; Theorem ASM-COND explicitly *conditional*; §4's two
failed routes labelled *heuristic* with no theorem claimed. The
status line is updated by R-F5 to record this audit. No milestone
completion is claimed anywhere. PASS.

## 8. Gap-map effect (item 8: PASS; O3 stays OPEN)

No leaf changes status. Leaf O3 (`X9'` on `R1reg = {L < h < 6L/5}`,
E16) remains open: the audited note proves statements about the
`h = L` word family `R1` (disjoint from `R1reg`), specifically

- a method-free obstruction for low-read first stages
  (`STAGE1-BLOCK`, `n1 <= 2^-27 L ln L`) — a new excluded shape
  inside O3's remaining set, not a closure;
- a `(P-sound)` certificate `CHI_u` for bounded-branch candidates
  (sound for all truths and read-dependent candidates; complete on
  all `R1` at `h = L`) — supplies the soundness half the bounded
  branch lacked, at `h = L` candidates only;
- a conditional anchor-removal assembly at the slice `B = L, u = 3`
  assuming the open computation.

The map's O3 entry is updated with a dated progress paragraph
citing the note and this audit, preserving history. O3 stays OPEN.

## 9. Repairs (exact)

Applied to the audited note as a signed commit on this audit branch:

- **R-F1 (undersampled cap, §3.4).** ASM-COND peak/GROW scans use the
  first `min(n, n0')` reads; estimator defined for all `n >= 1`,
  work `O(nL)`; slice claim at `n >= n0'`.
- **R-F2 (moment carry-over, Lemma BSTAT-X (iv)).** Added: the
  standardised third/fourth moment bounds `<= 20000` / `<= 531441`
  and the `531444` fourth-moment bound carry over verbatim (only
  distinct offsets, `|C_S| = 3`, coefficients `1/b_J` used).
- **R-F3 (LOC data processing, §2).** Added explicit
  `I(A;Ĵ) <= I(A;Y^{n1},coins)` sentence and the
  predetermined-`n1` clause (no stopping-time claim).
- **R-F4 ((I-PEAK) scope, §3.4).** Added: computed-peak-equals-`Pk(S)`
  is the (I-LAG) union for any three-`C` truth (remainder states it
  in its collapse context).
- **R-F5 (wording/status, §0.2 + header).** Gate primitivity
  parenthetical clarified (`a_g > x_g` always); status line updated
  to record this audit (PASS with repairs R-F1–R-F5).

None of these changes a theorem statement's constants or bounds.
Both verifiers pass after the repairs (source: 37 checks; this
audit: 32 checks).

## 10. Failed approaches in this audit

- A first scratch verifier enumerating the mean formula over all
  letter assignments at `L = 6..15` was killed (runtime/memory).
  Replaced by enumeration over `C`/non-`C` patterns only, which is
  exact because `Pr[C | truth letter]` depends only on whether the
  truth letter is `C` (symmetric channel); this is verifier [K4].
  No claim was weakened.
- Attempted break of `CHI_u` via read-dependent candidates exploiting
  the spectrum step: fails because the `h = L` union bound already
  ranges over all gate pairs, and the `h > L` case is covered
  uniformly by `Psi_long`. Attempted break via a candidate whose
  `x_g` differs from the truth's small gap but with matching
  spectrum: SPEC-FORCE forces `S` into the same spectrum class, and
  the triple mean at the wrong anchor is still `<= T(L) - 3/10`
  (Lemma 4.3 needs only that `g` is not a rotation). No break found;
  [K5] exhausts this at `L <= 18`.

## 11. Ledger

- **Question.** Independent audit of the unmerged `r1fast` packet
  (Theorem LOC, Theorem CHI, conditional ASM-COND) against the
  gap map (O3), the bounded/argmax notes and audits, and every
  imported note (`Psi_long`, `Psi^sharp` context, peak localization,
  order-9 front end, Lemma 4.1 package), with `CHI_u` first.
- **Result.** PASS with repairs R-F1–R-F5 (Section 9). CHI soundness
  (all truths, read-dependent candidates, `2^203`/`2^206`, uniform
  in `B`, `O(nL)` incl. undersampled) and completeness on all `R1`
  at `h = L` confirmed; Lemma KLREF recomputed exactly; Fano/LOC
  scope exact with R-F3; ASM-COND correctly conditional at the
  slice. O3 stays OPEN; milestone 2 not achieved.
- **Epistemic class.** Independent audit (proof checking against
  named audited imports + exact finite verifier, 32 checks);
  repairs are wording/scope clarifications, no new theorem.
- **Assumptions.** #506 scope lock, exactly `eps = 1/20`; imported
  audited statements at their scopes (`Psi_long` SG-ALL/COMP,
  Theorem A1 front end, Lemma 4.1/Cor. 4.2/Lemma 4.3, (I-VAR),
  (I-LAG), Theorem B-stat, `N*` bounds); (S-FANO), (S-BERN),
  (S-BT), (S-CCK) as named standard theorems at their stated scopes.
- **Evidence.** This note; [verify_506_x10_r1_fast_audit.py](verify_506_x10_r1_fast_audit.py)
  (32 exact checks, all passing); source verifier re-run (37 checks);
  `scripts/check-research-docs.py` passes; `git merge-tree` against
  `origin/optimal-noisy` clean (recorded at commit time).
- **Failed approaches.** Section 10.
- **Recommended next packet.** (a) A first stage with
  `2^-27 L ln L < n1 <= n0` by a non-FFT method, or a single-pass
  `O(nL)` class-sum computation outside kinds (i)–(iv) — ASM-COND
  then promotes it to a slice decoder and the next obligation is
  the general-`u` tail; or (b) sharpen Lemma KLREF (exact orthogonal
  `Var_0(B_S)`) to enlarge `2^-27`; or (c) `B > L` completeness for
  bounded branches (CHI soundness half ready).
- **Branch and commit.** `research/506-s50-r1fastaudit-20261213`,
  based on `origin/research/506-s50-r1fast-20261213` at `5936b25d`
  with `origin/optimal-noisy` merged in; commits signed (Otto Jung,
  GPG `-S`, co-authored-by the managed agent identity); pushed to
  origin (verified with `git ls-remote`); no merge into `main`; no
  GitHub post.
