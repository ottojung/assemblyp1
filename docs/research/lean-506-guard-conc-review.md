# Independent review of `Noisy5BLGuardConc`: the accept-side concentration of `Psi_U'` in Lean (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **independent review, not the author's note.** Reviewed branch
`research/506-s50-leanconc-20261214` at `e904e4f1`, rebased by merge in this
review onto `origin/optimal-noisy` at `780d3273` (packet base `b5106010`).
Review branch `research/506-s50-leanconcchk-20261214`. The reviewed module
`AssemblyP1/Noisy5BLGuardConc.lean` (1526 lines, 37 declarations) and its note
[lean-506-guard-conc-506.md](lean-506-guard-conc-506.md) were written by
another worker; I wrote none of them. Verdict: **PASS with repairs R-1..R-3**
(textual, applied here), **no FAIL**. Exactly `epsilon = 1/20`; no other noise
rate is considered. No milestone completion is claimed.

Controlling plan and scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2/3: exactly `eps = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite verifier:
[verify_506_guard_conc_review.py](verify_506_guard_conc_review.py) (standard
library and `fractions.Fraction` only; exact arithmetic; no randomness; no
floating point in any decision). Recorded output in Section 6.

## 0. Verdict table

| Item | Verdict |
|---|---|
| Build of the new module with `lake --wfail` | **PASS** |
| Build of the root `AssemblyP1` with `lake --wfail` | **PASS** |
| `#print axioms` on all 37 new endpoints | **PASS** (standard axioms only) |
| `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`extern` | **PASS** (none) |
| Statement fidelity of `(V)` completeness (`Vconj_tail`) | **PASS** |
| Statement fidelity of `(UM)` (`UMconj_tail`) | **PASS** |
| Statement fidelity of `(BND)` (`BNDconj_tail`) | **PASS** |
| Statement fidelity of the accept assembly (`otherConj_accept_large`) | **PASS** |
| `PsiUc_accept_large` really feeds `PsiUc_accept_strong` | **PASS** |
| `hlag` genuinely needed and non-vacuous | **PASS** |
| `hQ` genuinely needed and non-vacuous | **PASS** (with the interface caveat of Section 4) |
| `Sconj` "genuinely needed" at `L >= 18` | **PASS with repair R-1** (vacuous there by design; doc wording fixed) |
| Docs honest about what is proved | **PASS with repairs R-1..R-3** (applied) |
| Claim that `(I-VTEST)` soundness is not established | **PASS** |
| Merged results recorded as proved that depend on it | none currently unconditional; exact list and statuses in Section 5 |

No item is FAIL. R-1..R-3 are wording repairs to the author's note (and one
line of the predecessor note), applied in commit `36dc892a`; they do not
change any Lean statement or proof.

## 1. Build and axiom evidence

Environment: this review's own worktree, Lean `v4.34.0` (the pinned
toolchain), `LEAN_NUM_THREADS=2`, one build at a time. `.lake/packages` and
`.lake/build` were copied with `cp -a` from the already-built checkout
`/home/lubko/ap1-506/check` (originals not modified), so Mathlib was not built
from source.

```
$ LEAN_NUM_THREADS=2 lake build AssemblyP1.Noisy5BLGuardConc --wfail
Build completed successfully (9158 jobs).

$ LEAN_NUM_THREADS=2 lake build AssemblyP1 --wfail
Build completed successfully (10042 jobs).
```

The `--wfail` flag was accepted by Lake and the builds succeeded, so the
module and the root are warning-free.

`AssemblyP1.lean` lines 1777-1813 print exactly the 37 declarations of the new
module (I compared the two name lists mechanically: `37` declared, `37`
printed, same set). Every line reports either `does not depend on any axioms`
or `depends on axioms: [propext, Classical.choice, Quot.sound]`. The full root
build log contains no `sorryAx`, `Lean.ofReduceBool` or `Lean.trustCompiler`
for any of them.

`grep` over the module for `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `unsafe`, `opaque` finds only the docstring
sentence "No `sorry`, `admit` or `axiom` is used." No such construct occurs.

## 2. Statement fidelity against the source notes

The read law is the repository's, unchanged: `noisy5Law S L =
noisyLaw (1/20) S L` (`AssemblyP1/Noisy5AdjacentLower.lean:52`), built from
`readChannel (1/20)` (`AssemblyP1/NoisyReadModel.lean:24`) with
`baseChannel (1/20)` (`:11`, diagonal `19/20`, off-diagonal `1/60`) over the
contiguous circular uniform-start `window` (`AssemblyP1/SourceFaithfulIs.lean:91`).
`noisy5Law_eq_window` is kernel-checked (`AssemblyP1/Noisy5BLGuardRandom.lean:66`).
The probability is `eventProb p n` over `Fin n → DNARead L` with
`tupleLikelihood p n t = ∏ i, p (t i)`
(`AssemblyP1/FiniteReadRecovery.lean:87,93`): exactly `n` independent reads,
not a single read or a dependent tuple. This part is **PASS**.

- **`(V)` completeness, `Vconj_tail`.** Source: guard2 Section 3.1
  (`Varhat_a = (1/n) sum_i (X_{i,a} - Xbar_a)^2`, `V_a(g) = 19 c_a(g)/400 +
  59(L-c_a(g))/3600`, `tau(n,v) = 6L sqrt(0.05 L v/n)`), imported as
  `(I-VTEST)` and re-audited as `(I-VC)` completeness only in
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 8:
  failure `<= 2^-v` at `n >= 2^28 L(v + ln L)` for `|S| = L`, `g` a rotation.
  Lean: `S.len = L`, `g` with the truth's letter counts (a rotation is a
  special case), `n >= 2^28 L (u+2+lnL)`, conclusion
  `Pr[not (V at u+2)] <= 2^{-(u+2)}`. The exponent, the threshold and the
  statistic match (`tauV^2 = 1.8 L^3 (u+2)/n` is `36 * 0.05`). **PASS.**
- **`(UM)`, `UMconj_tail`.** Source: strong note Section 3
  `|Xbar_a/L - (lambda p_a(g) + 1/60)| <= tau_UM`,
  `tau_UM^2 = 256(u+3)/(nL)`, failure `2^{-(u+2)}` at `n >= 2^29 L(u+lnL)`.
  Lean statement is verbatim (same threshold, same failure). **PASS.**
- **`(BND)`, `BNDconj_tail`.** Source: `xi_{s,a,b}(Y) = M(a,Y_0) M(b,Y_{L-s})`,
  `|xibar - R_g(s;b,a)| <= tau_B`, `tau_B^2 = 64(u+4+ceil(log2(16L)))/n`,
  failure `2^{-(u+3)}` at `n >= 2^29 L(u+lnL)`. Lean: the same with the lag
  reindexed `s : Fin (L-1)` (source lag `s+1`), plus the cyclic lag identity
  `hlag`. At `h = L` and `g` a rotation, `hlag` is exactly the cyclic symmetry
  `R_S(L-s;a,b) = R_S(s;b,a)` (Section 4). **PASS.**
- **Accept assembly, `otherConj_accept_large`.** Source: repair note Section 4
  allocation `(V) 2^{-(u+2)} + (UM) 2^{-(u+2)} + (BND) 2^{-(u+3)} +
  (Q) 2^{-(u+3)} + (U') 2^{-(u+4)} = 2^-u`. Lean combines the three proved
  tails and an abstract `(Q)` accept bound `hQ : 1 - BQ <= Pr[Qconj]` by the
  four-way inequality, and `PsiUc_accept_large` adds the kernel-checked
  `(U')` accept tail `2^{-(u+2)}` through `PsiUc_accept_strong`. At the source
  `BQ = 2^{-(u+3)}` the total is exactly `2^-u` (verifier [D]). **PASS.**
- **`PsiUc_accept_large` -> `PsiUc_accept_strong`.** The latter needs
  `hL : 0 < L`, `hL2 : 2 <= L`, `hn`, `hu`, `hnth : 2^29 ... <= n`, `A` and
  `hOther : 1 - A <= Pr[OtherFull]`. The former supplies all of them
  (`hL0`, `hL2`, `h`, `hnth29`, `A = the four-way sum`), proving `hOther`
  from `otherConj_accept_large` via `eventProb_OtherFull_eq` (needs `hgate`,
  `hprim`) and `eventProb_congr` for `otherConj` at `L >= 18`. Its conclusion
  is exactly `1 - (A + 2^{-(u+2)}) <= Pr[PsiUc = true]`. **PASS.**

`hnth28` is redundant given `hnth29` for `u >= 3` (verifier [H]: the
difference is `2^28 (u + 2 lnL - 2) >= 0`). That is an observation, not an
error: the theorem states both source thresholds explicitly.

## 3. What the docstring and note claim

The module docstring says the `(S)` conjunct stays abstract and that the
soundness concentration for `h > L` is not proved because the standalone
`(I-VTEST)` soundness clause is not established under the contiguous-window
model. Both are true of the module: it proves only accept-side statements
(plus the general union bound and the second-moment ingredients). The note
claims no milestone completion, no lower bound, and no other noise rate.
**PASS.**

Repairs applied to the author's note (wording only):

- **R-1.** "except the `(Q)` accept bound and the `(S)` test, which remain as
  stated" (Section 0) and "leaves exactly `(S)` and the `(Q)` accept bound"
  (Section 4): for `L >= 18`, `(S)` is vacuous by the definition of
  `otherConj`, and `PsiUc_accept_large` has no hypothesis on `Sconj` (only a
  `DecidablePred` instance). The text now says this. The same one-line
  wording is fixed in the predecessor [lean-506-guard-psi-506.md](lean-506-guard-psi-506.md).
- **R-2.** Section 2 item 5 attributed the four-letter union to
  `eventProb_exists_le`; the actual union in `Vconj_tail` is inline, and
  `eventProb_exists_le` is a proved but unused general lemma. The text now
  says so.
- **R-3.** Section 3 attributed the `(UM)` centre to `avg_Xbar_div`; the Lean
  proof derives `m_a/L = lam5 p_a + 1/60` inline (`hmfrac`) and does not use
  `avg_Xbar_div` (they state the same identity). The text now says so.

## 4. The hypotheses: needed, non-vacuous, not trivially false

- **`hlag`** (`lagRead g (s+1) b a = lagGenome S (L-(s+1)) a b`). It is
  genuinely needed: `BNDconj` compares `xibar_{s,a,b}` to `lagRead g ...`,
  while the population mean proved by `expect_xi` is `lagGenome S ...`; without
  the identity the Bernstein tail is centred on the wrong value. It is
  non-vacuous: for `h = L` and `g` a rotation of `S` it holds for every pair
  (exhaustively checked for binary words `L = 2..7`, verifier [E]), and it is
  not automatic: `S = AACC`, `g = ACAC`, `L = 4` has equal letter counts but a
  coordinate gap larger than `2 tauB` (verifier [E]). It is an explicit
  hypothesis, not proved in the module (the symmetry is finite-checked in the
  predecessor's verifier and listed as not formalized): honestly disclosed.
  **PASS.**
- **`hQ`** (`1 - BQ <= Pr[Qconj]`). It is exactly the remaining `(Q)` accept
  import: the conclusion of `otherConj_accept_large` implies the weaker bound
  `1 - (a+b+c+BQ) <= Pr[Qconj]` (the four-way event is contained in
  `Qconj`), so without an assumption on `Qconj` at that scale the theorem
  cannot be true in general. It is not trivially false. Caveat: as an
  interface it has a trivial inhabitant `BQ = 1` (the bound
  `0 <= Pr[Qconj]`); it is informative only when `BQ` is the source's small
  value `2^{-(u+3)}`, whose proof is exactly the unformalized `(Q)`
  completeness. This is an honest conditional interface, not a proof of
  `(Q)`. **PASS** with that caveat.
- **`Sconj`**. At `L >= 18` it is vacuous by design (`otherConj` consults it
  only when `L <= 17`), and `PsiUc_accept_large` assumes nothing about it.
  For `L <= 17` it is the abstract imported `(S)` test, satisfiable (e.g.
  `True`) and not trivially false. The note's earlier claim that it "remains a
  hypothesis" at `L >= 18` was the wording repaired in R-1. **PASS with
  repair.**

## 5. Is `(I-VTEST)` soundness established, and what depended on it?

**The claim is correct: it is not established.** The merged notes say:

- [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md)
  Section 5, **R-5**: "`(I-VAR)` is refuted and `(I-VTEST)`'s soundness clause
  is not usable"; the repaired Theorem SG-2L lists the imports actually used
  and drops both. [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
  Section 9 records the same R-5.
- [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 8
  re-audits guard2 Proposition 3.2 under the contiguous-window model:
  Lemma 3.1(1)'s hypergeometric `Var(C_a)` **FAILS** (`A^13C^14`, `L=18`:
  `34/3` vs `14/9`; `A^18C^18`: `163/6` vs `81/35`), Lemma 3.1(2)'s lower
  bound **FAILS in `C_506`** (`AAACAGGC`, `L=4`), Lemma 3.1(4)'s
  `Var <= 0.27L`/`mu4 <= 2.2L^3` **FAIL in `C_506`** (`A^200C^201`, `L=100`;
  `A^18C^18` kernel-checked), the soundness *proof* is **INVALID**, and the
  standalone soundness *statement* is **NOT ESTABLISHED** (neither asserted
  nor refuted). The exact instances reproduce in verifier [G] for the two
  `Var_t(C_A)` values.

**What depended on it.** The direct dependents that were recorded as proved
at some point, and their current recorded status:

| Result | Recorded as proved? | Current status in the merged notes |
|---|---|---|
| guard2 Proposition 3.2's soundness clause for `h >= 2L` (the statement `(I-VTEST)` itself) | yes ("Proposition C ... proved") | 2026-12-13 update: soundness clause **not established**; inputs refuted |
| `full-read-bl-guard-strong-506.md` Theorem SG, `h >= 2L` case | yes, "proved modulo imports"; its audit PASSed | **OPEN** (status line and Theorem SG line); replaced for `Psi_long` by the long note |
| strong `(GUARD)` (as claimed from Theorem SG), tag 7/8/11 `(P-sound)` at `C_0 <= 2^208`, `X10'` guard half | yes, as consequences of Theorem SG | **OPEN/superseded** as `Psi_U` claims; re-supplied for `Psi_long` (long note Section 7.4, gap map E20) |
| `full-read-bl-guard-strong-audit-506.md` audit verdict PASS | yes | **superseded in part**: it treated `(I-VTEST)` as audited |
| `x10-decoder-506.md` Theorem F12 composite | only **conditional** on `(I-SG)` | marked **OPEN** for `Psi_U`; long note R-2 restates it for `Psi_long` |
| composition3/gap-map guard-half rows | conditional on `(GUARD)` | updated to `Psi_long`; no unconditional claim |

So no merged result currently stands as unconditionally proved on
`(I-VTEST)` soundness: every such result is now marked OPEN, superseded, or
explicitly conditional, and the `h >= 2L` replacement (Theorem SG-LONG for
`Psi_long`) does not use it. This is on the evidence of all `I-VTEST`
mentions and all `Theorem SG` uses in `docs/research/*506*.md`. The Lean
module under review also does not use it: it proves only the completeness
half.

## 6. Finite verifier

`python3 docs/research/verify_506_guard_conc_review.py` (about 0.5 s),
exact `Fraction` arithmetic, checks: `tauV^2 = 1.8 L^3 v/n`; `V_a` in both
forms and `171/3600 = 19/400`; `0.05/2^28 <= 1/70000^2`; the `(V)`, `(UM)`,
`(BND)` exponent inequalities at `u >= 3`; `tau_UM` and `tau_B` threshold
algebra; `2^-ceil(log2(16L)) <= 1/(L-1)`; the union allocations
`4*2^{-(u+4)} = 2^{-(u+2)}`, `4*2^{-(u+5)} <= 2^{-(u+2)}`,
`16*2^{-(u+7)} = 2^{-(u+3)}`; the accept allocation `V+UM+BND+Q+U' = 2^-u`;
`2^28(u+2+lnL) <= 2^29(u+lnL)`; `hlag` exhaustive for rotation pairs at
binary `L = 2..7` and a failing same-count non-rotation; and the two
`Var_t(C_A)` source instances. Recorded output:

```
== [A] (V) constants: tauV^2 = 1.8 L^3 v/n, V_a, variance ceiling ==
[ok] [A] 36 * (1/20) = 9/5 = 1.8 (tauV^2 = 1.8 L^3 v/n)
[ok] [A] V_a = 19c/400+59(L-c)/3600 = 59L/3600+112c/3600 (L=2..60, every c)
[ok] [A] 171/3600 = 19/400 (h=L variance ceiling is the h=L value at c=L)
[ok] [A] sqrt coefficient: 0.05/2^28 <= (1/70000)^2
[ok] [A] V exponent: 0.45(u+2)/(171/1800+1/35000) >= (u+4)ln2 for u=3..100
== [B] (UM): tauUM^2 = 256(u+3)/(nL) and the exponent ==
[ok] [B] 256(u+3)L/n <= 1/1000^2 from n >= 2^29 L(u+lnL), u+3 <= 2(u+lnL)
[ok] [B] UM exponent >= (u+6)ln2 for u=3..100
[ok] [B] four letters at 2^-(u+5): 4*2^-(u+5) <= 2^-(u+2)
== [C] (BND): alpha5, tauB^2 = 64(u+4+C)/n, union 16(L-1) ==
[ok] [C] BND exponent 64(u+4+C)/D >= (u+8+C)ln2 (u=3..100, C in 0,1,5,20,100)
[ok] [C] 2^-ceil(log2(16L)) <= 1/(L-1) for L=2..500
[ok] [C] 16(L-1) * 2^-(u+7)/(L-1) = 2^-(u+3)
[ok] [C] tauB <= 1/500 at n = 2^29 L u (dropping ln L >= 0), L=2..200, u=3..50
== [D] accept-assembly allocation (source values) ==
[ok] [D] V+UM+BND+Q+U' = 2^-u for u=0..59
[ok] [D] 4*2^-(u+4) = 2^-(u+2) and 4*2^-(u+5) <= 2^-(u+2) for u=0..59
== [E] hlag: true for rotations at h = L, false for a same-count non-rotation ==
[ok] [E] hlag holds for every rotation pair, binary L=2..7 (exhaustive)
[ok] [E] hlag fails for the same-letter-count non-rotation S=AACC, g=ACAC
[ok] [E] that pair's coordinate gap exceeds 2*tauB (tauB <= 1/500)
== [F] the V union bound: 4 * 2^-(u+4) = 2^-(u+2) ==
[ok] [F] u=0..39
== [H] the 2^28 threshold is implied by the 2^29 threshold ==
[ok] [H] 2^28(u+2+x) <= 2^29(u+x) for u=3..100 and x in {0,69/100,1,5,20}
== [G] source instances quoted in the merged notes ==
[ok] [G] A^13 C^14, L=18: Var_t(C_A) = 34/3
[ok] [G] A^13 C^14, L=18: D = 68/3 > L/4
[ok] [G] A^18 C^18, L=18: Var_t(C_A) = 163/6

OK: all guard-conc review checks passed
```

These are finite instances and constant identities, not substitutes for the
Lean statements.

## 7. Limitations

This review checks statements, constants, hypotheses and the kernel/axiom
boundary of the listed endpoints. It does not re-prove the source propositions
in full, does not formalize `(Q)`, `(S)`, the lag symmetry or the `(V)`
soundness/sum-of-margins argument, and does not assess the `h >= 2L` regime.
The `(Q)` accept bound remains an explicit hypothesis, so the accept assembly
is conditional on it exactly as recorded.

## Ledger

- **Question.** Independently review the new Lean module
  `Noisy5BLGuardConc` (37 endpoints) and its note for #506 milestone 3 at
  exactly `eps = 1/20`: build with `--wfail`, check axioms and forbidden
  constructs, check each statement against its source, check the hypotheses
  `hlag`/`hQ`/`Sconj`, check that `PsiUc_accept_large` discharges
  `PsiUc_accept_strong`, check the docs, and independently assess the claim
  that `(I-VTEST)` soundness is not established and whether any merged result
  recorded as proved depends on it.
- **Result.** **PASS with repairs R-1..R-3** (wording only, applied), no
  FAIL. Module and root build warning-free; all 37 endpoints use only
  `propext`, `Classical.choice`, `Quot.sound` (or no axioms); no forbidden
  construct; every statement is the source's at the same constant, threshold
  and read law (with `g` allowed to be any same-letter-count word where the
  source needs a rotation, and the cyclic lag identity made explicit);
  `hlag` is needed and non-vacuous; `hQ` is the honest remaining `(Q)`
  interface; `(S)` is vacuous at `L >= 18` (doc corrected); the `(I-VTEST)`
  soundness claim is correct, and no currently unconditional merged result
  depends on it.
- **Epistemic class.** Independent review of kernel-checked Lean plus exact
  finite arithmetic; the source-level statements are checked against the
  merged audited notes, not re-proved.
- **Assumptions.** The repository read model and 5% channel, `L >= 2`,
  `u >= 3`, the hypotheses displayed in each theorem; no new axiom or
  modelling assumption.
- **Evidence.** The two `--wfail` builds; `AssemblyP1.lean:1777-1813`;
  `AssemblyP1/Noisy5BLGuardConc.lean`; the source notes cited in Section 2;
  the verifier of Section 6.
- **Failed approaches.** None: no statement failed. The only defects found
  were three wording inaccuracies in the note, repaired.
- **Recommended next packet.** Formalize `(Q)` (the Bernstein bound on
  `Qhat_j` via the multinomial fourth moment and the block factorization of
  `(I-LET2)`) to remove `hQ`; then the cyclic lag symmetry to make `hlag`
  unnecessary; then the `(V)` sum-of-margins event (Proposition V-EVENT,
  Lemma MU4cond) for the soundness side.
- **Branch and commit.** Review branch
  `research/506-s50-leanconcchk-20261214`, based on
  `origin/research/506-s50-leanconc-20261214` (`e904e4f1`) with
  `origin/optimal-noisy` (`780d3273`) merged in. Commits: `67890064`
  (finite verifier), `36dc892a` (wording repairs R-1..R-3), and the commit
  adding this note.
