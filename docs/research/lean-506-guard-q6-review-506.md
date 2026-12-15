# Independent review of the guard accept side at `h = L`: the `(S)` conjunct, exact `2^-u` completeness and the sharper `(Q)` tail (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs R1-R2 (documentation only).** Session 50,
2026-12-15, review branch `research/506-s50-leanq6chk-20261215`, based on
`origin/research/506-s50-leanq6-20261215` (`8d76c644`) merged with
`origin/optimal-noisy` (`f53a25d4`). The reviewed source commits are
`19f570d6` (module `AssemblyP1/Noisy5BLGuardQ6.lean` plus the root
registration) and `8d76c644` (note
[lean-506-guard-q6-506.md](lean-506-guard-q6-506.md), the finite verifier and
the gap-map entries E41-E43). Exactly `epsilon = 1/20`; no other noise rate is
considered. No milestone completion, `(GUARD)`, Theorem SG/SP, runtime or
general lower-bound claim is made or implied.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
exactly `eps = 1/20`; `h >= L >= 2`; estimator gets neither `h` nor `B`;
uniform-in-`B` sample target; `O(nL)` worst-case word-RAM). This review
changes no goal: the mathematical claims cited here are either kernel-checked
in the reviewed module or exact finite computations.

Independent checker: [verify_506_guard_q6_review.py](verify_506_guard_q6_review.py)
(pure `fractions.Fraction`/integer arithmetic; finite checks [A]-[E] below).

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Build the new module and the root with `lake` (`--wfail`) | **PASS** | Module: `Built AssemblyP1.Noisy5BLGuardQ6 (145s)`, 9164 jobs. Root: `Build completed successfully`, 10048 jobs. Both `--wfail`, `LEAN_NUM_THREADS=2`, one target at a time; no warnings. |
| (2) `#print axioms` on every new endpoint | **PASS** | 11 endpoints at `AssemblyP1.lean:1913-1923`; each reports only `[propext, Classical.choice, Quot.sound]`. No `sorryAx`. |
| (3) Forbidden constructs | **PASS** | Grep hits only the module doc comment (`Noisy5BLGuardQ6.lean:31-32`); a comment-stripped scan finds no code occurrence of `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`unsafe`/`opaque`/`extern`. |
| (4) Statements mean what the note says | **PASS** | Sections 3-4: the `(S)` conjunct is already `L <= 17`-only in the research guard note, `hS` is a genuine hypothesis and is labelled, the small-`L` theorems are non-vacuous, the `2^-(u+4)` tail holds exactly for `u = 3..200`, and the five-term totals are `15*2^-(u+4)` and `(7/8)2^-u + 2^-(u+34)`, both `<= 2^-u`. |
| (5) Docs and gap map honest; verifier on the merged tree | **PASS with repairs** | R1-R2: the source note still said "no independent review yet" and E41 was `PROVED-UNAUDITED`; both are updated. `verify_506_m2_gap_map.py` prints `OK: 731 gap-map checks passed` (724 before R2); `check-research-docs.py` passes. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2
(documentation only; repairs applied on this review branch); every packet
item passes after the repairs.

The label applies to the accept side at `h = L` only. Runtime has no cost
model (E43 stays OPEN), the `(S)` input is abstract (E42 stays CONDITIONAL),
and `(GUARD)` is not assembled.

## 1. Builds and axioms (checks 1-3)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=2`;
`.lake/packages` and `.lake/build` copied from `/home/lubko/ap1-506/check`
with `cp -a`, so Mathlib was not built from source and the originals were not
modified):

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ6` -- success, 9164 jobs,
  `Built AssemblyP1.Noisy5BLGuardQ6 (145s)`; the count matches the note.
* `lake build --wfail AssemblyP1` -- success, 10048 jobs, matching the note.

The root build prints, at `AssemblyP1.lean:1913-1923`, exactly the eleven
registered endpoints `binom_tail_le_four`, `Qconj_tail_four`,
`Qconj_accept_four`, `otherConj_accept_large_four`,
`PsiUc_accept_large_rotate_noQ_le`, `small_threshold_le`,
`otherConj_accept_small`, `PsiUc_accept_small_rotate`,
`PsiUc_accept_small_rotate_le`, `PsiUc_accept_rotate_le`,
`otherConj_congr_of_large`, each depending only on
`[propext, Classical.choice, Quot.sound]` (standard axioms only). All eleven
theorems of the module are registered, so the note's "all eleven endpoints"
is exact.

## 2. Forbidden constructs (check 3)

`grep -nE '\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|extern)\b'`
on `AssemblyP1/Noisy5BLGuardQ6.lean` returns only lines 31-32, the module doc
comment saying none is used. Stripping nested block comments and line comments
before the same scan gives zero occurrences of every token.

## 3. Semantics and non-vacuity (check 4)

### 3.1 Is the `(S)` conjunct really vacuous at `L >= 18`?

Yes, in the research guard note itself. Its Section 3 lists the conjuncts of
`Psi_long` and says literally "(S) (if `L <= 17`): guard3's `Psi_{L-1}` at
exponent `u+34`" ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
§3), and "For `L >= 18`, `Psi_long = Psi_U'`". The Lean definition of
`otherConj` (`Noisy5BLGuardPsi.lean:438`) is
`Vconj (u+2) g r ∧ (L <= 17 -> Sconj r) ∧ (18 <= L -> UMconj u g r ∧ BNDconj u hL g r ∧ Qconj u r)`.
At `L >= 18` it is `(V)`, `(UM)`, `(BND)`, `(Q)` and `PsiUc` adds `(U')` via
`Udecide`, exactly the research guard. So `otherConj_congr_of_large` is an
honest reading of the guard: the research guard does not check `(S)` at
`L >= 18`, and the Lean definition does not leave out an `(S)`-like conjunct
there.

One nuance, stated plainly: at `L <= 17` the Lean `otherConj` is the non-`U'`
part of `Psi_U'` (`(V)` and `(S)`) and omits `(UM)`/`(BND)`, which the
research `Psi_long` adds for small `L`. That is not a gap on the accept side:
`otherConj_accept_small` lower-bounds the larger conjunction
`V ∧ S ∧ UM ∧ BND` and only then projects onto `otherConj` by monotonicity,
and `PsiUc_accept_small_rotate` adds `(U')`; so the accept-side bound holds
for `Psi_long` at `L <= 17` too. The only remaining small-`L` input is `hS`.

### 3.2 `hS` is a genuine hypothesis, labelled everywhere

* *Not derivable from the other hypotheses.* Take `Sconj := fun _ => False`.
  The gate, threshold, rotation and primitivity hypotheses do not mention
  `Sconj` and stay satisfiable, but `hS` fails (`Pr[False] = 0` while
  `1 - 2^-(u+34) > 0`). At `L <= 17`, `otherConj` then requires `Sconj`, so
  `PsiUc` accepts nothing and the conclusion would read `1 - 2^-u <= 0`,
  which is false for `u >= 1`. Hence `hS` cannot be dropped or derived.
* *Labelled.* It appears in the module docstring
  (`Noisy5BLGuardQ6.lean:23`), in the docstrings of
  `otherConj_accept_small` and `PsiUc_accept_small_rotate`, in the note
  Sections 0, 1.2, 1.3, 3 and the Limitations and Ledger, and as the
  `CONDITIONAL` label of gap-map entry E42.
* *What it is.* `hS` is the completeness of guard3's `Psi_{L-1}` at exponent
  `u+34`; that concrete test is not in Lean
  ([lean-506-guard-random.md](lean-506-guard-random.md), mapping table: `(S)`
  is the explicitly abstract `Sconj`).

### 3.3 Non-vacuity of the small-`L` theorems

Checker [D] verifies `L = 17`, `u = 3`, `n = 10^11`: the gate term is
`1.87e9 <= n`, both `n`-thresholds hold (using the rigorous `log 17 < 3`),
`GQ 3 = 43 <= n`, the conclusion's constant `1 - 2^-3 = 7/8` is positive, and
`Sconj := fun _ => True` satisfies `hS` (`Pr = 1 >= 1 - 2^-34`). A primitive
candidate is available (`S = A^16 C` at `L = 17`, `g = S`, `d = 0`; a single
`C` rules out every proper period). So all hypotheses are jointly
satisfiable and the bound is not vacuous. This witness is a finite
computation plus the standard primitive-word argument, not a kernel check.

## 4. The sharper `(Q)` tail and the composed constants (check 4)

* `binom_tail_le_four` states
  `C(GQ u, GQ u/2+1) * (GQ u/(49(u+2)))^(GQ u/2+1) <= 2^-(u+4)` for
  `u >= 3`. Checker [A] recomputes it exactly with `Fraction` for
  `u = 3..200` (independent of the author's verifier, which covers
  `u = 3..300`): no violation, tightest at `u = 3` with exact ratio
  `bound/lhs = 313.4019...`. The proof is the Q4 induction with two more
  exponent bits; its two base facts, `2^7 <= (245/43)^3` and
  `2^50 <= 5^22 <= (245/43)^22`, are exact and checked in [E].
* `Qconj_tail_four`/`Qconj_accept_four` transfer the tail to `Qconj`
  through `eventProb_card_qBad_le`, exactly as in Q5.
* *Composition.* With `(V) 2^-(u+2)`, `(UM) 2^-(u+2)`, `(BND) 2^-(u+3)`,
  `(Q) 2^-(u+4)` and `(U') 2^-(u+2)` the large-`L` total is
  `3*2^-(u+2) + 2^-(u+3) + 2^-(u+4) = 15*2^-(u+4) = (15/16)2^-u <= 2^-u`;
  with `(S) 2^-(u+34)` replacing `(Q)` the small-`L` total is
  `(7/8)2^-u + 2^-(u+34) <= 2^-u`. Checker [B] verifies both identities and
  inequalities exactly for `u = 3..200`; these are the source allocations
  `15/16` and `7/8 + 2^-34`. The Lean `nlinarith` steps (`hT`) prove exactly
  these comparisons, so `PsiUc_accept_large_rotate_noQ_le` and
  `PsiUc_accept_small_rotate_le` compose to `1 - 2^-u` correctly.
* *The `(S)` threshold.* `small_threshold_le` states
  `10^6 L(u+34+ln L) <= 2^29 L(u+ln L)` for `L >= 1`, `u >= 3`. The proof
  reduces it to `34 <= 13u + 13 ln L` (true since `13u >= 39` for `u >= 3`
  and `ln L >= 0`) and `14*10^6 <= 2^29`; checker [E] verifies the two
  rational ingredients. This matches the threshold of guard3's Proposition
  3.3 (`C_G = 10^6`).

## 5. Docs and gap map (check 5)

* Runtime: E43 is `OPEN`, and the note is honest. I found no reference to
  `PsiU` or `Noisy5BLGuard` in the clean word-RAM modules, and the named cost
  functions (`rowStoreCost` in `CleanRAMStreamRows.lean`; `decodeStageCost`,
  `nearCost`, `preprocCost`, `largeCost` in `CleanLinearRuntime.lean`) exist
  only for the clean pipeline. No guard cost model or RAM implementation is
  present, so no `O(nL)` statement about `PsiUc` can be stated in the
  existing model.
* `(GUARD)`: the note says explicitly it is not assembled, and E41 records
  only the accept side. The strong candidate-union soundness for `|S| > L`
  and the runtime clause are indeed not in Lean; the only kernel-checked
  soundness is `PsiUc_sound` in the `Wblock(S) > L/4` regime.
* `(S)`: E42 is `CONDITIONAL`, matching `hS` in the module.
* The note's Section 5 job counts (9164 module, 10048 root), verifier `OK`
  and clean grep reproduce on the merged tree.
* `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 731 gap-map checks passed` (724 before R2) on the tree merged with
  `origin/optimal-noisy`, and `python3 scripts/check-research-docs.py` passes.
* `git merge-tree --write-tree origin/optimal-noisy HEAD` is clean.

## Repairs

Both repairs are documentation only; no mathematical statement changed.

* **R1.** [lean-506-guard-q6-506.md](lean-506-guard-q6-506.md): the Status
  line, the Limitations item, the `(Q)`-tail remark and the Ledger
  epistemic class said `PROVED-UNAUDITED` / "no independent review yet";
  they now cite this review and say `PROVED-AUDITED`.
* **R2.** [m2-gap-map-506.md](m2-gap-map-506.md) E41: `LABEL` goes from
  `PROVED-UNAUDITED` to `PROVED-AUDITED`, `AUDIT`/`AUDIT-STATUS` cite this
  review, and the tree line agrees.

## Ledger

- **Question.** Independently review the new Lean work for #506 milestone 3
  at exactly `epsilon = 1/20` (branch
  `origin/research/506-s50-leanq6-20261215` at `8d76c644`, module
  `AssemblyP1/Noisy5BLGuardQ6.lean`, note `lean-506-guard-q6-506.md`, gap
  map E41-E43) before merging into `optimal-noisy`: builds, axioms,
  forbidden constructs, statement semantics (guard reading, `hS`, exact tail,
  composition), and docs/gap-map honesty.
- **Result.** PASS with repairs R1-R2 (documentation only). All eleven
  endpoints are kernel-checked with standard axioms only. The `(S)` conjunct
  is genuinely `L <= 17`-only in the research guard note, so
  `otherConj_congr_of_large` is honest; `hS` is a genuine, labelled
  hypothesis and the small-`L` theorems are non-vacuous; the `2^-(u+4)` tail
  and the `1 - 2^-u` composition are exact. Runtime and `(GUARD)` remain
  open, and `(S)` remains conditional.
- **Epistemic class.** Kernel-checked Lean (independent rebuild and axiom
  printout); exact finite computation for the numeric content and small
  instances; source inspection for semantics and hypotheses. No new proof of
  a general statement is claimed.
- **Assumptions.** The repository read model at exactly 5% symmetric
  substitution; `h = L`; `L >= 2`, `u >= 3`, the two `n`-thresholds, the
  gate, primitivity and `g` a rotation of `S`; `hS` on the `L <= 17` branch
  when assessing the small-`L` bound.
- **Evidence.** Independent `lake build --wfail` (9164 and 10048 jobs);
  `#print axioms` at `AssemblyP1.lean:1913-1923` all standard; grep clean in
  code; [verify_506_guard_q6_review.py](verify_506_guard_q6_review.py) parts
  [A]-[E] all pass; `verify_506_m2_gap_map.py` prints `OK`;
  `check-research-docs.py` passes.
- **Failed approaches.** None of the packet checks failed. My first `[B]`
  allocation check compared the four-term non-`U'` sum with the five-term
  total; it was corrected to include the `(U')` term and no mathematical
  discrepancy remained.
- **Recommended next packet.** Formalize guard3's `Psi_{L-1}` and its
  completeness at `u+34` (this would discharge `hS`), or implement the guard
  in the existing word-RAM model to prove the `O(nL)` count, then assemble
  `(GUARD)` including the strong candidate-union soundness. No lower bound or
  milestone completion follows from this packet.
- **Branch and commit.** `research/506-s50-leanq6chk-20261215`, based on
  `origin/research/506-s50-leanq6-20261215` (`8d76c644`) merged with
  `origin/optimal-noisy` (`f53a25d4`); this note, the checker and the repairs
  are in the signed commits at the head of that branch (see `git log`).
