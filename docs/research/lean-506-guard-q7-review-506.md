# Independent review of the concrete small-`L` test `Psi_{L-1}` and the `hS`-free accept side (#506 milestone 3, exactly `epsilon = 1/20`)

Status: **PASS with repairs R1-R2 (documentation only).** Session 50,
2026-12-15, review branch `research/506-s50-leanq7chk-20261215`, based on
`origin/research/506-s50-leanq7-20261215` (`f32f4358`) merged with
`origin/optimal-noisy` (`26902811`). The reviewed source commit is
`f32f4358` (module `AssemblyP1/Noisy5BLGuardQ7.lean`, the note
[lean-506-guard-q7-506.md](lean-506-guard-q7-506.md), the finite verifier
and the gap-map entry E42). Exactly `epsilon = 1/20`; no other noise rate is
considered. No milestone completion, `(GUARD)`, Theorem SG/SP, runtime or
general lower-bound claim is made or implied.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
exactly `eps = 1/20`; `h >= L >= 2`; estimator gets neither `h` nor `B`;
uniform-in-`B` sample target; `O(nL)` worst-case word-RAM). This review
changes no goal: the mathematical claims cited here are either
kernel-checked in the reviewed module or exact finite computations.

Independent checker: [verify_506_guard_q7_review.py](verify_506_guard_q7_review.py)
(pure `fractions.Fraction`/integer arithmetic; finite checks [A]-[G] below,
written independently of the author's `verify_506_guard_q7.py`).

## Verdicts

| Packet check | Verdict | Evidence |
|---|---|---|
| (1) Build the new module and the root with `lake --wfail`; forbidden constructs; `#print axioms` on every new theorem | **PASS** | Module: `Built AssemblyP1.Noisy5BLGuardQ7 (233s)`, 9165 jobs, no warnings. Root: `Build completed successfully`, 10049 jobs, no warnings. All 38 endpoints are registered at `AssemblyP1.lean:1925-1962`; every axiom report is a subset of `[propext, Classical.choice, Quot.sound]` (32 report all three, 3 `[propext, Quot.sound]`, 3 `[propext]`); no `sorryAx`. A comment-stripped scan finds zero occurrences of the eight forbidden tokens. |
| (2) Each definition matches guard3 Proposition 3.3 (statistic, windows, thresholds, constants) and the repository's read model at exactly 5% substitution, `h = L` | **PASS** | Section 2: order `L-1`; two linear `(L-1)`-windows per read with `T_w = (Z_0+Z_1)/2`; `F_w = c_{L-1}(w;g)/L`; `B_w = ceil(log2(2/F_w))`, exactly `Nat.clog 2 (ceil(2L/c))`; `tau_w^2 = 10^5 (F_w+1/L)(u+B_w)/n`; UM with `Lambda_1 = 256` and centre `lambda p_a(g)+1/60`; gate `C_G = 10^6` with guard3's documented implementation `u+ceil(log2 L)+1`. No mismatch. |
| (3) Each headline theorem states what the ledger and gap map say; no vacuous or hidden restriction | **PASS** | Section 3: the mean identity is exact at `h = L`; both tails are `2^-(u+5)`; the completeness theorems are non-vacuous; `hS_small` has exactly the `hS` shape; `PsiUc_accept_rotate_le_noS` is for every `L >= 2` with no hidden `L <= 17`. The retained `hgate`/`hprim` are the test's own acceptance conditions, not extra assumptions, and are satisfiable (checker [F]). |
| (4) E42's new label justified; nothing else in the gap map upgraded | **PASS** | Section 4: the reviewed branch changes only E42 (and its tree line); with items 1-3 passing, E42 is set to `PROVED-AUDITED` with an `AUDIT`/`AUDIT-STATUS`. `verify_506_m2_gap_map.py` prints `OK` after the edit. |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2
(documentation only; repairs applied on this review branch); every packet
item passes after the repairs.

The label applies to the accept side at `h = L` only. Runtime has no cost
model (E43 stays OPEN), `(GUARD)` is not assembled, and no lower bound or
milestone completion follows.

## 1. Builds and axioms (check 1)

Independent rerun on `billy-dev` (Lean `v4.34.0`, `LEAN_NUM_THREADS=2`, one
build at a time; `.lake/packages` and `.lake/build` copied from
`/home/lubko/ap1-506/check` with `rsync -a`, so Mathlib was not built from
source and the originals were not modified):

* `lake build --wfail AssemblyP1.Noisy5BLGuardQ7` -- success, 9165 jobs,
  `Built AssemblyP1.Noisy5BLGuardQ7 (233s)`, no warnings; the job count
  matches the note.
* `lake build --wfail AssemblyP1` -- success, 10049 jobs, no warnings,
  matching the note.

The root build prints, at `AssemblyP1.lean:1925-1962`, exactly the 38
theorems of the module; the registered list equals the theorem list of
`Noisy5BLGuardQ7.lean` name by name (checked mechanically). Every report is
a subset of `[propext, Classical.choice, Quot.sound]`; none contains
`sorryAx`. The module has no `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `unsafe`, `opaque` or `extern` outside its doc comment
(comment-stripped scan: zero occurrences of each token).

## 2. The definitions against guard3 Proposition 3.3 (check 2)

[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) Proposition 3.3 (and
its Definition 2.0) versus the Lean definitions:

| guard3 Proposition 3.3 / Definition 2.0 | Lean (`Noisy5BLGuardQ7.lean`) | Match |
|---|---|---|
| order `k = L-1` | `abbrev Kmer (L : ℕ) := DNARead (L - 1)` | exact |
| read length `L`, `h = L` | hypotheses `hSL : S.len = L` (`SconjSmall_accept`, `lin_tail`, `um_letter_tail`, `expect_Tsmall`) | exact |
| linear `(L-1)`-mer inverse-channel windows, `m = 2` per read, `T_w = (Z_0+Z_1)/2` | `Zsmall w Y hL x = ∏ j : Fin (L-1), M5R (w j) (Y (linPos hL x j))`, `Tsmall = (Z_0+Z_1)/2` | exact |
| `fhat_w` = average of `T_w` over the `n` reads | `fhatSmall hL w r = (1/n) * ∑ i, Tsmall w (r i) hL` | exact |
| support `supp_{L-1}(g)`, multiplicity `c_{L-1}(w;g)`, `F_w = c_{L-1}(w;g)/L` | `suppSmall = genomeNodes`, `countSmall = nodeCount`, `Fsmall = countSmall/L` | exact |
| `B_w = ceil(log2(2/F_w))` | `Bsmall = Nat.clog 2 ((2*L + c - 1)/c)` | exact: `(2L+c-1)/c = ceil(2L/c)` and `clog 2 (ceil x) = ceil(log2 x)` (checker [A], all `L = 2..17`, `c = 1..L`) |
| `tau_w^2 = Lambda (F_w + 1/L)(u + B_w)/n`, `Lambda = 10^5` | `tauLin = sqrt (10^5 * (Fsmall + 1/L) * (u + Bsmall)/n)` | exact |
| UM test: `|xbar_a - (lambda p_a(g)+1/60)| <= tau_1`, `tau_1^2 = Lambda_1 u/(nL)`, `Lambda_1 = 256` | `UMsmall`: `|Xbar r a / L - (lam5 * readFreq g a + 1/60)| <= sqrt (256*u/(n*L))` | exact |
| gate `C_G = 10^6`, implemented as `n < C_G L(u + ln L)` reject with rational bracket | `gateSmall = decide (10^6 * L * (u + ceilLog2 L + 1) <= n)` | exact per guard3's implementation remark (which states the implemented gate uses `u + ceil(log2 L) + 1`) |
| accept iff gate, UM and LIN9 (here LIN at order `L-1`) | `SconjSmall = gateSmall = true ∧ UMsmall ∧ ∀ w ∈ supp, |fhat_w - F_w| <= tau_w` | exact |

Read model: `noisy5Law S L` is the uniform-start contiguous circular read
law through `readChannel (1/20)` (`noisy5Law_eq_window`), and
`readChannel (1/20)` is `baseChannel (1/20)` per position with
`baseChannel ε x y = if x = y then 1-ε else ε/3`, i.e. exactly 5% symmetric
substitution (match `19/20`, mismatch `1/60`). No mismatch is found; the
`B_w` value off the support is irrelevant (`c = 0` never enters `tauLin`,
which is used only for `w ∈ supp`), and the gate is guard3's documented
rational bracket, not a different test.

## 3. The headline statements (check 3)

| Claim (note/ledger) | Theorem | Statement | Verdict |
|---|---|---|---|
| `E[T_w] = F_w(g)` at `h = L` | `expect_Tsmall` | for all `S`, `g`, `d` with `S.len = L`, `g` a rotation of `S`: `expect S (Tsmall w ·) = Fsmall g w` | exact; no extra hypothesis |
| linear-coordinate failure `<= 2^-(u+5)` | `lin_tail` | `L <= 17`, `u >= 3`, `n >= 10^6 L(u+lnL)`, `g` rotation of `S`, `w ∈ supp` | non-vacuous (checker [F]) |
| letter-mean failure `<= 2^-(u+5)` per letter | `um_letter_tail` | as above, per `a : DNA` | non-vacuous |
| completeness `1 - 2^-u <= Pr[Psi_{L-1} accepts]` | `SconjSmall_accept` | `L <= 17`, `u >= 3`, `n >= 10^6 L(u+lnL)`, gate, `g` rotation of `S` | true as stated; the gate is a hypothesis (see below) |
| completeness at exponent `u+34` | `SconjSmall_accept_34` | same at `u+34` | true |
| the `hS` hypothesis, discharged | `hS_small` | at `n >= 2^29 L(u+lnL)`: `L <= 17 -> 1 - 2^-(u+34) <= Pr[SconjSmall (u+34)]` | exactly the `hS` shape of `PsiUc_accept_rotate_le`; the gate is derived here |
| `hS`-free accept side, every `L >= 2` | `PsiUc_accept_rotate_le_noS` | `1 - 2^-u <= Pr[Psi_U' accepts]` at the `2^28`/`2^29` thresholds, gate, primitivity, rotation | no hidden `L <= 17` |

Vacuity analysis:

* *The gate.* `SconjSmall_accept` takes `hgate : gateSmall L u n = true`; it
  is not implied by `10^6 L(u+ln L) <= n` alone (the note says so), and
  `hS_small` discharges it from the `2^29` threshold. In
  `PsiUc_accept_rotate_le_noS` the remaining `hgate : gate L u n = true` and
  `hprim : primitiveOk g = true` are the outer test's own acceptance
  conditions: `PsiUc ... = true` is `gate ∧ primitiveOk ∧ otherConj ∧
  Udecide`, so the conclusion would be false without them. They are not
  extra mathematical assumptions about `S`, and they are satisfiable
  (checker [F]: `L = 17`, `u = 3`, `n = 6*10^10` clears every threshold and
  both gates; the candidate `S = A^16 C` at `g = S`, `d = 0` is primitive
  because `17` is prime and the word is not constant -- a finite argument,
  not a kernel check). The theorem is an
  accept-side conditional, not an unconditional `Pr[accept]` bound.
* *No hidden `L <= 17`.* `PsiUc_accept_rotate_le_noS` holds for every
  `L >= 2`; the `L <= 17` case is the implication inside `hS_small`, which
  is exactly the `hS` shape `L <= 17 -> ...` of the parent theorem. At
  `L >= 18` the `(S)` conjunct is vacuous in the guard, as in Q6.
* *Probability measure and ranges.* All probabilistic statements are over
  `eventProb (noisy5Law S L) n`, the `n`-fold iid product law of one read;
  `n >= 1` (or `n >= 2` where the parent needs it) and `u >= 3`. The
  thresholds and the witness above show the hypotheses are jointly
  satisfiable.

## 4. Gap map (check 4)

Against `origin/optimal-noisy`, the reviewed branch changes exactly one gap-map entry (plus its tree line): E42 `CONDITIONAL -> PROVED-UNAUDITED`, with `STATUS` quoting the Q7 note. Nothing else in the gap map is upgraded by the branch.

The upgrade to `PROVED-AUDITED` is justified by this review: items 1-3
pass, the module is kernel-checked with standard axioms only, and the
definitions are guard3's. E42 now carries `LABEL: PROVED-AUDITED`,
`AUDIT` = this review, and an `AUDIT-STATUS` quote from §Verdicts. The
runtime clause of guard3 Proposition 3.3 is not part of E42 (it is E43), so
the upgrade does not claim it.

`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 757 gap-map checks passed` on this branch, and
`python3 scripts/check-research-docs.py` passes.
`git merge-tree --write-tree origin/optimal-noisy HEAD` is clean.

## Repairs

Both repairs are documentation only; no mathematical statement changed.

* **R1.** `AssemblyP1/Noisy5BLGuardQ7.lean` module doc comment: the proved
  tails are `2^-(u+5)` (not `2^-(u+40)`) for both coordinates, and the
  letter-mean tail is named `um_letter_tail` (there is no `um_tail`).
* **R2.** [lean-506-guard-q7-506.md](lean-506-guard-q7-506.md): the Status
  line, the Limitations item and the Ledger epistemic class said
  `PROVED-UNAUDITED`/"no independent review yet"; they now cite this review.

## Ledger

- **Question.** Independently review the new Lean work for #506 milestone 3
  at exactly `epsilon = 1/20` (branch
  `origin/research/506-s50-leanq7-20261215` at `f32f4358`, module
  `AssemblyP1/Noisy5BLGuardQ7.lean`, note `lean-506-guard-q7-506.md`, gap
  map E42) before merging into `optimal-noisy`: builds, axioms, forbidden
  constructs, definitional fidelity to guard3 Proposition 3.3, statement
  semantics, and docs/gap-map honesty.
- **Result.** PASS with repairs R1-R2 (documentation only). All 38
  endpoints are kernel-checked with standard axioms only; the concrete
  `Psi_{L-1}` is guard3's test at the same statistic, windows, thresholds
  and constants; the mean identity at `h = L` is exact; both tails are
  `2^-(u+5)` and the union allocation is `21/32 2^-u <= 2^-u`; `hS` is
  discharged at the `2^29` scale; and `PsiUc_accept_rotate_le_noS` removes
  `hS` for every `L >= 2`. E42 is audited to `PROVED-AUDITED`.
- **Epistemic class.** Kernel-checked Lean (independent rebuild and axiom
  printout); exact finite computation for the numeric content; source
  inspection for definitional fidelity and semantics. No new proof of a
  general statement is claimed.
- **Assumptions.** The repository read model at exactly 5% symmetric
  substitution; `h = L`; `L >= 2`, `u >= 3`, `n >= 1` (or `n >= 2`), the
  `2^28`/`2^29` thresholds, the gate, primitivity and `g` a rotation of `S`.
- **Evidence.** Independent `lake build --wfail` (9165 and 10049 jobs);
  `#print axioms` at `AssemblyP1.lean:1925-1962` all standard; grep clean in
  code; [verify_506_guard_q7_review.py](verify_506_guard_q7_review.py) parts
  [A]-[G] all pass; `verify_506_m2_gap_map.py` prints `OK`;
  `check-research-docs.py` passes.
- **Failed approaches.** Reading the module header as the specification: it
  claimed `2^-(u+40)` tails and a nonexistent `um_tail`; the kernel output
  and the note give `2^-(u+5)` and `um_letter_tail`, so the header was stale
  and is repaired (R1). `lake -j 2` is not a valid option; the build was run
  with `LEAN_NUM_THREADS=2` only.
- **Recommended next packet.** Runtime in a cost model (E43), the guard's
  strong-soundness clause, and the assembly of `(GUARD)`. No lower bound or
  milestone completion follows from this packet.
- **Branch and commit.** `research/506-s50-leanq7chk-20261215`, based on
  `origin/research/506-s50-leanq7-20261215` (`f32f4358`) merged with
  `origin/optimal-noisy` (`26902811`); this note, the checker and the
  repairs are in the signed commits at the head of that branch (see
  `git log`).

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2
(documentation only; repairs applied on this review branch).
