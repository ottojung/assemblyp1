# M2 gap map at exactly 5% noise: the open leaves of the promise composition (#506, milestone 2)

Status: **research reconciliation note, no new mathematics**, session 50,
2026-12-13, branch `research/506-s50-gapmap-20261213`, based on
`origin/optimal-noisy` at `59dd9363` (which includes merge 132). It maps what
is still open for milestone 2 at exactly `epsilon = 1/20`, using the scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the top-level composition [composition3-promise-506.md](composition3-promise-506.md)
with [composition3-audit-506.md](composition3-audit-506.md), and the
transitive citation closure of those two notes. It proves no new estimator,
no lower bound and no milestone completion, and it is not Lean. Where two
merged notes disagree, Section 4 records the disagreement and the
correction I propose; no other note is edited.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion mechanical check:
[`verify_506_m2_gap_map.py`](verify_506_m2_gap_map.py) (standard library
only). It checks that every note and section cited here exists, that every
quoted status string occurs verbatim in the cited note and section, and that
every label in the tree is one of the five labels and is supported by the
quoted status of its settling entry. It does not check the mathematics of the
cited notes.

## 0. Conventions and how to read the labels

`C_506 = C_506(L)` is the truth class of the scope lock: primitive circular
DNA words `S` of length `h = |S| >= L` whose own-length `L`-spectrum fibre is
a singleton. `N*(B,L,delta)` is the minimax requirement with a comparator
that knows `B` but not `h` (composition3 §1.2). The five labels are:

* **PROVED-AUDITED** -- a complete argument exists at the stated scope and an
  independent audit records a PASS (possibly with repairs, which are applied).
* **PROVED-UNAUDITED** -- a complete argument exists at the stated scope but
  there is no independent audit of it.
* **CONDITIONAL** -- the statement is a theorem only under a named
  hypothesis that is not supplied; the hypothesis is named on the node.
* **OPEN** -- no proof at the stated scope.
* **REFUTED** -- the named statement is false, with the refutation cited.

A node is not a branch until it has an entry in §2.1. The label always
describes the *newest audited statement* I could find, not the first note
that stated the item. The `old Definition 3.1` column of composition3 is
historical: Theorem 3.3' shows that interface is unsatisfiable in every
regime, so its REFUTED entries are not M2 statuses and appear here only as
method obstructions.

The symbols `R1` and `R2` are overloaded (Section 4, item 9): `R1` is both
the `X9'` regime `{L < h < 6L/5}` and the word class `H_R1` of the
full-read decoder (`R1mult` is a third, related use), while `R2` is both
the middle-band regime and a repair label of middle-band-certified-audit.
Every occurrence below is qualified.

## 1. The top-level statement M2 needs

M2 needs the following statement `T` (composition3 §1.3, the conclusion of
Theorem 3.1''): there are an absolute constant `C` and one randomized
length-blind estimator `A` -- it receives `n`, `L`, `delta` and the reads
`Y_1..Y_n`, never `h` or `B` -- such that for every `L >= 2`, every
`B >= L`, every `0 < delta <= 1/8`, every truth `S in C_506(L)` with
`|S| <= B`, and every `n >= C N*(B,L,delta)`,

```
Pr[ A(Y_1,...,Y_n) is not a rotation of S ] <= delta,
```

and `A` uses at most `O(nL)` word-RAM operations in the worst case on every
input (`n >= 1`; `O(nL+L)` at `n = 0`), with words of `Theta(log(nL+2))`
bits, including preprocessing, guards, confidence decoding and writing the
output. Equivalently `N_A(A,B,L,delta) <= C N*(B,L,delta)` uniformly, where
`N_A` is the least `n` at which the length-blind `A` with its runtime budget
achieves supremum error `<= delta`. M2 is the discovery plus independent
audit of such an `A`; `T` is its analytical core and the runtime clause is
part of `T`. `T` is **CONDITIONAL** on the five branch obligations
`X6'`-`X10'` being promise-certified on their full home classes
(Theorem 3.1''); `X6'` is now proved, and the newer shared-verifier
composition states the remaining condition as `X7'`-`X10'` plus the named
`R2` and near-periodic bands, with an explicit absolute constant (E02).

## 2. Dependency tree

Each node carries exactly one label and the entry `(E..)` that settles it.
Indentation is the dependency: a child is a component, refinement or
obstruction of its parent.

- M2 target `T` (on `X6'`-`X10'` promise certification) [CONDITIONAL] (E01)
  - `T` under the shared `VERIFY_u` composition (on `X7'`-`X10'`, the `R2` band, the near-periodic bands) [CONDITIONAL] (E02)
  - `VERIFY_u`, the shared certificate verifier [PROVED-AUDITED] (E26)
  - `X1'` dispatch at the integer exponent [PROVED-AUDITED] (E03)
  - `X2'` confidence conversion and `N*` stability [PROVED-AUDITED] (E04)
  - `X3'` promise selector [PROVED-AUDITED] (E05)
  - `X4` regime partition [PROVED-AUDITED] (E06)
  - `X5(1,4)` monotonicity and `B = L` conversion [PROVED-AUDITED] (E07)
  - `X5(5)` uniform `B > L` upper bound [OPEN] (E08)
  - `X6'` dense branch `R4` [PROVED-AUDITED] (E09)
  - `X7'` dense-intermediate branch `R3` [OPEN] (E10)
    - `X7'` on the `(D)+(A)-(E)` subclass [PROVED-AUDITED] (E11)
    - `X7'` at `Q = 2`: `(P-sound)` [PROVED-AUDITED] (E12)
    - `X7'` at `Q = 2`: `(P-complete)` and promise certification on `H7^2` [PROVED-AUDITED] (E28)
    - `X7'` at every fixed `Q`: `(P-sound)` [PROVED-AUDITED] (E31)
    - `X7'` at every fixed `Q`: `(P-complete)` and promise certification on `H7^Q` [PROVED-AUDITED] (E32)
    - `X7'` extended span-`p` arm: `(P-sound)` [PROVED-AUDITED] (E33)
    - `X7'` extended span-`p` arm: `(P-complete)` and promise certification on `H7''^Q` [PROVED-AUDITED] (E34)
    - `X7'` extended strip arm: `(P-sound)` and strip `(P-complete)` [PROVED-AUDITED] (E35)
    - `X7'` extended general single-cycle pair arm [PROVED-AUDITED] (E36)
    - `X7'` extended multi-cycle separation arm: `(P-sound)` [PROVED-AUDITED] (E37)
    - `X7'` extended multi-cycle arm: `(P-complete)` on `H7M^Q` [PROVED-AUDITED] (E38)
    - part (iii) pair-balance obstruction `gcd(p, h-mp) > 1` [PROVED-AUDITED] (E39)
  - `X8'` middle-band branch `R2` [OPEN] (E13)
    - `X8'` on `W_band` [PROVED-AUDITED] (E14)
    - `X8'` on `H_gamma3` (composed selector) [PROVED-AUDITED] (E15)
  - `X9'` near-full branch `R1` [OPEN] (E16)
    - `X9'` `(P-complete)` on `W_R1` [PROVED-AUDITED] (E17)
  - `X10'` full-read branch `R0` [OPEN] (E18)
    - `X10'` `H_R1` slice branch [PROVED-AUDITED] (E19)
      - `X10'` `H_R1` slice `(P-sound)` [PROVED-AUDITED] (E29)
    - `X10'` guard half for `|S| > L` (`Psi_long`) [PROVED-AUDITED] (E20)
    - `X10'` `Psi_U` guard route [REFUTED] (E21)
    - `Psi_U` accept-side `(Q)` chain [PROVED-AUDITED] (E40)
      - `Psi_U` accept side at `h = L`: exact `2^-u` completeness [PROVED-AUDITED] (E41)
      - `Psi_U` accept side `(S)` conjunct at `L <= 17` [PROVED-AUDITED] (E42)
      - `Psi_U` worst-case `O(nL)` runtime [OPEN] (E43)
    - `X10'` decoder remainder [OPEN] (E22)
      - `X10'` slice `{k* = 15}` closed by `out_inv16` (I16) [PROVED-UNAUDITED] (E30)
      - `E_15` Euler branch [PROVED-AUDITED] (E25)
        - `(H_conn)` connectivity hypothesis [PROVED-AUDITED] (E24)
    - `X10'` slice `(P-sound)` at `B = L` [OPEN] (E23)
  - shared `(P-sound)` certificate self-check [OPEN] (E27)

### 2.1 Settling entries

Format: `NOTE`/`AUDIT` are a markdown link followed by ` §` and a section
heading of that note (`Status` means the status block before the first
section); `STATUS`/`AUDIT-STATUS` are exact substrings copied from the cited
section, with markdown line wrapping treated as a single space.

```
ENTRY E01
NODE: M2 target T (on X6'-X10' promise certification)
LABEL: CONDITIONAL
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §5.2 Remark 3.3''
STATUS: <<promise-soundness is only a conditional guarantee>>

ENTRY E02
NODE: T under the shared VERIFY_u composition (on X7'-X10', R2 band, near-periodic bands)
LABEL: CONDITIONAL
NOTE: [shared-verify-composition-506.md](shared-verify-composition-506.md) §0. Verdicts
STATUS: <<**CONDITIONAL** on `X7'`-`X10'`, the `R2` band below the audited tiers, and the near-periodic marginal band and total `>= 2` (Theorem 4.6); none is claimed>>

ENTRY E03
NODE: X1' dispatch
LABEL: PROVED-AUDITED
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §X1'. Dispatch at the integer exponent
STATUS: <<**Status: PROVED** (arithmetic).>>
AUDIT: [coverage-selector-audit-506.md](coverage-selector-audit-506.md) §0. Summary of verdicts
AUDIT-STATUS: <<**PASS with stated repairs** (core `U<L => B=L` is sound; claim 1 is overbroad for the dense branches)>>

ENTRY E04
NODE: X2' confidence conversion
LABEL: PROVED-AUDITED
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §X2'. Confidence conversion, union bound and `N*` stability
STATUS: <<**Status: PROVED** (elementary;>>
AUDIT: [composition-audit-506.md](composition-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with stated repairs** (integer-exponent dispatch; full-read gate; minor citations)>>

ENTRY E05
NODE: X3' promise selector
LABEL: PROVED-AUDITED
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §X3'. Promise selector
STATUS: <<**Status: PROVED** from Definition P and Definition V.>>
AUDIT: [composition3-audit-506.md](composition3-audit-506.md) §2.3 Proof steps
AUDIT-STATUS: <<I found no gap in these steps. **PASS.**>>

ENTRY E06
NODE: X4 regime partition
LABEL: PROVED-AUDITED
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §X4. Regime partition
STATUS: <<**Status: PROVED.**>>
AUDIT: [coverage-selector-audit-506.md](coverage-selector-audit-506.md) §0. Summary of verdicts
AUDIT-STATUS: <<Regime boundaries (`5h<6L`, `6L/5<=h<K`, `K`, `64K`) | **PASS**>>

ENTRY E07
NODE: X5(1,4) monotonicity and B=L conversion
LABEL: PROVED-AUDITED
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §X5. Yardstick `N*`
STATUS: <<**Status: PROVED for items 1-4 as stated:**>>
AUDIT: [composition-audit-506.md](composition-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with stated repairs** (integer-exponent dispatch; full-read gate; minor citations)>>

ENTRY E08
NODE: X5(5) uniform B>L upper bound
LABEL: OPEN
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §X5. Yardstick `N*`
STATUS: <<The uniform-in-`L` upper bound `N*(B,L,delta) <= C B^4 t/L` for `B > L` (item 5) is **OPEN**>>
AUDIT: [o8-upper-506-review.md](o8-upper-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Independent audit `o8upperaudit-20261223` (2026-12-23), [o8-upper-506-review.md](o8-upper-506-review.md) §0. Verdicts (audit verifier [verify_506_o8_upper_audit.py](verify_506_o8_upper_audit.py), `OK: 21894 exact audit checks passed`, no shared code): overall **PASS with repairs** (R-O8U-1--R-O8U-4); O8 remains **OPEN**, E08 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`.>>

ENTRY E09
NODE: X6' dense branch R4
LABEL: PROVED-AUDITED
NOTE: [dense-long-read-sound-506.md](dense-long-read-sound-506.md) §0. Verdicts
STATUS: <<**PROVED here** (Theorems 5.1, 6.1), conditional on the audited `#550`/`#551`/`#553` imports>>
AUDIT: [dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with repairs** (mesh exponent, `N* >= 1`, `B = L` case, verifier representation)>>

ENTRY E10
NODE: X7' dense-intermediate branch R3
LABEL: OPEN
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §6.4 Per-obligation status
STATUS: <<general `H_7` is **OPEN**>>
AUDIT: [x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) §0. Verdicts
AUDIT-STATUS: <<Overall: PASS with repairs R1-R4; the arm-union refutation is correct and O1 stays OPEN.>>

ENTRY E11
NODE: X7' on the (D)+(A)-(E) subclass
LABEL: PROVED-AUDITED
NOTE: [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §Status
STATUS: <<**independently audited analytical result**>>
AUDIT: [coverage-selector-audit-506.md](coverage-selector-audit-506.md) §2. Coverage-map rows
AUDIT-STATUS: <<PASS (evidence label repaired, §2.1)>>

ENTRY E12
NODE: X7' at Q=2, (P-sound)
LABEL: PROVED-AUDITED
NOTE: [long-read-soundness-506.md](long-read-soundness-506.md) §0. Verdicts
STATUS: <<**PROVED here** (Sec. 5): (P-sound) for every truth at `Q = 2`>>
AUDIT: [long-read-soundness-audit-506.md](long-read-soundness-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS**: every numeral recomputes exactly>>

ENTRY E28
NODE: X7' at Q=2, (P-complete) and promise certification on H7^2
LABEL: PROVED-AUDITED
NOTE: [x9-word-soundness-506.md](x9-word-soundness-506.md) §0. Verdicts
STATUS: <<**PROVED here** (Sec. 5): with `C_Q(2) = 626502316 < G = 10^9`>>
AUDIT: [x9-word-soundness-audit-506.md](x9-word-soundness-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<with the audited (P-sound) the branch is promise-certified on `H7^2`>>

ENTRY E31
NODE: X7' at every fixed Q, (P-sound)
LABEL: PROVED-AUDITED
NOTE: [x7-q3-506.md](x7-q3-506.md) §3.2 Theorem
STATUS: <<**Theorem 3.1 ((P-sound); proved here).**>>
AUDIT: [x7-q3-audit-506.md](x7-q3-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with repairs**>>

ENTRY E32
NODE: X7' at every fixed Q, (P-complete) and promise certification on H7^Q
LABEL: PROVED-AUDITED
NOTE: [x7-q3-506.md](x7-q3-506.md) §4.3 Theorem
STATUS: <<**Theorem 4.1 ((P-complete); proved here).**>>
AUDIT: [x7-q3-audit-506.md](x7-q3-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<is correct modulo the audited imports at their stated scopes>>

ENTRY E33
NODE: X7' extended span-p arm, (P-sound)
LABEL: PROVED-AUDITED
NOTE: [x7-residual-506.md](x7-residual-506.md) §2.3 Soundness and completeness
STATUS: <<**Theorem 2.3 ((P-sound); proved here).**>>
AUDIT: [x7-residual-audit-506.md](x7-residual-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with repairs**>>

ENTRY E34
NODE: X7' extended span-p arm, (P-complete) and promise certification on H7''^Q
LABEL: PROVED-AUDITED
NOTE: [x7-residual-506.md](x7-residual-506.md) §2.3 Soundness and completeness
STATUS: <<**Theorem 2.4 ((P-complete); proved here).**>>
AUDIT: [x7-residual-audit-506.md](x7-residual-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<correct modulo the audited imports at their stated scopes>>

ENTRY E35
NODE: X7' extended strip arm, (P-sound) and strip (P-complete)
LABEL: PROVED-AUDITED
NOTE: [x7-tail-506.md](x7-tail-506.md) §0. Verdicts
STATUS: <<**PROVED here** (Theorems 2.3-2.4)>>
AUDIT: [x7-tail-audit-506.md](x7-tail-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS** (Sec. 2)>>

ENTRY E36
NODE: X7' extended general single-cycle pair arm
LABEL: PROVED-AUDITED
NOTE: [x7-tail-506.md](x7-tail-506.md) §0. Verdicts
STATUS: <<**PROVED here conditionally** (Theorems 3.3-3.4)>>
AUDIT: [x7-tail-audit-506.md](x7-tail-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS** (Sec. 3)>>

ENTRY E37
NODE: X7' extended multi-cycle separation arm, (P-sound)
LABEL: PROVED-AUDITED
NOTE: [x7-multi-506.md](x7-multi-506.md) §2.2 Soundness
STATUS: <<**Theorem 2.2 ((P-sound) of the extended branch with the multi-cycle arm; proved here).**>>
AUDIT: [x7-multi-audit-506.md](x7-multi-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS** (Sec. 2)>>

ENTRY E38
NODE: X7' extended multi-cycle arm, (P-complete) on H7M^Q
LABEL: PROVED-AUDITED
NOTE: [x7-multi-506.md](x7-multi-506.md) §3. Completeness on the length-proportional home slice
STATUS: <<**Theorem 3.2 ((P-complete) on `H7M^Q`; proved here).**>>
AUDIT: [x7-multi-audit-506.md](x7-multi-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with repairs** XA1-XA4>>

ENTRY E39
NODE: part (iii) pair balance forces gcd(p, h-mp) > 1
LABEL: PROVED-AUDITED
NOTE: [x7-multi-506.md](x7-multi-506.md) §5.1 The obstruction
STATUS: <<**Theorem 5.1 (proved here).**>>
AUDIT: [x7-multi-audit-506.md](x7-multi-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS** (Sec. 6)>>

ENTRY E40
NODE: Psi_U accept-side (Q) chain
LABEL: PROVED-AUDITED
NOTE: [lean-506-guard-q5-506.md](lean-506-guard-q5-506.md) §Status
STATUS: <<Independent review: [lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md) §Verdicts -- **PASS with repairs R1-R3**; the module is independently audited (E40 `PROVED-AUDITED`).>>
AUDIT: [lean-506-guard-q5-review-506.md](lean-506-guard-q5-review-506.md) §Verdicts
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (repairs applied on this review branch); every packet item passes after the repairs.>>

ENTRY E41
NODE: Psi_U accept side at h = L: exact 2^-u completeness (sharper (Q) tail)
LABEL: PROVED-AUDITED
NOTE: [lean-506-guard-q6-506.md](lean-506-guard-q6-506.md) §Status
STATUS: <<**research note plus kernel-checked Lean module `AssemblyP1/Noisy5BLGuardQ6.lean`, PROVED-AUDITED** (independent review: [lean-506-guard-q6-review-506.md](lean-506-guard-q6-review-506.md) §Verdicts -- PASS with repairs R1-R2, documentation only)>>
AUDIT: [lean-506-guard-q6-review-506.md](lean-506-guard-q6-review-506.md) §Verdicts
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation only; repairs applied on this review branch); every packet item passes after the repairs.>>

ENTRY E42
NODE: Psi_U accept side (S) conjunct at L <= 17
LABEL: PROVED-AUDITED
NOTE: [lean-506-guard-q7-506.md](lean-506-guard-q7-506.md) §Status
STATUS: <<The concrete small-`L` test `Psi_{L-1}` is formalized in Lean and its completeness at `h = L` is proved (`AssemblyP1/Noisy5BLGuardQ7`, PROVED-AUDITED).>>
AUDIT: [lean-506-guard-q7-review-506.md](lean-506-guard-q7-review-506.md) §Verdicts
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (documentation only; repairs applied on this review branch); every packet item passes after the repairs.>>

ENTRY E43
NODE: Psi_U worst-case O(nL) runtime in a cost model
LABEL: OPEN
AUDIT: [lean-506-guard-q64-review-506.md](lean-506-guard-q64-review-506.md) §Overall
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-Q64-1..4, E43 stays OPEN**>>
NOTE: [lean-506-guard-q65-506.md](lean-506-guard-q65-506.md) §7. E43
STATUS: <<E43 stays OPEN. q65 re-threads RAM40 and RAM45-RAM52 at 3 <= u (following q64's RAM29-RAM37 re-thread): Noisy5BLGuardVUMChain40 proves e43_letter_total_runsW_any and e43_letter_total_boundW_any (costs 800008 (n L + 1), 800271 (n L + 1)), consuming e43_after_pre_runs_any; Noisy5BLGuardVUMChain45 proves e43_global_runsW_any (cost 803542 (n L + 1)); Noisy5BLGuardVUMChain49 proves e43_global_runsW_small_any (cost 803843 (n L + 1)), consuming e43_global_runsW_any; Noisy5BLGuardVUMChain50 proves e43_global_runsW1_any (cost 803542 (n L + 1)) and e43_global_runsW_small1_any (cost 803843 (n L + 1)); Noisy5BLGuardVUMChain51 proves e43_global_runsW_cond_any, e43_global_runsW_of_fit_any, e43_global_runsW_small97_any and e43_global_runsW_gate135_any (costs 803542 (n L + 1), 803843 (n L + 1), 803843 (n L + 1), 803843 (n L + 1)); Noisy5BLGuardVUMChain52 proves lGuard_runs_big_any (cost 400000 (n L + 1)), bigCode_runsW52_any (cost 800000 (n L + 1)), e43_runsW52_any (cost 800008 (n L + 1)), e43_global_runsW52_any (cost 803542 (n L + 1)), e43_global_runsW52_of_setup_any and e43_global_runsW_all_any (costs 803843 (n L + 1), 803843 (n L + 1)). All 16 theorems are registered in AssemblyP1.lean and the root AssemblyP1 builds. Still open: the originals still declare 6 <= u (raw census 67 occurrences in 24 guard modules); the sites not re-threaded to 3 <= u are 6 in 3 modules (RAM23 2 width diagnostics at u + 34, Layout 2, SampleSize 2), plus the existence of a feasible N for B > L (milestone 2), and the sample-size choice n >= 2^205 sampleSize L delta.>>
ENTRY E13
NODE: X8' middle-band branch R2
LABEL: OPEN
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §6.4 Per-obligation status
STATUS: <<The verified form is **OPEN**; the residual `R = {not WinSep, not (C), not (A)}` is **OPEN**; (P-sound) is **OPEN**>>
AUDIT: [x10-o2-eval-506-review.md](x10-o2-eval-506-review.md) §0. Verdicts
AUDIT-STATUS: <<AUDIT-STATUS (this audit, for E13 / O2 soft-score eval boundary): **PASS with repairs R-O2EV-1** (typo only, applied on this audit branch). O2 stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.>>

ENTRY E14
NODE: X8' on W_band
LABEL: PROVED-AUDITED
NOTE: [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md) §Status
STATUS: <<the (O0) clustering theorem on `WinSep` passes with the repairs in its section A.2>>
AUDIT: [middle-band3-audit-506.md](middle-band3-audit-506.md) §Summary of verdicts
AUDIT-STATUS: <<(O0) main theorem: two-pass clustering, `m <= n/U`, `O(nL)` work, error `2^-t` on `WinSep` | PASS with stated repairs>>

ENTRY E15
NODE: X8' on H_gamma3 (composed selector)
LABEL: PROVED-AUDITED
NOTE: [shared-verify-composition-506.md](shared-verify-composition-506.md) §0. Verdicts
STATUS: <<**PROVED with `C = 2 x 10^15`** (Theorem 4.4) on `R4 u W_R1 u H_gamma3`, and `C_BL = 3 x 10^14` on `H_V u H_ACAG^bal` at `B = L` (Corollary 4.5)>>
AUDIT: [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with minor caveats**: every constant recomputes>>

ENTRY E16
NODE: X9' near-full branch R1
LABEL: OPEN
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §6.4 Per-obligation status
STATUS: <<The verified form is **OPEN**; no branch covers all of `R1`>>
AUDIT: [x10-o3-claim-506-review.md](x10-o3-claim-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Independent audit `o3claimaudit-20261222` (2026-12-22), [x10-o3-claim-506-review.md](x10-o3-claim-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_claim_audit.py](verify_506_x10_o3_claim_audit.py), no shared code, standard library only, `OK` `307922` counted checks, `--mutate` `13` caught and `1` expected survivor, `16` further packet mutations with `10` caught and `6` explained survivors, `15` MB peak): item 1 **PASS** (the `g_1 < q` part of Claim S is proved: for `k >= q+1`, K-EDGE-STRAT extends K-EDGE to the stratum, and for `k < q`, CLAIM-S-LOW reduces the step-`q` E-system to the step-`g_1` one and applies the audited `q | k` result at `q' = g_1`; every proof line is re-derived and the case split is complete, with an independent scan `q <= 8`, `D0 <= 3`, all `rho`, all `k` giving `103690` stratum words and `22142` E-zero words with `0` failures); item 2 **PASS with repair** R-O3CL-1 (the `q | k` case at `L = G` is the audited `Z_G = locus(g_12)`, both certificates check out coefficient by coefficient (`cut_rho = -E_K`, `cut_rho = 2 sum E_s`), and the all-`L` strengthening is refuted exactly at `(2,2,17,2,16,01)` with `E_s = 0` for `s <= 13`, `cut_rho = 2` and `b = (-1,1,1,-1)` at `{0,1,17,18}`; the minimality scan is narrowed from "every admissible `L`" to the pinned `L <= G`); item 3 **PASS with repairs** R-O3CL-1, R-O3CL-2 (packet verifier rerun `OK`; my independent engine reproduces every packet pin -- `A 692`, `B 568`, `C 640`, `D 14` with `6` non-constant, `E 488/976`, `F 132/11470/622`, `G 36/600/72`, `H 408` -- and the `408` count is `(tuple, word)` evaluations, not triples); item 4 **PASS** (imports `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Lemma START-VANISH, Theorem K-EDGE, Corollary CLAIM-S-QK, Corollary CLAIM-S-BAND, Theorem D-ZERO, Theorem LOCUS-ZERO, Corollary Q2-COMPLETE and Theorem Z-RHO0 at their audited scopes in repaired form; `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` and `D-IND` are not used; no removed claim reintroduced: `LIMIT-FORCE(1)` is false and rotation arguments were refuted at `q = 6`); item 5 **PASS** (the failed approaches are recorded in Sec 10 and none is retried); item 6 **PASS** (`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom, `sorry` or `admit`; Claim S is not a leaf); item 7 **PASS** (counts pinned, every block failure fatal through `check`/`main`, exact integer comparisons, non-vacuous; the verifier's own `9/9` mutations are caught and of `16` further mutations `10` are caught while `6` survivors are explained as semantically equivalent assertions on the scanned family); item 8 **PASS** (the O3/E16 entry is labelled `UNAUDITED` for the packet, upgrades no label -- `O3` and `E16` stay OPEN -- and this `AUDIT-STATUS` is appended); `O3` stays **OPEN**>>

AUDIT: [x10-o3-fend-506-review.md](x10-o3-fend-506-review.md) §Residual risk / not claimed
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-O3FD-1 (boundary-lemma sufficiency wording + q=13 recomputation made explicit); O3/E16 remain OPEN.**>>
AUDIT-STATUS: <<Independent audit `o3periodaudit-20261223` (2026-12-23), [x10-o3-period-506-review.md](x10-o3-period-506-review.md) (audit verifier [verify_506_x10_o3_period_audit.py](verify_506_x10_o3_period_audit.py), stdlib only, no code reuse, default `OK`): item 1 **PASS with repair** R-O3PD-2 (E-ID-BAND/LIMIT-FORM/PERIOD/ID-CUT/S0-BOUND-STRONG/TAIL-LOCUS re-derived line by line; LIMIT-FORM side-condition wording clarified: `s+j < G-k` uses `G >= s+q+k`, `G-s-q+j < G-k` uses `s >= k`; conclusions unchanged); item 2 **PASS** (short end proved only on audited imports; no whole-c2/O3 closure; c=3 NOT STARTED; O3/E16 OPEN); item 3 **PASS** (audited/repaired imports only; LIMIT-FORCE(1) false not used; unrestricted periodicity refuted not retried; rotation not used; LIMIT-Z kept as conjecture; ID-CUT proved here); item 4 **PASS with repair** R-O3PD-1 (stale branch/commit metadata corrected; scope lock matches); item 5 **PASS** (packet verifier rerun default+`--mutate` `10/10` OK with pinned counts; independent audit verifier confirms A 6896/216952, B/C 2898/82782 sharp/nonperiod 112 at q<=8, D 330/12804/2609/1974, E 168 maxima (1,2,3,5,5,9,9) digest 1036796964742550547, F 120/120, G 79600, H 28880/33560/48624, mutations 5/5); O3 stays **OPEN**, E16 stays **OPEN**.>>

AUDIT-STATUS: <<Independent audit `o3middleaudit-20261223` (2026-12-23), [x10-o3-middle-506-review.md](x10-o3-middle-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_middle_audit.py](verify_506_x10_o3_middle_audit.py), no shared code, standard library only, big-integer pair-histogram engine cross-checked against the naive loop, `OK` in `4.7` s, `--mutate` `9/9`, `11.5` MB peak): item 1 **PASS** (the three-case split of Sec. 3 is re-derived and exhaustive -- the predicates `s <= k-q-1`, `k-q <= s <= k-1`, `s >= k` partition every `s >= 1` -- and every case checks, with `C2_s = 0`; in case A the two effective band ranges are `[G-k, G-s-q-1]` of length `k-s-q` and `[G-k, G-s-1]` of length `k-s`, the substitution `u = a+y+s` runs over all residues and gives `B_s = -RD(s)`, `C3_s = RD(s)`; in case B the first band sum is empty and the reindexing `c = j-q` of `C3` matches `-B_s` under `c = b+s`; in case C both band sums vanish since `s >= k` forces `x+s >= G` and `x+s+q > G-1`; the S0 bound is exact: `s0 = k + ((rho-k) mod q) in [k, q+k-1]`, ID-CUT gives `L_{s0} = -cut_k`, CUT-A-KERNEL gives `minperiod | gcd(q,k) < q` at a primitive `cut_k`-zero, a contradiction, so `LIMIT-FORCE` at `s0` and `S0 <= q+k-1`); item 2 **PASS with repair** R-O3MD-1 (the conflict is real: R-O3LZ-2/R-O3IC-1 and [x10-o3-period-506.md](x10-o3-period-506.md) §5.3 say CONJECTURE, while [x10-o3-revz-506.md](x10-o3-revz-506.md) §4.2 and its merged audit say PROVED, both inclusions; the resolution is that the CONJECTURE labels are stale -- all trace to R-O3LZ-2, written before Theorem REV-Z, and the period audit repeats the period packet's own scope -- and `LIMIT-Z` in full is PROVED, with no gap-map label changed and O3/E16 still OPEN); item 3 **PASS** (no whole-`c=2` closure claimed: the window `(G-2q+1)/2 < k < (G+2q-1)/2` stays OPEN; `c = 3` NOT STARTED; the refuted routes are recorded and unused -- LIMIT-FORCE(1), unrestricted periodicity at `q = 8`, rotation closure at `q = 6`, plain reversal and the set equality `Z_L(k) = Z_L(G-k)`, and the `S0 <= q+rho` bound beyond `k > q+rho` with the exact witness `(8,5,21)`, `S0 = 20 > 13`); item 4 **PASS with repairs** R-O3MD-2, R-O3MD-3 (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, docs and Python only, no Lean and no axiom/sorry/admit; branch metadata and two citations are repaired in the note, no theorem or count changed); item 5 **PASS** (packet verifier rerun default/deep/mutate all `OK` with every pin reproduced by my independent engine -- `A 2544/72000`, `B 27240` with cases `10832/9080/7328`, `C 278/19440/28864`, `D1 8424`, `D` maxima `3q-2` at `q <= 8`, sum `1720`, `k < q` maxima `1,2,3,5,5,9,9`, witnesses `S0(8,5,21) = 20`, `S0(8,4,21) = 4`, `E 214/188604/231040`, `F 1189236`). O3 stays **OPEN**, E16 stays **OPEN**.>>

**NOTE (2026-12-23, O3 mid-half packet; UNAUDITED).** [x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) §0 (exact verifier [verify_506_x10_o3_midhalf.py](verify_506_x10_o3_midhalf.py), default `OK` `1334` checks about `2.3` s, `6/6` semantic mutations detected, `13.6` MB peak) proves **Theorem MID-HALF**: for every `q >= 2`, `rho in [0,q)`, `k >= q+1` and every `p` in the union span `V_{g_1}+V_{g_2}` (over `R`), `sum_{j<q} M_j = cut_k/2 = W_0 - W_k`. The proof is Lemma MID-INV (the block sum is translation invariant), Lemma HALF-G1 (`Q = 0` on `V_{g_1}`), Lemma HALF-G2 (`Q = cut_k/2` on `V_{g_2}`) and the Fourier symbol argument on the span; it settles the merged Conjecture MID-HALF (R-O3MI-1) in its repaired range and in fact for every `k >= q+1`. Hence `S0 <= k-1` for `q ∤ k`, `k >= 2q+1` (Corollary MID-HALF-S0, one lag better than MID-LAG), and the middle window is covered for `2k <= G-q+1` (`2432` of `8803` pinned-sample instances, against `2300` for MID-COVER-LAG and `1078` for MID-COVER-S0). The sharpening `S0 <= k-q+g_2-2` stays **OPEN**: the exact `q = 12` data give the `g_2-2` lag maximum, and the block-equality, twisted-sum, `g_2`-periodicity and partial-sum routes are refuted exactly. No label is changed; `E16` stays `OPEN`; `O3` stays `OPEN`.

AUDIT-STATUS: <<Independent audit `o3midhalfaudit-20261223` (2026-12-23), [x10-o3-midhalf-506-review.md](x10-o3-midhalf-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_midhalf_audit.py](verify_506_x10_o3_midhalf_audit.py), no code reuse, standard library only, `OK` `111115` checks in `1.6` s, `14` MB peak): item 1 **PASS with repairs** R-O3MH-1, R-O3MH-3 (Theorem MID-HALF re-derived: BLOCK-SUM each term, HALF-G1 by summation by parts with `Pd` `g_1`-periodic, HALF-G2 with `h = 0`, `Delta`/`f` `g_2`-periodic and `k = rho (mod g_2)`, then the Fourier symbol argument on the span with `Ahat(1) = 0`; independently reproduced at `q <= 7` exhaustively and at the four `q = 12` pairs, plus an extension scan of `100896` `q = 12` span cases over every `k in [q+1,2q+1]`); item 2 **PASS** (the sharpening stays OPEN and is honestly reported; the fourth route row is ambiguous and unpinned, recorded as non-blocking); item 3 **PASS** (no `c = 2` closure, `c = 3` NOT STARTED, no refuted route retried); item 4 **PASS** (`O3`/`E16` stay OPEN, exactly `eps = 1/20`, no axiom/`sorry`/`admit`); item 5 **PASS with repair** R-O3MH-2 (packet verifier `OK 1334` checks, `6/6` mutations; Block B was vacuous and is now checked; the independent audit verifier reproduces the census `100/24`, the lag maximum `(2,4,4,2)`, `96` primitive union words, the refuted-route witnesses and the cover counts `8803/2300/2432/1078`); O3 stays **OPEN**, E16 stays **OPEN**.>>

ENTRY E17
NODE: X9' (P-complete) on W_R1
LABEL: PROVED-AUDITED
NOTE: [regime-r1-cover-506.md](regime-r1-cover-506.md) §0. Verdicts
STATUS: <<Self-check: (P-complete) on `W_R1` | **PROVED HERE** (Sec. 6.1)>>
AUDIT: [regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS with stated repairs** (same amplification repair; state the `VERIFY_u` interface)>>

ENTRY E18
NODE: X10' full-read branch R0
LABEL: OPEN
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §6.4 Per-obligation status
STATUS: <<after the `H_R1` branch above, that decoder half is open exactly on the remainder>>

ENTRY E19
NODE: X10' H_R1 slice branch
LABEL: PROVED-AUDITED
NOTE: [x10-decoder-506.md](x10-decoder-506.md) §0. Result
STATUS: <<**Theorem R12-C (proved here modulo imports; `P-complete` on `H_R1`).**>>
AUDIT: [x10-decoder-audit-506.md](x10-decoder-audit-506.md) §0. Verdict table
AUDIT-STATUS: <<uniform in `B >= L`, `delta` | **PASS**>>

ENTRY E29
NODE: X10' H_R1 slice (P-sound)
LABEL: PROVED-AUDITED
NOTE: [x10-decoder-506.md](x10-decoder-506.md) §0. Result
STATUS: <<**Theorem R12-S (proved here modulo imports; slice `(P-sound)`).**>>
AUDIT: [x10-decoder-audit-506.md](x10-decoder-audit-506.md) §0. Verdict table
AUDIT-STATUS: <<including outside `H_R1`; exact search for a wrongly accepted certificate | **PASS**>>

ENTRY E30
NODE: X10' slice {k* = 15} closed by out_inv16 (I16)
LABEL: PROVED-UNAUDITED
NOTE: [x10-decoder-half-506.md](x10-decoder-half-506.md) §Status
STATUS: <<**a new order-16 inversion branch** `out_inv16`/`check_inv16`, proved here to be promise-certified on the whole level-15 class>>
AUDIT: [x10-decoder-half-audit-506.md](x10-decoder-half-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<Theorem I16: order-16 channel inversion at exactly `1/20` | **PASS**>>

ENTRY E20
NODE: X10' guard half for |S|>L (Psi_long)
LABEL: PROVED-AUDITED
NOTE: [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §0. Result
STATUS: <<**Corollary SG-ALL (proved here from SG-LONG + imported SG-2L).**>>
AUDIT: [full-read-bl-guard-long-audit-506.md](full-read-bl-guard-long-audit-506.md) §Status
AUDIT-STATUS: <<Overall verdict: PASS with repairs (R-1, R-2, R-3 and the verifier items V-1, V-2); no FAIL>>

ENTRY E21
NODE: X10' Psi_U guard route
LABEL: REFUTED
NOTE: [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md) §0. Verdict
STATUS: <<the note's `C_506` version is refuted too>>

ENTRY E22
NODE: X10' decoder remainder
LABEL: OPEN
NOTE: [x10-decoder-506.md](x10-decoder-506.md) §7. What remains of `X10'`, exactly
STATUS: <<After Sections 4-6, `X10'` (both clauses on the full `H_10`) is open with the following exact remaining content at `L>=400`.>>
AUDIT: [x10-o4-law3-506-review.md](x10-o4-law3-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X3-1-R-X3-11 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

ENTRY E23
NODE: X10' slice (P-sound) at B=L
LABEL: OPEN
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §6.4 Per-obligation status
STATUS: <<(P-sound) is **OPEN** on the slice `B = L`>>
AUDIT: [x10-o5-gate-506-review.md](x10-o5-gate-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-GATE-1 (applied on this review branch); every packet item passes after the repair, and the universal O5 statement stays **OPEN**.>>

AUDIT: [x10-o5-s3ub-506-review.md](x10-o5-s3ub-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Independent audit `o5s3ubaudit-20261223` (2026-12-23). Verdicts: items 1-3,5-6 PASS; item 4 PASS with repair R-O5S3-1 (K_req bracket was misattributed to I-O3C and arithmetically inconsistent with the note's stated P,Sigma0,s by ~2.1e-10; repaired to the formula-derived self-consistent bracket, window end moved by 2.1e-10, obstruction unchanged). Independent verifier `verify_506_x10_o5_s3ub_audit.py` (own code, stdlib only, 369 checks, 0 failed) confirms constants/window/moment-freedom algebra and note pins. O5 stays **OPEN**; no milestone/lower bound claimed.>>

AUDIT: [x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Independent audit `o5s3nearaudit-20261223` (2026-12-23), [x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) §0. Verdicts: item 1 **PASS with repairs** R-O5S3N-1 (the T4 close-origin count 60 is not justified: the exact maximum is 89, mean 71.39 over the 9705 close pairs; repaired to the exact per-pair count, T4 <= 4.508355036005) and R-O5S3N-2 (the window end 0.068582396361 came from the 9-decimal Sigma0 display via R-O5S3-1; the exact-input value is 0.068582396570, as in R-O5O3C-3 and K_req-W_full = 0.246581820809); item 2 **PASS** (loose bound honestly reported, no closure); item 3 **PASS**; item 4 **PASS** (O5/E23 stay OPEN); item 5 **PASS with repair** R-O5S3N-3 (the packet verifier did not pin the T3/T4/total/S_3 displays; repaired, 40 checks). Independent verifier `verify_506_x10_o5_s3near_audit.py` (my own code, stdlib only, no shared code, two independently validated engines, 103 checks, 0 failed, 130 s): T1, T2_disjoint, NNSUM, NFCLOSE, FFFAR_sum, FFCLOSE_sum, the T3 count and every repaired display are reproduced exactly. O5 stays **OPEN**; no milestone or lower bound is claimed.>>

AUDIT: [x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Independent audit `o5massfixaudit-20261223` (2026-12-23), [x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md) §0. Verdicts: item 1 **PASS with repair** R-O5MF-1 (the fixed set `W(D)` of Theorem 2.2 is the union of the fixed alignment windows, not the 31-position span of Section 0; the equality `P[O_c | W(D)] = P(r_- + r_+ >= 16)` and the corollaries `min(1, sum_j prod_j)` and `kappa_C(c)` are correct); item 2 **PASS** (`|N(x) union N(y)| = 61 + cyc(x,y)`, `X <= 89` with exact max 89, min 30, mean 138575/1941, the attained sharp mass 1/60 and `M_16 = p_loc/57` are independently reproduced); item 3 **PASS with repairs** R-O5MF-2 (the close-origin mass factor 1/60 also needs the case where `c` lies inside a fixed alignment window: the fixed letter is then not `C`, so the probability is 0), R-O5MF-5 (the 0.011182... threshold assumes the `X`-weighted mean equals the unweighted mean, which the record does not determine; only `X >= 30` is rigorous) and R-O5MF-6 (the table displays are truncations; all strict conclusions are robust at 1e-9); the corrected `S_3 <= 0.22226520766780003` and the window end 0.068582396570... are reproduced exactly and do not close the window; item 4 **PASS** (O5/E23 stay OPEN, exactly eps = 1/20, no numpy, no axiom/sorry/admit); item 5 **PASS with repairs** R-O5MF-3 (the packet verifier's `prods` used the wrong anchor alignment `Z(s)` instead of `Z(s-j)`: its `sum_j prod_j = 16 mu*` is false for the actual `M_j`, whose sum is below `16 mu*` although its maximum is `mu*`; the verifier and the note's Proposition 2.5 proof sentence are repaired, 1018 checks) and R-O5MF-4 (the far maximum is attained on every far `c` in `[31,125]`, not only at 100 and 125). Independent verifier `verify_506_x10_o5_massfix_audit.py` (my own code, stdlib only, no repository module imported, 176 checks, 0 failed, 0.4 s): the union/run identity exhaustively, the conditional staircase against direct enumeration, and every exact `F1_140` value by two independent formulas (run sum and inclusion-exclusion) are reproduced. O5 stays **OPEN**; no milestone or lower bound is claimed.>>

ENTRY E24
NODE: (H_conn) connectivity hypothesis
LABEL: PROVED-AUDITED
NOTE: [x10-euler-conn2-506.md](x10-euler-conn2-506.md) §Status
STATUS: <<the connectivity form of `(H_conn)` is proved here (Theorem C, Section 4)>>
AUDIT: [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md) §0. Verdict summary
AUDIT-STATUS: <<**PASS with minor textual repair.**>>

ENTRY E25
NODE: E_15 Euler branch
LABEL: PROVED-AUDITED
NOTE: [x10-euler-506.md](x10-euler-506.md) §Status
STATUS: <<Theorem U (primitive form) and Theorem E are proved here modulo the recorded imports of Section 1 and the recorded `REFL` reading>>
AUDIT: [x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md) §0. Verdict summary
AUDIT-STATUS: <<**PASS with minor textual repair.**>>

ENTRY E26
NODE: VERIFY_u shared certificate verifier
LABEL: PROVED-AUDITED
NOTE: [shared-verify-composition-506.md](shared-verify-composition-506.md) §0. Verdicts
STATUS: <<**PROVED here** (Theorem 2.2, from the audited per-tag work bounds)>>
AUDIT: [shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md) §0. Verdicts
AUDIT-STATUS: <<**PASS**: the ten tag checks and the `(g,c)` core are each `O(nL)` under the shared envelope>>

ENTRY E27
NODE: shared (P-sound) certificate self-check
LABEL: OPEN
NOTE: [composition3-promise-506.md](composition3-promise-506.md) §5.2 Remark 3.3''
STATUS: <<(P-sound) is open for every branch (§6)>>
AUDIT: [lemmaw-mu-506-review.md](lemmaw-mu-506-review.md) §0. Verdicts
AUDIT-STATUS: <<items 1 **PASS with repairs** (Lemmas 2.1-2.4, Theorem 2.5 and the L=4..24 ratios independently recomputed; R-MU-6: the spectral remark is narrowed, R-MU-9); item 2 **PASS with repairs** (Theorem MU and gamma correct; R-MU-1: E20^2304 >= 10^1000, not >= 10; R-MU-2: margin 16.0048, not 16.0057; R-MU-3: gamma < 0.11092; R-MU-8: the numerical limit is not computed); item 3 **PASS with repairs** (Corollary 4.1 correct under (E-obs); R-MU-4: (E-obs) omitted in §0, the `n <=` line is an `N*`-interval statement, `<=` not `<`, explicit L >= 2880; the conclusion is confined to the mu-route, not Lemma W); item 4 **PASS with repairs** (Lemma 5.1 and the exact means correct; R-MU-5: B=L+1 and the order-2 pairs at L=4,5 overstate the uniform conclusion); item 5 **PASS** (O7 stays OPEN, E27 unchanged, Section 6 labelled open, scope lock respected); item 6 **PASS with repairs** (packet verifier reruns OK (10,426 exact checks) and is not vacuous overall, but one check does not test its claim and two guards would skip silently; independent audit verifier 10,676 exact checks, no shared code)>>
```

Further delimitation of E27 (2026-12-18, `o7sparse` packet; the label stays OPEN): the
multi-coordinate far-average criterion `(6.1)`, on which the shared `(P-sound)`
self-check depends, is not decided for large `L`; the width-`L` window-coordinate
form is excluded at the two-run pair for `L >= 594` (see the O7 entry and
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) §0).

Further delimitation of E27 (2026-12-22, `o7berry` packet; the label stays OPEN): at
the two-run pair the exact two-coordinate Berry-Esseen bound for the binding pair
`(B, A^L)` (anti5 Theorem 1 with repaired constants, exact 2-D moments) gives
`E_2D <= 2.08e-7` at `L = 465` and `2.39e-6` at `L = 20000`, excludes every
two-coordinate `(7/8,1/8)` witness there (`Pr_S >= 0.270` and `>= 0.977`), and
brackets the joint orthant mass at the orthant route's `ell*` in `[0.2300,0.2746]`
and `[0.9717,0.9932]` — it does not drop below `1/8` (see the O7 entry and
[x10-o7-berry-506.md](x10-o7-berry-506.md) §0). `(M0)` and `(6.1)` at `L = 20000`
stay OPEN; no uniform-in-`L` statement is proved.

Further delimitation of E27 (2026-12-23, `o7widthl` packet; the label stays OPEN): the fixed-finite-order FO-R/Span-R blindness mechanism does not extend to width-`L`/full-profile checks, because `K` is invertible (`q_x` determines `D_L(x)`, imported audited) and `C_506` is singleton-fibre, so distinct same-length in-class candidates have different read laws; order-growing union-bounded checks with `R(L) <= floor(L/8)` remain FO-R-blind for large `L`. A width-`L`/order-growing shared `(P-sound)` self-check therefore still needs a proved `B`-scaled statistical separation lemma uniform in `B,L,delta` at budget `C N*` (not profile-collision avoidance). (x10-o7-widthl-506.md §0.)

AUDIT-STATUS (o7widthl, 2026-12-23): <<Independent audit `o7widthlaudit-20261223` ([x10-o7-widthl-506-review.md](x10-o7-widthl-506-review.md) §0): overall **PASS** (no repairs; O7 remains **OPEN**, E27 keeps its label). Packet verifier rerun `OK x10-o7-widthl: 8367 checks`; independent verifier [verify_506_x10_o7_widthl_audit.py](verify_506_x10_o7_widthl_audit.py) `OK x10-o7-widthl-audit: 8366 checks` (stdlib only, no shared code). The boundary lemma is correctly narrowed: FO-R/Span-R blindness does not extend to width-`L`/full-profile checks, but this is not a soundness proof; the remaining obligation is a proved `B`-scaled separation lemma (S1-S3).>>

Further delimitation of E27 (2026-12-23, `o7proj` packet; the label stays OPEN): the whole `T(g)`-projection class (any decision depending only on `(N_w(Y): w in T(g))` and `n`, including BTAG and any support-count/likelihood statistic restricted to `T(g)`) fails `(P-sound)` or `(P-complete)` on the audited ZC two-run family at benchmark budget `C_0*N*(B,L,1/8)` (`L=19362`, `C_0<=10^12` pinned; same mechanism at the ZC threshold for every fixed `C_0`), by a zero-on-`T(g)` mass obstruction (deterministic error `>=3/4`, randomized `>=3/8`). This is a class boundary/obstruction, not a certificate; off-`T(g)`/projection-free information is necessary for this sparse-scale family, not shown sufficient. O7/E27 remain **OPEN**.

AUDIT-STATUS (o7proj, 2026-12-23): <<Independent audit `o7projaudit-20261223` ([x10-o7-proj-506-review.md](x10-o7-proj-506-review.md)): overall **PASS with repairs** (R-O7PR-1 audit artifacts/gap-map audit status only; no target-math change; O7 remains **OPEN**, E27 keeps its label). Target verifier rerun `OK (x10-o7-proj-506, 29 checks)` and `--mutate 37 checks`; independent verifier [verify_506_x10_o7_proj_audit.py](verify_506_x10_o7_proj_audit.py) `OK (x10-o7-proj-506 audit, 756 checks)` (stdlib only, no shared code). The T(g)-projection obstruction and ZC-family use are within audited scope; no projection-free certificate is claimed.>>

Further delimitation of E27 (2026-12-23, `o7off` packet; the label stays OPEN): the Hamming-neighborhood projection class `W_r(g)` (any decision depending only on `(N_w(Y): w in W_r(g))` and `n`, where `W_r(g)` is the Hamming `r`-ball around the noiseless support `T(g)`) fails `(P-sound)+(P-complete)` on the audited ZC two-run family at benchmark budget `C_0*N*(B,L,1/8)` (error level `1/4`, stronger than the `1/8` requirement) whenever `n*m*V_L(r)*(19/20)^L <= 1/4`: exact integer boundary `r<=131` at `C_0=1` and `r<=126` at `C_0=10^12` (the note states `r<=10` there, conservative). This contains the audited `T(g)`-projection class (`r=0`) and rules out the concrete `O(nL)` Hamming-1 check; it is a boundary lemma only, not a certificate. O7/E27 remain **OPEN**. (x10-o7-off-506.md §0.)

AUDIT-STATUS (o7off, 2026-12-23): <<Independent audit `o7offaudit-20261223` ([x10-o7-off-506-review.md](x10-o7-off-506-review.md) §0): overall **PASS with repairs** (R-O7OF-1--R-O7OF-4 verifier/bookkeeping only; no target-math change; O7 remains **OPEN**, E27 keeps its label). Target verifier rerun `OK (x10-o7-off-506, 61 checks)` and `--mutate` `OK (x10-o7-off-506, 70 checks, mutations included)` after the repairs; independent verifier [verify_506_x10_o7_off_audit.py](verify_506_x10_o7_off_audit.py) `OK (x10-o7-off-506 audit, 168 checks)` (stdlib only, no shared code). Theorem 1, Lemma 2 and Corollary 1 are correct and stay within the audited ZC/Z1/(PV) scope; the `W_r(g)` class is a genuine superset of the audited `T(g)`-projection class, and no projection-free certificate is claimed.>>

Further delimitation of E27 (2026-12-23, `o7agg` packet; the label stays OPEN): the ZC two-run pair has an exact endpoint-supported difference structure (`q_S - q_g` is supported on the read endpoints, Theorem 1); the 10-cell unordered endpoint aggregate (every cell has mass `>= 1/3600`) separates the ZC pair at `C_0 N*` with both errors at most `2^-95` at the pinned `L = 19362` (pair-level, not the uniform `(P-sound)`). Every per-read aggregate of a reversal-invariant feature - including the endpoint aggregate, `M_1` and the canonical `r`-mer aggregates - is blind on the in-class non-rotation family `ACAG A^{L-4}` vs `GAC A^{L-3}` (the audited reflection identity of b-gt-l-lemmaw2 §0), so none can be a shared `(P-complete)+(P-sound)` check. O7/E27 remain **OPEN**. (x10-o7-agg-506.md §0.)

AUDIT-STATUS (o7agg, 2026-12-23): <<Independent audit `o7aggaudit-20261223` (2026-12-23), [x10-o7-agg-506-review.md](x10-o7-agg-506-review.md) §0. Verdicts (target verifier `OK (x10-o7-agg-506, 27586 checks)` and `--mutate` `OK (x10-o7-agg-506, 27592 checks)`; audit verifier [verify_506_x10_o7_agg_audit.py](verify_506_x10_o7_agg_audit.py), `OK (x10-o7-agg-506 audit, 28768 checks)` with `--mutate`, no shared code): overall **PASS with repairs** (R-O7AG-1--R-O7AG-5; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`): item 1 **PASS with repairs** (Theorem 1 and Theorem 3 correct; R-O7AG-1: Theorem 2's `exp(-10^14)` soundness display is not uniform in `L` - at `L = 19` the exponent is 2389974 < 10^14, and `a > p` fails at `L = 29674`, so the theorem is restricted to the pinned instance; R-O7AG-2: Lemma 1's unordered upper bound is false - at `L = 2`, `x = AC`, `q_x({A,C}) = 65/72 > (19/20)^2`; R-O7AG-3: Lemma 2 needs the complement condition - at `L = 2`, `g = ACG`, `r = 1`, `W_1(g)` is all of `Sigma^2` except `TT`); item 2 **PASS** (ZC used only for scope/budget membership, J5 and PV at their audited scopes; R-O7AG-5: Theorem 3's general form is the audited Corollary R1 of b-gt-l-lemmaw2 §0 and is now cited); item 3 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 4 **PASS with repairs** (R-O7AG-4: the packet verifier's `[D]` used the clean window-endpoint law instead of Definition 1's noisy `q_g`; fixed with `n0 = 10^6` and the exact noisy masses, count unchanged; `[B]` pins only the ordered cells and only at `L = 19362`, both consistent with the repaired note)>>

AUDIT-STATUS (o7orient, 2026-12-23): <<Independent audit `o7orientaudit-20261223` (2026-12-23), [x10-o7-orient-506-review.md](x10-o7-orient-506-review.md) §0. Verdicts (target verifier after the repairs `OK (x10-o7-orient-506, 149962 checks)` and `--mutate` `OK (x10-o7-orient-506, 149967 checks, mutations included)`, counts unchanged; audit verifier [verify_506_x10_o7_orient_audit.py](verify_506_x10_o7_orient_audit.py), `OK (x10-o7-orient-506 audit, 14970 checks)`, no shared code): overall **PASS with repairs** (R-O7OR-1--R-O7OR-6; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`): item 1 **PASS with repairs** (Theorems 1-4 correct at their stated scopes; R-O7OR-2: Theorem 4(iii)'s expansion display is for `f_s`, not `f`; R-O7OR-4: Corollary 5 reworded and the §6 table row clarified - Theorem 3 obstructs endpoint-based statistics of any orientation; R-O7OR-6: §7's "the full read laws of `x` and `rev(x)` do differ there" is not true in general, exact case `h = 4`, `L = 3`, `x = ACAG` where `rev(x)` is a rotation; the boundary is not claimed as a closure); item 2 **PASS with repairs** (ZC/agg/off/proj/sep facts used at their audited scopes; R-O7OR-1: Remark 4.3 dropped the complement condition of the repaired o7agg Lemma 2 - at `L = 2`, `g = ACG`, `r = 1`, `W_1(g) = Sigma^2 \ {TT}` and the endpoint statistic is a `W_1`-projection; R-O7OR-3: the (ZC) import is narrowed to `C_0 <= 10^12` at `L = 19362`, the audited pin; no retry of `T(g)`/`W_r(g)`-projection, `BTAG`, Lemma SEP, fixed-order or sub-`L/8` classes); item 3 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`; the recommendation of interior coordinates with mixed orientation is honest); item 4 **PASS with repairs** (R-O7OR-5: two inert checks replaced by a nonzero off-diagonal count pin and a full-read-law-difference check, counts unchanged; the mutation block is semantic, not source mutation)>>

**Interior coordinates: antipodal membership for every even h, ordered 2-mer separation at `C N*`, ZC interior mean-blindness (2026-12-23, `o7interior` packet; unaudited; the label stays OPEN).** [x10-o7-interior-506.md](x10-o7-interior-506.md) §0 (exact verifier [verify_506_x10_o7_interior.py](verify_506_x10_o7_interior.py), `OK (x10-o7-interior-506, 5154 checks)` and `OK (x10-o7-interior-506, 5163 checks, mutations included)`, under 1 s at 28 MB, no shared code) takes the interior-coordinate recommendation of the o7orient audit. Proved: for every even `h >= 6`, `L = h/2+1`, the antipodal pair `x = A^{h-2}CG`, `g = rev(x)` is in `C_506(L)` in two distinct classes (Theorem 1; previously verified only at `h = 6, 8`). The ordered adjacent-pair aggregate `V_ord` (16 ordered cells, mass `>= 1/3600` under every read law, `O(nL)`) separates the pair at the benchmark budget: the exact cell gap is `196/(225h)`, and at `n = C_0 4h^4(h+3) >= C_0 N*(h,L,1/8)` the separation holds for every even `h <= 59471`, with both errors at most `2^-95` at the pinned `h = 38722` (the `a > p` boundary is exactly `h = 59472`; R-O7IN-2), while every endpoint-based statistic is blind there (o7orient Theorem 3). At ZC the same aggregate is mean-blind: every ordered `r`-mer feature with `r <= L-1` has zero mean difference (Theorem 4), so ZC still forces an endpoint component; the conjunction `V_ord and V_end` is `(P-complete)+(P-sound)` at both stress instances (Theorem 5, pair-level). At `B = L` the reversal pair is separable at `C N*` with `C = 2 x 10^14` (Corollary 6). Not a shared `(P-sound)` certificate; O7/E27 remain **OPEN**.

AUDIT-STATUS (o7interior, 2026-12-23): <<Independent audit `o7interioraudit-20261223` ([x10-o7-interior-506-review.md](x10-o7-interior-506-review.md) §0): overall **PASS with repairs** (R-O7IN-1--R-O7IN-5; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`). Target verifier rerun `OK (x10-o7-interior-506, 5154 checks)` and `--mutate` `OK (x10-o7-interior-506, 5163 checks, mutations included)` after the repairs (counts unchanged); independent verifier [verify_506_x10_o7_interior_audit.py](verify_506_x10_o7_interior_audit.py) `OK (x10-o7-interior-506 audit, 6976 checks)` (stdlib only, no shared code). R-O7IN-1: the soundness Chernoff exponent has no `(L-1)` factor (the exact value at the pin is `3.37 x 10^16`, so the pin is `E >= 10^16`, not `10^20`; the `2^-95` conclusion survives); R-O7IN-2: the `2^-95` error is pinned only at `h = 38722` (and at `B = L` on `[59,1200]`), not for every even `h <= 59471`; R-O7IN-3/R-O7IN-5: Theorem 1 proof prose and Theorem 3 wording; R-O7IN-4: the `L = 19362` pin uses Corollary 6's `n = 2^20 L (t+2)`.>>

**Combined coordinates: exact read-law ratio for the `B = L` reversal pair, `O(1)` reads do not separate (2026-12-23, `o7combined` packet; unaudited; the label stays OPEN).** [x10-o7-combined-506.md](x10-o7-combined-506.md) §0 (exact verifier [verify_506_x10_o7_combined.py](verify_506_x10_o7_combined.py), `OK (x10-o7-combined-506, 15579 checks)` and `OK (x10-o7-combined-506, 15587 checks, mutations included)`, about 47 s at 24 MB, no shared code) takes branch (b) of the o7interior audit's next packet. For the `B = L` reversal pair `x = A^{L-2}CG`, `g = rev(x)` (both in `C_506(L)` for `L >= 3`): the exact read-law ratio is `q_x(y)/q_g(y) = T(y)/T(rev y)` with `T(y) = sum_j 57^{-[y_j=A]-[y_{j+1}=A]+[y_j=C]+[y_{j+1}=G]}` (the `A`-count cancels; Lemma 2.2), `E_x[T-T^rev] = 36264704/12825` independent of `L` (Lemma 3.1), and `KL(q_x||q_g) <= 3249^2 E_g[(T-T^rev)^2]/L^2 <= 1.06 x 10^16/L` (Theorem 4.2, Lemma 4.3). Hence `n KL -> 0` for `n = o(L)`: no `o(L)` reads - in particular no `O(1)` reads - separate the pair (Corollary 4.4), which answers the open question of o7interior Remark 6.1 negatively and is consistent with the audited `2^20 L (t+2)`-read separation (Corollary 6 there). The exact KL is pinned at `L = 3..9` (`6.130995, 6.010866, 6.000537, 5.988037, 5.975672, 5.963393, 5.951200`) and `Var_g(T-T^rev) = 2aL + c_0` exactly at `L = 4..9`; the reduction is `B = L`-specific (the ratio is not pair-class at the antipodal or ZC instances). A matching lower bound and the exact limit stay **OPEN**; O7/E27 remain **OPEN**.

AUDIT-STATUS (o7combined, 2026-12-23): <<Independent audit `o7combinedaudit-20261223` ([x10-o7-combined-506-review.md](x10-o7-combined-506-review.md) §0): overall **PASS with repairs** (R-O7CO-1--R-O7CO-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`). Target verifier rerun `OK (x10-o7-combined-506, 15579 checks)` and `--mutate` `OK (x10-o7-combined-506, 15587 checks, mutations included)` after the repairs (counts unchanged); independent verifier [verify_506_x10_o7_combined_audit.py](verify_506_x10_o7_combined_audit.py) `OK (x10-o7-combined-506 audit, 27374 checks)` (stdlib only, no shared code). The exact `B = L` ratio, the mean constant, the `1/L` KL bound, the finite table and the no-`o(L)`-reads conclusion are correct; R-O7CO-2 corrects the Lemma 4.3 display constants (the `2.8 x 10^7` conclusion stands), R-O7CO-1 the reflection step, R-O7CO-3 the budget-comparison range and R-O7CO-4 the `[C]` verifier bound.>>

NOTE (o7klbound, 2026-12-23; unaudited; the label stays OPEN): [x10-o7-klbound-506.md](x10-o7-klbound-506.md) §0 (exact verifier [verify_506_x10_o7_klbound.py](verify_506_x10_o7_klbound.py), `OK (x10-o7-klbound-506, 6044 checks)` and `OK (x10-o7-klbound-506, 6051 checks, mutations included)`, about 6 s at 19 MB, no shared code) supplies the matching lower bound recommended by the o7combined audit. With `E_i[T-T^rev] = a = 36264704/12825` for every hidden rotation `i` and a 5-colouring of the read cycle, the sub-Gaussian mgf bound `E exp(t(z-Ez)) <= exp((5/2)57^4 L t^2)` gives `KL(q_x||q_g) >= 2a^2/(5·57^4 L) >= 1/(4L)` (Theorem 4.1), against the audited upper bound `1.06 x 10^16/L`. Hence `KL = Theta(1/L)` for this pair and `Theta(L)` reads are necessary and sufficient (`n = o(L)` fails; `n = 40L` gives sum error `1/8`, Corollary 5.1). The exact limit constant stays OPEN; the mean-difference route is empty at ZC (`E_S[z] = E_g[z] = 0`) and does not transfer to the antipodal family (`E_i[z]` is not constant there). O7/E27 remain **OPEN**.

AUDIT-STATUS (o7klbound, 2026-12-23): <<Independent audit `o7klboundaudit-20261223` ([x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md) §0): overall **PASS with repairs** (R-O7KL-1--R-O7KL-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`). Target verifier rerun `OK (x10-o7-klbound-506, 6044 checks)` and `--mutate` `OK (x10-o7-klbound-506, 6051 checks, mutations included)` after the repairs (counts unchanged); independent verifier [verify_506_x10_o7_klbound_audit.py](verify_506_x10_o7_klbound_audit.py) `OK (x10-o7-klbound-506 audit, 5718 checks)` and `5726` with `--mutate` (stdlib only, no shared code). The 5-colouring/Hoeffding/Hoelder mgf bound, the Donsker-Varadhan constant `2a^2/(5·57^4 L) >= 1/(4L)` and the pair-level `Theta(L)` statement are correct; R-O7KL-1 corrects the sum-error limit wording, R-O7KL-2 the budget pin (`40L`, not `20L`), R-O7KL-3 the Lemma 3.2 case list and R-O7KL-4 the "no statement at ZC/antipodal" wording (it is "no lower bound"). The variance-aware Freedman/Bernstein route and the pair-count expansion are not attempted and stay future work.>>

NOTE (o7variance, 2026-12-23; unaudited; the label stays OPEN): [x10-o7-variance-506.md](x10-o7-variance-506.md) §0 (exact verifier [verify_506_x10_o7_variance.py](verify_506_x10_o7_variance.py), `OK (x10-o7-variance-506, 6528 checks)` and `OK (x10-o7-variance-506, mutations included: 9 caught)`, about 4 s under a 1.5 GB limit, no shared code) takes the variance-aware refinement recommended by the o7klbound audit. For the `B = L` reversal pair the exact variance is `Var_x[z] = 2aL + c_0`, `c_0 = 195452779741184/164480625`, for every `L >= 4` (Lemma 2.2), and Bennett per block with a two-class Hoelder step gives the mgf bound with `C_L <= kappa L + lambda`, `kappa = 73870048/12825` (Theorem 4.1). Hence `KL >= c/L` with `c >= a/8 = 353.457...` for every `L >= 8000`, `c >= a/4 = 706.914...` for every `L >= 12000`, and `liminf c >= a^2/kappa = 1388.169...`, against the audited `1/4` (o7klbound). The exact limit stays **OPEN**. For the antipodal family `E_i[z]` is `a` or `0` (half each) and `Var_i[z]` lies in `[2aL, 2aL+c_0]` for `h = 6..30` (verified finite); conditionally on the all-`h` variance bound `c_anti -> a^2/(4 kappa) = 347.04...`. O7/E27 remain **OPEN**; no milestone-2 claim.

AUDIT-STATUS (o7variance, 2026-12-23): <<Independent audit `o7varianceaudit-20261223` ([x10-o7-variance-506-review.md](x10-o7-variance-506-review.md) §0): overall **PASS with repairs** (R-O7VA-1--R-O7VA-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`). Target verifier rerun `OK (x10-o7-variance-506, 6528 checks)` and `--mutate` `OK (x10-o7-variance-506, mutations included: 9 caught)` after the repairs (counts unchanged); independent verifier [verify_506_x10_o7_variance_audit.py](verify_506_x10_o7_variance_audit.py), `OK (x10-o7-variance-506 audit, 5576 checks)`, no shared code. Item 1 **PASS with repairs** (the exact variance `Var_x[z] = 2aL+c_0`, the Bennett-per-block mgf bound and the Donsker-Varadhan chain are correct; R-O7VA-1: the antipodal conditional proposition needs the block-variance sum, not `Var_i[z]`, as its hypothesis; the Freedman/conditional-variance route is recorded as not attempted); item 2 **PASS with repairs** (old `1/4` vs new `a/8`, `a/4`, `liminf a^2/kappa = 1388.169...` re-derived; R-O7VA-7: the verifier's `9/16` antipodal constants are replaced by the note's `a^2/(4kappa) = 347.04...` and by `a^2/(4R_0^2) < 1/4`); item 3 **PASS** (ZC means recomputed as zero, no Definition P/V label changes since no certificate is built, benchmark budget `C_BL N* > 6.9 x 10^11`, no ruled-out class retried); item 4 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 5 **PASS with repairs** (counts pinned and blocks substantive; R-O7VA-3: the block-variance helper counted zero covariances at distance two; R-O7VA-4: the sampled `t` was outside the mgf range; R-O7VA-5: the limit pin used `4R_0` instead of `beta`; R-O7VA-6: a tautological `c_0` check).>>

NOTE (knownb audit, 2026-12-23; no label changed): [knownb-506.md](knownb-506.md) (the `B`-known variant of M2, exact verifier [verify_506_knownb.py](verify_506_knownb.py), `OK: 16708 exact checks passed` and `12/12` semantic mutations caught, about 12 MB) is independently audited in [knownb-506-review.md](knownb-506-review.md) §0. Verdicts: overall **PASS with repairs** `R-KNB-1..8`; the dependency statuses it quotes are this map's labels (`X7'` `E10`, `X8'` `E13`, `X9'` `E16`, `X10'` `E18` with `E20`/`E22`/`E23`, all OPEN or as recorded), no leaf is upgraded, and milestone 2 is not complete. With `B` known, `X1'`, `X5(5)`/`O8` and the `B_hat` search are not needed (Proposition R item (a) with `N~ = N*`, `K = 1`); the four full-home obligations `X7'`-`X10'` are exactly what remains. The conditional constant table is at the shared-verify envelope of the fitting branches (not universal: `ADM` has `c_q = 10^18` and `C_0 = 2^205`), and the `2^4149` line is the short-read composition's merged upper bound. Independent audit verifier [verify_506_knownb_audit.py](verify_506_knownb_audit.py) (`OK: 30544 exact audit checks passed`, `15/15` audit mutations, standard library only, no shared code, about 9 s and 12 MB).



## 3. Open leaves

Each leaf is a node labelled OPEN (or CONDITIONAL) in §2, except O6,
which is closed (E24 is PROVED-AUDITED). "Ruled out" lists
method-class obstructions only: a failed route is not a lower bound, and no
general word-RAM lower bound is known or claimed for any leaf.

### O1. `X7'` on the general dense-intermediate regime `R3` (E10)

**Statement.** For every `L >= 2` and `S in H_7 = {S in C_506 : K <= |S| < K4}`
(with `B >= |S|`), an `O(nL)` length-blind branch `out_7` with a certificate
accepted by a fixed `VERIFY_u`, `(P-complete)` at `N_7(B,L,u) <= c_7 N*(B,L,2^-u)`
and `(P-sound)` at `C_{0,7} N*(B,L,2^-u)` for every truth `|S| <= B`.

**Slice.** `R3 = {K <= h < K4}`, all `B >= h`; the source proofs are for
`L >= 400`.

**Already ruled out.** The monotone-lap certificate is `h`-correct only on
`(D)+(A)-(E)` (E11). At `Q = 2` the branch is promise-certified on `H7^2`
(E12, E28), but `Q >= 3` exceeds the `G`-envelope on the displayed sufficient
condition (long-read-soundness §0) (historical: the `G`-route sufficient
condition only; superseded for fixed `Q` by E31/E32 below). No correct
general branch is known, and under the old Definition 3.1 interface the
regime is refuted modulo the `R2` existence repair (composition3 §6.1).

**Audited progress, not a closure (2026-12-13, X7' fixed-Q packet).** The
note [x7-q3-506.md](x7-q3-506.md) proves, and the independent audit
[x7-q3-audit-506.md](x7-q3-audit-506.md) §0 passes with repairs R1-R5
(applied in the note; audit verifier
[verify_506_x7_q3_audit.py](verify_506_x7_q3_audit.py), 109 exact
checks), that for every fixed `Q >= 1`, `out_7^{(Q)}` is
promise-certified on `H7^Q` under tag 0 with
`C_{0,7}(Q) = 52500 C_Q(Q)` (least absorption constant;
`C_Q(2) = 626502316`, `C_Q(3) = 22548731222`, recomputed exactly) and
`c_7(Q) = 105000 C_Q(Q)`, in worst-case `O_Q(nL)` work. Scheduling is
by the `c_q` route (no `G` enlargement; the `C_Q < G` condition is a
sufficient condition for the alternative `G` route only): in the
cited selector (x9-word-soundness §6), every `Q <= 1021` (exact
maximum) fits the unchanged final constant `C = 2^4149`, and every
fixed `Q` fits with the explicit `C(Q)`. No shared self-check is
needed or used (`Psi^sharp` rejects every home output, `|g| = h >= K
> L`); O7 is unchanged. Inside the home slice `{L>=400} cap R3` the
residual after all finite `Q` is exactly `Res400` (x7-q3 §6.1 as
repaired): the `not (D)` part (characterized, uninstantiated) and
the part satisfying `(D)` but failing `(A)`, `(B)`, `(E)` with some
`p in P(S)`, `4p+2 > L` (instantiated at `L=400`, `p=201`, x7-q3
§7.6). Constants grow like `Q^2 16^Q`, so growing `Q` through
`(C_Q)` admits no absolute constant by this route (obstruction for
this route only; no general lower bound). O1 as stated stays
**OPEN** on `Res400`.

**Audited progress, not a closure (2026-12-13, span-`p` residual
packet).** The note [x7-residual-506.md](x7-residual-506.md) adds a
fine-stage span-`p` arm to the tag-0 branch: a mismatch pattern at
distance `p = lcm` of the varying heavy cycles (saturated at `L`),
which annihilates every varying cycle (constant `d_H`, mean `d/h`),
and proves (Theorem 4.1 there) that on `R3` the first dense clause of
`(D)` may be replaced by the explicit runtime guard `D <= n/4`
(training guard from `h >= K`, `C >= 122880`). The independent audit
[x7-residual-audit-506.md](x7-residual-audit-506.md) §0 passes with
repairs R1-R10 (applied in the note; audit verifier
[verify_506_x7_residual_audit.py](verify_506_x7_residual_audit.py), 92
exact checks): extended branch promise-certified on
`H7''^Q = {L>=400, K<=|S|<K4, 4^L <= 92160|S|^4/L, and (A) or (B) or
(C_Q) or (E) or lcm P(S) <= 127L/128}` (E33, E34), with
`K' = 2^14`, `C' = 1252698796`, `C_eff = max(C_Q(Q), C')`,
`C_{0,7}^{eff} = 52500 C_eff`, `c_eff = 105000 C_eff`, worst-case
`O(nL)`, scheduled unchanged under `C = 2^4149` for `Q <= 1021`.
`H7^Q` is contained in `H7''^Q`; the extension adds the `Res400`
instance at `L=400, P={201}` (and its `not (D)` sibling, via the
`(D)`-guard replacement) and every home-slice truth with
`lcm P(S) <= 127L/128` or with an arm and `D <= n/4`.
Inside `{L>=400} cap R3` the residual after the extended branch is
exactly: `lcm(varying) > 127L/128` with no arm `(A),(B),(C_Q),(E)`
(in particular every varying `p > 127L/128`, including `p >= L` where
no distance-`p` pattern fits a read, and single-period `p <= h/7`
nontrivial by Remark 5.1 of the note), union `not (D)` with
`D > n/4`. Exact obstructions are recorded for the named methods
only (`(C_Q)` construction at `p > L/2`, the `(E)` large-gap argument
at `p^2 < L V^L`, count-one pinning, the full-window pattern at
`p >= L`, the deterministic-`z` interface). O1 as stated stays
**OPEN** on that residual.

**Audited progress, not a closure (2026-12-13, tail packet).** The
note [x7-tail-506.md](x7-tail-506.md) (independently audited in
[x7-tail-audit-506.md](x7-tail-audit-506.md) §0, PASS with repairs
RA1-RA6 applied there; audit verifier
[verify_506_x7_tail_audit.py](verify_506_x7_tail_audit.py), 80 exact
checks; the note's own [verify_506_x7_tail.py](verify_506_x7_tail.py)
passes) adds two fine methods inside the same tag-0 branch. Strip arm at
`L0<=L-1` with runtime guard `Delta>127L/128`, selecting the nearest
eligible mean at tolerance `d Delta/(2U^2)`: `(P-sound)` at
`52500 C_eff` for every truth, and `(P-complete)` on strip territory, in
particular every `P(S)={p}` with `127L/128<p<L` (instance
`L=400, p=398, d=397`). General degree-`<=2` letter/pair arm with exact
numerator `N_P=|p d_h-e_P h|`: `(P-sound)` for every truth and
`(P-complete)` for single-varying-cycle truths with
`N_P^2>=14336 L/C'` (instances `L=400, p=799` with `N_T=318801`, and
random `L=400, p=2000` with best letter `N=46400`). Scheduling is
unchanged (`Q<=1021`, `C=2^4149`). Part (b) (`not (D)`, `D>n/4`) is
characterized by `h^4<4DL/(C_eff u)` (up to the integrality of `n`), the
range above `K` is nonempty for all `L>=400` at `u=3`, and the
`L=400, p=201` instance at `m_K=81374`, `h=16356573` has `not (D)` and
`D>n0` at `n0=N_7(h,400,3)`; no decoder for that range is proved. What
remains inside `{L>=400} cap R3` at `n>=N_7` with `D<=n/4`:
`J>=2` with `lcm>=L`; `J>=2` with `L0<=L-1` and `Delta<=127L/128`;
`J=1` with `p>=L` and all degree-`<=2` numerators sub-threshold;
`D>n/4` at the given `n`. (`L<400` is not part of the residual: the
`SHORT` tag 10 is promise-certified on `R0 u R1 u R2 u R3` at `L<400`,
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) §2.)
O1 as stated stays **OPEN** on that residual.

**Audited progress, not a closure (2026-12-13, multi-cycle packet).**
The note [x7-multi-506.md](x7-multi-506.md) (independently audited
in [x7-multi-audit-506.md](x7-multi-audit-506.md) §0. Verdicts, PASS with
repairs XA1-XA4 applied there; audit verifier
[verify_506_x7_multi_audit.py](verify_506_x7_multi_audit.py), 104 exact
checks; the note's own [verify_506_x7_multi.py](verify_506_x7_multi.py)
passes) adds a third fine method inside the same tag-0 branch: a
multi-cycle separation arm over the tail letter/pair family with the
exact guard `m (d_H H' - d_H' H)^2 >= 256 Var_P (H H')^2` and strict
monotonicity of the candidate means. It is `(P-sound)` for every truth at
`52500 C_eff` (the guard gives 2-tolerance separation, Chebyshev gives
`1/64` per group, and no truth property is used beyond `h` eligible on
`E`), and `(P-complete)` on `H7M^Q` for length-proportional patterns with
`N_P(S)^2 >= 14336 L/C'` (Theorem 3.2; the audit repaired the missing
`J=1` condition on the general single-cycle clause, XA3). Three `L=400`
instances with two heavy cycles (`400/400` via letter `A`, `399/400` and
`57/7` via letter `T`, all exact numerators `399`) are verified finite;
the audit notes that `J` (varying cycles) is data-dependent, so they
exercise the multi-cycle arm only when `J=2` (XA2; for `J=1` the general
arm's numerators are `39900`, `159201`/`159600`, `22743`/`2793`). For
part (iii), pair balance of a `J=1` truth `S = C^m W` forces
`gcd(p, h-mp) > 1` (Theorem 5.1), hence at `L <= 87381` every
pair-balanced `J=1` truth has the shared factor (Corollary 5.2, using the
audited RA2 cutoff). Remaining: `gcd > 1` (existence at `L >= 400` open),
`L > 87381` sub-threshold non-balanced truths, and part (iv) `D > n/4`
untouched. O1 stays **OPEN**.

**Audited progress, not a closure (2026-12-14, x7-balance packet).**
The note [x7-balance-506.md](x7-balance-506.md) is independently
audited in [x7-balance-audit-506.md](x7-balance-audit-506.md) §0 (PASS with
repairs R1-R3 applied there; audit verifier
[verify_506_x7_balance_audit.py](verify_506_x7_balance_audit.py), all exact
checks pass; the note's own [verify_506_x7_balance.py](verify_506_x7_balance.py)
passes). It proves, for part (iii), that pair balance gives
`p/gcd(p,w) | M_t(C)(a,b)` at every lag `t < L` with at most `gcd(p,w)`
positive entries per lag (Theorem 2.1); that the period-`p/q` descent from
divisibility alone is obstructed by a length-14 word (352 subsets of
`Z_14` with all-even lag counts vs 128 `+7`-invariant, Proposition 2.2);
and that in the template class (all markers of one base letter at circular
gaps `>= L` in both `C` and `S`) pair balance + primitivity + `h > p`
excludes singleton fibre at every `L >= 2` (Theorem 2.5, flower-graph
loops/excursions). An explicit pair-balanced word at `L = 400` with an
explicit second fibre element `(A^400 T)^3` is verified finite, so it is
not in `C_506`. The extended census is finite evidence only (697690
`(C,W,m)` tuples, 216 pair-balanced, all `L = 3`, 156 template, 60
non-template, 0 singleton). Non-template pair-balanced singleton
existence at `L >= 400` stays **OPEN**. For part (b), Lemma 4.1 improves
the variance `+1` to `+1/4`, the per-group failure is `1/15` under the
guard `m N_P^2 >= 60 Var U^4`; the strengthened single-cycle method is
`(P-sound)` at `52500 C_eff` for every truth, and `(P-complete)` at
`N_P(S)^2 >= 560 Var L/C'`, so `N_P >= 1` suffices for letter patterns up
to `L <= 8947844` and for any searched pattern up to `L <= 431969`
(Corollary 4.4, exact cutoffs). Sub-threshold truths beyond these cutoffs
stay **OPEN** (the majority-shape and triangle-bound joint-pattern routes
are obstructed for those methods only). For part (iv), direct
per-candidate sparse inversion costs `>= (2L-1) n1 L` with probability
`>= 99/100` on the ring family (method obstruction only, at the `C'`
scale: the part-(iv) range at `n >= N_7` needs `N_7 < 4D`, see R2), so
the sparse coarse stage stays **OPEN**. Scheduling unchanged: tag 0, no
new selector call, `Q <= 1021`, `C = 2^4149`. O1 as stated stays
**OPEN**.

**Progress, not a closure (2026-12-15, x7-sparse packet).**
The note [x7-sparse-506.md](x7-sparse-506.md) (independently audited in
[x7-sparse-audit-506.md](x7-sparse-audit-506.md) §0. Verdicts, PASS with
repairs R1-R3 and the scope finding F1; exact verifier
[verify_506_x7_sparse.py](verify_506_x7_sparse.py), 16093 checks)
strengthens the part-(iv) obstruction of the x7-balance entry above.
For the class `S` of coarse stages implementing the monotone interface
by exact per-candidate full-scan inversion — with **arbitrary**
candidate generation (any list, even `C = A`, generation cost free) —
it proves (Theorem 2.1 there) cost `>= s n1 L` with probability
`>= 127/128 >= 99/100` at `u = 7` on the explicit family
`S_L = B B G^{L-1}` (`B` binary de Bruijn of order `l'`, `p = 2^{l'}`,
`s = p + 2L - 2 >= K/3`): ratio to `nL` at least `K/9`, exponential in
`L`, against the linear `(2L-1)/3` of Proposition 5.1 (which fixed
`C = Cobs`). The family is in `C_506 cap R3` with `not-(D)` (forced-walk
singleton fibre; part-(iv) range nonempty at the `C'` scale for all
`L >= 400`). Pruning to `O(1)` candidates before inversion is
impossible inside `S`. Subset-truncation shared evaluators have
error `> tol` at the constant input for `k <= L/16` (all-input
evaluators only; no read-model obstruction, x7-sparse Sec. 3.2);
level-`l` sketch support identification is proved inside `O(nL)`
(completion open).
Shared-structure exact evaluation in amortized `o(n1L)` per candidate
is outside `S` and **not** obstructed; part (iv) in general stays
**OPEN**. No selector change (`C = 2^4149` unchanged). O1 as stated
stays **OPEN**.

**Progress, not a closure (2026-12-15, O1 arm-union packet).**
The note [x7-o1-arm-506.md](x7-o1-arm-506.md) (independently audited in
[x7-o1-arm-review-506.md](x7-o1-arm-review-506.md) §0. Verdicts, PASS with
repairs R1-R4; exact verifier
[verify_506_x7_o1_arm.py](verify_506_x7_o1_arm.py), 72
checks) shows that the tag-0 arm union is **not** `(P-complete)` on `Res*`
and settles the pair-balanced `J = 1` risk positively. At `L = 400`,
`p = 401`, `C = A^397 C A C C`, `W = A^397 C C A C`, `S = C^m W` with
`m = 17921310237374902377966781967607865937338905871278056212439` and
`h = (m+1)p = 7186445405187335853564679569010754240872901254382500541188440`:
`S in C_506` (bouquet-of-two-cycles argument at `p = 401`), `S in R3` with
`(D)` and `D <= n/4` at `n = N_7`, `C` is the unique heavy cycle,
`gcd(p,h-mp) = 401 > 1`, pair balance holds at every lag `t < L` (exact at
`p = 401`, extended to every `m` by the junction identity), and `h`,
`h-p`, `h-2p` are eligible for every `z` on `E`, so `J = 1`. Every tag-0
guard fails (`(A)`-`(E)`, singleton, large-gap, span-`p`, strip,
general/strengthened single-cycle, multi-cycle) and the branch abstains at
every `n >= N_7`. What remains for the first half is a new arm for
pair-balanced single-cycle truths (degree-`>=3` patterns or a method using
the divisibility of [x7-balance-506.md](x7-balance-506.md) Theorem 2.1),
plus the `J >= 2` clauses and the `L > 87381` sub-threshold truths;
part (iv) is untouched. The audit re-derives the bouquet fibre argument,
pair balance, the eligibility boxes and every guard exactly
([verify_506_x7_o1_arm_audit.py](verify_506_x7_o1_arm_audit.py), 91
checks), repairs the proof wording of Theorem 2.4 and the abstention
wording of Theorem 3.1(4), and adds a dated correction to
[m2-plan-506.md](m2-plan-506.md) §3.3 (Correction). O1 stays **OPEN**.

**Progress, not a closure (2026-12-15, O1 tag-0 triple-arm packet).**
The note [x7-o1-tag0-506.md](x7-o1-tag0-506.md) (not independently
audited; exact verifier
[verify_506_x7_o1_tag0.py](verify_506_x7_o1_tag0.py), 37 checks) adds a
degree-3 single-cycle arm inside the tag-0 branch, after the
strengthened arm: all triple patterns at offsets `(0,s,t)`,
`1 <= s < t <= L-1`, exact numerator `N_P = |p d_h - e_P h|`, variance
`9 alpha^6/q + 1/4`, guard `m N_P^2 >= 60 Var_P U^4`. It is
`(P-sound)` for every truth at the unchanged `52500 C_eff` scale with
worst-case `O(nL)` work and no new selector call
([x7-o1-tag0-506.md](x7-o1-tag0-506.md) §3), and `(P-complete)` at
`N_7` on the triple-active part `A3*` of the pair-balanced `J = 1`
part `PB1` of `Res*` (some triple numerator with
`N_P^2 >= 560 Var_P L/C'`), including every truth with an annihilating
triple pattern ([x7-o1-tag0-506.md](x7-o1-tag0-506.md) §4). The audit
counterexample family lies in `A3*`: the pattern at offsets `(0,1,3)`
with letters `CCC` occurs in `C^m W` for every `m` and in no
`C`-window at `p = 401` (general insertion lemma plus finite check,
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) §5). The suggested
`C`-window-count route is examined and not proved: the generic
full-window variance guard fails on the audit family (verified
finite) and direct evaluation costs `Theta(pL)` per read
([x7-o1-tag0-506.md](x7-o1-tag0-506.md) §6). What remains in `PB1` is
exactly `PB1 \ A3*` (every triple numerator sub-threshold; at
`L = 400` exactly the triple-balanced case), whose existence in
`C_506` is open; the `J >= 2` clauses, the `L > 87381`
sub-threshold truths and part (iv) are unchanged
([x7-o1-tag0-506.md](x7-o1-tag0-506.md) §7). The whole of `PB1` is
not proved and nothing is upgraded. O1 stays **OPEN**.

**AUDIT-STATUS (2026-12-15, O1 tag-0 triple-arm audit).** Independent
audit [x7-o1-tag0-review-506.md](x7-o1-tag0-review-506.md) §0 of
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) (verifier written for the audit,
[verify_506_x7_o1_tag0_audit.py](verify_506_x7_o1_tag0_audit.py), 60
exact checks): Overall for merge into `optimal-noisy`: **PASS with
repairs** R1-R5 (repairs applied on this review branch); every packet
item passes after the repairs and O1 stays OPEN. The triple search is
`O(nL)` on the passing path (`nL >= 2^28 U^4` from the group guard), the
soundness budget is unchanged, and the remainder wording is repaired to
the sufficient-threshold convention. No leaf is upgraded: O1 stays
**OPEN**.

**Progress, not a closure (2026-12-15, O1 triple-balanced remainder packet).**
The note [x7-o1-tb-506.md](x7-o1-tb-506.md) (not independently audited;
exact verifier [verify_506_x7_o1_tb.py](verify_506_x7_o1_tb.py), 60
checks) appends a general degree-`r` pattern arm (headline `r = 4`) after
the triple arm in tag 0: all offset patterns `(0,o_1,...,o_{r-1})`, exact
numerator `N_P = |p d_h - e_P h|`, variance `r^2 alpha^{2r}/q + 1/4`, guard
`m N_P^2 >= 60 Var_r U^4`. It is `(P-sound)` for every truth at the
unchanged `52500 C_eff` scale with no new selector call
([x7-o1-tb-506.md](x7-o1-tb-506.md) §2.5), and `(P-complete)` at `N_7` on
the active part `Ar*` ([x7-o1-tb-506.md](x7-o1-tb-506.md) §3.1). For
`r = 4` the search is `O(nL)` on every input; for `r = 5, 6` it is
`O(nL)` on the home slice `R3` ([x7-o1-tb-506.md](x7-o1-tb-506.md) §2.4).
Every annihilating quadruple passes the pure threshold at `L >= 400`
([x7-o1-tb-506.md](x7-o1-tb-506.md) §3.2). Triple balance forces
`p' | e_P` at every triple pattern and at most `g = gcd(p,w)` distinct
triples per offset pair ([x7-o1-tb-506.md](x7-o1-tb-506.md) §4.1), and no
`PB1` truth is `L`-balanced, so every triple-balanced truth has a minimal
separating degree `r0 in [4,L]` ([x7-o1-tb-506.md](x7-o1-tb-506.md) §4.2).
What remains is `TB \ A4*` (all quadruple numerators sub-threshold), whose
emptiness and whose non-vacuity are both open; degree-4 marginals do not
separate all words (finite evidence,
[x7-o1-tb-506.md](x7-o1-tb-506.md) §5.2). No fixed degree is proved
complete on `TB` and nothing is upgraded. O1 stays **OPEN**.

**AUDIT-STATUS (2026-12-15, O1 triple-balanced remainder audit).**
Independent audit [x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) §0 of
[x7-o1-tb-506.md](x7-o1-tb-506.md) (verifier written for the audit,
[verify_506_x7_o1_tb_audit.py](verify_506_x7_o1_tb_audit.py), 50 exact
checks): Overall for merge into `optimal-noisy`: **PASS with repairs**
R-TB1-R-TB7 (repairs applied on the audit branch); every packet item
passes after the repairs and O1 stays OPEN. The degree-4 search is
`O(nL)` on every input on the passing path (`nL >= 2^28 U^4` from the
group guard); the `r = 5, 6` arms are home-slice variants only; the
`r0 >= 4` claim is restricted to triple-balanced truths (`TB` at
general `L` may contain sub-threshold `r0 = 3` truths). No leaf is
upgraded: O1 stays **OPEN**.

**Progress, not a closure (2026-12-15, O1 minimal-separating-degree
packet).** The note [x7-o1-r0-506.md](x7-o1-r0-506.md) §5 (exact verifier
[verify_506_x7_o1_r0.py](verify_506_x7_o1_r0.py), 47 checks) does **not**
settle whether every triple-balanced truth has `r0 = 4`. It proves the
structural lemmas: support equality at every balanced degree (the *sets* of
offset projections of `S` and `C` agree, Lemma 3.1/Corollary 3.2), the
insertion decomposition `c_S = (m-1) 1_C + R` with `R` an Eulerian
circulation balanced against `C` (Lemma 3.3), the Euler-fibre identity
`t_w prod (out-1)! = prod c(e)!` for the own-length-`L` fibre (Theorem 3.4,
elementary BEST), the two-petal reduction (Theorem 3.5: `r0` is the minimal
separating degree of the light cycle), and the mixture lemma at degree 4
(Lemma 5.2). The exact exhaustive searches (complete only for their stated
bounds) find **no triple-balanced truth** at `(L,q,nmax) = (4,2,16),
(5,2,16), (6,2,21), (3,4,10)`; **no equal-`2,3` pair of simple cycles
sharing exactly one vertex** at `(5,2,18), (6,2,18), (7,2,16), (5,3,12)`;
and every such pair has unequal degree-4 marginals, i.e. `r0 = 4`. The
homometric family `0^k 100 1^j 011` / `0^k 110 1^j 001` explains the pairs
and never shares exactly one vertex. `r0 = 4` for every triple-balanced
truth stays a conjecture (Conjecture 5.1 there); O1 stays **OPEN**.

**AUDIT-STATUS (2026-12-15, O1 minimal-separating-degree audit).**
Independent audit [x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) §0 of
[x7-o1-r0-506.md](x7-o1-r0-506.md) (verifier written for the audit,
[verify_506_x7_o1_r0_audit.py](verify_506_x7_o1_r0_audit.py), 74 exact
checks): Overall for merge into `optimal-noisy`: **PASS with repairs** R-r0-1-R-r0-6 (repairs applied on the audit branch); every packet item passes after the repairs and O1 stays OPEN. The Euler-fibre identity is correct
(including the `per(T)` correction); the two-petal reduction needed two
statement repairs (the missing `m2` factor and the singleton sentence,
which fails for `m2 >= 2`); the example sentence `t_w = k` is not a
theorem; all eight exhaustive searches reproduce exactly on independent
code (singleton counts 1040, 3955, 106657, 105658 with zero
triple-balanced truths; pair tables 12, 21, 6, 3 with no shared-one pair
and no equal degree-4 pair); the homometric family table reproduces. No
leaf is upgraded: O1 stays **OPEN**.

**Progress, not a closure (2026-12-16, O1 shared-one packet).** The note
[x10-o1-share-506.md](x10-o1-share-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_share.py](verify_506_x10_o1_share.py),
75 checks) attacks Conjecture 5.1 of [x7-o1-r0-506.md](x7-o1-r0-506.md)
through the shared-one configuration. It proves the support containment
direction at every balanced degree (every pattern of the light cycle `Y`
at offsets `|A| <= 3` occurs in the heavy cycle `C`, Lemma 3.1 and
Corollary 3.2), the necklace switching bound
`F(m 1_C + m2 1_Y) >= N(m,m2)` on the fibre for edge-disjoint petals
(Lemma 4.1), and the sharpened two-petal reduction (Theorem 4.3):
`min(m,m2) = 1` for every two-petal truth with singleton fibre, and `r0` is
the minimal separating degree of `(Y, C)`. The shared-one exclusion (no
equal-`2,3` pair of simple cycles shares exactly one vertex) is stated as
Conjecture 5.1 there and stays **OPEN**; it is **not** proved. Exact
searches (complete only for their bounds) find no counterexample, including
the complete binary `L = 6` vertex universe `B(2,5)` (29384 equal-`2,3`
pairs, none sharing exactly one vertex; 336 degree-4-equal pairs, all
edge-sharing with fibre quotient `>= 2048`, so no singleton two-petal
candidate; minimum fibre quotient `4` over all pairs), and extended pair
and shared-one scans at `(7,2,24), (8,2,22), (9,2,20), (10,2,20)` and DNA
`(4,4,12)`. The `t_w >= 2` step of the r0 packet is superseded: the
singleton hypothesis negates `F >= 2`, which Lemma 4.1 supplies for
`m, m2 >= 2` without any `t_w` estimate; the `k >= 2` case is Conjecture
5.2 there (open, verified finite: `F = 2` at `k = 2`, `F = 4` at `k = 4`).
The truth searches extend to `(7,2,20)` (95970 singleton-fibre words,
92209 cycles tested, zero triple-balanced). Conditionally on Conjectures
5.1-5.2, no two-petal truth is triple-balanced. Conjecture 5.1 of the r0
note stays **OPEN** and O1 stays **OPEN**.

**AUDIT-STATUS (2026-12-16, O1 shared-one audit).** Independent audit
[x10-o1-share-506-review.md](x10-o1-share-506-review.md) §0 of
[x10-o1-share-506.md](x10-o1-share-506.md) (verifier written for the audit,
[verify_506_x10_o1_share_audit.py](verify_506_x10_o1_share_audit.py), 139
exact checks; the packet verifier reruns green at 75 checks): Overall for
merge into `optimal-noisy`: **PASS with repairs** R-S1-R-S8 (repairs applied
on this audit branch); every packet item passes after the repairs and O1
stays OPEN. Support containment (Lemma 3.1/Corollary 3.2) is correct; the
necklace bound (Lemma 4.1) is correct only as repaired with a shared-vertex
hypothesis (without it, `C = 01`, `Y = 23` at `L = 2` give fibre 0); the
conditional reduction now correctly assumes Conjectures 5.1 and the
strengthened 5.2+ at the truth's own multiplicities, and the `t_w >= 2`
step is superseded only for `m, m2 >= 2`. All finite evidence reproduces on
independent code: truth search `(7,2,20)` (95970 singleton-fibre words,
92209 distinct cycles tested, zero triple-balanced; the `(4,2,16)` /
`(5,2,16)` tested tallies are corrected to the distinct counts 1232 / 5126),
the complete `B(2,5)` universe (32 vertices; 29384 equal-`2,3` pairs, none
sharing one vertex; 336 degree-4-equal pairs, all edge-sharing and all
separating at degree 5; fibre-quotient minima exactly 4 overall and 2048
over the degree-4 pairs), and the shared-one scans including DNA `(4,4,12)`
with 24 degree-2 pairs, none degree-3 equal. No leaf is upgraded: O1 stays
**OPEN**.

**Progress, not a closure (2026-12-16, O1 two-petal fibre packet).**
The note [x10-o1-fibre-506.md](x10-o1-fibre-506.md) (not independently
audited; exact verifier
[verify_506_x10_o1_fibre.py](verify_506_x10_o1_fibre.py), 114 checks)
settles Conjecture 5.2+ of
[x10-o1-share-506.md](x10-o1-share-506.md): for two distinct simple cycles
`C, Y` with disjoint edge sets sharing `k >= 2` vertices, the fibre is
`F(m 1_C + m2 1_Y) >= 2` for **all** multiplicities `m, m2 >= 1`
(Theorem 2.1 there; for `m, m2 >= 2` it is the audited necklace bound, and
for `min(m,m2) = 1` two explicit Euler circuits `(P Q)^m R T` and
`P T R Q (P Q)^{m-1}` are constructed and shown distinct). Consequently
the conditional reduction "no two-petal truth is triple-balanced" for
edge-disjoint petals now needs Conjecture 5.1 alone (Corollary 4.1 there),
and unconditionally a two-petal singleton-fibre truth with edge-disjoint
petals sharing `k >= 2` vertices is not triple-balanced (Corollary 4.2
there). The shared-one exclusion
(Conjecture 5.1 of [x10-o1-share-506.md](x10-o1-share-506.md)) is proved
for `L = 3` and `L = 4` for every alphabet (Theorem 3.2 there) and stays
**OPEN** for `L >= 5`; exact searches find no counterexample, including
the complete universes `B(2,k)` for `k <= 5` (reproducing the audited
`B(2,5)` data: 30176 cycles, 29384 equal-`2,3` pairs, minimum 4 shared
vertices), a partial `B(2,6)` run to cycle length 24 (163225 cycles,
386 equal-`2,3` pairs, none sharing exactly one vertex) and an auxiliary
exact searcher extending it to cycle length 33 (5054722 cycles, 95017
equal-`2,3` pairs, none sharing exactly one vertex; §3.4 there). O1
stays **OPEN**: no branch, selector or constant changes.

**AUDIT-STATUS (2026-12-16, O1 two-petal fibre audit).** Independent audit
[x10-o1-fibre-506-review.md](x10-o1-fibre-506-review.md) §0. Verdicts of
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) (verifier written for the audit,
[verify_506_x10_o1_fibre_audit.py](verify_506_x10_o1_fibre_audit.py), 3508
exact checks; the packet verifier reruns green at 114 checks): Overall for
merge into `optimal-noisy`: **PASS with repairs** R-F1-R-F2 (repairs applied
on this audit branch); every packet item passes after the repairs and O1
stays OPEN. Theorem 2.1 is correct: the two circuits are Euler circuits of
`m 1_C + 1_Y`, distinct as cyclic words, on all 488 edge-disjoint
`k >= 2` pairs of `B(2,3)` and `B(2,4)` at `m = 1, 2, 3`; the necklace bound
is used only at its repaired shared-vertex scope. The only substantive
repair is R-F1: Corollaries 4.1-4.2 need the edge-disjoint hypothesis of
their proofs (two-petal form alone does not give it), so the shared-edge
case is not covered; R-F2 corrects the bouquet citation. Theorem 3.2 is
correct at `L = 3, 4` for every alphabet. All finite evidence reproduces
independently: complete `B(2,k)`, `k <= 5` (30176 cycles, 29384 equal pairs,
minimum 4 shared vertices at `k = 5`), the partial `B(2,6)` run to length 24
(163225 cycles, 386 pairs, none shared-one), and the committed Go searcher
reruns to exactly 5054722 cycles / 95017 pairs / 0 shared-one at length 33.
Conjecture 5.1 stays OPEN for `L >= 5`; no leaf is upgraded.

**Progress, not a closure (2026-12-16, O1 L=5 + shared-edge packet).**
The note [x10-o1-l5-506.md](x10-o1-l5-506.md) (not independently audited;
exact verifier
[verify_506_x10_o1_l5.py](verify_506_x10_o1_l5.py), 76 checks) takes the
two next steps the fibre audit recommends. (a) It proves Conjecture 5.1
for `L = 3` and `L = 4` for arbitrary pairs including shared-edge petals
(Theorem 2.1 there: the fibre-note proof never uses edge-disjointness),
and pinpoints exactly where the `L = 3, 4` method stops at `L >= 5`
(Proposition 3.1 there): no offset triple is a vertex, and triple counts
are not forced to 1 (binary `L = 5` pair `000110111001 / 000100111011`
with all pinning counts 2 at the shared vertex `0011`), so no degree-3
route to vertex-multiset equality exists; length rigidity and the
triple-support combinatorics stay open. (b) It settles the shared-edge
two-petal case as far as the fibre route allows: `S = 0011001` at `L = 3`
has singleton fibre with `k = 3` shared vertices and shared edges
(refuting the edge-disjoint-free fibre bound), and the strongest true
replacement is proved -- conditionally, a triple-balanced two-petal
singleton-fibre truth has shared-edge petals with `k >= 2` (Corollary 4.2
there), unconditionally a disjunction (Corollary 4.3 there); the
shared-edge `k >= 2` triple-balance residual has no example and no
refutation. (c) New exact censuses at `L = 5, 6` over ternary and
quaternary alphabets (up to 9.3M cycles; 258 + 24 + 6 + 6 equal-`2,3`
pairs, none shared-one; auxiliary searcher
[verify_506_x10_o1_l5_search.go](verify_506_x10_o1_l5_search.go)), with
both searchers reproducing the audited `B(2,4)` and partial-`B(2,6)`
numbers exactly. O1 stays **OPEN**: no branch, selector or constant
changes.

**AUDIT-STATUS (2026-12-16, O1 L=5 + shared-edge audit).** Independent audit
[x10-o1-l5-506-review.md](x10-o1-l5-506-review.md) §0. Verdicts of
[x10-o1-l5-506.md](x10-o1-l5-506.md) (verifiers written for the audit,
[verify_506_x10_o1_l5_audit.py](verify_506_x10_o1_l5_audit.py), 113 exact
checks, and [verify_506_x10_o1_l5_audit_search.go](verify_506_x10_o1_l5_audit_search.go),
a two-pass streaming census searcher; the packet verifier reruns green at
76 checks): Overall for merge into `optimal-noisy`: **PASS with repairs**
R-L5-1-R-L5-4 (repairs applied on this audit branch); every packet item
passes after the repairs and O1 stays OPEN. Lemma 1.1 and Theorem 2.1 are
correct: Conjecture 5.1 at `L = 3, 4` holds for arbitrary pairs including
shared-edge petals, the fibre-note proof never using edge-disjointness
(R-L5-1 makes the length-1 loop subcase explicit). Proposition 3.1 and
Exhibit P5 are exact (all-offset marginals, all pinning counts 2 at
`0011`). Exhibit S refutes the edge-disjoint-free fibre bound exactly as
claimed (R-L5-2 narrows the quotient wording to the tabulated range);
Remark 4.1, Corollary 4.2 (conditional) and Corollary 4.3 (unconditional
disjunction) are correct, with the shared-edge `k >= 2` triple-balance
residual labelled open. All Sec. 5 censuses reproduce on independent code
(ternary `L = 5` to 18: 9,336,856 cycles, 258 pairs; ternary `L = 6` to 16:
24 pairs; quaternary `L = 5, 6` to 12: 6 pairs each; quaternary `L = 4` to
12: 0 pairs; zero shared-one pairs everywhere; `B(2,4)` and partial
`B(2,6)` reproduced exactly), and the degree-3-only coincidences in
`B(2,4)`, `B(2,5)` and ternary cap 14 are now backed by audit `[E]`/`[F]`/
`[G]` (R-L5-3). No leaf is upgraded: O1 stays **OPEN**.

**Progress, not a closure (2026-12-19, O1 length-rigidity + Euler-fibre
packet).** The note [x10-o1-rig-506.md](x10-o1-rig-506.md) (not
independently audited; exact verifier
[verify_506_x10_o1_rig.py](verify_506_x10_o1_rig.py), 550 checks) attacks
the two next steps the L5 audit recommends. (a) Length rigidity:
`|C| = |Y|` is proved for equal-`(2,3)` simple-cycle pairs when
`min(|C|,|Y|) <= L-1` (Theorem 2.1 there) and at `L = 3, 4` for every pair
(Theorem 2.2 there); it stays **OPEN** at `L >= 5` (Conjecture 2.3 there).
Complete censuses of the de Bruijn universes `B(2,4)` (`L = 5`: 179
cycles, 353 degree-2 pairs, 12 degree-3 pairs) and `B(2,5)` (`L = 6`:
30176 cycles, 3727830 degree-2 pairs, 29384 degree-3 pairs) find no
unequal-length group at degree 2, at degree 3, or at `(2,3)`; without
simplicity unequal-length homometric primitive pairs exist (incomparable
lengths 12 and 16 at `L = 5`), so simplicity is essential. At `B(2,5)`
the shared-edge structure of every equal-`(2,3)` pair has an even number
`r` of maximal shared paths, never `r = 1` (histogram
`0:1, 2:5, 4:688, 6:16554, 8:10120, 10:2016`; audit repair R-O1R-1
(2026-12-19) removes the earlier "`r >= 2`", false for the one pair with
no shared edge).
(b) Shared-edge `k >= 2` residual: for a two-petal graph with one shared
path, `t_w = (m+m2)^s m^{a-1} m2^{b-1}` and the Euler-fibre quotient is
exactly `Q = (m+m2-1)!/(m! m2!)`, independent of the path lengths
(Lemma 3.1, Theorem 3.2 there), so `Q = 1` exactly when
`min(m,m2) = 1` (Corollary 3.3 there): the Euler-fibre identity alone
cannot exclude the residual, as Exhibit S already realizes `Q = 1` with
`F = 1`; the general `r >= 2` quotient is not computed. O1 stays
**OPEN**: no branch, selector or constant changes.

**AUDIT-STATUS (2026-12-19, O1 length-rigidity + Euler-fibre audit).**
Independent audit
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) §0. Verdicts of
[x10-o1-rig-506.md](x10-o1-rig-506.md) (verifier written for the audit,
[verify_506_x10_o1_rig_audit.py](verify_506_x10_o1_rig_audit.py), 550 exact
checks in the default run and 16,248 with `--deep`; the packet verifier
reruns green at 550 checks in 8.4 s, 272 MB peak RSS): Overall for merge
into `optimal-noisy`: **PASS with repairs**
R-O1R-1-R-O1R-6 (repairs applied on this audit branch); every packet item
passes after the repairs and O1 stays OPEN. Theorems 2.1 and 2.2 and
Lemma 2.4 are re-derived; the complete universes reproduce independently
(`B(2,4)`: 179 cycles, 353 degree-2 pairs, 12 degree-3 pairs; `B(2,5)`:
30176 cycles, 3727830 degree-2 pairs, 29384 degree-3 pairs; shared-path
histogram `0:1, 2:5, 4:688, 6:16554, 8:10120, 10:2016`, never `r = 1`, one
pair with `r = 0`), as do the primitive-necklace census (37 unequal-length
groups, none with two simple members of different lengths), the theta
arborescence formula `t_w = (m+m2)^s m^{a-1} m2^{b-1}` and quotient
`Q = (m+m2-1)!/(m! m2!)` on a `1..3` grid, the `B(2,4)` quotients
(`Q(1,1) = 32`, `Q(1,2) = 675` on all twelve pairs), and Exhibit S (`Q = 1`
with `F = 1` at `(1,1)`). Repairs: R-O1R-1 the `r >= 2` claim; R-O1R-2
Theorem 3.2's second displayed equality was the reciprocal; R-O1R-3 the
`L = 3` window-multiset sentence (false in general, true for simple
cycles); R-O1R-4 three cross-references; R-O1R-5 the "critical path"
wording; R-O1R-6 a self-contradictory parenthetical in the verifier
description. No label is upgraded: Conjecture 2.3 stays a conjecture, `O1`
stays `OPEN` on `Res400`, no uniform-in-`Q` branch or lower bound is
claimed, and milestone 2 is not complete. `O1` stays **OPEN**.

**Progress, not a closure (2026-12-19, O1 pair-balanced record + vertex
packet).** The note [x10-o1-pair-506.md](x10-o1-pair-506.md) (not
independently audited; exact verifier
[verify_506_x10_o1_pair.py](verify_506_x10_o1_pair.py), 171 checks) first
corrects the record: the explicit pair-balanced `J = 1` truth `S_401` of
[x7-o1-arm-506.md](x7-o1-arm-506.md) Sec. 3.1 is in `A3_ann` (the `CCC`
triple at `(0,1,3)` has `e = 0`, `d = 1`, `N = 401`, and `560 Var_P L < C'`),
so the triple arm already certifies it and the "every tag-0 guard fails"
premise is superseded; the same truth refutes "no pair-balanced single-cycle
truth in `C_506` at `L >= 400`". The remaining `J = 1` gap is exactly `TB`.
New structure: for every `r <= L`, `r`-balance gives `p' | e_P`, support
equality and support `<= g` at every offset set, and `g | N_P` always
(Theorems 3.1-3.2 of the note); a `PB1` truth with `p` not dividing `w` has
`r0 <= L-1` (Corollary 3.3), while the general `r0 <= L-1` claim (Theorem
4.1) is not proved (R-O1P-1), so `r0 in [4, L]` stands for triple-balanced
truths.
A vertex arm at degree `L-1` over the `p` vertex
patterns is `O(nL)` on every input, `(P-sound)` at `52500 C_eff` and
`(P-complete)` on `A_{L-1}*` (Theorems 5.3-5.6); the degree-`r` arm union is
costed to `r = 16` on the home slice (Proposition 5.7). `TB` is covered at
`r0 <= 16`, at `r0 = L-1` only when the vertex numerator is `>= 4164745301`
at `L = 400`, and where `g^2 >= 560 V_rmax(r0) L/C'`; `[17, L-2]` has no
costed fixed-degree arm under the recorded analysis and `r0 = L` is not
covered. No `TB` truth is exhibited or excluded, `O1` stays **OPEN** on
`Res400`, and no selector or constant changes.

**AUDIT-STATUS (2026-12-20, O1 pair-balanced record + vertex packet audit).**
Independent audit [x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) §0.
Verdicts of [x10-o1-pair-506.md](x10-o1-pair-506.md) (verifier written for the
audit, [verify_506_x10_o1_pair_audit.py](verify_506_x10_o1_pair_audit.py),
`6239` exact checks default and `7049` with `--wide`; the packet verifier
reruns green at `171` checks, `1.0` s, `17.2` MB): Overall for merge into
`optimal-noisy`: **PASS with repairs** R-O1P-1-R-O1P-3 (applied on this audit
branch); every packet item passes after the repairs, Theorem 4.1 is narrowed
to OPEN, and O1 stays **OPEN**. The arm construction, the `S_401` record
(`A3_ann` by the annihilating `CCC` triple), the refutation of the second
alternative, the `r = 16` cost boundary and the failed approaches are correct;
the exact numbers all reproduce independently; the one mathematical defect is
the circulation step of Theorem 4.1 (a nonzero circulation can have zero
out-degree everywhere), so `r0 <= L-1` is not proved and `r0 in [4, L]`
stands. The gap-map paragraph's `170` was corrected to `171` (R-O1P-2). No
leaf is upgraded: `O1` stays **OPEN**.

**Progress, not a closure (2026-12-20, O1 exact joint-pattern covariance
packet).** The note [x10-o1-jp-506.md](x10-o1-jp-506.md) §7 (not
independently audited; exact verifier
[verify_506_x10_o1_jp.py](verify_506_x10_o1_jp.py), 281 checks, 173 pinned
exact values, totals pinned) computes the exact covariance of joint pattern
statistics. The per-coordinate second moment at a matched read position is
exactly `V = 3307/3136`, not `alpha^2 = 3481/3136`, so
`Var(Z_P) <= V^{span+1}` for every truth (Corollary 2.3). Along the
eligible chain the exact variance of a product weight is
`(A+kB)/H_k - (a+kb)^2/H_k^2` with `H_k = H_- + kp`, whose derivative
numerator is linear, so its exact maximum over **all** eligible spectra
costs `O(1)` exact operations after one `O(q^2 s r)` accumulation
(Theorems 4.1-4.2); this repairs the cost sentence of
[x7-balance-506.md](x7-balance-506.md) Proposition 4.6. The joint arm is
`(P-sound)` at the unchanged `52500 C_eff` scale (Theorem 5.1) and
`(P-complete)` on `J*` (Theorem 5.3), which contains the searched
single-pattern active parts (Corollary 5.4); the triangle factor `P` is
replaced by `kappa <= P` (Theorem 5.5). The arm is `O(nL)` when
`P^2 q^2 r <= 2^28 U^3` and `P r q = O(L)` (Theorem 6.1); at the vertex
degree `P = O(1)` is forced. `TB subset J*` is not proved, `r0 in [4,L]`
stands for triple-balanced truths (R-O1P-1, R-TB1), and no selector or
constant changes. `O1` stays **OPEN**.

**AUDIT-STATUS (2026-12-20, O1 exact joint-pattern covariance audit).**
Independent audit [x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) §0.
Verdicts of [x10-o1-jp-506.md](x10-o1-jp-506.md) (verifier written for the
audit, [verify_506_x10_o1_jp_audit.py](verify_506_x10_o1_jp_audit.py), `2846`
exact checks default and `20846` with `--wide`; the packet verifier reruns
green at `281` checks, `173` pinned exact values, about `1` s): Overall for
merge into `optimal-noisy`: **PASS with repairs** R-O1JP-1-R-O1JP-7
(applied on this audit branch); every packet item passes after the repairs
and O1 stays **OPEN**. The kernels, the base `V = 3307/3136`, the support-sum
moments, the chain rational form with its linear derivative numerator and
`O(1)` exact maximum, the `52500 C_eff`/`105000 C_eff` constants, the tag
interface and the `TB`/vertex obstructions are correct; the repairs are the
proof count in Corollary 2.3 (R-O1JP-1), the definition of `a_i` in
Theorem 5.5 (R-O1JP-2), the word-RAM bit accounting of Theorem 6.1
(R-O1JP-3), the `TB`/`r0` triple-balanced qualifier removed by R-TB1
(R-O1JP-4), a duplicate corollary number (R-O1JP-5), one unproved existence
assertion (R-O1JP-6) and a cross-reference (R-O1JP-7). `J* = TB` /
`TB subset J*` is not proved, `r0 <= L-1` stays OPEN (R-O1P-1), the
shared-one exclusion and length rigidity are untouched, `TB ∩ C_506` stays
**OPEN**, and no leaf is upgraded: `O1` stays **OPEN**.


**Progress, not a closure (2026-12-20, O1 TB vertex-degree packet).**
The note [x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) §2 (not independently
audited; exact verifier
[verify_506_x10_o1_tbdec.py](verify_506_x10_o1_tbdec.py), 77 checks pinned
and asserted, about 12 s) proves the vertex-degree structure of a `PB1`
truth under `(L-1)`-balance: `k = h/p` is an integer, `c_S(u) = k c_C(u)` at
every `(L-1)`-mer, `D = c_S - k c_C` is a circulation with
`out_D = in_D = 0`, `p | w`, every vertex-pattern numerator vanishes and
every full-window numerator is `N_e = p |D(e)|` (§2.1, Theorem 2.1); for
simple `C` with `r0 = L`, `D != 0` in `C_506` and every separating single
pattern is a full-window `L`-mer with `N >= p` (§2.1, Corollary 2.2). New
rigidity: if every `(L-2)`-mer of `C` occurs exactly once then the induced
de Bruijn graph is the cycle `C`, `D = 0`, and `r0 <= L-1` (§3.2, Lemma 3.2
and Theorem 3.3). The balance constraints on `D` reduce exactly to `out_D = 0` plus
the offset sets containing `L-1` (§4.1, Proposition 4.1), and a nonzero
solution exists at `L = 3` with non-simple `C` and fibre `12` (§4.2,
Proposition 4.3); the tempting extension to an acyclic high-degree subgraph
is refuted exactly (§3.2, Remark 3.4). `TB subset J*` is **not** proved: the
full-window family separates, but the threshold against its exact chain
maximum is not bounded, and at `L = 400`, `p = L`, `C_eff = C'`, the base
bounds give `560 V^{399} L/C' > L^2` and `560 V^{400} L/C' > L^2` (§5; the
full-window comparison reverses at `C_eff = C_Q(3)`). `TB cap C_506` stays **OPEN**,
`r0 <= L-1` stays **OPEN** (R-O1P-1), and no selector or constant changes.
`O1` stays **OPEN**.

**AUDIT-STATUS (2026-12-20, O1 TB vertex-degree packet audit).** Independent
audit [x10-o1-tbdec-506-review.md](x10-o1-tbdec-506-review.md) §0. Verdicts of
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) (verifier written for the audit,
[verify_506_x10_o1_tbdec_audit.py](verify_506_x10_o1_tbdec_audit.py), `806`
exact checks in the default run and `2218` in blocks `[A]`-`[E]` with
`--wide`; the packet verifier reruns
green at `77` checks, `9.4` s, `14.6` MB): Overall for merge into
`optimal-noisy`: **PASS with repairs** R-O1T-1-R-O1T-8 (applied on this audit
branch); every packet item passes after the repairs and O1 stays **OPEN**.
Theorem 2.1 (all six items), Corollary 2.2, Lemma 3.2, Theorem 3.3 and
Proposition 4.1 are re-derived and correct, the `L = 3` instance and the
`L = 400` constants reproduce exactly on independent code, and the five failed
approaches are recorded and unused. The repairs are: R-O1T-1 the Corollary 2.2
proof cites item (4) at the vertex degree; R-O1T-2 the base-bound comparison
is at `C_eff = C'` with the full-window base `V^L` (it reverses at
`C_eff = C_Q(3)`, so the obstruction is not uniform in `Q`);
R-O1T-3 the Ledger Question restores `TB = PB1 \ A3*` (R-TB1, R-O1JP-4);
R-O1T-4 a cited import is no longer claimed used; R-O1T-5 the missing
degree-2 offset set at the `L = 3` instance is named; R-O1T-6 the summary's
resource list; R-O1T-7 the `[D]` description; R-O1T-8 "Lemma 3.2 and Theorem
3.3" replaces "Theorems 3.2-3.3". No label is upgraded: `TB` stays **OPEN**,
`r0 <= L-1` stays **OPEN** (R-O1P-1), and `O1` stays **OPEN**.

**Progress, not a closure (2026-12-20, O1 singleton-fibre vertex-degree packet).**
The note [x10-o1-d0-506.md](x10-o1-d0-506.md) (not independently audited; exact
verifier [verify_506_x10_o1_d0.py](verify_506_x10_o1_d0.py), `2974` checks,
about `7` s, total pinned and asserted, every block failure fatal) proves the
vertex-degree Euler-fibre identity `t_w ((kappa-1)!)^p = prod c_S!` for a
primitive singleton-fibre truth, the arborescence cap `t_w <= kappa^{p-1}`, the
sign and product structure of the difference circulation `D`, the forced
inequality `prod (kappa-s_u)! prod d_f! <= kappa^{p-1} ((kappa-1)!)^p`, and the
`kappa = 2` subcase (`W` is a Hamiltonian cycle; edge-disjoint petals give
`F >= 2` by the audited two-petal bound). It does **not** prove `D = 0`: the
cap is compatible with small nonzero `D`, and the exhaustive search (complete
only for its bounds) finds no primitive singleton-fibre word with a simple
cycle `C` in its support balanced at every `r <= L-1`. On the joint-arm side it
bounds the full-window chain variance by `V^L(1/p + 59/3307)`, giving
`TB subset J*` at `r0 = L` for `L <= 464` at `C_eff = C'` and `L <= 521` at
`C_eff = C_Q(3)`, and for `p >= p_min(L, C_eff)` beyond; the base bound fails
from `L = 465` at `p = L` and `C_eff = C'`. `TB cap C_506` stays **OPEN**,
`r0 <= L-1` stays **OPEN** (R-O1P-1), shared-one exclusion and length rigidity
are untouched, and `O1` stays **OPEN**.

**AUDIT-STATUS (2026-12-20, O1 singleton-fibre vertex-degree packet audit).**
Independent audit [x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) §0.
Verdicts of [x10-o1-d0-506.md](x10-o1-d0-506.md) (verifier written for the
audit, [verify_506_x10_o1_d0_audit.py](verify_506_x10_o1_d0_audit.py),
`3637` exact checks, about `23` s, about `50` MB peak RSS): Overall for
merge into `optimal-noisy`: **PASS with repairs** R-O1D-1-R-O1D-3 (applied
on this audit branch); every packet item passes after the repairs and O1
stays **OPEN**.

**Progress, not a closure (2026-12-20, O1 shared-one + length-rigidity lens
packet).** The note [x10-o1-lens-506.md](x10-o1-lens-506.md) (not
independently audited; exact verifier
[verify_506_x10_o1_lens.py](verify_506_x10_o1_lens.py), 214 checks with a
pinned total, fatal block failures and semantic mutations, about 10 s and
33 MB) attacks the shared-one exclusion and length rigidity. New **proved**
constraints: in a shared-one pair `p + q - gcd(p,q) >= L` (Fine-Wilf,
Lemma 3.1), and a degree-`2`/`3` pattern of count `1` on one side forces that
side's length to divide the other's (Lemma 3.3, Corollary 3.4), so if neither
length divides the other every positive degree-`2,3` count is at least `2`
in both words. New exact **obstruction**: degree-`(2,3)` homometry does not force
equal length for primitive circular words -- at `L = 5` up to length 16 there
are exactly 38 unequal-length pairs, histogram `(6,12):2, (7,14):12,
(8,16):24`, all `q = 2p` (first: `000001 / 000000100001`), so any proof of
length rigidity must use the distinctness of the `(L-1)`-mers; the rig
note's `12/16` pair is degree-`2` homometric only and separates at degree 3.
The difference-of-periods argument is refuted exactly by the `6/12` pair
(`gcd = 6 <= 2L-1 = 9`). A new `L = 5` census over all 8800 primitive binary
necklaces to length 16 finds 4032 equal-`(2,3)` pairs and **none** sharing
exactly one vertex, and the complete `B(2,4)` numbers reproduce (179 cycles,
353 degree-2 pairs, no unequal-length group, 12 equal-`(2,3)` pairs, no
shared-one). The shared-one exclusion stays **OPEN** at `L >= 5` and length
rigidity stays **OPEN**; no branch, selector or constant changes, and O1
stays **OPEN** on `Res400`.

**AUDIT-STATUS (2026-12-20, O1 shared-one + length-rigidity lens audit).**
Independent audit [x10-o1-lens-506-review.md](x10-o1-lens-506-review.md) §0.
Verdicts of [x10-o1-lens-506.md](x10-o1-lens-506.md) (verifier written for the
audit, [verify_506_x10_o1_lens_audit.py](verify_506_x10_o1_lens_audit.py),
41984 exact checks in the default run and 41988 with `--deep`; the packet
verifier reruns green at 214 checks in 10.2 s, 33.2 MB peak RSS): Overall for
merge into `optimal-noisy`: **PASS with repairs** R-O1L-1-R-O1L-7 (applied
on this audit branch); every packet item passes after the repairs and O1
stays **OPEN**.

**Progress, not a closure (2026-12-21, O1 length-rigidity + shared-one census packet).**
The note [x10-o1-rig2-506.md](x10-o1-rig2-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_rig2.py](verify_506_x10_o1_rig2.py), 109
checks with a pinned total, fatal blocks and semantic mutations, about 15 s;
exact searcher [verify_506_x10_o1_rig2_search.go](verify_506_x10_o1_rig2_search.go))
attacks length rigidity and the shared-one exclusion. New **proved**: if the
common normalized degree-3 marginal has at most one continuation per
supported bigram then `|C| = |Y|` (Lemma 2.1), so an unequal pair has a
branching bigram (Corollary 2.2); in the `p | q` case `q/p <= 2^{L-4}`
(binary, eq. (2.2)); and the shared-vertex agreement-profile inequality (3.1),
which yields `q' <= 1 + (q-1)(m-3)/m` and no contradiction. The `B(2,6)`
pair search is extended from cycle length 33 to length 38 (22,696,729
cycles, 1,162,695 groups, 1,535,363 equal pairs, per-length table pinned)
with **0 mixed-length groups** and **0 shared-one pairs**; the length-33
overlap reproduces the committed run exactly, so the remaining unequal pairs
at `L = 7` have longer length in `[39,64]`. Primitive-necklace censuses at
`L = 5, 6, 7` to length 16 (the `L = 5` row reproduces the audited lens
numbers 8800/4032/38/0) find no unequal pair with a simple member on either
side and no shared-one pair. A complete `B(2,6)` census is obstructed by
resources only: `B(2,6)` has `2^26` Hamiltonian cycles at length 64 (binary
de Bruijn sequences of order 6). Length rigidity and the shared-one
exclusion stay **OPEN** at `L >= 5`; no branch, selector or constant
changes, and O1 stays **OPEN** on `Res400`.

**AUDIT-STATUS (2026-12-21, O1 length-rigidity + shared-one census audit).**
Independent audit [x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) §0.
Verdicts of [x10-o1-rig2-506.md](x10-o1-rig2-506.md) (verifier written for the
audit, [verify_506_x10_o1_rig2_audit.py](verify_506_x10_o1_rig2_audit.py),
`221` exact checks with a pinned total, about `83` s and `196` MiB peak RSS;
the packet verifier reruns green at `117` checks, about `45` s, `453` MiB):
Overall for merge into `optimal-noisy`: **PASS with repairs**
R-O1R2-1-R-O1R2-3 (applied on this audit branch); every packet item passes
after the repairs and O1 stays **OPEN**. Lemma 2.1 with Corollary 2.2, the
`p | q` bound (2.2) and the agreement-profile double counting are correct;
the `B(2,6)` searcher was rerun at caps 15/23/32/37 and reproduces every
pinned row (the whole per-length table, 22,696,729 cycles,
1,162,695 groups, max group 16, 1,535,363 pairs, 0 mixed-length groups,
0 shared-one pairs), the committed searcher reproduces the cap-23 row, and
all four census rows (including `(7,16)`) reproduce exactly. The repairs
are: R-O1R2-1 the simple-cycle length range is `[1, 2^{L-1}]`, not
`[L, 2^{L-1}]` (the self-loop has length 1), and the `p | q` range is
`p in [5,32]` (the `k = 2` slice is `[20,32]`); R-O1R2-2 the displayed
inequality (3.1) is false as stated -- the proof gives `C(m,3) - 1 + t_X`
(exact counterexample: `L = 5`, cycle `00001111`, `v = 0000`,
`A = (0,1,2)`, `t_X = 2`, sum `6 < 8`) -- so (3.2) is replaced by the
immediate `q' <= 1 + (q-1) C(m-1,3)` and the gapped-triple route yields no
exclusion; R-O1R2-3 the `(7,16)` census row is now pinned in the packet
verifier. Length rigidity and the shared-one exclusion stay **OPEN** at
`L >= 5`, no label is upgraded, and no branch, selector or constant changes.

**Progress, not a closure (2026-12-21, O1 `TB` centered-weight packet).**
The note [x10-o1-tb2-506.md](x10-o1-tb2-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_tb2.py](verify_506_x10_o1_tb2.py), 382
checks with a pinned total, fatal blocks and semantic mutations, under 1 s)
attacks `TB` on the product-weight arm. New **proved**: for the centered
product weight `v_i = delta_{phi(i)} - 1/4` at an offset set `A`, the exact
kernel obeys `G_2^v(x) = (15/14) v_i(x) v_{i'}(x) + (15/784) Q_{ii'}` with
maximum `mu = 1935/3136 < V` (Lemma 2.1); if `|A| = r0` and `A` separates,
the interaction expansion makes the numerator exactly equal to the separating
pattern's, `N_v = N_phi >= 1` (Lemma 2.2: no cancellation, because every term
of order below `r0` vanishes); and the chain maximum is at most `mu^{r0}`
(Lemma 2.3). Hence `S in J*` whenever `560 L mu^{r0} <= C_eff`
(Theorem 3.1), which covers **every** `TB` truth with `r0 = L` and every one
with `r0 = L-1` for every `L >= 400`, `C_eff >= C'`
(Corollaries 3.2-3.3); the `r0 = L` band extends the `L <= 464` of
[x10-o1-d0-506.md](x10-o1-d0-506.md) at `C_eff = C'` to all `L` (at `L = 465`
the d0 route fails by the exact factor `1.0134...`, while the centered route
has `560*465*mu^465/C' = 6.45*10^{-102}`), and the `r0 <= 16` band is
reproduced (Corollary 3.4). The arm with this one weight stays `O(nL)`
whenever `r0 (L - span A) = O(L)` (the audited cost theorem). What remains is
exactly `17 <= r0 <= L-2` with `r0 (L - span A) = omega(L)` for every
separating `A`: there the weight still meets the `J*` threshold as certified
by the `mu^{r0}` bound for `L <= 8212494130` at `C_eff = C'` (the `r0 = 17`
crossover; beyond it the bound does not reach the threshold), but the
`O(nL)` read budget is not certified. `J* = TB` is not proved as a runtime
statement, no `TB` truth is exhibited or excluded, no branch, selector or
constant changes, and `O1` stays **OPEN** on `Res400`.

**AUDIT-STATUS (2026-12-21, O1 `TB` centered-weight audit).** Independent audit [x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) §0. Verdicts of [x10-o1-tb2-506.md](x10-o1-tb2-506.md) (verifier written for the audit, [verify_506_x10_o1_tb2_audit.py](verify_506_x10_o1_tb2_audit.py), `135815` exact checks with a pinned total, about `22` s and `16` MB peak RSS; the packet verifier reruns green at `382` checks, about `0.06` s): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1TB2-1-R-O1TB2-5 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**. Lemma 2.1 is exact (`mu = 1935/3136` is the kernel maximum and is `< V`), Lemma 2.2's isolation `N_v = N_phi >= 1` and Lemma 2.3's chain maximum `<= mu^{r0}` are re-derived, and `560 = 60*28/3` is recomputed from (T3) and the absorption. The repairs are: R-O1TB2-1 `L mu^L` decreases for `L >= 2`, not `L >= 1`; R-O1TB2-2 Corollary 3.3's vertex numerator is only `>= 1` when `e_u = 1` (it need not be a multiple of `p`; exact example `C = 0010`, `W = 1`, `N_u = 3`), not `>= p`; R-O1TB2-3 the band `17 <= r0 <= L-2` uses the imported `r0 <= 16` coverage for every `L`, since Corollary 3.4 reproduces it only to `L = 5067339331` at `C_eff = C'`; R-O1TB2-4 the threshold sentence is certified by `mu^{r0}` only for `L <= 8212494130` at `C_eff = C'`; R-O1TB2-5 the first surviving interaction term after enlarging `A` is at order `r0`, not `r0+1`. Nothing is upgraded: `J* = TB` is not proved, `TB ∩ C_506` is neither shown empty nor nonempty, `r0 <= L-1` stays OPEN, no branch, selector or constant changes, and O1 stays **OPEN** on `Res400`.

**Progress, not a closure (2026-12-21, O1 band padding packet).**
The note [x10-o1-band-506.md](x10-o1-band-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_band.py](verify_506_x10_o1_band.py), `751`
checks with a pinned total, fatal blocks and semantic mutations, about `3` s)
attacks the remaining band `17 <= r0 <= L-2` of the centered-weight packet by
its cost side. New **proved**: from any separating `A` at degree `r0` with
span `<= L-2`, translate `A` into `[0,L-2]` and add the offset `L-1`; the four
product weights `v^{(c)} = (tensor_{a in A'} (delta_{phi(a)} - 1/4)) tensor
(delta_c - beta)`, with an absolute constant `beta >= 29/56` (`beta = 1024`
pinned), have `|B| = r0+1`, span `L-1` and `q = 1`, some numerator
`>= (4 beta-1)/4`, and every chain maximum `<= mu^{r0}(beta^2 + 59/3136)`
(`mu = 1935/3136`). Hence `S in J*` whenever
`560 L mu^{r0}(beta^2+59/3136) <= ((4 beta-1)^2/16) C_eff`, and the 4-weight
arm is `O(nL)` (reads `4(r0+1) <= 4L`, training `16(r0+1) <= 2^28 U^3`).
With `beta = 1024` the exact crossovers are `L = 8208484465` at `C'` and
`L = 147753722246` at `C_Q(3)` for `r0 = 17` (the binding row; `r0 = 18` gives
`13303259578` at `C'`), so the band is in `J*` with an `O(nL)` arm for
`L <= 8208484465` at `C_eff = C'` (the padded arm; if some separating `A` has
span `L-1`, the centered weight covers it up to `8212494130`, R-O1TB2-4).
What is **not** decided is the literal
same-degree statement at `r0`: an abstract function on windows with the full
zero-marginal structure has every separating set confined to an interval of
length `r0` (Proposition 4.1 there), so a proof must use the circular-window
(or `C_506`) structure; the full-span conjecture (`r0 >= 3`) is recorded as
**OPEN** with exact evidence (`S_401` has two full-span separating triples;
the primitive `L = 5`, `h <= 12` pair census has all `4` pairs at `r0 = 3`
with maximal span `L-1`; at `r0 = 2` a mechanism instance has maximal span
`L-2`).
`TB cap C_506`, `r0 <= L-1` (R-O1P-1), the threshold beyond the pinned
crossovers, shared-one exclusion and length rigidity stay **OPEN**; no
branch, selector or constant changes; `O1` stays **OPEN** on `Res400`.

**AUDIT-STATUS (2026-12-21, O1 band-padding audit).** Independent audit
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) §0. Verdicts of
[x10-o1-band-506.md](x10-o1-band-506.md) (verifier written for the audit,
[verify_506_x10_o1_band_audit.py](verify_506_x10_o1_band_audit.py), `5571`
checks with a pinned total, about `26` s and `38` MB peak RSS; the packet
verifier reruns green at `751` checks, about `4.3` s): Overall for merge into
`optimal-noisy`: **PASS with repairs** R-O1B-1-R-O1B-7 (applied on this audit
branch); every packet item passes after the repairs and O1 stays **OPEN**.
The padding construction, the tensor expansion, the family sum
`(1 - 4 beta) T_{A'}(E)(phi')`, the kernel maximum `M(beta) = beta^2 +
59/3136`, the chain bound `mu^{r0} M(beta)`, the four crossovers and the cost
`4(r0+1) <= 4L` are re-derived independently. The repairs are: R-O1B-1
Theorem 2.3 silently assumed `span A <= L-2` (the case `span A = L-1` is the
centered weight of the tb2 packet, whose crossover `8212494130` covers the
corollary's range); R-O1B-2 the threshold is `V - 59/3136 <= 2 beta`, not
`V + 59/3136`; R-O1B-3 the `r0 = 2` mechanism instance is not pair-balanced
(`r0 = 2` contradicts it, and lag `3` fails); R-O1B-4 the displayed optimal
full-window ratio is not exact - the exact optimum is
`p^2 h^2 sum_y (mu - mu_C)^2 / mu`, the matrix
`M^{tensor L} diag(P_H) (M^{tensor L})^T` is the second-moment matrix with
`P_H = mu` (inverse `K^{tensor L} diag(mu)^{-1} K^{tensor L}`, covariance
minus `P_S P_S^T`); R-O1B-5 the proof of Proposition 4.1(3) sums over a
constrained coordinate (the vanishing is by pigeonhole); R-O1B-6 the packet
census assertion now tests the per-pair maximal span (count unchanged);
R-O1B-7 the census is over primitive words (`49` pairs without primitivity,
not `4`). Nothing is upgraded: the literal band stays **OPEN**
(Conjecture 4.2), `TB cap C_506` stays **OPEN**, `r0 <= L-1` stays **OPEN**
(R-O1P-1), shared-one exclusion and length rigidity are unchanged, no branch,
selector or constant changes, milestone 2 is not claimed, exactly
`epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-21, O1 full-span at `r0 = 3` packet).**
The note [x10-o1-span3-506.md](x10-o1-span3-506.md) (not independently
audited; exact verifier [verify_506_x10_o1_span3.py](verify_506_x10_o1_span3.py),
`530` checks and `540` with `--census`, pinned total, fatal blocks, twelve
semantic mutations) decides the full-span conjecture of
[x10-o1-band-506.md](x10-o1-band-506.md) at `r0 = 3` **negatively**. At
`L = 400`, `p = 401`, the words `X = C A A C A A A C A^393` and
`Y = C A A C A^393 C A A A` are simple, edge-disjoint, share exactly one
`(L-1)`-mer, and have equal pair marginals at every lag; `S = X^M Y` with
`M = 4^99 - 1` has singleton fibre and is primitive (audited two-petal
theorem), `h = 401 * 4^99` lies in `R3` and satisfies `(D)`, and the eligible
chain is `H = 401(a+1)` for `14*4^97 - 1 <= a <= 18*4^97 - 1` (`4^98 + 1`
values, all `0 mod p`), so `J = 1` with varying cycle `X` and `S in PB1`.
Exhaustively over all `79401` triples, `r0 = 3` and exactly six separate,
with spans `7,7,397,397,398,398`; no triple of span `L-1` separates. So
Conjecture 4.2 is **false at `r0 = 3`**. The instance does not refute the
literal band: its maximal separating span is `L-2`, so `r0 (L - span A) =
O(1)` there, and the cost question at `17 <= r0 <= L-2` is unchanged and
stays **OPEN**. It is in `A3*` (`560 Var_P L < C' < N_P^2 = 401^2` with
`Var_P = 9 alpha^6/(L-7) + 1/4`, the witness span being `7`), hence
outside `TB`, and `r0 >= 4` is untouched. A `p = 401` census over the `79800`
three-marker sets (`13400` pair-signature groups) finds `1782` shared-one
pairs, all with `r0 = 3` (none triple-balanced), `27` with a full-span
separating triple, `1755` without, and only `9` of those with a separating
triple at span `L-2`, so the "almost full span" strengthening fails too. No branch, selector or constant changes; `O1` stays
**OPEN** on `Res400`.

**AUDIT-STATUS (2026-12-21, O1 full-span at `r0 = 3` audit).** Independent audit [x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) §0. Verdicts of [x10-o1-span3-506.md](x10-o1-span3-506.md) (verifier written for the audit, [verify_506_x10_o1_span3_audit.py](verify_506_x10_o1_span3_audit.py), `570` exact checks with a pinned total, about `25`-`60` s and `32` MB peak RSS; the packet verifier reruns green at `530` checks, `540` with `--census`): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1SP-1-R-O1SP-3 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**. The counterexample is re-derived from scratch: the pair is simple, edge-disjoint, shares exactly one vertex and is pair-balanced at every lag; `S = X^M Y` is a primitive singleton-fibre truth; `h = 401 * 4^99` lies in `R3`, satisfies `(D)`, and the chain `H = 401(a+1)` has `J = 1` with varying cycle `X`; `r0 = 3`; and the exhaustive scan of all `79401` triples gives exactly the six separating triples with maximal span `L-2`, so Conjecture 4.2 is false at `r0 = 3`. The census is reproduced in full (`13400` groups, `1782` shared-one pairs, none triple-balanced, `27` full-span, `1755` without, `45` with a small witness, `9` at span `L-2`). The repairs are: R-O1SP-1 the note said the verifier checks `401` lags, it checks the `400` lags `0 <= t <= L-1` (the definition's range; the argument gives every `t`); R-O1SP-2 the `A3*` variance used `L-3` (the degree) instead of `L-7` (the witness span), so `Var_P = 9 alpha^6/(L-7) + 1/4`; `560 Var_P L = 63015.8... < C'`, and the conclusion `S in A3*` is unchanged (the packet verifier is corrected too, same check count); R-O1SP-3 the chain's `[L,U]` range is non-binding (`L <= 7h/8`, `9h/8 <= 4^L <= U`), which the proof now states. The branch history is verified: the force-push left every commit tree identical (only the `Co-authored-by` trailer was added; pre-force-push commits in the reflog), and all four commits are signed. Nothing is upgraded: the literal band stays **OPEN**, `r0 >= 4` and `TB cap C_506` are untouched, `r0 <= L-1` stays **OPEN** (R-O1P-1), no branch, selector or constant changes, milestone 2 is not claimed, exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-21, O1 `r0 = 4` with four or more markers).**
The note [x10-o1-r04-506.md](x10-o1-r04-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_r04.py](verify_506_x10_o1_r04.py), `3183`
checks with a pinned total, fatal blocks and semantic mutations, about `0.3` s)
attacks the `r0 = 4` analogue of the full-span question (Definition 1.2 there:
every `S in PB1` with `r0 = 4` has a separating `4`-set of span `L-1`; it stays
**OPEN**). New **proved**: for prime `p`, `0/1` circular words of the same
length `p` with equal degree-`2,3` marginals at every offset are rotations
(Theorem 2.1, exact group-algebra argument), and when `L >= 2p/3+1` the
windowed marginals suffice (Corollary 2.2), so an equal-length two-petal truth
there is not triple-balanced and has no `r0 = 4` (Corollary 2.3; includes
`p = 401`, `L = 400`). The composite-`p` zero case stays open (Remark 2.4).
At the difference level full span at `r0 = 4` is **refuted** exactly: at
`L = 6` an explicit word `S` of length `465` and a simple `31`-cycle `C` are
`3`-balanced against `C`, have `r0 = 4`, every separating `4`-set has span
`<= L-2`, and no full-span `4`-set separates (Theorem 3.1, exact certificate),
so a proof of the analogue must use the singleton fibre. Every `C_506` route
to a witness needs the shared-one exclusion (Conjecture 5.1 of
[x10-o1-share-506.md](x10-o1-share-506.md)), length rigidity (Conjecture 2.3 of
[x10-o1-rig-506.md](x10-o1-rig-506.md)) or `TB cap C_506` nonempty, all
**OPEN**. The exact full-window second-moment matrix is
`M^{tensor L} diag(mu) (M^{tensor L})^T` with inverse
`K^{tensor L} diag(mu)^{-1} K^{tensor L}`, and the exact optimal second-moment
ratio over all weights is `p^2 h^2 sum_y (mu-mu_C)^2/mu` (Theorems 4.1-4.2);
the product-weight optimum stays open (Remark 4.3). No branch, selector or
constant changes, `TB cap C_506` and `r0 <= L-1` (R-O1P-1) stay **OPEN**, and
`O1` stays **OPEN** on `Res400`.

**AUDIT-STATUS (2026-12-21, O1 `r0 = 4` four-marker audit).** Independent audit [x10-o1-r04-506-review.md](x10-o1-r04-506-review.md) §0. Verdicts of [x10-o1-r04-506.md](x10-o1-r04-506.md) (verifier written for the audit, [verify_506_x10_o1_r04_audit.py](verify_506_x10_o1_r04_audit.py), `5982` exact checks with a pinned total, about `8`-`21` s and `19` MB peak RSS; the packet verifier reruns green at `3183` checks, about `1` s): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R4-1-R-O1R4-4 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**. The `r0 = 4` statement (`FS(4)`) and the rotation theorem are re-derived: the prime-`p` group-algebra proof is correct (the zero case needs the empty word separated, R-O1R4-4), the windowed form is exact with the gap criterion (exhaustively checked for `p <= 9`), and the `L = 6` certificate is rebuilt from scratch, including an explicit Euler circuit `S` of length `465`: `E` is a circulation with all order-`1,2,3` marginals zero, every full-span `4`-marginal zero, the short `(0,1,2,3)`/`0000` marginal `2`, negative support exactly the simple `31`-cycle `C`, and `c_S = E + 15C` connected with `465` windows, so `S` is `3`-balanced against `C`, `r0 = 4` and every separating `4`-set has span at most `L-2`. The full-window weight is exact at `L = 2` on two truths by direct read-law enumeration (`M^{otimes L} diag(mu) (M^{otimes L})^T`, inverse `K^{otimes L} diag(mu)^{-1} K^{otimes L}`, quadratic form), and the Cauchy-Schwarz ratio is re-derived. The repairs are: R-O1R4-1 the `r0 = 4` motivation is narrowed to `L = 400` (`TB` is triple-balanced at `L = 400`, R-TB1); R-O1R4-2 verdict row 4 no longer says "no `r0 <= L`" (a non-triple-balanced truth has `r0 = 3`) and qualifies "not in `TB`" to `L = 400`; R-O1R4-3 (4.2) is the exact full-family variance optimum, not an upper bound (the maximizer has mean zero); R-O1R4-4 the empty-`Y` case in the rotation proof. Nothing is upgraded: `FS(4)`, `TB cap C_506`, `r0 <= L-1` (R-O1P-1), the shared-one exclusion and length rigidity stay **OPEN**, ENTRY E10 stays `LABEL: OPEN`, no branch, selector or constant changes, milestone 2 is not claimed, exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-21, O1 full-window product-weight packet).**
The note [x10-o1-jointw-506.md](x10-o1-jointw-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_jointw.py](verify_506_x10_o1_jointw.py), `1005`
checks with a pinned total, fatal blocks and semantic mutations, about `18` s and
`15` MB peak RSS) re-derives the exact full-window joint weight
`w* = K^{tensor L} z*`, `z* = (mu_S - mu_C)/mu_S`, with exact value
`chi^2 = p^2 h^2 sum_y (mu_S - mu_C)^2/mu_S` ([x10-o1-jointw-506.md](x10-o1-jointw-506.md) §2;
the audited original is [x10-o1-r04-506.md](x10-o1-r04-506.md) Theorems 4.1-4.2,
R-O1R4-3), and attacks the product-weight arm: in the `z` coordinates the product
weights are exactly the pure tensors, the exact slice decomposition
`kappa = sum_a w_a cos_a^2` holds ([x10-o1-jointw-506.md](x10-o1-jointw-506.md) §3.2), and it
gives the exact bound `G_v^2/V_v <= chi^2` for the product arm
([x10-o1-jointw-506.md](x10-o1-jointw-506.md) §3.4), attained iff `z*` is a pure tensor,
which is decidable by a flattening rank (§3.3). The exact best product weight in
general is a best rank-one approximation and is obstructed for a closed form
([x10-o1-jointw-506.md](x10-o1-jointw-506.md) §4); exact rational branch and bound
certifies `kappa in [0.96590..., 0.99]` on one pinned instance and
`[0.52743..., 0.60]` on another (§3.5). The `r0 = 4` fallback is already covered by
the merged audited [x10-o1-r04-506.md](x10-o1-r04-506.md) (`FS(4)` stays OPEN).
Nothing is upgraded: `J* = TB`, `TB cap C_506`, `r0 <= L-1` (R-O1P-1), the
shared-one exclusion and length rigidity stay **OPEN**, no branch, selector or
constant changes, `O1` stays **OPEN** on `Res400`, milestone 2 is not claimed,
exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**AUDIT-STATUS (2026-12-21, O1 full-window product-weight audit).**
Independent audit [x10-o1-jointw-506-review.md](x10-o1-jointw-506-review.md)
§0. Verdicts of [x10-o1-jointw-506.md](x10-o1-jointw-506.md) (verifier
written for the audit,
[verify_506_x10_o1_jointw_audit.py](verify_506_x10_o1_jointw_audit.py),
`1856` exact checks with a pinned total, about `17` s and `17` MB peak RSS;
the packet verifier reruns green at `1005` checks, about `16` s and `12` MB
peak RSS): Overall for merge into `optimal-noisy`: **PASS with repairs**
R-O1JW-1-R-O1JW-7 (applied on this audit branch); every packet item passes
after the repairs and O1 stays **OPEN**. The exact full-window weight
`w* = K^{tensor L} z*`, `z* = (mu_S - mu_C)/mu_S`, and the exact value
`chi^2 = p^2 h^2 sum_y (mu_S-mu_C)^2/mu_S` are re-derived and checked exactly,
the second-moment matrix `M^{tensor L} diag(mu_H) (M^{tensor L})^T` and its
inverse `K^{tensor L} diag(mu_H)^{-1} K^{tensor L}` are checked entrywise at
`L = 2` against a direct read-law enumeration, every pinned value of the note
is reproduced, and the product-arm claims are checked: product weights are
exactly the pure tensors, the slice decomposition is an inequality with
equality at the optimal slice, `kappa <= 1`, and `G_v^2/V_v <= chi^2` on the
product arm. The repairs are: R-O1JW-1 the upper-bound proof of Theorem 2.2
used `Var <= z^T D z` in the wrong direction (the shift to mean zero replaces
it); R-O1JW-2 the `F_a` display omitted the factor `mu_t(a)` and Theorem 3.2
(3.2) were stated as equalities for every `z_t` (they are inequalities with
equality at the optimum); R-O1JW-3 the middle equality
`N^2/Var = p^2 h^2 kappa` of Theorem 3.6 is false when the mean is nonzero
(the final `J*` bound is unaffected); R-O1JW-4 the covariance coordinates;
R-O1JW-5 the rank-`1` purity criterion is rank at most `1`; R-O1JW-6 the
packet verifier's vacuous `1/4` check; R-O1JW-7 the ratio name in Proposition
3.8. Nothing is upgraded: `J* = TB`, `TB cap C_506`, `r0 <= L-1` (R-O1P-1),
the shared-one exclusion and length rigidity stay **OPEN**, ENTRY E10 stays
`LABEL: OPEN`, no branch, selector or constant changes, `O1` stays **OPEN**
on `Res400`, milestone 2 is not claimed, exactly `epsilon = 1/20`, and there
is no `axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-22, O1 joint-weight structure packet).**
The note [x10-o1-struct-506.md](x10-o1-struct-506.md) (not independently
audited; exact verifier [verify_506_x10_o1_struct.py](verify_506_x10_o1_struct.py),
`473` checks with a pinned total, fatal blocks and semantic mutations, about
`4` s and `15` MB peak RSS) attacks the joint-weight optimum `(4.1)` of the
product arm structurally. New **proved**: `(4.1)` is exactly the cosine
maximization `cos_D(z,z*)^2` over pure tensors, `z* = (mu_S-mu_C)/mu_S`,
`D = diag(mu_S)` ([x10-o1-struct-506.md](x10-o1-struct-506.md) §2.1); every
maximizer is a common fixed point of the exact slice updates
`U_t(z') = diag(g)^{-1} b`, each of which never decreases the ratio and is
exact in its slice (§2.2); and the exact recursion
`kappa_best(L) <= sum_a w_a kappa_best(a)` over the four slices,
`w_a = F_a/sum F`, with equality iff one `z'` is simultaneously optimal for
every positive-weight slice (§2.3). The coordinate-subset families are
exactly solvable (`kappa_best(L) >= kappa_best(B)`; the exact one-factor
value `f_t^T diag(mu_t)^{-1} f_t` and the exact single-pattern value
`max_a f(a)^2/mu(a)`, §3.1), and at `L = 2` the problem reduces exactly to
`max_v sum_i (F_i.v)^2/(MU_i.v^2)` on `P^3` with the quadratic critical
system `u_i g_i = (Fv)_i`, `v_j h_j = (F^T u)_j` (§3.2). Exact rational
ascent (strictly increasing at every accepted step) pins witnesses
`A: 0.96590...`, `G: 0.52743...`, `C: 0.94897...`, `E: 0.49834...`, all
strictly above the [x10-o1-jointw-506.md](x10-o1-jointw-506.md) pins, the
`(0,2)`-marginal of `E` gives `0.50748...` with a certified pair upper end
`19/20`, and at `P` and `B` the ascent reaches `kappa = 1` exactly, so `z*`
is pure there and `kappa_best = 1` is decided (§3.3). The general optimum
stays the best rank-one approximation with no closed form; at `E` the
recursion weights are pinned and the weighted slice bound is `>= 0.993`, so
the recursion cannot certify `E` usefully, and the exact branch and bound at
an `L = 3` slice exceeds `2000` boxes at target `999/1000` (§4). No `J*`
band is closed: `J* = TB`, `TB cap C_506`, `r0 <= L-1` (R-O1P-1), the
shared-one exclusion and length rigidity stay **OPEN**, no branch, selector
or constant changes, `O1` stays **OPEN** on `Res400`, milestone 2 is not
claimed, exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**AUDIT-STATUS (2026-12-22, O1 joint-weight structure audit).** Independent
audit [x10-o1-struct-506-review.md](x10-o1-struct-506-review.md) §0. Verdicts
of [x10-o1-struct-506.md](x10-o1-struct-506.md) (verifier written for the
audit, [verify_506_x10_o1_struct_audit.py](verify_506_x10_o1_struct_audit.py),
`769` exact checks with a pinned total, about `1` min `40` s and `17` MB peak
RSS; the packet verifier reruns green at `473` checks): Overall for merge into
`optimal-noisy`: **PASS with repairs** R-O1ST-1-R-O1ST-8 (applied on this
audit branch); every packet item passes after the repairs and O1 stays
**OPEN**. The cosine form, the exact slice update and its equality criterion,
the fixed-point characterization, the exact recursion with its equality
criterion, the `L = 2` reduction and its critical system are re-derived, and
every pinned computation reproduces on independent code (Table 3.1, the six
witness pins with their improvement over the jointw pins, the recursion
weights and the weighted slice lower bound `0.99309...`, the `16407`/`10743`/
`1535` box certificates). The repairs are: R-O1ST-1 the coordinate-subset
inequality holds for `kappa_B^amb = (Varf_B/Varf) kappa_B^marg`, not for the
marginal `kappa_B` (`|B| = 1` gives `kappa_B = 1` while `kappa_best(A) <=
99/100`); R-O1ST-2 the `(0,2)`-marginal of E gives `0.50748...` only as
`kappa^marg` -- the ambient value is `0.34498...`, below the full-space
witness `0.49834...`, and the pair upper end `19/20` is marginal (the packet
verifier's cross-normalized comparison is repaired, same check count);
R-O1ST-3 the second-moment ratio is a lower bound for `N^2/Var_S`, not an
upper bound for the `J*` ratio (R-O1JW-3); R-O1ST-4 the every-`L` `r0 <= 16`
coverage is pair Proposition 5.7, tb2 Corollary 3.4 only reaching
`L = 5067339331` (R-O1TB2-3); R-O1ST-5 the band statement is qualified by the
padded-arm crossovers (`8208484465` at `C'`, `147753722246` at `C_Q(3)`);
R-O1ST-6 `f != 0` in the cosine/attainment statements; R-O1ST-7 the
zero-vector proportionality convention and the degenerate one-factor
attainment; R-O1ST-8 the `L = 2` caps are the jointw verifier's and `P`, `B`
are exact (not "only brackets"). No label is upgraded: `J* = TB`,
`TB cap C_506`, `r0 <= L-1` (R-O1P-1), the shared-one exclusion and length
rigidity stay **OPEN**, ENTRY E10 stays `LABEL: OPEN`, no branch, selector or
constant changes, `O1` stays **OPEN** on `Res400`, milestone 2 is not claimed,
exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-22, O1 upper end of the band).**
The note [x10-o1-upper2-506.md](x10-o1-upper2-506.md) (not independently
audited when this paragraph was written; exact verifier
[verify_506_x10_o1_upper2.py](verify_506_x10_o1_upper2.py), `511` checks with
a pinned total, fatal blocks and semantic mutations, about `4` s and `14` MB
peak RSS) attacks the band `17 <= r0 <= L-2` beyond the pinned crossovers. New **proved**: the per-shift chain bound
`E[Z_v^2] <= mu^r Phi(A,q)`, `Phi = (1/q^2) sum_{|d|<=q-1} (q-|d|) rho^{r-s(d)}`,
`rho = 196/215`, `s(d) = |A cap (A+d)|` (a strict refinement of
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) Lemma 2.3 for `q >= 2`, exactly empty
at `q = 1`); the family identity
`sum_c <E, tensor v ⊗ u_c> = (1-4 beta) <E, tensor v ⊗ 1>` at any free offset;
the exact last-coordinate kernel `max |G_2^{u_c,v_a}| = 3 beta/4 + 57/3136`;
and the padded chain bound
`V_v <= mu^{r0}[M(beta)/q_B + (1-1/q_B) rho beta^2 (1+19/(784 beta))]`.
Consequences: the upper half of the band, `L < 2(r0+1)`, is in `J*` for
**every** `L >= 400`; and for `q = floor(L/(r0+1)) >= 2` with `q < L - span A`
the certificate
`(4L-1)^2/64 >= (560L/C_eff) mu^{r0} Phi_pad` holds for every
`L <= 9008603253` (proved to `9008603215` by a monotone bound, exact to
`L* = 9008603253`, fails at `L*+1`). The exact obstruction is `rho`: the
off-diagonal placements always contribute `(1-1/q_B) rho beta^2`, so no
`beta` or `q_B` certifies beyond `C_eff/(560 mu^{r0} rho (1-1/q_B))`, i.e.
`9008603255.54...` at `r0 = 17`, `C'`. Nothing is upgraded: `J* = TB` is not
proved, `TB cap C_506` is neither shown empty nor nonempty, the band beyond
`L*` for `17 <= r0 < floor(L/2)` stays **OPEN**, `r0 <= L-1` (R-O1P-1), the
shared-one exclusion and length rigidity stay **OPEN**, no branch, selector
or constant changes, `O1` stays **OPEN** on `Res400`, milestone 2 is not
claimed, exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**AUDIT-STATUS (2026-12-22, O1 upper-end-of-band audit).** Independent audit
[x10-o1-upper2-506-review.md](x10-o1-upper2-506-review.md) §0. Verdicts of
[x10-o1-upper2-506.md](x10-o1-upper2-506.md) (verifier written for the audit,
[verify_506_x10_o1_upper2_audit.py](verify_506_x10_o1_upper2_audit.py), `601`
exact checks with a pinned total, about `1.5` min and `17` MB peak RSS; the
packet verifier reruns green at `511` checks): Overall for merge into
`optimal-noisy`: **PASS with repairs** R-O1UP-1-R-O1UP-7 (applied on this
audit branch); every packet item passes after the repairs and O1 stays
**OPEN**. The per-shift chain bound, the family identity, the padded chain
bound, the upper half of the band for every `L`, the exact crossover
`L* = 9008603253` and the ceiling `9008603255.54...` are re-derived and every
pin is reproduced on independent code. The repairs are: R-O1UP-1 the sum of
the four numerators in (3.2) is `>=`, not `=` (mixed-sign counterexample
`9/4, 21/4, 3, 3` at `S = 000`, `C = 01`, `L = 2`, `beta = 1`, sum `27/2` vs
`9`); R-O1UP-2 `(3.3)` needs `beta >= 411/784` (the maximum at `29/56` is
`1305/3136 > 1275/3136`); R-O1UP-3 the `c(d) <= 1` step of Lemma 3.3 is false
at an interior `t` (`A' = (0,2)`, `t = 1`, `d = 1`), repaired by
`c = 2 => s' <= r0-2`; R-O1UP-4 the `q`-jump at `L = 100000` is
`+1.1097...*10^{-10}`, not below `10^{-12}` (an upward jump; monotonicity
unaffected); R-O1UP-5 the binding row of Theorem 4.3 uses
`mu M < rho L^2 (1+x)`, not the bracket increase alone; R-O1UP-6 the word-size
count is `O(L + log n)` bits because only the last coordinate is
`O(log L)`-bit; R-O1UP-7 the packet verifier total is `511`, not `508`.
Nothing is upgraded: `J* = TB` is not proved, `TB cap C_506` is neither
shown empty nor nonempty, `r0 <= L-1` (R-O1P-1), the shared-one exclusion
and length rigidity stay **OPEN**, ENTRY E10 stays `LABEL: OPEN`, no branch,
selector or constant changes, `O1` stays **OPEN** on `Res400`, milestone 2 is
not claimed, exactly `epsilon = 1/20`, and there is no
`axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-22, O1 two-petal / short-petal packet).**
The note [x10-o1-petals-506.md](x10-o1-petals-506.md) (not independently
audited; exact verifier [verify_506_x10_o1_petals.py](verify_506_x10_o1_petals.py),
`111` checks with a pinned total, fatal blocks and semantic mutations, about
`55` s, and the corrected searcher
[verify_506_x10_o1_petals_search.go](verify_506_x10_o1_petals_search.go))
attacks the two-petal front of `TB`. New **proved**: no equal-`(2,3)` pair of
simple cycles sharing exactly one vertex has `min(|C|,|Y|) <= L-1`
(Theorem 3.1, from the audited short-length rigidity and the period argument),
and none has `|C| = |Y| = L` (Theorem 3.2, boundary bigrams). Hence a
two-petal `TB` truth would have `min(m,m2) = 1`, exactly one shared vertex,
and petals with `|C|, |Y| >= L`, not both `L` (Theorem 4.1); conditionally on the
shared-one exclusion and triple balance -- in particular at `L = 400`, where
`TB` is exactly the triple-balanced case, or with equal petal lengths --
there is no two-petal `TB` truth (Corollary 4.2 as repaired R-O1PE-1).
The remaining shared-one range `|C|, |Y| >= L` is **OPEN**, and length
rigidity does not by itself exclude the equal-length pairs there (at
`p = q` the vertex marginal separates, so `r0 <= L-1`, which `TB` permits).
New exact computation at `L = 8`: the corrected `B(2,7)` search over cycle
lengths `<= 25` covers `938076` simple cycles with `257` equal groups and
`287` pairs, `0` mixed-length groups and `0` shared-one pairs (cross-checked
in Python at lengths `<= 16`, where `6130` cycles give `6` groups / `6`
pairs); the primitive censuses at `L = 8` (`maxlen 16`) and `L = 9`
(`maxlen 14`) have no unequal-length pair with a simple member and no
shared-one pair. The audited searcher's `uint64` vertex mask is exact only
for `K <= 6`; at `K = 7` it truncates and admits repeated vertices, so the
`L = 8` run uses a widened `[4]uint64` copy (the `K <= 6` results, including
the audited cap-37 table, are unaffected). `TB cap C_506` is neither shown
empty nor nonempty; `r0 <= L-1` (R-O1P-1), `J* = TB`, shared-one exclusion at
`p, q >= L` and length rigidity stay **OPEN**; no branch, selector or
constant changes; `O1` stays **OPEN** on `Res400`, milestone 2 is not
claimed, exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**AUDIT-STATUS (2026-12-22, O1 two-petal / short-petal audit).** Independent
audit [x10-o1-petals-506-review.md](x10-o1-petals-506-review.md) §0. Verdicts
of [x10-o1-petals-506.md](x10-o1-petals-506.md) (verifier written for the
audit, [verify_506_x10_o1_petals_audit.py](verify_506_x10_o1_petals_audit.py),
`274` exact checks with a pinned total, about `68` s and `23` MB peak RSS; the
packet verifier reruns green at `111` checks, about `92` s; the audit searcher
[verify_506_x10_o1_petals_audit_search.go](verify_506_x10_o1_petals_audit_search.go)
reproduces the cap-25 table and summary): Overall for merge into
`optimal-noisy`: **PASS with repairs** R-O1PE-1-R-O1PE-5 (applied on this
audit branch); every packet item passes after the repairs and O1 stays
**OPEN**. The short-petal exclusion (Theorem 3.1) and the boundary case
`p = q = L` (Theorem 3.2) are re-derived, and both proofs use only equal
normalized degree-`2` marginals (R-O1PE-2), so Theorem 4.1(4)-(5) stand. The
repair is: R-O1PE-1 Theorem 4.1(3) ("triple balance") is not available for
every `TB` truth at large `L`: `TB = PB1 \ A3*` is exactly the
triple-balanced case only at `L = 400` (R-TB1), so item (3) and Corollary 4.2
are narrowed to triple-balanced `S` -- automatic at `L = 400`, for
`560 V3max L <= C'` (`L <= 178114`), and for `p = q` at every `L >= 400`,
where a nonzero triple numerator is a multiple of `p >= L`. Items
(1), (2), (4), (5) are unaffected. R-O1PE-3/R-O1PE-4 narrow the Sec. 5
descriptions of blocks `[C]` (equal lengths are required) and `[F]`
(`B(2,4)`, and the fibre is checked only by the audit verifier); R-O1PE-5
narrows the searcher hash scope for `n <= K`. Sixteen further mutations of the
packet verifier (12 data-level, 4 statement-level) are all rejected
([verify_506_x10_o1_petals_audit_mutations.py](verify_506_x10_o1_petals_audit_mutations.py)).
Nothing is upgraded: `TB cap C_506` is neither shown empty nor nonempty,
shared-one exclusion at `p, q >= L`, length rigidity, `r0 <= L-1`
(R-O1P-1) and `J* = TB` stay **OPEN**, ENTRY E10 stays `LABEL: OPEN`, no
branch, selector or constant changes, `O1` stays **OPEN** on `Res400`,
milestone 2 is not claimed, exactly `epsilon = 1/20`, and there is no
`axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-22, O1 `S_401` witness + two-petal
vertex-count packet).** The note [x10-o1-s401-506.md](x10-o1-s401-506.md)
(not independently audited; exact verifier
[verify_506_x10_o1_s401.py](verify_506_x10_o1_s401.py), `100` checks with a
pinned total, fatal blocks and semantic mutations, about `11` s) states the
witness `S_401` exactly (`L = 400`, `p = 401`, `C = A^397 C A C C`,
`W = A^397 C C A C`, `S_401 = C^m W`, `h = (m+1)p =
7186445405187335853564679569010754240872901254382500541188440`) and
re-derives its certification by the triple-arm product weight
([x10-o1-s401-506.md](x10-o1-s401-506.md) §3.2): the `CCC` triple at
`(0,1,3)` has `e = 0`, `d_h = 1`, `N_P = 401`,
`Var_P = 9 alpha^6/397 + 1/4 = 3440592013777/12243868844032`, and
`560 Var_P L/C' = 430074001722125/8559084687109820416 < 1`, so
`S_401 in A3_ann`. The arm is `(P-sound)` at `52500 C_eff` and
`(P-complete)` on `A3*` at `N_7`, in worst-case `O(nL)`, with
`C' = 1252698796`, `C_eff = max(C_Q(Q), C')`, `Q <= 1021`,
`C = 2^4149`; at `C_eff = C'`, `B = h`, `u = 3` one has
`N_7 = ceil(C' h^4 * 3/400) =
25059040955337648785385853038284890842266552964228354252530121931938311452112013309441937322243607913552692087261780210958725481345781714958756008700320184690425775057100049499479407030879788897714106086209787088297271118293589023710974720035731891200`
(`251` digits, `>= 4D`). The vertex arm does not cover the witness (vertex
numerators `0/401` against the exact `4164745301` boundary at `L = 400`),
and `S_401` lies in `A3*`, not in `TB`. On the next front the merged petals
work did not close it: Theorem 5.1 of the note proves that a two-petal word
with `V(Y)` not contained in `V(C)` is not `(L-1)`-balanced, so
`r0 <= L-1`; hence every two-petal truth has `r0 <= L-1`, a two-petal
`TB` truth has `3 <= r0 <= L-1` (with `4 <= r0` when it is triple-balanced,
in particular at `L = 400`), and the two-petal part of the `r0 = L`
band is empty. The shared-one exclusion at `p, q >= L`, length rigidity and
`TB cap C_506` stay **OPEN**; no branch, selector or constant changes;
`O1` stays **OPEN** on `Res400`.

**AUDIT-STATUS (2026-12-22, O1 `S_401` witness + two-petal vertex-count
audit).** Independent audit
[x10-o1-s401-506-review.md](x10-o1-s401-506-review.md) §0. Verdicts of
[x10-o1-s401-506.md](x10-o1-s401-506.md) (verifier written for the audit,
[verify_506_x10_o1_s401_audit.py](verify_506_x10_o1_s401_audit.py), `1327`
exact checks with a pinned total, about `11` s and `38` MB peak RSS; the
packet verifier reruns green at `100` checks, about `8` s): Overall for merge
into `optimal-noisy`: **PASS with repairs** R-O1S4-1-R-O1S4-5 (applied on
this audit branch); every packet item passes after the repairs and O1 stays
**OPEN**. The witness data, the bouquet structure, the `CCC (0,1,3)`
certificate (`e = 0`, `d_h = 1`, `N_P = 401`,
`Var_P = 3440592013777/12243868844032`,
`560 Var_P L/C' = 430074001722125/8559084687109820416 < 1`), the
`4164745301` vertex boundary and the exhaustive `B(2,3)`/`B(2,4)` counts
(`19`/`179` cycles, `555`/`67467` instances, `0` balanced) all reproduce
independently, and Theorem 5.1 is re-derived. The repairs are: R-O1S4-1
`r0 >= 4` for a two-petal `TB` truth only when it is triple-balanced (R-TB1;
automatic at `L = 400`); R-O1S4-2 the `|Y| = 1` case added to Corollary
5.2's proof; R-O1S4-3 Sec. 5.2 qualified by the sub-threshold `p != q` case
of R-O1PE-1; R-O1S4-4 the share import qualified by triple balance (R-S3);
R-O1S4-5 `C_Q`, `Qmax` and `C = 2^4149` are imported, not recomputed in
`[A]`. Nothing is upgraded: `TB cap C_506` is neither shown empty nor
nonempty, the shared-one exclusion at `p, q >= L`, length rigidity, the
general `r0 <= L-1` (R-O1P-1) and `J* = TB` stay **OPEN**, ENTRY E10 stays
`LABEL: OPEN`, no branch, selector or constant changes, `O1` stays **OPEN**
on `Res400`, milestone 2 is not claimed, exactly `epsilon = 1/20`, and there
is no `axiom`/`sorry`/`admit`.

**Progress, not a closure (2026-12-22, O1 `r0 = 5` analogue packet).**
The note [x10-o1-r05-506.md](x10-o1-r05-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_r05.py](verify_506_x10_o1_r05.py), `4272`
checks with a pinned total, fatal blocks and semantic mutations, about `1.3`
s) defines `FS(5)` (every `S in PB1` with `r0 = 5` has a separating `5`-set of
span `L-1`; **OPEN**) and proves that `r0 = 5` already forces triple balance,
hence `S in TB` (Lemma 1.1); the equal-length two-petal case is excluded in
the covered range by the audited rotation theorem (Corollary 1.2, imported
from [x10-o1-r04-506.md](x10-o1-r04-506.md)). At the difference level `FS(5)`
is **refuted exactly**: at `L = 9` an integer circulation `E` on the `512`
binary `9`-mers and a simple Hamiltonian `256`-cycle `C` have negative
support exactly `C`, vanish at every marginal of order `<= 4` and at every
full-span `5`-set, and separate at the short `5`-set `(0,1,2,3,4)` with
pattern `00000` (`7252674016` against `T_{A0}(C) = 8`). With
`m = 263782109575`, `c_S = E + m 1_C` is a nonnegative connected circulation
of total `h = 67528220051200 = 256 m`, so its Euler circuit `S` is
`4`-balanced against `C`, balanced at every full-span `5`-set and has
`r0(S,C) = 5`; it is not claimed to be in `C_506` (no singleton fibre). A
`C_506` witness at `r0 = 5` would still need the shared-one exclusion,
length rigidity or `TB cap C_506` nonempty, all **OPEN**, and no general
`r0` pattern is proved. `TB cap C_506`, `r0 <= L-1` (R-O1P-1), the
shared-one exclusion and length rigidity stay **OPEN**; no branch, selector
or constant changes; `O1` stays **OPEN** on `Res400`, milestone 2 is not
claimed, exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**AUDIT-STATUS (2026-12-22, O1 `r0 = 5` analogue audit).** Independent audit [x10-o1-r05-506-review.md](x10-o1-r05-506-review.md) §0. Verdicts of [x10-o1-r05-506.md](x10-o1-r05-506.md) (verifier written for the audit, [verify_506_x10_o1_r05_audit.py](verify_506_x10_o1_r05_audit.py), `8307` exact checks with a pinned total, about `34` s and `16` MB peak RSS; the packet verifier reruns green at `4272` checks, about `1.4` s): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R5-1-R-O1R5-4 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**. The `r0 = 5` statement `FS(5)` is exact and stays **OPEN**, and Lemma 1.1 (`r0 = 5` forces triple balance, hence `S in TB`) is re-derived. The `L = 9` difference-level certificate is rebuilt from scratch in an independent representation (9-mers as integer bit vectors, tensor-contraction marginals, union-find connectivity): `C` is a Hamiltonian `256`-cycle of `B(2,8)` with distinct `9`-windows, `E` is a circulation with `gcd 1`, sum `0`, min `-263782109575`, max `269967216868`, `256/35/221` negative/zero/positive entries, every order-`1,2,3,4` marginal zero (`2850`) and every full-span `5` marginal zero (`35` sets, `1120` values), negative support exactly `C` with `E >= 0` off it, and the short `(0,1,2,3,4)`/`00000` marginal `7252674016` against `T_{A0}(C) = 8`; with `m = 263782109575`, `c_S = E + m 1_C` is a nonnegative connected circulation of total `h = 67528220051200 = 256 m` with `476` positive edges and one zero `C` edge, so every Euler circuit `S` is `4`-balanced against `C`, balanced at every full-span `5`-set, separates at `A0` and has `r0(S,C) = 5` with every separating `5`-set of span at most `L-2`. The repairs are: R-O1R5-1 the Corollary 1.2 proof used the `PB1` bound `r0 <= L` for an arbitrary two-petal truth (the definitional `|A| <= L` replaces it); R-O1R5-2 the two-petal `r0 <= L-1` import row is narrowed to Corollary 5.2's scope (`S in C_506`, edge-disjoint petals, not used as a proof step); R-O1R5-3 `C' = 1252698796` is cited from [x7-residual-506.md](x7-residual-506.md) Sec. 1 / [x7-residual-audit-506.md](x7-residual-audit-506.md), not only `x7-q3`; R-O1R5-4 the `p = 401, L = 400` coverage sentence is narrowed to `p = 401`. Nothing is upgraded: `FS(5)`, a `C_506` truth at `r0 = 5`, the general `r0` pattern, `TB cap C_506`, `r0 <= L-1` (R-O1P-1), the shared-one exclusion and length rigidity stay **OPEN**, ENTRY E10 stays `LABEL: OPEN`, no branch, selector or constant changes, `O1` stays **OPEN** on `Res400`, milestone 2 is not claimed, exactly `epsilon = 1/20`, and there is no `axiom`/`sorry`/`admit`.

**AUDIT-STATUS (2026-12-23, O1 `r0 = 6` analogue audit).** Independent audit [x10-o1-r06-506-review.md](x10-o1-r06-506-review.md) of [x10-o1-r06-506.md](x10-o1-r06-506.md) (independent verifier [verify_506_x10_o1_r06_audit.py](verify_506_x10_o1_r06_audit.py), 32 exact checks, pinned total, about 1 s and under 1.5 GB peak RSS; the packet verifier reruns green at 32 checks, about 0 s): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R6-1-R-O1R6-6 (repairs applied on this review branch); every packet item passes after the repairs and O1 stays **OPEN**. The exact constraint-count obstruction: at L <= 18 constraints outnumber 2^L variables, and at L >= 20 exact rational linear algebra on 2^L variables is infeasible. The general r0 pattern partial proof holds: for every r0 >= 4, r0 implies triple balance and S in TB; FS(r0) is open at every r0 in [4,L]; no C_506 witness is known at any r0. No leaf is upgraded: O1 stays **OPEN**.

NOTE (2026-12-23, O1 sharelen packet, not independently audited): [x10-o1-sharelen-506.md](x10-o1-sharelen-506.md) (verifier [verify_506_x10_o1_sharelen.py](verify_506_x10_o1_sharelen.py), 14808 exact checks, pinned total) gives the forced-long-petal reduction for the PB1 two-petal case: `p>=L` plus imported short-cycle length rigidity forces `q>=L` (Lemma 2.2), so `p,q>=L` is the whole remaining case. The edge-disjoint singleton-fibre two-petal TB subpart is exactly a shared-one equal-`(2,3)` simple pair with `p,q>=L` and `min(m,m2)=1` (Theorem 2.3). Shared-one exclusion at `p,q>=L` would empty that subpart (Corollary 2.4); length rigidity would only reduce it to the equal-length case (prime+window excluded by imported rotation; composite/out-of-window open, Proposition 2.5). Neither exclusion nor rigidity is proved; no label is upgraded and O1 stays **OPEN**.

**AUDIT-STATUS (2026-12-23, O1 sharelen audit).** Independent audit [x10-o1-sharelen-506-review.md](x10-o1-sharelen-506-review.md) (independent verifier [verify_506_x10_o1_sharelen_audit.py](verify_506_x10_o1_sharelen_audit.py), 16452 exact checks; target verifier reruns green at 14808). Overall: **PASS with repairs** R-O1SLN-1 (Theorem 2.3 converse/“exactly” wording narrowed so remaining `C_506/PB1/R3` benchmark membership is explicit; no mathematical claim strengthened). Lemma 2.2/Thm 2.3/Cor 2.4/Prop 2.5 check as reductions/boundary claims at the cited audited scopes; no `r0<=L-1` reintroduced; no shared-one exclusion, length rigidity, `TB cap C_506` closure, milestone-2/Lean/manuscript claim. ENTRY E10 / O1 stays **OPEN** (no label upgrade).

NOTE (2026-12-23, O1 shone packet, audited below): [x10-o1-shone-506.md](x10-o1-shone-506.md) (verifier [verify_506_x10_o1_shone.py](verify_506_x10_o1_shone.py), 590 exact checks, pinned total) records the count-one transfer / repeated-triple obstruction for the target shared-one equal-`(2,3)` simple pair with `p,q>=L`, `min(m,m2)=1`, edge-disjoint, singleton fibre (sharelen Thm. 2.3 / R-O1SLN-1, benchmark-membership caveat retained). For non-divisible unequal lengths both sides force every positive shared-vertex degree-3 pattern count to be `>=2`; for divisible unequal lengths the multiple-length side does. No shared-one exclusion proof and no in-class witness; audited/recorded ranges remain witness-free. No label upgrade; O1 stays **OPEN**.

**AUDIT-STATUS (2026-12-23, O1 shone audit).** Independent audit [x10-o1-shone-506-review.md](x10-o1-shone-506-review.md) (independent verifier [verify_506_x10_o1_shone_audit.py](verify_506_x10_o1_shone_audit.py), 581 exact checks; target verifier reruns green at 590 checks). Overall: **PASS with repairs** R-O1SHO-1..3 (row 1 narrowed to the R-O1SLN-1 benchmark-membership caveat; Sec. 2.1 `d>1` remark clarified; Lemma 2.3 prose clarified with no mathematical change; target verifier pinned total/comment corrected and D6-D8 made non-silent). Corollary 2.2 is a valid specialization of imported lens Lemma 3.3 (R-O1L-3); Lemma 2.3 case split is correct; boundary/census claims are scoped to cited complete/recorded ranges. No exclusion proof, no witness, no `r0<=L-1` general theorem, no label/milestone/Lean/manuscript upgrade. ENTRY E10 / O1 stays **OPEN**.
NOTE (2026-12-23, O1 length-rigidity obstruction packet): [x10-o1-lrig-506.md](x10-o1-lrig-506.md) (verifier [verify_506_x10_o1_lrig.py](verify_506_x10_o1_lrig.py), 132 exact checks, pinned total) gives a sharp obstruction characterization for the remaining `p,q>=L` length-rigidity case: any hypothetical unequal-length simple-simple equal-`(2,3)` pair would separate at contiguous degree `L-1` while agreeing at degrees `2,3`, satisfy divisibility/branching constraints, and lie outside the diagonal-period method (Theorem 2.2); the divisible `q=k p` shape survives lower-degree necessary conditions (Proposition 2.3). No proof/counterexample; O1 stays **OPEN**.

**AUDIT-STATUS (2026-12-23, O1 length-rigidity obstruction audit).** Independent audit [x10-o1-lrig-506-review.md](x10-o1-lrig-506-review.md) of [x10-o1-lrig-506.md](x10-o1-lrig-506.md) (independent verifier [verify_506_x10_o1_lrig_audit.py](verify_506_x10_o1_lrig_audit.py), 340 exact checks; target verifier [verify_506_x10_o1_lrig.py](verify_506_x10_o1_lrig.py) reruns green at 132). Overall: **PASS with repairs** R-O1LRIG-1..2 (R-O1LRIG-1: false `q'|T_A(Y)` equivalence in Prop. 2.3 narrowed to a forward implication; R-O1LRIG-2: unused "assume for contradiction" framing removed from Thm. 2.2). Theorem 2.2/Prop. 2.3 check as obstruction/reduction claims at the cited audited scopes; no `r0<=L-1` reintroduced; no length-rigidity proof, no counterexample, no `TB cap C_506` closure, no milestone-2/Lean/manuscript claim. ENTRY E10 / O1 stays **OPEN** (no label upgrade).

**Progress, not a closure (2026-12-22, O1 `r0 = 6` analogue packet).**
The note [x10-o1-r06-506.md](x10-o1-r06-506.md) (not independently audited;
exact verifier [verify_506_x10_o1_r06.py](verify_506_x10_o1_r06.py), `32`
checks with a pinned total, fatal blocks and semantic mutations, under
1 s) defines `FS(6)` (every `S in PB1` with `r0 = 6` has a separating
`6`-set of span `L-1`; **OPEN**) and proves that `r0 = 6` already forces
triple balance, hence `S in TB` (Lemma 2.1); the equal-length two-petal case
is excluded in the covered range by the audited rotation theorem
(Corollary 2.2, imported from [x10-o1-r04-506.md](x10-o1-r04-506.md)).
At the difference level `FS(6)` is **not established**: the certificate
method that gave exact refutations at `r0 = 4` (`L = 6`) and `r0 = 5`
(`L = 9`) is obstructed at `r0 = 6` by constraint count (Sec. 3 of the
note): at every `L` where exact computation is feasible (`L <= 18`) the
constraints outnumber the `2^L` variables, and at `L >= 20` where the
variables catch up, exact rational linear algebra on `2^L` variables is
infeasible. No exact certificate is constructed, and no `C_506` truth at
`r0 = 6` is known. Every `C_506` route needs the shared-one exclusion,
length rigidity, or `TB cap C_506` nonempty, all **OPEN**. The general
pattern is partially proved: for every `r0 >= 4`, `r0` implies triple
balance and hence `S in TB`; `FS(r0)` is open at every `r0 in [4,L]`;
difference-level refutations exist exactly at `r0 = 4` and `r0 = 5`; no
`C_506` witness is known at any `r0`. `TB cap C_506`, `r0 <= L-1`
(R-O1P-1), the shared-one exclusion and length rigidity stay **OPEN**; no
branch, selector or constant changes; `O1` stays **OPEN** on `Res400`,
milestone 2 is not claimed, exactly `epsilon = 1/20`, and there is no
`axiom`/`sorry`/`admit`.

**Closes M2 if proved?** It closes one of the four remaining branch
obligations; alone it does not close M2. If O1-O4 are all proved with both
halves, M2 closes; if O7 supplies the shared `(P-sound)` half, O1-O4 need
only their `(P-complete)` halves and O5 follows from O7.

### O2. `X8'` on the residual middle band `R2_open` (E13)

**Statement.** The same promise-certified-branch statement on
`R2 = {6L/5 <= h < K}` outside the audited positives, i.e. on
`R2_open = R2 \ (W_band u H_gamma3)`, with `(P-complete)`, `(P-sound)` and a
certificate.

**Slice.** `R2`, `L >= 400` (the `W_band` proof needs `L >= 400`).

**Already ruled out.** `W_band` is `h`-correct (E14) and `H_gamma3` is
covered by the composed selector (E15). The score self-check of
Proposition 5.4 fails as an interface (composition3 §5.2 and §6.3 `(F4)`).
On the residual band the fixed-point contraction is refuted and its `N*`
comparison FAILS (r2-mass-fp-audit §3.2); the mass interface fails for every
constant cap (r2-budget-506.md); two non-search interfaces miss the target
(r2-route2-506.md); and the finite `Clust` obstruction is not an obstruction
(r2-residual-band-audit-506.md). Under Definition 3.1 the regime is
refuted at `L >= 400` (composition3 §6.1).

**Progress (session 50, 2026-12-15, `research/506-s50-r2open-20261215`).**
[r2-open-506.md](r2-open-506.md) does not shrink `R2_open`, constructs no
branch and proves neither half of `X8'`. It records two exact facts and one
interface obstruction. `R2_open` is nonempty for every `h in R2` at every
`L >= 400`: the family `A^{h-1}C` lies in `C_506 cap R2_open` (Theorem 2.2
there). At `L = 400` it contains the explicit pair `S`, `T` of
[r2-mass-506.md](r2-mass-506.md) Theorem 4.2, which has
`N_{L-1}(S) = N_{L-1}(T)` (Theorem 2.1 there). The obstruction: no branch
whose producer **and** verifier are sub-read -- on every read, the union of
the positions they inspect has extent at most `L-1` -- is promise-certified
on a home class containing `S` or `T` (Theorem 3.2 there), because
`(P-complete)` on one truth transfers through the blindness to a verified
wrong output on the other, contradicting `(P-sound)`. In particular
read-local content confined to one interval of length `L-1` per read cannot
certify a branch (Corollary 3.3), while a full read-local de Bruijn walk is
not sub-read and is not excluded by this obstruction; and the quantitative
frontier is that at `u = 3` a certified `m`-full-read branch must have
`m >= 345` (Proposition 4.2; necessary, not shown tight). This is a
statement about a stated interface class, not a lower bound for general
`O(nL)` algorithms; `O2` stays **OPEN**.
Independent audit (session 50):
[r2-open-audit-506.md](r2-open-audit-506.md) -- item 2 **FAIL as stated,
PASS with repair R1**: sub-read must bound the union of all queries on a
read (two extent-`1` queries at positions `0` and `L-1` recover the
extent-`L` two-block statistic), the branch interface as a whole must be
sub-read, and the full `(L-1)`-mer profile / read-local de Bruijn walk is
the full read, not sub-read; the `345` frontier is a necessary condition
for `m`-full-read branches only (R2). Items 1 and 3 PASS, item 4 PASS with
wording repairs R3-R4; no branch and no shrinkage.

**Progress (session 50, 2026-12-15, `research/506-s50-r2full-20261215`).**
[r2-full-506.md](r2-full-506.md) follows the sub-read obstruction with the
full-read question and constructs no certificate; `O2` stays **OPEN**. It
proves a necessary condition for every branch, full-read or not: if a
branch is complete on a truth `g` and sound against another truth `S` at
`n` reads, then `TV(q_S^n, q_g^n) >= 1 - 2^{1-u}`, hence, with
`Lambda_u = -ln(2 sqrt(2^-u (1-2^-u)))`,
`n D_B(q_S,q_g) >= Lambda_u` (Theorem 3.1, corrected form; the originally
claimed `(u-1) ln 2` form used a false `TV <= 1-A^n` step and is
withdrawn -- see [r2-full-audit-506.md](r2-full-audit-506.md)). At the
explicit pair of [r2-mass-506.md](r2-mass-506.md) Theorem 4.2
(`S, T in R2_open` at `L = 400`, `TV = 49/22500`) this gives `n >= 190`
at `u = 3`, `333` at `u = 4`, `485` at `u = 5` total reads (Corollary
3.2); compare the `345/402/431` *fully-read* reads of the `m`-full-read
frontier of [r2-open-506.md](r2-open-506.md) (a different count, for a
narrower interface class). The pair's
structure is computed exactly: its two `L`-spectra agree on `1197` windows,
the six differing windows are `(letter) v (letter)`, the signed difference
is `(1/h) R (x) P_v` with `rank R = 2` and `max |R| = 196/225`. For the
exact-window multiplicity kind (reads hashed once as full `L`-mers and
compared with the candidate's window multiset) the per-read `KL` between
`S` and `T` is bracketed in `(7.30, 7.31) x 10^-12`, so the kind needs at
least `1.1 x 10^11` reads at `u = 3` where `880000` reads suffice for the
optimal test; at `L = 1000` the bracketed `KL` is `1.2587 x 10^-25`, so
`max(c_q,C_0) >= 6.7 x 10^6` against `(Upoly)` (growth of this ratio in
`L`, like `(20/19)^L`, is an estimate, not proved for general `L`). A
refutation at the promise scale is shown to be exactly a statement about
an upper bound on `N*` at `B > L`; with the audited `(Upoly)`
`N* <= 4B^4(B+u)` the exact-window kind is not refuted at `L = 400`
(forced constant of order `10^-5`), and for histogram-ball
kinds the exact obstruction is the total variation itself. This is a
statement about stated interface kinds, not a lower bound for general
`O(nL)` algorithms. Independent audit (session 50):
[r2-full-audit-506.md](r2-full-audit-506.md) -- item 1 **FAIL as stated**
(the `TV <= 1-A^n` step is reversed; corrected frontier
`190/333/485`), items 2 and 4 PASS, items 3 and 5 PASS with repairs
(corrected constants; `L`-growth labelled an estimate); no branch and
no shrinkage; `O2` stays **OPEN**.

**AUDIT-STATUS (2026-12-23, O2 full-read boundary/cert audit, x10-o2-cert-506).** Independent
audit [x10-o2-cert-506-review.md](x10-o2-cert-506-review.md). Verdicts
(verifier written for the audit,
[verify_506_x10_o2_cert_audit.py](verify_506_x10_o2_cert_audit.py), exact
`Fraction`/integer arithmetic, no randomness; independently recomputes the
L=400 pair structure/TV/Delta_inf and the exact-window KL bracket
`7.30e-12 < KL < 7.31e-12`, and checks the L=1000 `(Upoly)` obstruction
arithmetic): Overall for merge into `optimal-noisy`: **PASS with repairs**
R-O2CT-1 (applied on this audit branch; C1 narrowed to the repaired
r2-open whole-interface sub-read wording; broken local r2-* reference
files disclosed). `O2` stays **OPEN**, no leaf is upgraded, and
milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-19, `research/506-s50-o2pos-20261219`).**
[r2-pos-506.md](r2-pos-506.md) works the positive direction and constructs
no branch; `O2` stays **OPEN**. It states the two halves as branch
properties (Theorem 2.1): for a verifier that accepts a candidate with its
own spectrum, `(P-complete)` is exactly recovery on `H_q` at `N_q`, and the
abstaining branch has `(P-sound)` for every `C_0`, so the content is the
conjunction. It tests the explicit pair: the two-point test needs at most
`ceil(2u ln 2/TV^2)` reads and this is below `3 N*` for every `u >= 3`
(`TV = 49/22500`, with `X5(2)`), so the pair does not obstruct `c_8 = 3`;
the audited `190/333/485` frontier is necessary, not tight (Theorem 3.1).
It settles the Eulerian constraint at the pair exactly: the exact
`(L-1)`-profile has `6 = 3!` unit circulations, of which exactly two are
single-cycle words, `S` and `T` (Theorem 4.1); hence the exact-oracle
marginal-Eulerian interface cannot be correct on both truths, and the
sub-read form cannot be promise-certified (Corollaries 4.3-4.4).
It records that `O7`'s audited `Psi^sharp_u` cannot supply the
`(P-complete)` half for `R2` -- its `|g| = L` gate rejects every `R2`
rotation, since `h >= 6L/5 > L` (Theorem 5.1) -- while it does supply
`(P-sound)` at `2^203`; and states exactly what `O7` must supply (§5.2).
This is a progress summary, not an audit, and it upgrades no label:
`O2` stays **OPEN** (its audit status is the `AUDIT-STATUS` of `E13`).
No lower bound for general `O(nL)` algorithms is claimed.

**Progress (session 50, 2026-12-19/20, `research/506-s50-o2win-20261219`,
UNAUDITED).** [x10-o2-win-506.md](x10-o2-win-506.md) §0 answers the ranked
packet 7 of the route review and decides neither of its two goals; `O2`
stays **OPEN**. It states the exact-window kind's one-read law and the
no-refutation certificate `n_K <= ceil(2u ln2/H^2)`: a certified Hellinger
lower bound above `2u ln2/N_ub` proves that a given pair forces no
constant. It searches for a second pair in the in-class A-family
`S = A^{h_S-1}C`, `T = A^{h_T-1}C` (both in `C_506 cap R2_open` by the
audited Theorem 2.2 of r2-open) whose exact-window `KL` is computed with
rigorous rational brackets: the smallest `KL` is `3.93335e-16`
(`h_T = 1200`, `d = 1`) and no computed pair is refuted (the closest is
`h_T = 600`, about `4.05` times its threshold); the `d = 1` pairs are not
certified as non-refuting (`n_K/N_ub` about `2.0`-`2.5`), while the
`d = 2` pair (`4.98339e-1`) and the existing v-pair (`2.91466e-4`) are.
A general impossibility over all pairs is **OPEN**. For the `345`-read tag
it proves that `345` reads need read-law Chernoff information
`C >= Lambda_3/345 = 1.19808e-3`; the exact-window kind has
`D_B <= KL/2 < 3.66e-12` and is excluded, the affinity bound does not
certify any test at `345`, and the read-law `C` is unknown (only
`TV^2/2 = 2.37135e-6 <= C`), so no tag is constructed. Companion exact
verifier: `verify_506_x10_o2_win.py` (22967 checks). This is a progress
note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-20, O2 win/no-tag packet audit).** Independent
audit [x10-o2-win-506-review.md](x10-o2-win-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_x10_o2_win_audit.py](verify_506_x10_o2_win_audit.py), `13268`
exact checks default and `16095` with `--slow`, about `37` s and `19` MB
peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2W-1-R-O2W-8 (applied on this audit branch); item 1 FAILs as delivered and is corrected by R-O2W-1, every other item passes after its repairs, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-20, `research/506-s50-o2sup-20261220`,
UNAUDITED).** [x10-o2-sup-506.md](x10-o2-sup-506.md) attacks `(SUP')` with the
Eulerian constraint at the pair and constructs no read-based decision; `O2`
stays **OPEN**. It proves a general Eulerian block theorem
([x10-o2-sup-506.md](x10-o2-sup-506.md) §3): when every `(L-1)`-mer occurs
once, the de Bruijn circulation set is a product of symmetric groups over the
`(L-2)`-multiplicities, with `prod c_z!` candidates, all uniform L-spectra and
pairwise distinct. At the pair ([x10-o2-sup-506.md](x10-o2-sup-506.md) §4)
the exact `(L-1)`-profile has `6` circulations, all uniform on `1200`
windows, pairwise incompatible under the `(SUP')` weight clause
(`1/1200` against at most `1/5760000`), of which exactly `2` are word spectra
`S`, `T`; the pair's threshold graph is `400` triangles, so it lies in
`R2_small = R2_tri^m` and not in `R2_pair`. The one-repeated range theorem
([x10-o2-sup-506.md](x10-o2-sup-506.md) §5) gives `c!` candidates and
`(c-1)!` word preimages for multiplicity `c`, exact ranges `1,1,2,6` at
`c = 1,2,3,4`, realized at `L = 400` by `V_2`, `V_3 = S`, `V_4` with `400`
components of size `c`: support is recoverable from the exact profile iff
`c <= 2`, and the pair is the first ambiguous case. The Eulerian step is
`O(h prod c_z!)`, not the bottleneck. What remains is a both-errors read test
([x10-o2-sup-506.md](x10-o2-sup-506.md) §6): the pair is compatible at `3 N*`
(Theorem 3.1) and no `O(nL)` statistic at `C N*` is known. Among the six
`V_4` truths the minimum pairwise `TV` is `49/30000`, raising the necessary
frontier to `253/444/646` at `u = 3/4/5`
([x10-o2-sup-506.md](x10-o2-sup-506.md) §5, Theorem 5.2). Companion exact
verifier: `verify_506_x10_o2_sup.py` (`8528` checks). This is a progress note,
not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-20, O2 sup audit).** Independent audit
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) §0. Verdicts (verifier
written for the audit,
[verify_506_x10_o2_sup_audit.py](verify_506_x10_o2_sup_audit.py), `2276` exact
checks default and `174407` with `--slow`, about `5` s and `39` MB peak):
Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2S-1..4
(applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and
milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-20, `research/506-s50-o2agg-20261220`,
UNAUDITED).** [x10-o2-agg-506.md](x10-o2-agg-506.md) attacks the `O(L)`-per-read
likelihood aggregation on `R2_small` and constructs no branch; `O2` stays
**OPEN**. It proves the exact middle-block factorization of the one-read
likelihood,
`q_g(y) = (19/20)^L h^{-1} sum_z 57^{-d(y_mid,z)} F_z(y_0,y_{L-1})`, that the
`(L-2)`-multiplicity satisfies `c_z <= 3` on a simple-profile `R2_small`
truth at `L >= 400` (two windows with one middle differ in at most two
positions, inside one component; without the simple profile only
`c_z <= 3 m_max` holds, R-O2A-8), and that the per-read maximum-likelihood
choice over the whole block-permutation family factorizes into independent
per-block choices. On
the one-repeated-block class (the pair and `V_2`, `V_4`) an endpoint-vote
aggregation, given the exact block data, recovers the block permutation with
failure at most `1/8` in `26593` reads at `h = 1200`, below the audited
`X5(2)` lower bound `296228`, in `O(nL)` time. The exact likelihood ratio
still needs the normalizer, and two middle-index obstructions are proved:
exact-middle lookup hits the source with probability at most
`t(19/20)^{L-2}`, and an exact normalizer from distance queries needs all `h`
blocks (the capped trie is separately `Theta(L^2)`, imported). The `O(L)`
middle-index structure of `R2_small`, support recovery and `(SUP')` remain
open. Companion exact verifier: `verify_506_x10_o2_agg.py` (`3571` checks).
This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-20, O2 aggregation audit).** Independent audit
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) §0. Verdicts (verifier
written for the audit,
[verify_506_x10_o2_agg_audit.py](verify_506_x10_o2_agg_audit.py), `3771`
exact checks default and `5837` with `--slow`, about `51` s and `27` MB
peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2A-1..8 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-20, `research/506-s50-o2mid-20261220`, UNAUDITED).**
[x10-o2-mid-506.md](x10-o2-mid-506.md) §0. Verdicts works the middle-index
primitive at the `(L-2)` level recommended by [x10-o2-agg-506.md](x10-o2-agg-506.md)
§6 item 1 and constructs no branch; `O2` stays **OPEN**. It defines the
primitive `MIDX` (`MIDX-SRC`, `MIDX-BALL`, `MIDX-PROF`) in a subset-query cost
model and proves the exact middle-level transfer: two middles at distance
`< tau-2` have their windows in one `G_tau` component, so with
`rho < (tau-2)/2` the source cluster is the only set of blocks within `rho` of
the read middle and has at most `3` distinct middles (Theorem 3.1,
Corollary 3.2). The vote aggregation `MIDX-V` has exact cost
`O((d/s) Q_s + |Cand| L)` and exact failure bound
`P(Bin(t,(19/20)^s) < k) + sum_{z notin C*} P(Y_z >= k) + P(Bin(d,1/20) > d/10)`
with `Y_z` a sum of independent block Bernoulli variables (Theorem 4.4); at
the pair `L = 400`, `h = 1200`, `s = 2`, `k = 90`, `Q_2 = 91`, the three terms
are `1.1 x 10^-57`, `3.3 x 10^-31` and `2.8 x 10^-5`, in `O(L)` cost at that
instance. Under `Q_s = O(1)`, `gamma <= 1/8`,
`M >= max{8u ln 2, (ln h + u ln 2)/beta}` and `u <= d/(60 ln 2)` the primitive
is controlled on `R2_small` for `h <= L^a`, `a < 1000/37`, at large `L`
(Corollary 4.5). In the subset-query model (query-only access to `Z`) every
algorithm of expected cost `C` succeeds with probability at most
`C max_s (19/20)^s/(s+(h-1)4^{-s}) + 1/h` on a uniformly random truth
(Theorem 5.3), which is `e^{-Omega(L)}` at cost `O(L)` for `h = 2^{cL}`
(Corollary 5.4). The primitive on all of `R2_small` remains **OPEN**: `Q_s`
is not controlled by the class, and the exact threshold, adaptive queries,
distance queries and the normalizer variant are open. Companion exact
verifier: `verify_506_x10_o2_mid.py` (`16335` checks). This is a progress
note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-20, O2 middle-index audit).** Independent audit
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) §0. Verdicts (verifier
written for the audit,
[verify_506_x10_o2_mid_audit.py](verify_506_x10_o2_mid_audit.py), `451752`
exact checks default and `453254` with `--slow`, about `51` s and `38` MB
peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2M-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-21, `research/506-s50-o2qs-20261221`, UNAUDITED).**
[x10-o2-qs-506.md](x10-o2-qs-506.md) §3 decides the `Q_s` question in the
negative and constructs no branch; `O2` stays **OPEN**. It proves that `Q_s`
is not `O(1)` on `R2_small`: for every `L >= 400` and every `h in R2` there is
a truth in `C_506 cap R2_small` with `Q_s >= floor((h-20-s)/(16s)) + 1` at
`s = ceil(log_4(2h))` (planted `A^s` runs in a pseudo-random background,
chain-comparison union bounds), so `sup Q_s = infinity`; the exact instance
`L = 400`, `h = 1200` has `Q_6 = 20` with every `G_tau` component a singleton
(minimum pairwise distance `260`), against the pair's `Q_6 = 9`. It also
reproduces the audited uniform-truth subset-query lower bound: success at
most `C max_p (19/20)^p/(p+(h-1)4^{-p}) + 1/h` for expected cost `C`
([x10-o2-mid-506.md](x10-o2-mid-506.md) Theorem 5.3), which at
`h = 2^{cL}` and `C = O(L)` is `e^{-Omega(L)}` (Corollary 4.3). The delivered
fixed-truth Theorem 4.1 is **withdrawn**: its averaging identity fails, and
balanced marginals do not determine the joint law of the source middle
(`R-O2Q-6`). The planted `Q_s` witness is not balanced once `h >= L^12`
(`R-O2Q-8`), so the lower bound is not at that witness. Hence `MIDX-V`'s
`O(L)` cost is unavailable and no `O(L)`-cost subset-query primitive exists
at exponential `h` for a uniformly random truth. The exact threshold in `h`,
the comparison-augmented model, support recovery and the branch remain open.
Companion exact verifier: `verify_506_x10_o2_qs.py` (`50` checks). This is a
progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-21, O2 Q_s packet audit).** Independent audit
[x10-o2-qs-506-review.md](x10-o2-qs-506-review.md) §0. Verdicts (verifier
written for the audit,
[verify_506_x10_o2_qs_audit.py](verify_506_x10_o2_qs_audit.py), `58` exact
checks, no shared code): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2Q-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-21, `research/506-s50-o2threshold-20261221`, UNAUDITED).** [x10-o2-threshold-506.md](x10-o2-threshold-506.md) sharpens the `SQ` threshold and constructs no branch; `O2` stays **OPEN**. The maximum of the audited Theorem 5.3 is exactly `Theta(h^{-alpha}/(log_4 h)^{1-alpha})`, `alpha = log_4(20/19)` (Lemma 2.1, explicit constants `1/8` and `2`; this corrects the log power of the recorded calculus sketch and strengthens R-O2Q-7's `2h^{-alpha}`). Hence every `SQ` algorithm of expected cost `c'L` has success `O((log L)^{alpha-1}) -> 0` at `h >= L^{1/alpha}` (Theorem 3.1). A block-intersection algorithm with `p = ceil(log_4(2h))`, `t = ceil(8(20/19)^p)` disjoint `p`-blocks has expected cost `O(h^alpha log h)` and success at least `1 - 9e^{-8} - o(1) > 0.99` on the uniform ensemble (Theorem 3.2), hence `O(L)` cost for every `h^alpha log h = O(L)`. The threshold exponent is therefore exactly `1/alpha = 27.0268...`, and the exact threshold is sandwiched: `c_1 (L/log L)^{1/alpha} <= h*(L) <= c_2 L^{1/alpha}` (Theorem 3.4); the polylog factor is **OPEN**. For adaptive `SQ` no lower bound is proved: the recorded union-bound proof does not extend because the positions depend on the answers and past answers reveal letters overlapping `z*` (exact instance: `h = 8`, `L = 4`, `m = AC`, `P = {0}`, `A = {0}` gives `P(x* in A' | A) = 57/59` and `E|A'| = 175/59` against the unconditional `19/20` and `37/15`; `A = {0,1}` gives `0` and `2`). For comparison-augmented queries only the counting bound `Omega(L log h/log L)` is recorded, which is `Omega(aL)` at `h = L^a` and does not separate. The positive side is average-case over the uniform ensemble (not a minimax algorithm), and `Q_s` remains unbounded. Companion exact verifier: `verify_506_x10_o2_threshold.py` (`1081` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-21, O2 threshold audit).** Independent audit [x10-o2-threshold-506-review.md](x10-o2-threshold-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_threshold_audit.py](verify_506_x10_o2_threshold_audit.py), `218` exact checks, about `2-4` min and `35` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2T-1..9 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-21, `research/506-s50-o2polylog-20261221`, UNAUDITED).** [x10-o2-polylog-506.md](x10-o2-polylog-506.md) §0 closes the polylog factor of `h*(L)` up to constants and constructs no branch; `O2` stays **OPEN**. It runs the block-intersection algorithm at the block length `p = floor(log_4 h) - floor(log_4 log_4 h)` that witnesses the lower bound of the audited sharp-maximum lemma: expected cost `O(h^alpha (log h)^{1-alpha})` and success at least `1 - 9e^{-8} - o(1) > 0.99` on the uniform ensemble (Theorem 2.4; the answer size rises to `O(log h)`, the query count falls by `(log h)^{-alpha}`). Together with the audited impossibility this pins `h*(L) = Theta((L/(log L)^{1-alpha})^{1/alpha})` (Theorem 3.2), so the exponent of `log L` is exactly `(1-alpha)/alpha = 26.0268...`; the earlier sandwich `(L/log L)^{1/alpha} <= h*(L) <= L^{1/alpha}` is narrowed on both sides. The exact constants, the minimax/worst-case threshold (`Q_s` remains unbounded on `R2_small`), and adaptive and comparison-augmented queries remain open. Companion exact verifier: `verify_506_x10_o2_polylog.py` (`105` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-21, O2 polylog audit).** Independent audit [x10-o2-polylog-506-review.md](x10-o2-polylog-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_polylog_audit.py](verify_506_x10_o2_polylog_audit.py), `649` exact checks, about `0.04` s and `12.7` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2PL-1..5 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-21, `research/506-s50-o2constant-20261221`, UNAUDITED).** [x10-o2-constant-506.md](x10-o2-constant-506.md) narrows the exact constant of `h*(L)` and constructs no branch; `O2` stays **OPEN**. It proves the exact asymptotic constant of the sharp maximum, `max_p f_h(p) = (phi* + o(1)) h^{-alpha} (log_4 h)^{alpha-1}` with `phi* = (1-alpha)^{1-alpha} alpha^alpha = 0.8536...` (Theorem 2.2; this replaces the audited constants `1/8` and `2` of `R-O2T-1` by their exact common value). The block-intersection algorithm at the exact maximizing scale succeeds with probability `1/2` at expected cost `(mu0 + o(1)) h^alpha s^{1-alpha}/phi*`, where `mu0 = 1.6783...` is the root of `1 - e^{-mu}(1+mu) = 1/2` (Theorem 3.1), improving the recorded `57`; `mu0` is optimal up to `o(1)` in the single-scale vote family (Theorem 4.3, `R-O2C-5`). An FKG argument on the source-hit events improves the lower-bound constant from `1/2` to `ln 2 = 0.6931...` (Theorem 3.2), and `ln 2` is the exact limit of the hit-based route (Theorem 4.4). Hence `0.508 < liminf h*(L)^alpha (log_4 h*(L))^{1-alpha}/L <= limsup ... < 1.233` (Theorem 3.3). The exact constant remains **OPEN**: closing it needs an identification-based lower bound or an algorithm below `mu0`. Companion exact verifier: `verify_506_x10_o2_constant.py` (`123` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-21, O2 exact-constant audit).** Independent audit [x10-o2-constant-506-review.md](x10-o2-constant-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_constant_audit.py](verify_506_x10_o2_constant_audit.py), `181` exact checks, about `4` s and `14` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2C-1..8 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-21, `research/506-s50-o2support-20261221`, UNAUDITED).** [x10-o2-support-506.md](x10-o2-support-506.md) §0 evaluates the four conditions `(DET)`, `(MAR)`, the guard and `(I)` of [r2-sup3-506.md](r2-sup3-506.md) for `VOTE`'s block data at the ladder `V_2`, `V_3 = S`, `V_4` (`L = 400`) and constructs no branch; `O2` stays **OPEN**. At `u = 3`, `B = h` and `n = 225 h^4` (the reference promise scale): the guard is proved for all of `R2` (`U >= Bcap_eff`, `m >= 60 L Bcap_eff`); `(MAR)` is proved at the three instances on the clustering event (`26 J_min/h^2 = 444.53, 666.79, 889.06` against `412.48`); `(DET)` is refuted at `V_2` (mean `J = 21884498.48` below the threshold `27728989.56`, failure probability at least `1 - e^{-688483}`) and holds on an event at `V_3` (failure at most `400 e^{-718490}`) and `V_4`; `(I)` is refuted at all three for every `m <= 60 L Kguard`, `M_G <= h`, `Bcap_eff >= h`, the mass term alone exceeding the threshold with exact ratios at least `19.5`, `101.4`, `326.4` (uniform in `n`, `B` and `u`). Hence the four conditions cannot all be established for VOTE's block data. `V_2` is in `R2_pair`, already covered by the audited [r2-sup2-506.md](r2-sup2-506.md) `(SUP')`; at the pair the guard/`(DET)`/`(MAR)` conditions hold on an event, so the support half is conditional only on [r2-sup3-506.md](r2-sup3-506.md) Theorem 7.1 and its recorded Lemma 5.2 sketch, while `(I)` obstructs the weight clause everywhere. Companion exact verifier: `verify_506_x10_o2_support.py` (`30440` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-21, O2 support audit).** Independent audit [x10-o2-support-506-review.md](x10-o2-support-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_support_audit.py](verify_506_x10_o2_support_audit.py), `5512` exact checks (`5460` main plus `16` mutations), about `20` s and `43` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SU-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-22, `research/506-s50-o2fluct-20261222`, UNAUDITED).** [x10-o2-fluct-506.md](x10-o2-fluct-506.md) §0. Verdicts determines the exact status of the Lemma 5.2 fluctuation bound of [r2-sup3-506.md](r2-sup3-506.md) §5.2 and constructs no branch; `O2` stays **OPEN**. The present-class inequality is implied by `(DET)` with exact constants: its coefficient is `kappa(h) J/h^2` with `kappa` increasing and `kappa(400) = 2689600000/1241 > 2.16 x 10^6`, so `(DET)` gives it with a factor `> 4.3 x 10^6` (Theorem 2.1). `(MAR)` does not cover the margin `M = L` under the sketch's own `KL >= (3/2)/h^2`: the expected gap is `(3L + 54 ln 2)/52 < L`, short by a ratio at most `49/3` (asymptotically `49/3`; `15.81` at `L = 400`, and the margin/mean ratio is at least `16.8`) (Theorem 3.1). The fluctuation term is open and mis-scaled: the exact per-read variance is at most the reverse chi-square, `Theta(1/h^2)` at a mass difference `1/h`, so the scale is `sqrt(J t)/h` and not `sqrt(J t)` (Theorem 4.1); the crude sup-norm Bernstein bound does not close it (Theorem 4.2). The exact obstruction: the fluctuation-to-signal ratio is `sqrt(8 t h^2/(9J))`, `> 1` for every `h >= 321000` at `L = 400` (every `J <= 60 L Kguard`), and `31.24` at `h = 10^7`, so no fixed-constant linear condition controls the fluctuation at large `h` (Theorem 5.1). At the `(MAR)` boundary with the second-order constant `26/h^2` the noncentrality exceeds the margin `2L` by only `36 ln 2 = 24.95`, below one standard deviation `40.6`, so `(MAR)` is a mean condition and not a tail condition (Theorem 5.2). The sketch's printed `2(14/15)^2/(19/20) >= 3` is arithmetically false (`1568/855 = 1.83`); with both letters the one-coordinate chi-square is `45472/855 = 53.18`. Lemma 5.2 remains **OPEN** (no counterexample claimed); the exact one-coordinate instance has `h^2 KL = 25.45` at `h = 400` and `26.59` at `h = 10^7` (computed exact, evidence only). Companion exact verifier: `verify_506_x10_o2_fluct.py` (`63` checks default, `4663` with `--slow`). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-22, O2 fluctuation audit).** Independent audit [x10-o2-fluct-506-review.md](x10-o2-fluct-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_fluct_audit.py](verify_506_x10_o2_fluct_audit.py), `261` exact checks including a `17`-mutation black-box matrix on the packet verifier, about `0.6` s and `16` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2FL-1..6 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-22, `research/506-s50-o2uniform-20261222`, UNAUDITED).** [x10-o2-uniform-506.md](x10-o2-uniform-506.md) §0. Verdicts settles the scale of the Lemma 5.2 fluctuation and constructs no branch; `O2` stays **OPEN**. The correct upper scale is `h^{-1} sqrt(J t)`, not `sqrt(J t)`: in the exact two-point one-coordinate instance the per-read KL and chi-square are `Theta(h^{-2})` at mass deficit `s = 1/h` (exact factor `K_1 = 45472/855`, Theorem 2.3; `s = 1/h` is only a lower bound and is not attained), and in general `chi2 <= K_2 s^2` (Theorem 2.2), so the recorded scale is `Theta(h)` too large; the profile maximum over the simplex is a separate term of size `O(ln J + x)`, not `sqrt(J t)` (Theorem 3.2). An `h`-uniform Bernstein bound is proved with an `h`-independent sup norm `b <= 6 ln 60 + ln 3 < 25.67` (Theorem 2.1, Theorem 3.1). The exact obstruction is proved conditionally on `Uhat = U` and the plurality event at `s = 1/h` (not attained, so this is a conditional statement): for `H_0 <= h < K(400) = 16356417` at `L = 400` (`H_0 = 3014267`) the selection rule fails with probability at least `1 - 2e^{-50}` (Theorem 4.2, Corollary 4.3), and `(MAR)` fails for every `h >= 199144` there, so Lemma 5.2 is not refuted; the obstruction is exact for any second-moment/Chernoff proof because the exponent is positive only if `M > J ln(1+chi2)` (Theorem 4.1). The ladder instances `V_2`, `V_3` are not obstructed (exact `J chi2` above `8.8 x 10^6` and `7.8 x 10^6` at `J = 12000`). Lemma 5.2 remains **OPEN** (no counterexample claimed); `(DET)` is unaffected. Companion exact verifier: `verify_506_x10_o2_uniform.py` (`108` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-22, O2 uniform-in-h audit).** Independent audit [x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_uniform_audit.py](verify_506_x10_o2_uniform_audit.py), `201` exact checks including a `16`-mutation black-box matrix on the packet verifier, about `2` s and `16` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2U-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-22, `research/506-s50-o2supclose-20261222`, UNAUDITED).** [x10-o2-supclose-506.md](x10-o2-supclose-506.md) works the sup over weights in the separation step of Lemma 5.2 (packet (a) of [x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) §11) and constructs no branch; `O2` stays **OPEN**. It proves the exact profile expansion around the KL minimizer (Theorem 3.1: `Z_{beta_0+d} = Z_0 + d·Q - (J/2) d^T H d + R`, `|R| <= 8 ||d||_1 sum_r (d·w(Y_r))^2`, `H = sum_y q p_i p_j/p_0^2`, `Cov(Q) = J(H - 11^T)`), the localized Bernstein bound (Theorem 3.3) and the exact criterion (Theorem 4.1): the separation for a submodel is proved once `J kappa > M + fluctuation` and is impossible once `J kappa <= M - G(x)`, where `kappa = min_{|W| < c_G} min_beta KL(q||p_beta)`; the second half is method-independent (Cantelli). At `L = 400` the pair `V_3 = S` has `1.887 < kappa < 1.888` and closes at every `J >= 30L`; for a one-word submodel at mass deficit `1/h` the closure threshold is `H_close = 123420` and the obstruction threshold is `H_fail = 257039` (both boundary sides pinned), so the recorded `H_0 = 3014267` is replaced on the obstruction side by `257039`. At the proved Pinsker floor `kappa >= (98/75) s_W^2` the all-model closure threshold is `9149`, so the exact gap at `s = 1/h` is `9149 < h < 257039`. The exact vertex coefficients at `|U| = 1, 2` are `23128/435` and `1053290672/20170305` (computed exact over all ordered triples); the infimum over interior `q_in` is open. Companion exact verifier: `verify_506_x10_o2_supclose.py` (`156` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-22, O2 supclose audit).** Independent audit [x10-o2-supclose-506-review.md](x10-o2-supclose-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_supclose_audit.py](verify_506_x10_o2_supclose_audit.py), `292` exact checks, about `2` min and `21` MB peak; the Progress paragraph's `144` is corrected to the packet's `156`): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SC-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-22, `research/506-s50-o2selrule-20261222`, UNAUDITED).** [x10-o2-selrule-506.md](x10-o2-selrule-506.md) works the different selection rule of packet (b) of [x10-o2-uniform-506-review.md](x10-o2-uniform-506-review.md) §11 and constructs no branch; `O2` stays **OPEN**. The two proposed rules coincide: a margin-`M` rule is the likelihood-ratio threshold rule with threshold `M`, and the profile calibration gives exactly `M = G(x)` (Lemma 2.2, proved): `G(50) = 146.77... < L` at `J = Jmax`, so the calibrated margin removes more than `253` from the audited `M = L`. With the proved constants the exact criterion (Theorem 3.1, supclose Theorem 4.1 with `R-O2SC-2`) certifies the separation at `L = 400`, `J = Jmax`, `t = 50 ln 2` for `h <= 32767` (one-word submodel, `kappa >= 20 s^2`, `chi2 <= K_2 s^2`) and `h <= 2286` (one-word submodels at the Pinsker floor); the exact-variance limit coefficient `K_1/2` would give `h <= 117540` (computed exact only, `R-O2SC-4`); the `M = L` values with the same worst-case additive term are `32129`, `2282`, `105178` (the audited supclose table gives `32203`, `2283`, `106435` under a different additive convention). For every instance with mass deficit `s <= 1/144493`, one differing coordinate, and every margin `M >= G(x)` the mean separation cannot be paid (Theorem 4.1), so no margin is certified below `H_0 = 3014267`. The selection question is reduced to `s`: for every selection rule the two-point bound gives a sum of errors at least `1/2` for `h >= 6915` at `J = 30L` and `h >= 60215014` at `J = Jmax` at deficit `4/h` (Theorem 5.1, 5.4), vacuous at the ladder masses (`V_2`/`V_3` KL in `(0.34,0.35)`). The recorded floor is `s >= 1/h` (`R-O2U-7`) and the exact minimum of `s` is **OPEN**. Companion exact verifier: [verify_506_x10_o2_selrule.py](verify_506_x10_o2_selrule.py) (`330` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-22, O2 selrule audit).** Independent audit [x10-o2-selrule-506-review.md](x10-o2-selrule-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_selrule_audit.py](verify_506_x10_o2_selrule_audit.py), `349` exact checks including `14` black-box mutations of the packet verifier, about `80` s and under `30` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2SR-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-22, `research/506-s50-o2weightI-20261222`, UNAUDITED).** [x10-o2-weightI-506.md](x10-o2-weightI-506.md) §3, §4 works the weight clause `(I)` of [r2-sup3-506.md](r2-sup3-506.md) Theorem 7.2 and constructs no branch; `O2` stays **OPEN**. It states `(I)` exactly and proves that the triple inequality implies the pair one, and that the extremal parameters are `m = 60 L Kguard`, `M_G = h`, `Bcap_eff = h` (Lemmas 2.1-2.2), defining the exact ratio `R(L,h)`. Two exact obstructions are proved. First, a cap band: for every `400 <= L <= 575` and every `h in R2`, `(I)` fails for every admissible `m`, `M_G`, `Bcap_eff`, and the exact band minimum is at `(L,h) = (551,662)` with `R in (1.2567,1.2568)`; the band stops at `R(576,692) < 0.9308` (Theorems 3.1-3.2, Proposition 3.3). Second, the reference scale `n = 30000 B^4 u/L`, `B = h`, `u = 3`: for every `L >= 400` the exact `m` obeys `m <= C_m h^3/L` with `C_m < 13680`, so the mass term alone gives `t_C^2/Delta^2 >= (1/5700) L^2 ln(4800L)`, which exceeds `406` at `L = 400` and increases (Theorem 4.3); at `L = 400` the exact values are `m = 1891060164` and `R in (185.14,185.15)` (Proposition 4.4). `(I)` is neither proved nor uniformly refuted (the audited table records holding rows at `L = 4000`). Companion exact verifier: [verify_506_x10_o2_weightI.py](verify_506_x10_o2_weightI.py) (`407` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-22, O2 weightI audit).** Independent audit [x10-o2-weightI-506-review.md](x10-o2-weightI-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_weightI_audit.py](verify_506_x10_o2_weightI_audit.py), `814` exact checks including a `17`-mutation black-box matrix on the packet verifier, about `25` s and `17` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2WI-1..4 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Progress (session 50, 2026-12-22, `research/506-s50-o2window2-20261222`, UNAUDITED).** [x10-o2-window2-506.md](x10-o2-window2-506.md) §0. Verdicts works the identification-based lower bound for the exact constant of `h*(L)` (packet (a) of [x10-o2-constant-506.md](x10-o2-constant-506.md) §Ledger) and constructs no branch; `O2` stays **OPEN**. In the codebook model `SQ_cb` (its Definition 2.1, in which the per-position marginals of the audited `(5.3)` proof are exact and the non-source blocks are independent) it proves the posterior weight `R_x = prod_{i: x in A_i} rho_i` (Lemma 2.1, repaired by R-O2W2-1), the one-hit posterior-mass bound `E[R_{x*}/sum R] <= 6/(h beta_{i1})` for disjoint block queries (Lemma 3.1, Chebyshev on the answer size, R-O2W2-8), and with the exact efficiency maximum (Lemma 3.3) the delivered cost lower bound `C >= (mu0 - o(1)) h^alpha s^{1-alpha}/phi*` for success `1/2` (Theorem 3.4) is **not proved**: it uses the false Lemma 2.3 (R-O2W2-2, R-O2W2-3). `OPT-BLK` attains `mu0` (Theorem 3.5, `R-O2C-2`, `R-O2C-3`), so the exact constant of `SQ_cb` is **OPEN** and only the left endpoint `phi*/mu0` of the predecessor's window is established there (Corollary 3.6 narrowed by R-O2W2-4). The transfer to the circular uniform ensemble is not proved: the separated far set has exact mean `0.118...` at a one-hit transcript with disjoint queries (Theorem 4.2, Jensen sentence repaired by R-O2W2-5), so it cannot give the needed `o(1)` one-hit bound, and the near cluster has an `Omega(1)` expected size (at `L = 400`, `p = 6`: exactly `48204694267564097/1278278045691904` for the displayed averaging formula, R-O2W2-6) but non-product likelihood ratios (Theorem 4.3, Obstruction 4.4); the missing statement `(NEAR)` is stated exactly. Hence the full-model window remains `[0.508, 1.233]` and the exact constant of `h*(L)` remains **OPEN**. Companion exact verifier: [verify_506_x10_o2_window2.py](verify_506_x10_o2_window2.py) (`217` checks). This is a progress note, not an audit, and it upgrades no label.

**AUDIT-STATUS (2026-12-22, O2 window2 audit).** Independent audit [x10-o2-window2-506-review.md](x10-o2-window2-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_window2_audit.py](verify_506_x10_o2_window2_audit.py), `104` exact checks including a `16`-mutation black-box matrix on the packet verifier, about `35` s and under `40` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2W2-1..9 (applied on this audit branch); after the repairs the note is a correct partial result (the `SQ_cb` upper bound and the circular-model obstruction), the identification lower bound and the exact constant of `SQ_cb` stay **OPEN**, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**AUDIT-STATUS (2026-12-23, O2 `WSpan` superclass audit).** Independent audit [x10-o2-llrsuper-506-review.md](x10-o2-llrsuper-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_llrsuper_audit.py](verify_506_x10_o2_llrsuper_audit.py), `1628` exact integer/Fraction checks, no shared code with the packet verifier, about `2.4` s and `24` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2LS-1..5 (applied on this audit branch; span indexing, a false affine clause narrowed, inclusion precision, verifier labels, yardstick justification); the collapse obstruction covers symmetric `WSpan` members of span `<= L-1` on the explicit pair, the true `lse` LLR escapes at span `L`, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**AUDIT-STATUS (2026-12-23, O2 `WSpan(E)` boundary audit).** Independent audit [x10-o2-wspanobstr-506-review.md](x10-o2-wspanobstr-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_wspanobstr_audit.py](verify_506_x10_o2_wspanobstr_audit.py), `83098` exact integer/Fraction checks, no shared code with the packet verifier, about `65` s and `50` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2WO-1..7 (applied on this audit branch; endpoint-`KL` injectivity, LLR-surrogate variational argument, boundary-lemma taxonomy, obstruction-direction wording, sub-read mean justification, `E13` entry precision, false rolling update); the pair normal form and the `lse`/span-`L` escapes hold, the information route cannot obstruct the class, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**AUDIT-STATUS (2026-12-23, O2 coverage audit).** Independent audit [x10-o2-coverage-506-review.md](x10-o2-coverage-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_coverage_audit.py](verify_506_x10_o2_coverage_audit.py), `1607` exact integer/Fraction checks, no shared code with the packet verifier, about `4` s and `30` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2CV-1..4 (applied on this audit branch; a queried-word precision in the transfer lemma, an `n` quantifier, the true-LLR escape proof, one wording); the coverage schema, its `WSpan` instances and the `lse`/raw-read escapes hold, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**AUDIT-STATUS (2026-12-23, O2 qeval audit).** Independent audit [x10-o2-qeval-506-review.md](x10-o2-qeval-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_qeval_audit.py](verify_506_x10_o2_qeval_audit.py), `101` exact integer/Fraction checks, no shared code with the packet verifier, about `38` s and `73` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2QE-1..7 (applied on this audit branch); the `H_A` evaluator, full separation and the uniform `C <= 1.23 x 10^8` chain hold, coverage `(P-sound)` is not proved, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**AUDIT-STATUS (2026-12-23, O2 A-line coverage audit).** Independent audit [x10-o2-hacoverage-506-review.md](x10-o2-hacoverage-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_hacoverage_audit.py](verify_506_x10_o2_hacoverage_audit.py), `5082` exact integer/Fraction checks, no shared code with the packet verifier, about `2` s and `13` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2HC-1..6 (applied on this audit branch; the near-region union needs two candidates per distance, the far-region exponent display is at the best-case truth and the packet verifier computes it in floating point, a cell-law wording, the `h = L` use of the qeval formulas, and the `chi^2 >= 2(1-2^{1-u})^2/N*` simplification); the uniform-in-`h'` identification holds with `C_A = 2^27`, coverage `(P-sound)` is not proved, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

**Closes M2 if proved?** One of the four; see O1.

### O3. `X9'` on the full near-full band `R1` (E16)

**Statement.** The same promise-certified-branch statement on
`R1 = {L < h < 6L/5}` for the full class; currently only `(P-complete)` on
`W_R1` is proved (E17), with no `(P-sound)`.

**Slice.** `R1 = {L < h < 6L/5}`; the remaining hard range is `L >= 400`,
since at `L < 400` the `SHORT` tag 10 covers `R0`-`R3` under Definition P
(short-read-shared-verify-506.md; see Section 4 item 12 for the reconciliation
with shared-verify-composition §5).

**Already ruled out.** `W_R1` `(P-complete)` only (E17). The length stages of
the bounded-ambiguity and separated sub-branches are defeated deterministically
by the explicit truth `S* = A^83 C` at `L = 71` (long-read-soundness §2 and
§3). Two abstaining long-read branches are refuted as defined
(x9-certified-length-frontier2-506.md). The gap-marker route has an open
survivor and recovery (long-read-soundness §4), partial rotation ambiguity
gives only a candidate list with no selector (composition3 §6.4), and the
filtered-spectrum `(C)` route has no independent audit
(filtered-spectrum-506.md). Under Definition 3.1 the regime is refuted
modulo `R2` (composition3 §6.1).

**Progress, not a closure (2026-12-13, R1 growing/bounded class packets).**
The merged exact-argmax note [x10-r1-argmax-506.md](x10-r1-argmax-506.md)
(audited, [x10-r1-argmax-audit-506.md](x10-r1-argmax-audit-506.md)) refutes
exact-argmax `GROW` at `b_max = Theta(log L)` on each mirror (`<= 5/16`
success), and with [x10-cand3-r1-growing-506.md](x10-cand3-r1-growing-506.md)
Theorem G it covers every `b_max -> infinity`. The bounded-class
note [x10-r1-bounded-506.md](x10-r1-bounded-506.md), independently audited
in [x10-r1-bounded-audit-506.md](x10-r1-bounded-audit-506.md) (PASS with
repairs R-B1-R-B8), settles the remaining fixed-`b` statistical case at the
slice: Theorem B-stat gives success `>= 7/8` for every fixed `b >= 1` at
`u = 3`, `B = L`, anchor `x = 9` gratis, exact normalized class sums free and
exact in-class refinement, with `C_s = 10^7 b^2` and gate
`c_q = 2*10^15 b^2`; hence no anchor-9 `R1` (`3C`) truth requires a growing
class size, and Theorem T is sharp in `b` at that `b`-dependent budget.
Theorem B-comp restates the named-kind costs (`Theta(nL^2/b)`,
`Theta(nL log L)`, `Theta(nL^2)`, `Theta(nL^2/w)`) as a method obstruction
only (no general lower bound); Theorem AS refutes the new
`ANCHOR-POS(tau,K)` design on the mirrors (`<= 95/144`, `19/32` at `K = 1`);
Theorem REG gives `A^{h-1}C` at `h = L+1` BA6 ambiguity order `h`, outside
`W_R1`, but covered by `MARK9` at the `h`-correct level. No `(P-sound)`
certificate for a bounded branch is proved and the general-`u` tail is
open. **O3 stays OPEN**; the exact remaining set is in the bounded note
§0.5.

**Progress, not a closure (2026-12-13, R1 fast/bounded audit packet).**
The note [x10-r1-fast-506.md](x10-r1-fast-506.md), independently audited
in [x10-r1-fast-audit-506.md](x10-r1-fast-audit-506.md) (PASS with repairs
R-F1-R-F5; exact verifier
[verify_506_x10_r1_fast_audit.py](verify_506_x10_r1_fast_audit.py), 32
checks), proves for the `h = L` word family `R1` (`3C`, disjoint from
`R1reg` above): Theorem LOC, a method-free obstruction — no
`STAGE1-BLOCK(n1)` estimator with predetermined first-stage read count
`n1 <= 2^-27 L ln L` and output confined to the first-stage block of an
equal partition into classes of size `<= b` is `(P-complete)` on `R1`
at the slice `B = L, u = 3` (success `<= 239/480` on some anchor-9
truth, via Lemma KLREF `KL(q_S||P0) <= 2^21/L` + Fano); Theorem CHI,
the candidate-conditioned certificate `CHI_u` (family gate deriving
the anchor from the candidate + `Psi_long_{u+2}` + exact 9-mer
spectrum agreement + absolute anchored-triple test, `O(nL)` worst
case), `(P-sound)` at `2^203` (integer `u`; `2^206` for general
`delta`) for all truths `|S| <= B` and all read-dependent wrong
candidates, and complete on every `R1` truth at `h = L` (any small
gap, no rigidity needed); and the conditional assembly ASM-COND,
which under the open exact-`O(nL)` class-sum computation hypothesis
removes the gratis anchor at `B = L, u = 3` (`C_s' = 4*10^7 b^2`,
failure budget `20/256`) via imported peak localization, Lemma
BSTAT-X (audited B-stat proof at general anchor), and the `CHI_5`
wrap. The computation hypothesis remains open, as do the general-`u`
tail of bounded `GROW`, every `B > L` completeness clause for bounded
branches, `R0`/`N_rem` by any method, and `X9'` on `R1reg \ W_R1`
(O3 proper). No leaf changes status. **O3 stays OPEN**; the exact
remaining set is in the fast note §0.4.

**Progress, not a closure (2026-12-13, R1 pass audit packet).**
The note [x10-r1-pass-506.md](x10-r1-pass-506.md) was independently
audited in [x10-r1-pass-audit-506.md](x10-r1-pass-audit-506.md) (mixed
outcome; exact verifier
[verify_506_x10_r1_pass_audit.py](verify_506_x10_r1_pass_audit.py), 46
checks). Confirmed for the `h = L` word family `R1` (disjoint from
`R1reg` above): Lemma KLREF' gives the exact orthogonal
`Var_0(B_S) = (9v+(3+2r+m)v^2+kv^3)/L` for `x != a` (automatic on
`R1`), with uniform bound `< 2^18/L` (the audited bound was
`2^21/L`), and Theorem LOC' sharpens Theorem LOC's first-stage read
budget to `n1 <= 2^-20 L ln L`; Lemma THIN gives the exact
token-thinning variance `(1-p)S_J/(p n |J|^2)`. The audit found that
Theorem PSK's Gaussian tail comparison is not proved (exact
counterexample: `Bin(1,1/100)` at five standard deviations has tail
`1/100 > Phi(-5)`), so the claimed obstruction of the token-thinning
family is not established; the `2^58` sentence also needs
`ln(C C_W/b) <= 117`. No leaf changes status. **O3 stays OPEN**; the
remaining set is the fast note §0.4.

**Repair, not a closure (2026-12-13, PSK restatement packet).**
Theorem PSK of [x10-r1-pass-506.md](x10-r1-pass-506.md) §4.3 is
restated as PSK* there (audit repair record §11 in
[x10-r1-pass-audit-506.md](x10-r1-pass-audit-506.md); exact verifier
[verify_506_x10_r1_psk_fix.py](verify_506_x10_r1_psk_fix.py), 231
checks). The original Gaussian-tail proof is withdrawn (audit
counterexample `Bin(1,1/100)` at five sigma). PSK* proves the
Horvitz-Thompson token-thinning obstruction on the explicit
sub-range `n >= 22224 L b^2`, `p n b_min L >= 216000*10^4`
(single-pair conditional Berry-Esseen argument; pair failure
probability `2603227/12000000 > 1/8`): success `>= 7/8` within work
`C_W n L` forces `n >= b L^2/(11354204160000 C_W) - b L/52565760`,
excluding `(P-complete)` with `N_A <= C N*` for
`L >= 2^64 C C_W/b` with `ln(C C_W/b) <= 60`, with `N_A` in that
sub-range and stage 2 confined to the selected class; the
old `2^58` and unscaled `L >= 2^64` sentences are withdrawn. The
complementary regimes (small `n`, tiny revealed mean, non-HT
unbiased members, tie-favourable selection) are open, Lemma THIN
remains exact for the family, and `ASM-COND` stays conditional.
No leaf changes status. **O3 stays OPEN**.

**Progress, not a closure (2026-12-14, R1 sound audit packet).**
The note `x10-r1-sound-506.md` (branch `research/506-s50-r1sound-20261214`,
`126f11e8`) and its independent audit `x10-r1-sound-audit-506.md` address the
`h = L` word-family slice `R1 (3C)` (`B = L`, disjoint from `R1reg =
{L < h < 6L/5}`), verified by `verify_506_x10_r1_sound_audit.py` (exact
`Fraction` arithmetic).

- Theorem BST-GEN (general-`u` Bernstein tail at
  `n0 = ceil(10^7 b^2 L (u + ln L))`, gate `2*10^15 b^2`): the Bernstein,
  variance, union and gate machinery is sound, but the pivotal class-gap
  bound `gap_J >= (3/5)/b` is not validly established for every fixed
  `b >= 1` (the imported Lemma GAP `/b_J` step requires the unproved
  `pairsum_J <= 6`; with `P(a) <= 6` the valid crude bound gives
  `(3/5)/b` only for `b <= 2`, positivity to `b <= 9`). **BST-GEN is not
  proved for all fixed `b >= 1`.**
- Theorem BRANCH-CHI on `H_q = {S in R1 (3C), |S| = L}` (`h = L`):
  `(P-sound)` is proved unconditional at `C_0 = 2^203` for every truth
  `|S| <= B` (Theorem CHI, `CHI_u` run on the full `n` reads); `(P-complete)`
  and the `O(nL)` work bound are conditional on `H_SUM` and on BST-GEN,
  hence not achieved for all `b` on the current proof. The new shared-verifier
  tag `CHI` is scheduled with every call and exponent shift (`u`, `u+2`,
  `u+3`) counted; composition constants `C_0 = 2^203`, `c_q =
  max{2^203, 2*10^15 b^2}` are consistent with `composition3`.
- Proposition B-L-CHI: `CHI_u` deterministically rejects every well-formed
  candidate of length `!= L`, so `B > L` completeness for bounded branches
  needs a length-`h` accepting certificate and remains open.

`h = L` is consistently stated as the `B = L` slice, not inside O3's open
regime `{L < h < 6L/5}`. Every use of `H_SUM` is labeled conditional.
**O3 proper (`R1reg = {L < h < 6L/5}`) is untouched and stays OPEN.**

**Follow-up (2026-12-14, R1 gap-fix packet).** The class-gap insufficiency
recorded above is repaired at the level of the *statement*. The merged
Lemma GAP proof's `/b_J` step needs the unproved `pairsum_J <= 6`; the
statement `gap_J >= (3/5)/b_max` is nevertheless proved for every `b` and
every anchor `x` in `x10-r1-gap-fix-506.md` (Lemma GAP-R; exact
`Fraction` checks in `verify_506_x10_r1_gap_fix.py`): crude bound for
`b_max <= 2`, an overlap bound `pairsum_J <= 10` for `b_max = 3`, and a
pair-mass bound for `b_max >= 4`. So Theorem BST-GEN is not refuted, and
`(P-complete)` of BRANCH-CHI is again conditional only on `H_SUM`. The
`O(nL)` class-sum hypothesis `H_SUM` remains open. **No leaf changes
status; O3 stays OPEN.**

**Progress, not a closure (2026-12-15, `BLOCK-SUM` packet).** The note
[x10-r1-blocksum-506.md](x10-r1-blocksum-506.md) (branch
`research/506-s50-blocksum-20261215`, based on `origin/optimal-noisy`)
settles the exact per-read core named `BLOCK-SUM(b)` in
[x10-r1-hsum-branch-506.md](x10-r1-hsum-branch-506.md) §5 is settled: for every
fixed `b >= 1`, `BLOCK-SUM(b,B0)` is computable in worst-case `O(L)`
word-RAM time iff `BIN-CORR` is (Theorem EQUIV-BLOCK, using the audited
spaced encoding of [x10-r1-hsum-506.md](x10-r1-hsum-506.md) §2.1 on one
read for the forward direction, and profile split plus prefix sums for
the reverse). Hence `b >= 2` is EQUIV-strength, not easier than `b = 1`;
an `O(L)` `BLOCK-SUM` for any fixed `b` would be a linear-time
convolution algorithm, which is not known. The note also proves
restricted-model lemmas (any class-sum-query certificate needs
`Omega(M)` queries, so `O(1)` chosen classes cannot locate the spike;
`q` non-adaptive interval measurements have at most `2q+1` atoms, so
`q >= (M-1)/2`), and records that no avoidance of `BLOCK-SUM` on
`R1 (3C)` is proved: `CHI_u` supplies `(P-sound)` but not the `argmax`
for `(P-complete)`, and an `O(nL)` randomized sketch with proved
branch-scale error would itself be an `H_SUM^eta` algorithm. The
branch-scale approximate hypothesis `H_SUM^eta` remains **OPEN**: it
solves `BLOCK-SUM` and is solved by it only at the `Theta(n0)`
replication factor, so EQUIV-BLOCK does not settle it. Exact verifier
[verify_506_x10_r1_blocksum.py](verify_506_x10_r1_blocksum.py)
(1,000,093 checks). No `(P-complete)` or `(P-sound)` improvement for
`R1 (3C)` and **no leaf changes status; O3 stays OPEN.**

**Progress, not a closure (2026-12-15, `hsumn0` packet).** The note
[x10-r1-hsum-n0-506.md](x10-r1-hsum-n0-506.md) (branch
`research/506-s50-hsumn0-20261215`, based on
`origin/research/506-s50-blocksum-20261215` with `origin/optimal-noisy`
merged in) attacks the `Theta(n0)` factor separating `H_SUM^eta` from
`BLOCK-SUM` directly. (a) Aggregate-then-correlate is refuted exactly:
the tuples `(0^L, 1^L)` and `(even, odd)` (even `L`, even anchor) have
identical `(U,V)` and identical aggregate correlation but class sums
differing by `>= L/(2b)`, so no `(U,V)`-only estimator and no
`(U,V)`-rewrite of the `X_J` gates exists; the product-of-averages
bias is the full off-diagonal tensor. (b) Read subsampling for the
*empirical* `X_J` is refuted modulo Hájek's local CLT: success needs
`s >= m (1 - O((u + ln L)/L))`. A new population variant
`H_SUM^eta-avg` is defined and proved (Bernstein with the audited
`Var <= 500L` import, used as `500L <= 1000L`): `s_0 = ceil((1600080/9) b^2 L (u + ln L))`
reads estimate `mu_J` within `eta` at the branch failure allocation,
`O(n0 L)` via per-read FFT only as a **bounded-`L`** statement for
`L <= 2^56` in the normalized (I-KINDS) model (per-read FFT is
`Theta(L log L)`, so asymptotically the total is `Theta(n0 L log L)`
and the `O(nL)` time target is not closed) — but this is not the
imported all-inputs hypothesis and is not plugged into BRANCH-CHI. (c) The sign-per-read sketch is
unbiased with variance `L^2 (2 - 2/m)` on the all-ones tuple; any
fixed number of averaged sketches fails with probability `>= 1/544`
(Paley-Zygmund). Lag hashing is the block-sum problem itself; the
QS/IM restricted-model counts are reproduced. (d) Replication needs
`k > 3m/10` copies for rounding and still costs `Theta(n0 Lambda)`:
the SANDWICH factor is sharp within the replication pattern, while a
general tighter reduction stays open. Exact verifier
[verify_506_x10_r1_hsum_n0.py](verify_506_x10_r1_hsum_n0.py)
(52,588 checks). `H_SUM^eta` computability in `O(n0 L)` remains
**OPEN**, and **no leaf changes status; O3 stays OPEN.**

**Progress, not a closure (2026-12-15, `hsumavg` packet).** The note
[x10-r1-hsum-avg-506.md](x10-r1-hsum-avg-506.md) (branch
`research/506-s50-hsumavg-20261215`, based on `origin/optimal-noisy`)
tests read-law routes around `BLOCK-SUM` at the slice `h = L = B`
(distinct from the parallel `hsumn0` aggregation route). At that
slice: radius-`R` local features (`R <= L/7`, or more generally with
all large gaps `>= R`; this covers peak lags `<= 2000` at `L = 12000`
and the 9-mer spectrum) have identical expectations on
explicit `R1 (3C)` truths with different spike lags
(`L=12000, x=1, a0=4000` vs `6000`; Theorem LOCAL-FAIL), so
method-of-moments reconstruction cannot separate them;
fixed-frequency Fourier power has signal `O(1)` against averaged
std `Theta(sqrt(L/log L)) -> infinity` (Proposition FOURIER-FAIL,
modulo (S-BE)/(I-R1)); the spectrum leaves `Theta(L)` splits
(Theorem SPECTRUM-FAIL). The global residue-class screen is exactly
computable in `O(L+s log s)` per read when `s | L` with gap
`Theta(1/ell)` on the family (`ell_min/ell_max >= 1/2`), but for
every FFT-feasible step with `ell -> infinity` its argmax fails at
branch scale on a subsequence of `L = m 2^m` (Theorem RES-FAIL,
modulo (S-BE)/(S-CCK)/(S-BT)/(S-SUD)/(I-R1)), and for `ell = O(1)`
the FFT cost is `Theta(L log L)` per read. No `O(nL)` replacement certificate is
proved; `CHI_u` still verifies given candidates without searching.
Exact verifier
[verify_506_x10_r1_hsum_avg.py](verify_506_x10_r1_hsum_avg.py)
(639,983 checks). This does not contradict EQUIV-BLOCK (different
functionals; correctness only over the read law) and does not
settle `H_SUM^eta`. **No leaf changes status; O3 stays OPEN.**

**Progress, not a closure (2026-12-15, O3-reg packet).** The note
[x10-o3-reg-506.md](x10-o3-reg-506.md) (branch
`research/506-s50-o3reg-20261215`, based on `origin/optimal-noisy`; exact
verifier [verify_506_x10_o3_reg.py](verify_506_x10_o3_reg.py), 873,406
checks; unaudited) proves two things on `R1reg \ W_R1`. (i) Proposition 2.1:
the audited `MARKext` decoder with a deterministic structural certificate
(band, primitivity, marker unique in the candidate) is `(P-complete)` on
`H_mark = MARKext ∩ R1reg` at `c_q = 5.25*10^14`, `O(nL)` work — including
the `A^{h-1}C` family at `h = L+1` outside `W_R1` — with no `(P-sound)`
clause claimed. (ii) Theorem OBS: no candidate-conditioned certificate
whose acceptance implies the placement-averaged marker-length interval test
and width-9 spectrum agreement (class `ℳ` of the note, arbitrary tolerance
schedules) can be `(P-sound)`: for `L >= 400` and `u >= 2*10^9` it accepts
the wrong candidate `A^L C` under the proportional rival
`A^x C A^{2L-x} C` (both in `C_506`, identical marker mean and width-9
frequencies) with probability `> 7/8` at an explicit
`n1 >= C0 N*(2L+2, L, 2^-u)`, for every `C0`. The remaining open statement
is `(SOUND_MARK)`: a degree-≤4 extension-pattern certificate, whose
missing combinatorial core is the Arc Lemma stated in the note.
**No leaf changes status; O3 stays OPEN.**

**Audit (2026-12-15, O3-reg packet).** The note above is independently
audited in [x10-o3-reg-review-506.md](x10-o3-reg-review-506.md) §0. Verdicts
with independent exact verifier
[verify_506_x10_o3_reg_audit.py](verify_506_x10_o3_reg_audit.py) (1,543,022
checks, written from scratch). Proposition 2.1 stands with minor repairs
(the `A^{h-1}C` family is in `H_mark` for `L > 5`; the exposed selected arm
is an interface extension of Theorem 5.1; `H_mark` is a home class in
`R1reg` meeting `R1reg \ W_R1` at `A^{h-1}C`, not contained in it). Theorem
OBS is **not established as written**: the pair, the equal marker mean, the
proportional width-9 spectrum, the forced tolerances and the union-bound
arithmetic are exact, but class `M` (`accepts only if`) also contains rules
with extra tests, one of which is complete on `g_L` and rejects `S_P`, so
acceptance under `S_P` does not follow (repair R-O1 restricts `M` to rules
accepting whenever both tests hold). The `u >= 2*10^9` range is a
Chebyshev/union-bound artefact: since `(P-sound)` is universal in `u`, it
does not weaken the refutation for a branch complete at every `u`, and
Bernstein lowers it to `3.2*10^6` (R-O2). The Arc Lemma is already proved
for unbordered `g` (in particular `g_L = A^L C`); the general case stays
open. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with minor repairs** (R-O3, R-O4); item 2 **FAIL as written** -- the pair, the equal marker mean, the proportional width-9 spectrum, the forced tolerances and the union-bound arithmetic are exact, but acceptance under `S_P` does not follow from the two tests: class `M` as defined also contains rules with extra tests, and one such rule is complete on `g_L` and rejects `S_P` (R-O1); the `u >= 2*10^9` range is a proof artefact, not a weakening of the `(P-sound)` refutation for a branch complete at every `u`, and Bernstein lowers it to `3.2*10^6` (R-O2); item 3 **PASS**; item 4 **PASS with repairs**; `O3` stays **OPEN**>>

**Progress and refutation (2026-12-15, O3-arc packet).** The note
[x10-o3-arc-506.md](x10-o3-arc-506.md) (branch
`research/506-s50-o3arc-20261215`; exact verifier
[verify_506_x10_o3_arc.py](verify_506_x10_o3_arc.py), 17,084 checks;
unaudited) settles the Arc Lemma left open above. For every `L >= 400` the
pair `g = A^{L-1}C` with pattern `AC` and rival
`S = A C A^{L-2} C A^{L-1}` (both in `C_506`) satisfies the Arc Lemma's
hypotheses (a), (b), (c) with difference exactly `0`, with overlapping arcs
(distance `L-1`) and one uncovered position, yet `|S| = 2L != |g|`: the Arc
Lemma as stated is false in the bordered case (the audit's unbordered case
is proved there read as anchored-unbordered: the anchored word `g_P`, not
`g` in the abstract, must be unbordered). Consequently the `(SOUND_MARK)`
certificate as specified in the O3-reg note (marker + degree-4 extensions +
width-9 at its tolerances) is refuted: it accepts the wrong candidate with
probability at least `7/10` at an explicit sample size at least
`C0 N*(2L, L, 2^-u)` for every proposed `C0` and gate constant. A repaired
variant is proved on an explicitly defined part: with an anchored-unbordered
check and a feasible-span check added, it is `(P-complete)` on the
all-patterns-qualify home class at `c_q = 1.05*10^15` and `(P-sound)` at
`C0 = 10^12` in the `B > L` sector for `L >= 400`, in `O(nL)` work; the exact
remainder (bordered candidates, infeasible spans, the `B = L` sector,
`L < 400`, selected-arm restriction) is listed in the note. `Rem_R1`
nonemptiness at `L >= 400` is not decided there: the scaled m-sequence lies
in `WIN_R1`, and 63 single-defect period-7 words lie in `MARKext`.
**No leaf changes status; O3 stays OPEN.**

**Audit (2026-12-15, O3-arc packet).** The note above is independently
audited in [x10-o3-arc-review-506.md](x10-o3-arc-review-506.md) §0 with an
independent exact verifier
[verify_506_x10_o3_arc_audit.py](verify_506_x10_o3_arc_audit.py) (30,733
checks, written from scratch). The exact ARC-FAIL pair is confirmed at
`L = 400, 401, 1000` ((a)-(c) with difference `0`, arcs at distance `L-1`
overlapping in one position with one uncovered position, both words
primitive with singleton fibre under either convention), and Theorem
ARC-UNB is correct; the merged O3-reg review's "unbordered `g`" remark is
corrected to anchored-unbordered `g_P` (a dated correction is appended to
that review: the same circular word `A^{L-1}C` anchors bordered for `AC` and
unbordered for `CAA`). Theorem OBS-EXT is confirmed: at `u = 40` the exact
Chebyshev bookkeeping gives failure `<= 1/10` per family, so the wrong
candidate is accepted with probability `>= 7/10` at `n1 >= C0 N*` and
`n1 >= K L^2 u`, refuting `(SOUND_MARK)` as specified for every `C0, K`.
Theorem MARK* stands with one repair (R-ARC-1): the completeness marker
exponent `43u` is not established (the displayed chain drops the factor `8`
of `1/Bcap^2` and a `sqrt L`; the correct bound is `2.45u`), but
`2.45u >= (u+4) ln 2` for `u >= 3`, so the allocation and the theorem are
unaffected. The remainder list is exact and `Rem_R1` is reported without
overclaiming. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (ARC-FAIL exact at every `L >= 400`; ARC-UNB correct; the merged review's "unbordered `g`" remark is corrected to anchored-unbordered `g_P`, R-ARC-2); item 2 **PASS** (OBS-EXT refutes `(SOUND_MARK)` as specified for every `C0, K`); item 3 **PASS with repair** (R-ARC-1: the completeness marker exponent `43u` is false, the correct bound `2.45u` still gives the allocation); item 4 **PASS**; item 5 **PASS**; `O3` stays **OPEN**>>

**Progress, refutation and repair (2026-12-15, O3-border packet).** The note
[x10-o3-border-506.md](x10-o3-border-506.md) (branch
`research/506-s50-o3border-20261215`; exact verifier
[verify_506_x10_o3_border.py](verify_506_x10_o3_border.py), 11,466 checks;
unaudited) addresses the bordered-candidate and `B = L` remainders. For
bordered anchored candidates it proves a deterministic width lemma ((a) +
width-`L` support frequencies force rotation under the operative all-words
fibre convention, Sec. 2.1 of the note), an exact obstruction under the
primitive-only convention (`m = L+1` pair with identical read laws, so no
read statistic can be complete-and-sound there, Sec. 2.2), and lag-`L-1`
separation of the `m = L` ARC-FAIL family (Sec. 2.3); the general all-words
lag lemma and an `O(nL)` polynomial-scale implementation of the width
hypothesis remain open (Sec. 2.4). For the `B = L` sector it refutes
`VERIFY_ext*` as stated for every `C0, K` (explicit length-`L` pair
`B A^{L-4} C^3` vs `A^{L-3} C^3` with pattern `CCC`, wrong acceptance
`>= 997/1000` at `n = K L^2 u`, Sec. 3.1) and proves the repaired-gate
variant `VERIFY_ext**` (gate `10^8 L^3 u`) `(P-complete)` on `H_mark*` and
`(P-sound)` at `C0 = 10^12` for all `B >= L` including `B = L`, on the
anchored-unbordered feasible-span part (Sec. 3.2). Infeasible spans remain
open (Sec. 4). **No leaf changes status; O3 stays OPEN.**

**Progress and exact obstruction (2026-12-15, O3-lag packet).** The note
[x10-o3-lag-506.md](x10-o3-lag-506.md) (branch
`research/506-s50-o3lag-20261215`; exact verifier
[verify_506_x10_o3_lag.py](verify_506_x10_o3_lag.py), 20,772 checks;
unaudited) addresses the `B = L` completeness remainder and the all-words
bordered lag lemma. `B = L`, structure (proved): Lemma B-L-LEN, under the
target promise `n >= C N*(B,L,2^-u)`, `C >= 1`, for each fixed `c` and
`L >= L0(c)` the range `n <= c N*(L,L,2^-u)` forces `B = L`, hence
`h = L`; Lemma B-L-EXACT, at `m = h = L`, exact `(a)` and `(b)` at tolerance
`1/(16L)` force `S` a rotation of `g` (no border, fibre, primitivity or lag
hypothesis): the combinatorial core at `B = L` is empty. `B = L`, exact
obstruction (proved from the audited B-L-FAIL): Theorem B-L-GATE, in the
`VERIFY_ext` family with gate `G L^3 u` every `G < 1/1024` is refuted at
`B = L` (the explicit pair is accepted with probability `>= 997/1000` at the
gate), and the threshold is exact (`Bcap <= L/16` iff `G <= 1/1024` at
`n = G L^3 u`); Corollary B-L-CQ, a promise-certified branch of this family
needs `c_q >= L^2/(1024*15000*(1+ln L/u))`, so no fixed `c_q`
works. Audited subpart coverage (imported): on `H_SING16 = SING ∩ H^(16)`
the `ANCHOR` branch is `(P-complete)` at `B = L` with `N_q <= 6*10^8 N*`
and slice `(P-sound)` on `H^(16)` ([x10-anchor-506.md](x10-anchor-506.md),
audited PASS with repairs), and the tag-12 branch is `(P-complete)` on
`H_R1` for every `B >= L` at `c_R1 = 3*10^12` and slice `(P-sound)` at
`C_0 = 3*10^12` ([x10-decoder-506.md](x10-decoder-506.md),
audited PASS with repairs; full promise-certification needs the conditional
guard composite F12, audit repair R-LAG-3); neither covers the whole anchored-unbordered
feasible-span part, and the remainder is O4, unchanged. All-words bordered
lag lemma: stays **OPEN**; LAG-TILE and LAG-FIBRE are proved (a
counterexample needs a gap `!= m`, and `spectrum(S) != c spectrum(g)`), the
primitive-only pair is excluded because `g^2` is an all-words rival, and
exhaustive binary search at `L <= 7` finds no counterexample (finite
evidence only). **No leaf changes status; O3 stays OPEN.**

**Audit (2026-12-15, O3-lag packet).** The note above is independently
audited in [x10-o3-lag-review-506.md](x10-o3-lag-review-506.md) §0 with an
independent exact verifier
[verify_506_x10_o3_lag_audit.py](verify_506_x10_o3_lag_audit.py) (20,830
checks, written from scratch). Lemma B-L-EXACT and Lemma B-L-LEN are
re-derived and recomputed exactly (the tolerance-`1/(16L)` integer forcing
at `m = h = L`, the explicit `L0(c)` threshold by squaring, and a binary
tolerance-`1/L` sharpness witness). Theorem B-L-GATE is exact for
`G < 1/1024`, with one boundary repair (R-LAG-2): the boundary
`G = 1/1024` is also refuted along `1024 | L` (equality `L = 1024 K`), so
soundness of the sparse family needs `G > 1/1024`; the `c_q` bound of
Corollary B-L-CQ is unchanged and scoped to that family, and the Sec. 3.3
marker threshold is `4.52*10^13`, not `4.5*10^5` (R-LAG-1). The imported
coverage constants recompute (`6*10^8`, `3*10^12`, `1.4*10^12`), with
scope repairs (R-LAG-3: tag-12 is `(P-complete)` plus slice `(P-sound)`,
not unconditional promise-certification; R-LAG-4: ANCHOR needs `L >= 17`,
class empty for `L > 3^16+16`). LAG-TILE and LAG-FIBRE are proved and the
exhaustive binary search `L <= 7` is recomputed independently (no
counterexample; extended range `L <= 5`, `h <= 3L` also empty). **O3 stays
OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (B-L-EXACT and B-L-LEN re-derived; the tolerance-`1/(16L)` integer forcing and the explicit `L0(c)` threshold recomputed exactly, the `1/L` sharpness witness exhibited); item 2 **PASS with repairs** R-LAG-1, R-LAG-2 (B-L-GATE exact for `G < 1/1024`; the boundary `G = 1/1024` is also refuted along `1024 | L`, so soundness needs `G > 1/1024`; the `c_q` bound is unchanged and is scoped to the sparse `VERIFY_ext` family; the Sec. 3.3 threshold is `4.52*10^13`, not `4.5*10^5`); item 3 **PASS with repairs** R-LAG-3, R-LAG-4 (ANCHOR `6*10^8 N*` for `L >= 17`, class empty for `L > 3^16+16`; tag-12 is `(P-complete)` plus slice `(P-sound)`, not unconditional promise-certification; `k`-mer `1.4*10^12` with no certificate); item 4 **PASS** (LAG-TILE, LAG-FIBRE proved; exhaustive binary search `L <= 7` recomputed independently, no counterexample; extended range `L <= 5`, `h <= 3L` also empty); item 5 **PASS**; `O3` stays **OPEN**>>

**Progress, not a closure (2026-12-15, O3-words packet).** The note
[x10-o3-words-506.md](x10-o3-words-506.md) (branch
`research/506-s50-o3words-20261215`; exact verifier
[verify_506_x10_o3_words.py](verify_506_x10_o3_words.py)) continues the
all-words bordered lag lemma. Proved exactly: `(a)` forces `h = c m` with
`c in Z_{>=1}`; every `P`-occurrence of `S` carries a *full* length-`m` arc
`S[p+x] = g[theta+x]` for all `x in Z_m` (so the arc enumeration is
complete); the gap/overlap balance
`multiset(gap letters) = sum_{cover>=2} (cover-1) e_{S[y]}`; and the lemma
holds for `L = 2` and for `h = m`. Refuted exactly: the lag conditions alone
do not force `spectrum(S) = c spectrum(g)` (explicit `L = 6`, `m = 7`,
`c = 3` witness `g = 0001011`, `S = 000101100100101000111`), so a proof must
use the arc structure or the fibre property. The primitive-only OBS-PRIM pair
is not an all-words counterexample (its spectrum is proportional; `g^2` is
the rival). Exhaustive binary search over all words for `L <= 12`, `h <= 24`
finds no counterexample (190,384 solutions, all spectrum-proportional; finite
evidence only). The lemma stays **OPEN**; no leaf changes status. **O3 stays
OPEN.**

**Audit (2026-12-15, O3-words packet).** The note above is independently
audited in [x10-o3-words-506-review.md](x10-o3-words-506-review.md) §0 with
an independent exact verifier
[verify_506_x10_o3_words_audit.py](verify_506_x10_o3_words_audit.py)
(quick 46,725 checks; full 408,202 checks, written from scratch). WORDS-INT,
WORDS-ARC and WORDS-BAL are re-derived, including the `L = 2` and `h = m`
cases (also brute-forced over all binary words at `L = 2`). The LAG-SEP
witness recomputes exactly (all lags proportional, spectrum not, none of
the 63 count-1 patterns gives `(a)` and `(b)`) and is correctly not
presented as a counterexample to the full lemma, the fibre property being
unused. The OBS-PRIM pair is spectrum-proportional with a `g^2` rival, so
it is not an all-words counterexample. The exhaustive binary search
`L <= 12`, `h <= 24` is reproduced independently (190,384 solutions, all
spectrum-proportional; finite evidence only), with the auxiliary arc
counts (6020/2640) withdrawn as unaudited (R-WORDS-1); the packet verifier
reruns quick (25,161) and full (380,901) with mode/header wording
corrected (R-WORDS-2, R-WORDS-3). LAG-TILE and LAG-FIBRE are used at their
audited scope; no leaf changes status. **O3 stays OPEN; nothing is
upgraded.**

**Progress, classification not closure (2026-12-16, O3-twoarc packet).**
The note [x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) (branch
`research/506-s50-o3twoarc-20261215`; exact verifier
[verify_506_x10_o3_twoarc.py](verify_506_x10_o3_twoarc.py); unaudited)
classifies every two-arc (`c = 2`) configuration exactly (Theorem
TWO-ARC-CLASS: arc distance `d`, `w` with linear period `d` and border
`G = m-d`, `w = u^q u[:r]`, gap word `z` a multiset permutation of `w[:G]`,
`S = w + w[G:m] + z`). Spectrum proportionality is proved for tiling, for
aligned `r = 0` with prefix gap, and for prefix gap with `G >= L`
(slip-count proof). Prefix forcing is refuted at the threshold by an exact
`m = 19`, `L = 16` non-prefix lag-valid, spectrum-proportional example
(`G >= L` regime). Exhaustive labelled arc enumeration for binary words
extends the finite search to `m <= 24` (`h <= 48`): 130,810,706 checked
tuples, 53,868 lag-solution certificates, 0 bad tuples (finite evidence
only). The full `c = 2` implication (high lags for `G < L`; arbitrary gap
words for `G >= L`) stays **OPEN**; `c >= 3` is untouched. **No leaf
changes status; O3 stays OPEN.**

**Audit (2026-12-16, O3-twoarc packet).** The note above is independently
audited in [x10-o3-twoarc-506-review.md](x10-o3-twoarc-506-review.md) §0 with
an independent exact verifier
[verify_506_x10_o3_twoarc_audit.py](verify_506_x10_o3_twoarc_audit.py)
(written from scratch). Theorem TWO-ARC-CLASS is re-derived and the two-arc
parametrization is reconstructed exhaustively for `m <= 8`. The proved
subcases are correct as statements; repairs R-TWOARC-1..3 correct the phase
bookkeeping of `T`'s second segment (it starts at phase `r`, not `0`) and the
excess-pure phase set (the complement of `[r, r+h]`, not `h+1..d-1`). The
`m = 19`, `L = 16` example is recomputed exactly and is not a WORDS-LAG
counterexample. The exhaustive enumeration is reproduced independently:
130,810,706 checked tuples, 53,868 lag solutions, 12 non-prefix certificates
(first at `m = 19`), 0 bad tuples. The packet verifier reruns quick (73
checks) and full (81 checks). **O3 stays OPEN; nothing is upgraded.**

**Progress, reduction and a refuted strengthening (2026-12-16, O3-c2
packet).** The note [x10-o3-c2-506.md](x10-o3-c2-506.md) §0 (branch
`research/506-s50-o3c2-20261216`; exact verifier
[verify_506_x10_o3_c2.py](verify_506_x10_o3_c2.py), 8330 checks, unaudited)
attacks the remaining `c = 2` steps. New exact results: the whole two-arc
problem is the comparison `S = X A` versus `T = X X` with `A` an anagram of
`X` (Lemma C2-FORM), and the lag conditions are the exact quadratic defect
equations `n_11(S,s) - n_11(T,s) = sum_j b_j (w_{j-s}+w_{j+s}) + sum_{j<m-s}
b_j b_{j+s}`, `b = A - X` (Lemma C2-DEFECT). The anagram strengthening is
**false**: at `m = 7`, `L = 6`, `X = 0001011`, `A = 0001101` (primitive `X`)
all lags agree with `X X` and the spectra differ, and `m = 7` is minimal;
so the arc-specific relation between `A` and `X` is essential. In the
regime `G >= L` the slip decomposition is made rigorous (the pure
`p`-part is automatic; the one-slip identity reduces to a head/tail
equation). Exact finite findings: every lag-valid gap word is a rotation
of `P` in all 54 instances with `m <= 18` (CONJECTURE, not proved), at
`m = 19`, `L = 16`, `d = 2` exactly 3 of 24310 gap words are lag-valid and
all are rotations of `P`, and `P`'s circular spectrum is not sufficient
(at `m = 13`, `L = 11`, `d = 2`, `u = 01`, ten of eleven spectrum-mates are
bad). For `G < L` the high-lag step stays **OPEN** (the prefix window
identity is not automatic; exact `K >= 1` instance `m = 4`, `L = 4`,
`d = 3`, `u = 001`), although the high lags alone already force `z = P` in
all 2102 instances with `m <= 12` (finite evidence for Conjecture C2-PREF).
The `c = 3` classification is only set up (period relations and balance
proved). **No leaf changes status; O3 stays OPEN.**

**Audit (2026-12-16, O3-c2 packet).** The note above is independently
audited in [x10-o3-c2-506-review.md](x10-o3-c2-506-review.md) §0 with a
from-scratch exact verifier
[verify_506_x10_o3_c2_audit.py](verify_506_x10_o3_c2_audit.py)
(3,233,368 checks, `OK`, under a minute), and the repairs R-O3C2-1..7 are
applied in the note. Both lemmas are rechecked at wider scope than the
packet verifier; the anagram witness, the minimality, the slip
decomposition and every finite count are reproduced independently. No
theorem or finite count is weakened. **O3 stays OPEN; nothing is
upgraded.**

**Progress, end-swap equivalence and one-lag prefix (2026-12-16, O3-rot
packet).** The note [x10-o3-rot-506.md](x10-o3-rot-506.md) §0 (branch
`research/506-s50-o3rot-20261216`; exact verifier
[verify_506_x10_o3_rot.py](verify_506_x10_o3_rot.py), 98527 checks,
unaudited) proves from the defect equations, for `G >= L`: the exact
rotation defect `b = Delta ++ 0 ++ -Delta` with residue sums and
truncated autocorrelations (Lemma ROT-BQ), the end-swap lag formula and
lag `<=>` TOP equivalence (Theorem END-LAG), the rotation shift
identifying the two end-swaps (Lemma ROT-SHIFT), the slot lemma and the
four window equalities both ways (Lemmas SLOT, MATCH), and the end-swap
spectrum theorem with exact window census (Theorem END-SPEC), hence
lag `<=>` TOP `<=>` spectrum for `rot_{+-d}(P)`; the three `m = 19`,
`L = 16`, `d = 2` instances are the vacuous-TOP boundary `h = 2d-1`
(exactly `{P, rot_{+2}, rot_{-2}}`, all spectrum-good). It proves
`D_G(z) = -ham(z, P)` (Theorem C2-PREF-STRONG), so the single lag
`s = G` forces `z = P` in `G < L` (C2-PREF a fortiori). Finite
evidence: C2-ROT to `m <= 24` (`150` instances, `156` valid words,
all rotations with proportional spectra; multi-solutions exactly at
`m = 19, 21, 23`). Open: C2-ROT for arbitrary gap words, the `G < L`
multiset identity from the high lags, `c >= 3`. **No leaf changes
status; O3 stays OPEN.**

AUDIT-STATUS: <<item 1 **PASS** (C2-FORM and C2-DEFECT re-derived; the defect identity is rechecked for every binary `X` and anagram `A` at `m <= 10` and every `s` including `0`, while the packet verifier checks only arc-shaped pairs at `m <= 8` and `s >= 1`, a coverage repair); item 2 **PASS with repair** R-O3C2-4 (`m = 7`, `L = 6` witness recomputed with full pair counters, primitive `X`, no arc-family member for any `d <= m`, minimality exhaustive over every `X` at `m <= 6`, where every lag-valid pair has `A = X`; only a `d = m` parenthetical is narrowed); item 3 **PASS with repair** R-O3C2-5 (slip decomposition re-derived, pure `p`-part automatic, conditions sufficient and explicitly not necessary, both sufficient conditions failing at `m = 19` while the spectrum holds; the `h = m-L` notation is disambiguated from `h = |S|`); item 4 **PASS with repairs** R-O3C2-1, R-O3C2-2, R-O3C2-7 (C2-ROT reproduced for every `u`: 60 instances, 54 canonical, exactly one lag-valid `z` per instance at `m <= 18` and it is `P`; `m = 19` exactly 3 of 24310 for both `u`, all rotations; `m = 13` fibre 11 mates, 10 bad; C2-PREF reproduced for every `u`: 16160 instances, 2102 canonical, 307 with a solution, every solution `z = P`; the stale `6212` count and the unproved necessity sentence are corrected); item 5 **PASS with repair** R-O3C2-3 (C3-PER, C3-BAL and C3-TILE re-derived; the C3-PER overlap chain is corrected for the wrap-around orientation; the displayed example has one overlap, a gap of length 3 and balanced multisets); item 6 **PASS** (neither `c = 2` step claimed proved, WORDS-LAG OPEN for `c = 2`, `O3` stays OPEN, `B = L` unchanged, no leaf upgraded); item 7 **PASS with repairs** R-O3C2-1, R-O3C2-6 (packet verifier rerun: 8330 checks in about 1.2 s; mutations in Blocks A--D are caught; the displayed `m = 4` bad prefix and the `d = m` arc-family case are not tested by it, both checked in [verify_506_x10_o3_c2_audit.py](verify_506_x10_o3_c2_audit.py)); `O3` stays **OPEN**>>

**Audit (2026-12-16, O3-rot packet).** The O3-rot note is independently
audited in [x10-o3-rot-506-review.md](x10-o3-rot-506-review.md) §0 with a
from-scratch exact verifier
[verify_506_x10_o3_rot_audit.py](verify_506_x10_o3_rot_audit.py)
(9,342,748 checks, `OK`, about 3 minutes), and the repairs R-O3ROT-1..3
are applied in the note. All universal statements are re-derived; the
C2-ROT finite evidence is reproduced exactly (`150`/`156`) and extended
over every `u` (`192`/`204`, all `P`/`rot_{+d}`/`rot_{-d}` with
proportional spectra). C2-PREF-STRONG is narrowed to `m >= 2d` (its proof
and the packet verifier skip `G < d`), the C2-ROT counting convention is
stated, and the `m <= 28` scratch claims are narrowed to `m <= 24`. No
proved theorem or finite count is weakened otherwise. **O3 stays OPEN;
nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (ROT-BQ, LIN, ROT-SHIFT, SLOT and MATCH re-derived; all identities rerun over every `u`, not only necklaces: 296 end-swap instances at `m <= 26`, 1044 nonzero slot defect vectors, 4688 window-equality cases; no repair); item 2 **PASS** (END-LAG and END-SPEC re-derived; the census `U`/`V`/`Zp` forms and the `p`-identity checked over every `u` at `m <= 26`; 216 TOP instances with proportional spectra, 128 of them vacuous; the three `m = 19` words are exactly `P`, `rot_{+2}(P)`, `rot_{-2}(P)` with `h = 2d-1`); item 3 **PASS with repair** R-O3ROT-1 (the identity `D_G = -ham` is verified exhaustively for every `u` and gap word at `m <= 16`, including the `m < 2d` range, and on fixed families at `m = 17..20`; the proof uses `m >= 2d`, so the theorem statement is narrowed to `m >= 2d` and `G < d` is marked open); item 4 **PASS with repairs** R-O3ROT-2, R-O3ROT-3 (C2-ROT reproduced: 150 necklace instances, 156 valid words, multi-solutions exactly at `m = 19, 21, 23`; over every `u`: 192 instances, 204 valid words, all `P`/`rot_{+d}`/`rot_{-d}` and spectrum-proportional; the counting convention is stated and the `m <= 28` scratch claims are narrowed to `m <= 24`); item 5 **PASS** (arbitrary-`z` C2-ROT, the `G < L` multiset identity, `G < d` and `c >= 3` stay OPEN, WORDS-LAG stays OPEN for `c = 2`, `O3` stays OPEN, no leaf upgraded); item 6 **PASS with repair** R-O3ROT-1 (packet verifier rerun: 98527 checks in about 8 s, mutations in Blocks A, D, E and G are caught; Block G skips `m < 2d` and Block E enumerates `u` up to rotation, both recorded); `O3` stays **OPEN**>>

**Progress, reduction and census extension (2026-12-16, O3-crot packet).**
The note [x10-o3-crot-506.md](x10-o3-crot-506.md) §0 (branch
`research/506-s50-o3crot-20261216`; exact verifier
[verify_506_x10_o3_crot.py](verify_506_x10_o3_crot.py), 3102664 checks,
unaudited) proves Lemma GEN-LOW (the general-gap defect identity
`D_s = F_s + lin_s + cross_s + quad_s` for `s <= G - d`) and reduces
arbitrary-`z` C2-ROT to two exact steps: low lags force the rotation orbit
(computed to `m <= 24`, with `V_low != V_full` occurring) and rotations
are classified (open except the end-swap orbit closed by END-LAG/END-SPEC).
It records HIGH-SPEC (high lags hold iff the spectrum is proportional for
`z = P`, all `107645` instances with `m <= 18`: `1450` hold/hold,
`106195` fail/fail, never mixed) and PREF-EXT (`D_G = -ham` for every gap
word to `m <= 20` including `G < d`) as finite computations, with the
non-telescoping obstructions stated. The committed rerunnable Go searcher
[verify_506_x10_o3_crot_census.go](verify_506_x10_o3_crot_census.go)
extends the census to `m <= 30`: in `G >= L`, `362` lag-valid gap words,
all `P`/`rot_{+-d}` with proportional spectra, multi-solutions exactly the
`13` listed triples (four with non-vacuous `TOP_2 = 0` at `d = 3`); full
range `0` non-rotations, `0` bad spectra throughout. C2-ROT, the `G < L`
multiset identity, `G < d` and `c >= 3` stay **OPEN**. **No leaf changes
status; O3 stays OPEN.**

**Audit (2026-12-16, O3-crot packet).** The note
[x10-o3-crot-506.md](x10-o3-crot-506.md) §0 is independently audited in
[x10-o3-crot-506-review.md](x10-o3-crot-506-review.md) §0 with a
from-scratch exact verifier
[verify_506_x10_o3_crot_audit.py](verify_506_x10_o3_crot_audit.py)
(`3127770` checks, `OK`, about 2 minutes; no code shared with the packet
verifier). Lemma GEN-LOW is re-derived from C2-DEFECT at its audited scope
and checked at wider scope than the packet; LOW-ROT (`m <= 24`), HIGH-SPEC
(`107645` instances, `1450`/`106195`/`0`) and PREF-EXT (`m <= 20`
including `G < d`) are reproduced exactly as computations. The committed
`G >= L` census log reproduces byte-identically (`362`/`13`/`0`/`0`), and
the full labelled census is reproduced by an independent census through
`m = 28` (every `m <= 24` row equals the audited twoarc table; `53868`/`6`
over every `u`, `204` valid words in `G >= L`); the `m = 29, 30` full rows
are not independently reproduced. The displayed `D = -7 = -8 + 1`
witness is false and is replaced, `V_low` needs its `L-1` cap, and the
reduction to steps (a)+(b) is an implication with both steps OPEN. No
proved theorem or finite count is weakened. **O3 stays OPEN; nothing is
upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3CROT-A4 (GEN-LOW re-derived from C2-DEFECT at its audited scope and checked independently for 38459 instances: every u at m<=10, necklaces above, both G>=L and G<L, m<=14; the d=1 triviality re-derives; the packet's Block A exercises the T_s term at only one (m,L,d,s)); item 2 **PASS with repairs** R-O3CROT-A1, R-O3CROT-A2 (LOW-ROT reproduced to m<=24 with the capped V_low = {D_s = 0, s <= min(L-1,G-d)}: 184 V_low words, all rotations, V_low != V_full in 14 instances; without the cap V_full subset V_low fails; C2-ROT follows from (a)+(b) but is not equivalent to it, and (a) is OPEN as a universal statement); item 3 **PASS** (HIGH-SPEC reproduced exactly: 107645 instances, 1450 hold/hold, 106195 fail/fail, 0 mixed; PREF-EXT reproduced for 2513100 gap words over 467983 instances to m<=20 including G<d, with D_G = 0 => z = P); item 4 **PASS with repair** R-O3CROT-A5 (the committed -ge-l log reproduces byte-identically, 362/13/0/0; my own census gets 53868/6/0/0 and 204 valid words over every u at m<=24, and matches every per-L row of the audited table and every row of Sec. 5.3 for m=25..28; m=29,30 full rows not reproduced; at the four d=3 multis g_0=2, g_1=1, so END-LAG has the single equation TOP_2=0 and END-SPEC one slot t=1, resolved by (B) for u=011 and by (A) for u=001); item 5 **PASS with repair** R-O3CROT-A3 (single-lag non-isolation checked; the displayed m=14, L=12, d=4, u=0111 example gives D=lin=quad=0, the numbers -7=-8+1 occur (first in the m<=18 scan) at m=15, L=13, d=14, u=01011011011011, s=12); item 6 **PASS with repair** R-O3CROT-A2 (O3 stays OPEN, no leaf upgraded, the G<L multiset identity and c>=3 are OPEN; (a) and (b) now both explicitly OPEN); item 7 **PASS with repair** R-O3CROT-A6 (packet verifier rerun: 3102664 checks in about 2 minutes; per-block 13437/114/2981084/107646/315/68; mutations in every block are caught; block D is 107645 instances plus one range assertion); `O3` stays **OPEN**>>

**Progress and refutation of the two-step reduction (2026-12-16, O3-step
packet).** The note [x10-o3-step-506.md](x10-o3-step-506.md) (branch
`research/506-s50-o3step-20261216`; exact verifier
[verify_506_x10_o3_step.py](verify_506_x10_o3_step.py), 34849 checks,
unaudited) refutes both steps of the `C2-ROT` reduction of the O3-crot
packet. Step (a) fails at `m = 25`, `L = 21`, `d = 4`, `u = 101`: the exact
`V_low` is `{742741, 873813, 873814, 1398101, 1398102, 1398106}`, containing
the non-rotation `873814` (it satisfies every low lag and fails only at
`s = 18, 19, 20`) and the rotations `rot_{+-2}(P)`; the sharp range
`V_low = {P, rot_{+d}, rot_{-d}}` is computed for every `G >= L` instance
with `m <= 24` and every `u`. Step (b) fails at `m = 31`, `L = 26`, `d = 4`,
`u = 0101`: the rotations `rot_{+-2}(P)` are lag-valid and spectrum-good,
outside the end-swap orbit (further witnesses at `m = 33, 35, 41`).
Proved: Lemma ZERO-LAG (`d | m`, `G >= 2d`: lag `d` forces `z = P`,
settling `C2-ROT` and the spectrum conclusion for `c = 2`, `G >= L`,
`d | m`) and Lemma HIGH-ID (for `z = P`, `G < L`, `m >= 2d`:
`D_{m-k} = A(k+r) + A(k-r) - 2A(k) + T_{d-k}`, the exact `G < L` high-lag
system). The `G < L` multiset identity and `C2-ROT` stay **OPEN**. **No leaf
changes status; O3 stays OPEN.**

**Closes M2 if proved?** One of the four; see O1.

**Audit (2026-12-17, O3-step packet).** The note above is independently
audited in [x10-o3-step-506-review.md](x10-o3-step-506-review.md) §0. Verdicts
with independent exact verifier
[verify_506_x10_o3_step_audit.py](verify_506_x10_o3_step_audit.py) (34849
exact checks, written from scratch, no code shared with the packet
verifier). All eight items pass: step (a) refuted at `m = 25`, `L = 21`,
`d = 4`, `u = 101` (exact `V_low` `{742741, 873813, 873814, 1398101,
1398102, 1398106}`; non-rotation `873814` confirmed; failing lags `18, 19,
20` with `D = 1, -2, 3`); step (b) refuted at `m = 31`, `L = 26`, `d = 4`,
`u = 0101` (`rot_{+-2}(P)` lag-valid, spectrum-proportional, outside the
end-swap orbit; further witnesses at `m = 33, 35, 41`); Lemma ZERO-LAG
proved with its scope correctly limited to `r = 0`, `G >= L`, `d | m`;
Lemma HIGH-ID proved and tested exactly; `C2-ROT` and `O3` stay OPEN, no
leaf upgraded, no earlier merged theorem contradicted; the 34849 checks are
non-vacuous. No wrong statement was found in the note, so no repair is
needed. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (step (a) refuted: exact V_low {742741, 873813, 873814, 1398101, 1398102, 1398106} at m = 25, L = 21, d = 4, u = 101; non-rotation 873814 confirmed; failing lags 18, 19, 20 with D = 1, -2, 3); item 2 **PASS** (sharp range V_low = {P, rot_{+d}, rot_{-d}} for every G >= L instance with m <= 24 and every u; m = 25 is the first failure); item 3 **PASS** (step (b) refuted: rot_{+-2}(P) lag-valid and spectrum-proportional, outside the end-swap orbit, at m = 31, L = 26, d = 4, u = 0101; further witnesses at m = 33, 35, 41); item 4 **PASS** (Lemma ZERO-LAG proved; consequence correctly scoped to r = 0, G >= L, d | m); item 5 **PASS** (Lemma HIGH-ID proved and tested exactly on instances); item 6 **PASS** (refutations refute only the reduction route; C2-ROT and O3 stay OPEN; no leaf upgraded; no earlier merged theorem contradicted); item 7 **PASS** (failed approaches correctly stated; imports used only at audited scopes); item 8 **PASS** (34849 exact checks, non-vacuous, testing the stated claims). Overall: PASS; no repairs needed.>>

**Progress, rotation families and a full-lag non-rotation (2026-12-17,
O3-rotcls packet).** The note [x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) §0
(branch `research/506-s50-o3rotcls-20261217`; exact verifier
[verify_506_x10_o3_rotcls.py](verify_506_x10_o3_rotcls.py), 30729 checks,
unaudited) goes beyond the two refuted steps. Proved: Lemma ROT-GEN (a
rotation `z = rot_k(P)` has defect `b = Delta ++ f_{k mod d} ++ f_{(k-r) mod d}`)
and Corollary ROT-PER (`k` in the `q`-orbit, `q` the minimal period of `u`,
gives the ROT-BQ shape `Delta ++ 0 ++ (-Delta)` with tail length `k`), with
residue sums and quadratic pieces (Lemma ROT-PER-RES); low-lag vanishing is
computed for general `k`. Computed over `2148` `G >= L` instances (`m <= 40`,
`d <= 8`, every `u`): every lag-valid rotation is a `q`-orbit rotation, the
valid offsets are `{0, q, ..., t q}`, and every one is spectrum-good; the
threshold closure is refuted (`m = 25`, `L = 21`, `d = 3`, `u = 110`).
**With the full lag set a non-rotation is explicit** at `m = 31`, `L = 26`,
`d = 2`, `u = 10`, `z = 01101010101010101010101010110`: anagram of `P`, all
lags `s < 26` vanish, not a rotation, `S` primitive, spectrum proportional;
it refutes CONJECTURE C2-ROT in the normal form (`P` is not count-1 there,
so WORDS-LAG for the actual class is not refuted). `LAG-FIBRE` at `c = 2`
and `C2-ROT` stay **OPEN**, no leaf upgraded, and the `K` equations of
HIGH-ID are not started. **O3 stays OPEN.**


**Audit (2026-12-17, O3-rotcls packet).** The note above is independently
audited in [x10-o3-rotcls-506-review.md](x10-o3-rotcls-506-review.md) §0 with
the independent exact verifier
[verify_506_x10_o3_rotcls_audit.py](verify_506_x10_o3_rotcls_audit.py)
(18456 fast checks, about 3 s, written from scratch, no code shared with the
packet verifier; opt-in census modes rerun the m = 31 and m = 32 rows). All
eight items pass with repairs R-A1 to R-A4: R-A1 the `k = 0` parenthetical of
ROT-PER is `b = Delta ++ 0^G`, not `b = 0`; R-A2 the `Q_s` identity of
ROT-PER-RES needs `1 <= s <= m-k`; R-A3 N10-ID is false as printed
(`m = 13, L = 11, d = 2, u = 01, z = 11111000000, s = 7`: `D = -4` against
`-3`) and is replaced by the corrected proved identity; R-A4 Block B does not
check the residue sums. The `m = 31` census row and the `m = 32` row up to
`d = 3` were reproduced by an independent census, and the `m = 33` uint64
overflow was confirmed by exact emulation. No leaf changes status. **O3
stays OPEN.**

AUDIT-STATUS: <<item 1 **PASS with repairs** R-A1, R-A2 (ROT-GEN, ROT-PER for 0 < k <= G with q | k and the negative representative, and the residue sums re-derived and checked exactly; the k = 0 parenthetical b = 0 is false, b = Delta ++ 0^G; the Q_s identity needs 1 <= s <= m-k); item 2 **FAIL as printed, repaired** R-A3 (N10-ID is false: m = 13, L = 11, d = 2, u = 01, z = 11111000000, s = 7 gives D = -4 against the printed -3; the corrected identity with (w - B)(w - B) is proved and checked); item 3 **PASS** (ROT-PER-LOW is stated as computed, not proved; 1064 cases reproduced for m <= 18, d <= 6, 598 with k != d; k = d is END-LAG at its audited scope); item 4 **PASS** (threshold refutation m = 25, L = 21, d = 3, u = 110 with V_rot = {0, +-3}, h-d+1 = 2, TOP_2 = 0; end-swap refutations m = 31, d = 4 and m = 33, d = 2 recomputed); item 5 **PASS** (the m = 31 witness is an anagram, all 25 lags vanish with first failure at s = 26, not a rotation, S primitive of period 62, spectrum proportional, P count 2; the admissibility argument is correct: P is not count-1 in g = w, so it refutes C2-ROT only in the normal form and WORDS-LAG stays open); item 6 **PASS** (own census reproduces m = 31: 73/8/1/0 with perL 26:36 27:19 28:11 29:5 30:2, and m = 32 for d <= 3: 40/3/0/0 with all three MULTI lines; the m = 33 uint64 overflow is confirmed by exact emulation: z = P for u = 11111 is BADSPEC only under the truncated arithmetic); item 7 **PASS** (O3 stays OPEN, no leaf upgraded, C2-ROT in the actual class and LAG-FIBRE at c = 2 stay open, no earlier merged theorem contradicted); item 8 **PASS with caveats** (the packet verifier reruns 30729 checks; mutations in A, B, C, D, E are caught; Block F's correction term is identically zero on its range so its sign or removal is not caught, and the D2 balanced-offset mutation is not caught); O3 stays **OPEN**>>

**Progress, admissibility and the exact state of `LAG-FIBRE` at `c = 2`
(2026-12-17, O3-lagfib packet).** The note
[x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) §0 (branch
`research/506-s50-o3lagfib-20261217`; exact verifier
[verify_506_x10_o3_lagfib.py](verify_506_x10_o3_lagfib.py), 57587 checks,
unaudited) settles the admissibility question for the `m = 31`, `L = 26`,
`d = 2`, `u = 10` full-lag non-rotation of the O3-rotcls packet: it is
excluded by the **singleton-fibre** constraint (it is primitive with period
`62` and `spectrum_26(S) = spectrum_26(w^2)`, so `w^2` is a distinct rival;
Proposition FIBRE-EXCL, proved), while the **count-one** constraint does
*not* exclude it (`74` legal markers with `count_g = 1`, `count_S = 2` and
condition `(b)`, e.g. offsets `(0,6,8)`; the printed argument used the word
`w[:G]`, which has `G = 29` offsets and is not a legal marker with `r <= 3`).
No admissible variant exists for `m <= 32` (audited census `m <= 30`; the
committed searcher run here at `m = 31, 32` gives `73/8/1/0` and `60/3/0/0`,
`bad = 0`). The `q`-orbit necessity of the lag-valid rotations stays
**OPEN**: with the corrected condition `q | k` or `q | (G-k)`, the exact scan
here (every `G >= L` instance, `m <= 40`, `1024` instances, `18689`
lag-valid rotations) finds every lag-valid rotation in the `q`-orbit (both
forms), spectrum-proportional, with valid offsets `{0,q,...,tq}`; the
`r = 0` case is proved (ZERO-LAG), and a single lag cannot prove the
condition (`m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2` has `D_{L-1} = 0`
and is not lag-valid). For `LAG-FIBRE` at `c = 2`: an admissible instance
must have a **bad** spectrum (proved from LAG-FIBRE), no lag-valid
bad-spectrum word is known to `m = 32`, and END-SPEC covers only the
end-swap orbit (the `m = 13`, `L = 11`, `d = 2`, `u = 01` fibre example has
ten bad rotations, so `q`-orbit membership alone does not extend it). The
exact missing statements are `(S-spectrum)` and `(BAD-FIBRE)` in the note.
**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-17, O3-lagfib packet).** The note above is independently
audited in [x10-o3-lagfib-506-review.md](x10-o3-lagfib-506-review.md) §0 with
the independent exact verifier
[verify_506_x10_o3_lagfib_audit.py](verify_506_x10_o3_lagfib_audit.py)
(`57874` checks, about `8` s, written from scratch, no code shared with the
packet verifier). All seven items pass with repairs R-LF1 to R-LF2: R-LF1
narrows the sentence saying the O3-rotcls repairs R-A1/R-A2 are "used"
(the `Q_s` identity of ROT-PER-RES is not used); R-LF2 narrows the "singleton
fibre" characterisation of a `c = 2` counterexample to `S in C_506`
(singleton fibre and primitive `S`). The `m = 31, 32` census rows were rerun
here and are byte-identical, and an independent census agrees with the
committed log to `m = 26`. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (FIBRE-EXCL re-derived: S primitive with minimal period 62, spectrum_26(S) = spectrum_26(w^2) = 2 spectrum_26(w), w^2 non-primitive and not a rotation of S, so the all-words fibre is not a singleton; the LAG-FIBRE remark needs neither (a) nor (b); the m <= 32 claim: audited census m <= 30, the committed searcher rerun at m = 31, 32 reproduces 73/8/1/0 and 60/3/0/0 byte-identically, own independent census identical to the committed log to m = 26); item 2 **PASS** (MARKER-PASS reproduced with a complete labelled-pattern enumeration: 2306 patterns, 180 legal markers, every legal marker has count_S = 2, 74 satisfy (b); the marker (0,6,8)/(0,0,1) works and 11 fails (b) at (26,0); w[:G] has 29 offsets and is not a legal marker); item 3 **PASS** (the corrected condition q | k or q | (G-k) is re-derived; the full m <= 40 scan is reproduced independently: 1024 instances, 18689 lag-valid rotations, all in the q-orbit in both forms, all spectrum-proportional, valid offsets {0,q,...,tq}; the r = 0 case via ZERO-LAG is read and regressed; the single-lag counterexample m = 25, L = 21, d = 4, u = 1000, k = 2 is reproduced; ROT-CLS-(1) is correctly stated; the residue-marginal and Go-run remarks are session-only and were not reproduced); item 4 **PASS** (DICHOTOMY re-derived from LAG-FIBRE and primitivity; the m = 13, L = 11, d = 2, u = 01 example is reproduced: eleven rotations share P's spectrum, ten have a bad S-spectrum, only P is lag-valid; (S-spectrum)/(BAD-FIBRE) are the right missing forms and the downstream need is the spectrum conclusion, as the O3-rotcls note itself says); item 5 **PASS with repair** R-LF1 (ROT-GEN/ROT-PER are used at their repaired scope; R-A2's Q_s identity is not actually used, so "are used" is narrowed; N10-ID is not used; the 2m > 64 guard is real: the uint64 emulation at m = 33 gives a BADSPEC for z = P where exact arithmetic is proportional; the m = 31, 32 census rows are reproduced exactly); item 6 **PASS** (O3 stays OPEN, no leaf upgraded, no earlier merged theorem contradicted: the count-one correction refines the audited O3-rotcls reasoning while its conclusion stands, and the m = 31 witness is still inadmissible); item 7 **PASS with caveats** (the packet verifier reruns 57587 checks, OK; 12 of 14 mutations caught; not caught: the lag-range check is insensitive to s >= L-1, and shrinking the Block G width list has no effect since Python integers are exact anyway); O3 stays **OPEN**>>

**Progress, the `q | m` subcase of `q`-orbit necessity (2026-12-17,
O3-rotcls1 packet).** The note [x10-o3-rotcls1-506.md](x10-o3-rotcls1-506.md)
§0 (branch `research/506-s50-o3rotcls1-20261217`; exact verifier
[verify_506_x10_o3_rotcls1.py](verify_506_x10_o3_rotcls1.py), 254008 checks,
unaudited) proves the general lag-`d` defect identity
`D_d = -sum e_t^2 + sum_{t<G-d} e_t e_{t+d} + sum_{j<d} Delta_j e_j
+ sum_{t=G-d}^{G-1} e_t (p_{t-r} - p_t)` and, when `q | m`, the sign
`D_d <= 0` with equality iff `z = P`; hence `ROT-CLS-(1)` holds for every
`q | m` instance (Theorem ROT-CLS-ZERO). For `q ∤ m` it stays **OPEN**:
the boundary terms are unsigned (`D_d = 0` outside the `q`-orbit at
`m = 37`, `L = 31`, `d = 6`, `u = 010010`, `k = 2`), and the exact scan over
every `G >= L` instance with `m <= 72` (16458 instances, 218734 lag-valid
rotations, exact Python integers) finds no counterexample and confirms both
`q`-orbit forms. `(S-spectrum)`/`(BAD-FIBRE)` stay **OPEN**: the junction
census is set up and two exact obstructions are exhibited (a junction-word
collision `J_1 = J_14` at `q = 5`, `u = 00101`, `r = 3`; a junction word
that is a `p`-window at `q = 3`, `u = 001`, `r = 1`), and no lag-valid
bad-spectrum word is found for `m <= 36` on capped anagram spaces. `K = 1`
of HIGH-ID is not started. **O3 stays OPEN; no leaf upgraded; milestone 2
not complete.**

**Audit (2026-12-17, O3-rotcls1 packet).** The note above is independently
audited in [x10-o3-rotcls1-506-review.md](x10-o3-rotcls1-506-review.md) §0
with the independent exact verifier
[verify_506_x10_o3_rotcls1_audit.py](verify_506_x10_o3_rotcls1_audit.py)
(`676542` checks, about `112` s, written from scratch, no code shared with
the packet verifier). All six items pass with repairs R-RC1-1 to R-RC1-6
(applied to the note with a dated repair note): the notation `w = u^q u[:r]`
is corrected to `u^{floor(m/d)} u[:r]`; the rotation scan's "every instance"
is narrowed because it enumerates one representative `u` per rotation class
and that reduction is not an invariant (at `m = 25`, `L = 21`, `d = 3`,
`u = 001` has lag-valid `{0,3,19}` while `u = 100` has `{0}`) - the audit's
all-`u` scan (`97200` instances, `401416` lag-valid rotations, `m <= 72`)
finds no counterexample and no bad spectrum; `J_4 = 00` is corrected to
`J_4 = 00100`; "exhaustive" for the `m <= 36` bad-spectrum search is
narrowed to the capped anagram spaces; the timings are narrowed to the
measured `10.2` s / `66.6` s; and the `K_o` description is corrected for
`o > d`. The packet verifier's `254011`/`720051` checks are reproduced (the
count `254008` in the entry above is stale), with 9 of 12 meaningful
mutations caught. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repair** R-RC1-1 (Lemma D-D re-derived by hand: `b = Delta ++ e`, the index ranges `[0,d)`, `[d,m-d)`, `[m-d,m)` need `G >= d`, which the regime `G >= L > d` gives; the boundary term is `e_t (p_{t-r} - p_t)` on `t in [G-d,G)`; the `Delta^2 + 2 Delta p` telescoping and `2 sum e_t P_t = -sum e_t^2` from the anagram property are exact; independently checked for every `(m,L,d,u,k)` with `m <= 20`, every `u`, every `k` including `0`); item 2 **PASS** (Theorem ROT-CLS-ZERO re-derived: `q | m` gives `q | r` and `Delta = 0`; `2xy <= x^2 + y^2` gives `D_d <= 0`; equality forces `e_t = e_{t+d}`, `e = 0` on `[0,d)` and `[G-d,G)`, and propagation gives `e = 0`, i.e. `z = P`; conversely `z = P` makes `k` a period of the circular `P`, whose minimal period is `q`, so `q | k`; the `q = 1` vacuity and `q = 2` completeness remarks are correct; independently checked for every `q | m` instance with `m <= 26` and every `u`); item 3 **PASS with repair** R-RC1-2 (correctly OPEN; the three examples reproduced exactly: `D_6 = 0` and `D_2 = 1` at `m = 37, L = 31, d = 6, u = 010010, k = 2`, `D_20 = 0` at `m = 25`, `D_3 = 1` at `m = 20`; the scan reproduces `16458` instances and `218734` lag-valid rotations at `m <= 72`, `1024`/`18689` at `m <= 40`, `4328`/`75556` at `m <= 56`, with both `q`-orbit forms and proportional spectra; but it enumerates one representative `u` per rotation class and that reduction is not proved - it is false as an invariance statement at `m = 25`, `L = 21`, `d = 3` (`u = 001` has `{0,3,19}`, `u = 100` has `{0}`) - so the wording is narrowed; the audit's all-`u` scan (`97200` instances, `401416` lag-valid rotations, every `u`, `m <= 72`) finds no counterexample and no bad spectrum, with `3196` differing rotation classes); item 4 **PASS with repairs** R-RC1-3, R-RC1-4, R-RC1-6 (the census setup is exact: the `T` window multiset is `2` copies of the `w`-interior plus `2 {J_o}`, and the `S` multiset splits into good `p`-windows, `{K_o}`, `{K'_o}` and `z`-interior; `K_o` is the window at `m+d-o` only for `o <= d`, for `o > d` the same word crosses `m`; the `w`-`v` junction windows are `p`-windows; `J_1 = J_14` at `q = 5`, `u = 00101`, `r = 3` with offsets differing by `3 mod 5`; `J_4 = 00100` (not `00`) is a `p`-window at `q = 3`, `u = 001`, `r = 1`; `00011011` and `00100111` have equal letter counts and equal `n_11` at every lag but different `3`-mer multisets; the capped search to `m = 36` is `120` tested anagrams, all lag-valid and all spectrum-proportional, and "exhaustive" is narrowed to the cap `20000`); item 5 **PASS** (`O3` stays OPEN, no leaf upgraded, no earlier merged theorem contradicted: ROT-CLS-ZERO generalises the `r = 0` rigidity of ZERO-LAG without contradicting it, and the `m = 31` non-rotation lies outside its `q | m` hypothesis; the failed approaches and the recommended next step are correctly stated, `sum_t Delta_t = 0` verified, and the weighted-lag combination is explicitly a promising shape, not a result); item 6 **PASS with repair** R-RC1-5 and caveats (the packet verifier reruns `254011` checks in `10.2` s and `720051` checks with `--max-m 72 --spectrum-m 72` in `66.6` s; per-block counts `5404/58305/190163/2/6/10/121` reproduced; 9 of 12 meaningful mutations caught, not caught: a reduced `k` range in Block A, since the check count is printed but not asserted, and the `e_zero = (k % q == 0)` mutation, which is equivalent on the range because `z = P` iff `q | k` there); O3 stays **OPEN**>>
**Progress, the `q ∤ m` case of `q`-orbit necessity (2026-12-17,
O3-rotcls2 packet).** The note [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md)
§0 (branch `research/506-s50-o3rotcls2-20261217`; exact verifier
[verify_506_x10_o3_rotcls2.py](verify_506_x10_o3_rotcls2.py), 59590 checks,
unaudited) continues the `q ∤ m` case of `ROT-CLS-(1)` after the audited
`q | m` theorem. New exact structure: the `q`-shift identity E-ID
(`D_{s+q} - D_s` = band difference + `Delta` boundary, computed for every
`u`, `m <= 16`), its corollary E-SYSTEM (proved: lag-valid implies
`E_s = 0` for `1 <= s <= L-q-1`), and Q-BLOCK (the sum of `q` consecutive
`D`'s has no `p`-only part). The weighted-combination route is blocked
exactly: no nonzero `q`-periodic weight removes the surviving `p·e` boundary
term (exact rational elimination), and no negative semidefinite lag
combination was found by a cone search (not a proof of impossibility). Two
single-lag observations: `s = G-d` separates every non-orbit `k` in range
(`m <= 26`) and `-D_{G-d}` is a connected nonnegative Laplacian for
non-orbit `k` (`m <= 17`) -- the shape of a proof for `h < 2d`, not proved.
`ROT-CLS-(1)` for `q ∤ m` stays **OPEN**; the all-`u` exact scan to `m = 72`
(97200 instances, 401416 lag-valid rotations) finds no counterexample.
`(S-spectrum)`/`(BAD-FIBRE)` and `K = 1` of HIGH-ID are not started.
**Audit (2026-12-17, O3-rotcls2 packet).** The note above is independently
audited in [x10-o3-rotcls2-506-review.md](x10-o3-rotcls2-506-review.md) §0
with the independent exact verifier
[verify_506_x10_o3_rotcls2_audit.py](verify_506_x10_o3_rotcls2_audit.py)
(`60057` checks, about `4` s at the default bounds, `413709` with
`--all-u-m 72 --e-m 30`, written from scratch, no code shared with the packet
verifier). All eight items pass with repairs R-O3RC2-1 to R-O3RC2-5
(applied to the note with a dated repair note): E-SYSTEM is proved from
lag-validity alone, not from E-ID; the no-kernel elimination is narrowed to
`a0 = 1` (the kernel is one-dimensional at `a0 = 7`); the uniform `p·e`
coefficient is corrected; the weight formula's range is narrowed to
`G >= 10`, `G ≡ 1 mod 3`; and Block H's count is corrected. The packet
verifier's `59590`/`413242` checks are reproduced, with `9` of `12`
mutations caught. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (E-ID reproduced exactly with independent code: `6258` checks, every `u`, every `k`, every `0 <= s <= G-q`, `m <= 16`; no hand proof: the identity is not a polynomial identity in the gap difference `e` - it fails for a non-binary `e in {-1,0,1}^G` with `sum e_t = 0` at `m = 13, L = 11, d = 2, u = 10` - so a proof must use that `z` is a binary anagram of `P`, and none is attempted); item 2 **PASS with repair** R-O3RC2-1 (the proof is correct but uses only lag-validity: `D_s = D_{s+q} = 0` for `1 <= s <= L-q-1`; E-ID is not used, so the corollary is unconditional, not conditional on the computed E-ID); item 3 **PASS with repairs** R-O3RC2-2, R-O3RC2-3 (Q-BLOCK reproduced by exact finite differences for every `u`, every `a0 in [1, L-q]`, `m <= 16`; the `e·e` part is exactly the band and there is no `e_t^2`; the no-kernel elimination has rank `q` at `a0 = 1` but the kernel is one-dimensional at `a0 = 7` of the same instance, so the claim is narrowed to `a0 = 1`; the uniform `p·e` coefficient is `2` at every `(t,c)`, i.e. `2 (sum_c p_c) sum_t e_t`, not `2|u|_1 sum_t e_t`); item 4 **PASS with caveat** (correctly a documented search and explicitly not an impossibility proof; not reproducible from the packet - no code is committed and the constraint set on `e` is not specified; it is not used as evidence); item 5 **PASS** (reproduced with independent code: `s = G-d` is nonzero off the orbit for every `u`, `m <= 26`; `-D_{G-d}` is a Laplacian with nonnegative integer doubled weights, connected off the orbit, `m <= 17`; `s = L-1` separates for `h >= 2d`, `m <= 32`; the pinned `(8,10,6)` and the formula `((G-4)/3, (G-1)/3, (G-7)/3)` at `G = 16, 19, 22` (R-O3RC2-4); the `s = L-1` failure at `m = 28, L = 24, d = 4, u = 1000, k = 18`); item 6 **PASS** (the all-`u` scan reproduces exactly `97200` instances and `401416` lag-valid rotations at `m <= 72`, `5592`/`49774` at `m <= 48`, and the E-system exclusion `2472` at `m <= 30`, with no counterexample; the instance count also equals `sum_m sum_L sum_d 2^d` computed directly); item 7 **PASS** (`ROT-CLS-(1)` for `q ∤ m` stays OPEN, `(S-spectrum)`/`(BAD-FIBRE)` and `K = 1` are not started, `O3` stays OPEN, no leaf upgraded, no repaired claim of the earlier audits is reintroduced, and `ROT-CLS-ZERO`/`ZERO-LAG` are not contradicted); item 8 **PASS with caveats** (packet verifier rerun: `59590` checks `OK`, `413242` checks with `--all-u-m 72 --e-m 30`, `OK`; per-block counts `102/6258/1375/49774/1605/462/10/4`; `9` of `12` mutations caught, not caught: a reduced `k` range in Block A, a reduced `s` range in Block B and a reduced `a0` range in Block C, all because the per-block counts are printed but never asserted, and Block H contains one `ck(True)`); `O3` stays **OPEN**>>

**Progress, the single-lag Laplacian at `s = G-d` is refuted beyond `m = 24`
(2026-12-17, O3-rotcls3 packet).** The note
[x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) §0 (branch
`research/506-s50-o3rotcls3-20261217`; exact verifier
[verify_506_x10_o3_rotcls3.py](verify_506_x10_o3_rotcls3.py), 45865 checks,
unaudited) tests the proposed proof shape for `h < 2d`: `-D_{G-d}` is a
Laplacian `sum w_ij (p_i - p_j)^2` with rational weights, but the weights are
**not nonnegative in general**. First counterexample: `m = 25`, `L = 21`,
`d = 4`, `u = 1000`, `k = 2` has `w_12 = -1/2` (the previous packet's own
`laplacian_data` returns `None` there); `{w > 0}` is first disconnected at
`m = 28`, `L = 24`, `d = 4`, `u = 1000`, `k = 2` (`w_02 = w_13 = 10`, two
components). Both statements do hold exhaustively for every `u` and every
`k` with `m <= 24` (1983 forms). The form is still negative semidefinite with
kernel contained in the words of period `< q`: for every `u` and every
non-orbit `k` with `m <= 40` (default) / `m <= 64` (extended),
`D_{G-d}(p) <= 0` for every `p`, and `D_{G-d}(u^infty) < 0` (single-lag
separation, extending the imported `m <= 26`). The `G`-slope of `w` is
computed to be the cycle Laplacian of `<k>` (`q <= 7`). `ROT-CLS-(1)` for
`q ∤ m` stays **OPEN**; `(S-spectrum)`/`(BAD-FIBRE)` and `K = 1` are not
started. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-17, O3-rotcls3 packet).** The note above is independently
audited in [x10-o3-rotcls3-506-review.md](x10-o3-rotcls3-506-review.md) §0
with the independent exact verifier
[verify_506_x10_o3_rotcls3_audit.py](verify_506_x10_o3_rotcls3_audit.py)
(`1255479` checks in about `2m23s` at the default bounds, `2550772` with
`--extended`, written from scratch, no code shared with the packet verifier).
Both counterexamples are reproduced with exact rationals and are first
occurrences over the full scan `m <= 40` (they are not monotone thresholds),
the `m <= 24` surviving range reproduces `1983` forms, the zone identity is
checked exactly for every `u`, `k`, `p` with `m <= 40`, and the
negative-semidefiniteness/kernel scans reproduce at `m <= 40` and `m <= 64`
(finite evidence only). The packet verifier reruns `45865` checks default
and `1341158` with `--extended`, `OK`; `8` of `11` mutations are caught. Six
repairs R-O3RC3-1..6 are applied to the note: connectivity only for
non-orbit `k` (orbit `k` fails at `m = 13`), the thresholds narrowed to
first occurrences, the last step of the zone proof corrected (`Delta_j`,
zero only in sum), a false sentence about the verifier's blocks removed, the
spurious factor `1/2` in the edge-sum identity removed, and the Block F
kernel lag corrected to `G-d`. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3RC3-1, R-O3RC3-2 (the `m = 25` weights `w_01 = 0`, `w_02 = 17/2`, `w_03 = 1/2`, `w_12 = -1/2`, `w_13 = 15/2`, `w_23 = 0` and the `m = 28` weights `w_02 = w_13 = 10` are reproduced with exact rationals; they are first occurrences over the full scan `m <= 40`, every `u`, every `k`; but the thresholds are not monotone: no negative weight at `m = 28` and no disconnected non-orbit positive graph at `m = 29`, and for an orbit `k` the positive graph is already disconnected at `m = 13`, `L = 11`, `d = 2`, `u = 1`, `k = 1`); item 2 **PASS** (the `m <= 24` scan reproduces `1983` forms: nonnegative for every `k`, connected for every non-orbit `k`); item 3 **PASS with repair** R-O3RC3-3 (the zone identity is exact for every `u`, `k`, `p`, `m <= 40`; the proof's termwise step `Delta_j (p_{j+r}+p_j) = p_{j+r}^2 - p_j^2 = 0` is false for binary `p`, the true term is `Delta_j`, and only the sum vanishes); item 4 **PASS** (negative semidefiniteness and kernel containment reproduced for `m <= 40` and `m <= 64`; finite evidence only); item 5 **PASS with repairs** R-O3RC3-5, R-O3RC3-6 (the `G`-slope of `w` is the cycle Laplacian of `<k>`, with `sum_{i<j} a_ij (p_i-p_j)^2 = sum_c (p_c-p_{c+k})^2`, no factor `1/2`; the uniform part of the residue counting is exact but the slip correction is not transcribed, so the closed form is COMPUTED only); item 6 **PASS** (`ROT-CLS-(1)` for `q ∤ m` stays OPEN, goals 2-4 not started, `O3` stays OPEN, no leaf upgraded, `E-ID` is not used as proved, `ROT-CLS-ZERO` is not contradicted); item 7 **PASS with repairs** (packet verifier rerun: `45865` checks default, `1341158` with `--extended`, `OK`; `8` of `11` mutations caught, not caught: the Block F kernel lag `21-4-4 = 13` instead of the stated `G-d = 17` (repaired to `G-d`), a reduced `k` range in Block A, and reduced bounds in `main`, since per-block counts are printed but never asserted); `O3` stays **OPEN**>>

**Progress, not a closure (2026-12-17, O3-rotcls4 packet).** The note
[x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) §2, §3 and §4 (branch
`research/506-s50-o3rotcls4-20261217`; exact verifier
[verify_506_x10_o3_rotcls4.py](verify_506_x10_o3_rotcls4.py), `129531`
checks, `OK`, about `17` s default; `--extended` about `51` s) continues the
`q ∤ m` case of `ROT-CLS-(1)` at the lag `s = G-d`. The exact leading
coefficient is `(s-rho)/q = T-D0`, not `T` (correcting the packet's
`D = -T A_k - C`), and the correction is independent of `T` (of `D0` for
`k < d`) (COMPUTED exact); the `G`-difference identity
`D(G+q)-D(G) = -cut_A` reduces the binary statement to the base family
`G = 5d+rho` (COMPUTED exact). The semidefinite reading of the corrected
Laplacian conjecture is **REFUTED** exactly: at `m = 25`, `L = 21`, `d = 4`,
`k = 2` the form has `v^T M v = 1008 > 0` for `v = (119,-9,126,0)`, although
the binary maximum is `0`, at the words of period `< 4`. The `rho = 0` case
is **PROVED** (`D = -(T-D0) A_k`, kernel exactly the shift-invariant words;
this is the `q | m` case). The two natural exact kernel descriptions fail
(`p = 100100` at `q = 6`, `k = 2` has period `3 < 6` and `D = -16`;
`p = 0101` at `q = 4`, `k = 19` is a zero although `gcd(4,19) = 1`), so only
the containment `D(p) = 0 => minperiod(p) < q` is supported (COMPUTED). An
all-`p` scan to `q = 13` at `T = 5` (beyond `m = 64`) finds no positive value
and no zero at `minperiod(p) = q`. No counterexample to `ROT-CLS-(1)` is
known and no proof is obtained. `ROT-CLS-(1)` for `q ∤ m` stays **OPEN**;
**O3 stays OPEN; no leaf upgraded.**

**Audit (2026-12-17, O3-rotcls4 packet).** The note above is independently
audited in [x10-o3-rotcls4-506-review.md](x10-o3-rotcls4-506-review.md) §0 with
the independent exact verifier
[verify_506_x10_o3_rotcls4_audit.py](verify_506_x10_o3_rotcls4_audit.py)
(`611795` checks, about `13` s at the default bounds, `612659` with
`--extended`, written from scratch, no code shared with the packet verifier).
Theorem SLIP-ZERO is re-derived line by line and reproduced for `q in [2,8]`;
the `T`-independence of `C` and the `G`-difference identity reproduce, with
the `D0`-independence holding for `k < q` only; the `1008` certificate and
both kernel counterexamples are recomputed exactly; the all-`p` scan to
`q = 13` reproduces. Seven wording repairs R-O3R4-1..7 are applied (the
`k < d` summary narrowed to `k < q`, the unsupported `T`-propagation and the
reduction scope narrowed, the `q = 2` scan moved to the audit verifier, the
`100100` word/mask clarified, a dated repair note added to
[x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md), the timings updated). No
theorem or finite count changes. **O3 stays OPEN; nothing is upgraded.**

**Progress, not a closure (2026-12-17, O3-rotcls5 packet).** The note
[x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md) §2 (branch
`research/506-s50-o3rotcls5-20261217`; exact verifier
[verify_506_x10_o3_rotcls5.py](verify_506_x10_o3_rotcls5.py), `2500096` checks,
`OK`, about `72` s default, `14641846` with `--extended`, not yet audited)
transcribes the slip correction of the `G`-difference identity exactly and
**proves** it for `k <= G-d`: for every binary `q`-periodic `p`,
`D(G+q) - D(G) = -cut_A` (Theorem G-DIFF-POS; the two surviving `R4` sums
cancel term by term after reindexing). The range is exact: for `k > G-d` the
identity is **FALSE**, minimal exact counterexample `m = 19`, `L = 16`,
`d = 3`, `u = 010`, `k = 14`, `p = 010` with `D = -8, -9` and `cut_A = 2`
(the rotcls4 COMPUTED range `k in [1,3q)` lies inside the proved range).
Consequently the correction form `C = D + (T-D0)cut_A` is `T`-independent for
`k <= G-d` (PROVED) and not beyond (`q = 2`, `D0 = 2`, `k = 19`: `-16` vs
`-18`). The reduction `D_G = D_{G0} - (T-5D0)cut_A` is proved for
`k <= 4d+rho`; with the base scans at `T = 5 D0` (every `p`, every `k`,
`q <= 10` / `q <= 12` extended, `D0 <= 2`; `D <= 0` and off-orbit zeros only at
`minperiod < q`) this yields `D_G <= 0` for all `T` at `k <= 4d+rho` and
kernel containment for all `T > 5 D0` off the orbit without further scans.
The base case itself is not proved, so `ROT-CLS-(1)` for `q ∤ m` stays
**OPEN**; **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-17, O3-rotcls5 packet).** The note above is independently
audited in [x10-o3-rotcls5-506-review.md](x10-o3-rotcls5-506-review.md) §0 with
the independent exact verifier
[verify_506_x10_o3_rotcls5_audit.py](verify_506_x10_o3_rotcls5_audit.py)
(`3001480` checks in about `37` s at the default bounds, `15139391` with
`--extended`, written from scratch, no code shared with the packet verifier).
Lemma REM-FORM is re-derived zone by zone; its displayed `X_t` slip index is
corrected (`Delta_{t+k-d}`, not `Delta_{t+k-rho}`; R-O3R5-1), with no effect on
Theorem G-DIFF-POS, whose proof is re-derived line by line and reproduced for
`q <= 6`, `D0 <= 3`, every `k <= G-d` and every `p`. The pinned
counterexample reproduces definitionally (`D = -8, -9`, `cut_A = 2`), with
`D(22) = -9` for the second value (R-O3R5-2); the complete `m < 19` scan (not
in Block C) is supplied and finds none (R-O3R5-3); `q = 2` counterexamples
exist from `m = 25` (R-O3R5-4). `C-IND` is reproduced as a form identity, with
the failure values in the note's own sign convention (R-O3R5-5), and `RED`
plus the kernel step are reproduced with the base range restated
(R-O3R5-6). The base scans are COMPUTED only and reproduce in full for
`q <= 12`. The packet verifier reruns `2500096` / `14641846` checks, `OK`;
`8` of `13` mutations are caught. Six repairs R-O3R5-1..6 are applied to the
note. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3R5-1 (the transcription is re-derived zone by zone; the displayed `X_t` slip index `Delta_{t+k-rho}` is wrong, the correct one is `Delta_{t+k-d} = Delta_{t+k}`; the note-literal formula fails on `3656` of `33640` checked instances, the corrected one holds on all; Theorem G-DIFF-POS is unaffected since `I` is empty for `k <= G-d`); item 2 **PASS** (G-DIFF-POS re-derived line by line, no step uses a computed range; independently reproduced for `q <= 6`, `D0 <= 3`, `T in [5D0,5D0+3]`, every `k <= G-d`, every `p`: `394560` mask checks); item 3 **PASS with repairs** R-O3R5-2, R-O3R5-3, R-O3R5-4 (the pinned `m = 19` instance reproduces definitionally, `D = -8, -9`, `cut_A = 2`; the note's `D(25) = -9` is `D(22) = -9` (`D(25) = -11`); the minimality scan is not in Block C, the audit verifier scans every `m < 19` legal instance (`q = 2`, `d = 2`, `m = 13..18`, every `rho`, `T`, `k`, `p`; `75` forms) and finds no counterexample, so the claim stands; Block C never scans `q = 2`, and the audit finds `q = 2` counterexamples from `m = 25`: `q = 2`, `D0 = 2`, `rho = 1`, `T = 10`, `k = 19`, `p = 10` has `D(G+q)-D(G) = 0 != -2 = -cut_A`); item 4 **PASS with repair** R-O3R5-5 (C-IND follows from item 2 and holds as a form identity for every `p`, `q <= 6`; the reported `-16`/`-18` are the rotcls4 weight correction `w - (T-D0)A_k`, the note's own `C = D + (T-D0)cut_A` is `+16`/`+18`); item 5 **PASS with repair** R-O3R5-6 (RED telescopes correctly for `k <= 4d+rho`, the kernel step `cut_A = 0 => minperiod | gcd(q,k)` is right; Sec. 4.3's bullets do not restate the base scan's `q <= 10/12`, `D0 <= 2` range); item 6 **PASS** (the base scans are labelled COMPUTED exact, not proved, and reproduce in full for `q <= 12` with independent code: no positive value, no off-orbit zero at `minperiod = q`); item 7 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, no earlier claim reintroduced, no merged theorem contradicted); item 8 **PASS with caveats** (packet verifier rerun: `2500096` checks default, `14641846` with `--extended`, `OK`; `8` of `13` mutations caught, the `5` misses are reduced scan ranges (counts printed but not asserted) and the tautological `minperiod <= q`); O3 stays **OPEN**>>

AUDIT-STATUS: <<item 1 **PASS** (Theorem SLIP-ZERO re-derived line by line: with `rho = 0`, `Delta = 0` and `e = f_k`; the five zone sums are `R1 = 0`, `R2 = 2(d/q)(S_k-|p|)`, `R3 = (d/q)(2|p|-2S_k)`, `R4 = 2((G-3d)/q)(S_k-|p|)`, `R5 = 4(d/q)(S_k-|p|)` (over `2d` terms), whose sum is `2(G-d)/q (S_k-|p|) = -((G-d)/q) cut_A`; independently checked for `q in [2,8]`, `D0 in {1,2}`, `T in {5D0+1,5D0+2}`, every `k in [0,G)` and every `p`: `D = -(T-D0) cut_A`, `D <= 0`, `D = 0` iff `p` invariant under `k` iff `minperiod(p) | gcd(q,k)`; `1260` forms); item 2 **PASS with repairs** R-O3R4-1..3 (the coefficient `(s-rho)/q = T-D0` and the `T`-slope `A_k` of `w` are reproduced, `C = w-(T-D0)A_k` is independent of `T` for every scanned `(q,rho,D0,k)` with `q in [2,7]`; the `D0`-independence holds for `k < q` and fails at `k >= q`, e.g. `q = 3`, `rho = 1`, `k = 5` has `C(D0=1) != C(D0=2)`, so the summary "`k < d`" is narrowed to "`k < q`"; Block C scans `3 <= q <= 6`, not every `q <= 6`, so `q = 2` is moved to the audit verifier, where it holds; "propagates to every `T >= 5D0`" is not supported by the scanned `T in {5D0,...,5D0+3}`); item 3 **PASS with repair** R-O3R4-4 (the identity `D(G+q)-D(G) = -cut_A` is reproduced for `q in [2,7]`, `D0 in {1,2}`, every `rho`, `T in {5D0,5D0+1}` (`rho > 0` at `T = 5D0`), every `k in [1,3q)` and every `p`, and it is labelled COMPUTED exact; the telescoping to `G = 5d+rho` is rechecked at `T0+1..T0+3` for samples, but the consequences "for every `T >= 5D0`" and for every `k` are narrowed to the scanned range); item 4 **PASS** (the weights `w = {01:0, 02:17/2, 03:1/2, 12:-1/2, 13:15/2, 23:0}`, `v^T M v = 1008` for `v = (119,-9,126,0)`, and `max_{binary p} D = 0` at `{0,5,10,15}` are recomputed exactly; the certificate refutes only the negative-semidefinite reading, the binary statement survives); item 5 **PASS with repair** R-O3R4-5 (the two kernel counterexamples reproduce: `q = 6`, `m = 37`, `k = 2` has kernel `{0,21,42,63}` and `D(mask 36) = -16` at period `3`; `q = 4`, `m = 25`, `k = 19` has kernel `{0,5,10,15}` with `gcd(4,19) = 1`; the note's "`p = 100100`" is mask `36` = the word `001001` in position order, the literal word `100100` (mask `9`) has `D = -17`, also period `3`; the all-`p` scan at `q = 11,12,13`, `T = 5` is reproduced independently: `730` forms, no positive value, no zero at minimal period `q`); item 6 **PASS with repair** R-O3R4-6 (`ROT-CLS-(1)` for `q ∤ m` stays OPEN, O3 stays OPEN, no leaf upgraded, no earlier audited claim is reintroduced, `ROT-CLS-ZERO` is not contradicted; the missing dated repair note for the corrected `D = -T A_k - C` and the "negative semidefinite" summary is added to [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md)); item 7 **PASS with caveats** (packet verifier rerun: `129531` checks default, `130683` with `--extended`, `OK`; `11` of `14` mutations caught, the `3` uncaught ones are semantically equivalent on the checked data: dropping the kernel equality (`val <= 0` still holds), `minperiod <= q` (always true) and strictness `val < 0 -> <= 0` (no zero with minimal period `q` exists)); `O3` stays **OPEN**>>

**Progress, not a closure (2026-12-17, O3-base6 packet).** The note
[x10-o3-base6-506.md](x10-o3-base6-506.md) (branch
`research/506-s50-o3base6-20261217`; exact verifier
[verify_506_x10_o3_base6.py](verify_506_x10_o3_base6.py), `60404` checks,
`OK`, about `13` s default, `119953` with `--extended`, not yet audited)
attacks the base statement at `G0 = 5d + rho`. It stays **OPEN**: the full
scan over every `p`, every `rho` and every `k in [1,G0)` finds no positive
value and no zero at `minperiod = q` for non-orbit `k` for `q <= 12`,
`D0 <= 3` (`q <= 10`, `D0 <= 2` default), extending the audited
`q <= 12`, `D0 <= 2` range to `D0 = 3` (COMPUTED exact, not a proof). Three
natural reductions are **REFUTED** exactly: the base weights are not
`4D0` times the `k`-cycle plus the `D0 = 1` weights (`q = 3`, `rho = 1`,
`k = 5`: increment `(3,4,4)` not `(4,4,4)`), the base form is not monotone
in `D0` (`q = 4`, `rho = 1`, `k = 6`: increment `+2` at `p = 0101`), and
`D(5d+rho)` is not bounded by the proved `rho = 0` value (`q = 3`,
`D0 = 1`, `rho = 1`, `k = 4`: difference `+2` at `p = 100`). What **is
proved** is the goal-2 step identity for the failed range `k > G-d`: along
`k = G-K` with `K = G-k in (0,d)` fixed, the slip function is literally
unchanged by `G -> G+q`, and
`D(G+q,k+q) - D(G,k) = -2 #{a : p_a = 1, p_{a-K} = 0} <= 0`, with equality
iff `minperiod(p) | gcd(q,K)`. Hence `D` is nonincreasing along the family
and `C = D + (T-D0) cut_A` satisfies
`C(G+q,k+q) - C(G,k) = cut_A - 2 #{a : p_a = 1, p_{a-K} = 0}`, so `C` minus
`T` times this step value is `T`-independent. The remaining input for
`ROT-CLS-(1)` at this lag is the base statement on the full range
`k < G0` (scanned, not proved). `ROT-CLS-(1)` for `q ∤ m` stays **OPEN**;
**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-17, O3-base6 packet).** The note above is independently
audited in [x10-o3-base6-506-review.md](x10-o3-base6-506-review.md) §0 with
the independent exact verifier
[verify_506_x10_o3_base6_audit.py](verify_506_x10_o3_base6_audit.py)
(`2970460` checks in about `8`-`17` s at the default bounds, `33029696` with
`--extended`, written from scratch, no code shared with the packet
verifier; the definitional `n_11` defect on bitmask circular words). Lemma
E-FIX is re-derived and checked for every `t in [0,G)`; Theorem FIX-K is
re-derived zone by zone and reproduced on every mask for `q <= 6`,
`D0 <= 2`, every `rho` and every `K in (0,d)`; FIX-MONO and C-K-STEP are
checked on every mask. The base scans reproduce exactly (`5982`/`13990`
forms/zeros default, `20097`/`59424` extended) and stay COMPUTED, not
proved; the three reductions stay refuted. Five repairs R-O3B6-1..5 are
applied to the note: the `m = 25` weight sentence, the rotcls5-remainder
parenthetical (it is the family step `k -> k+q`), the range bookkeeping of
the closure claim (RED covers `k <= 4d+rho`, FIX-K covers `k > G-d`, the
range in between is covered by neither for `T > 5D0`), the `G-2d = 3d+rho`
equality, and the displayed C1 formula (the checked statement is the
increment). The packet verifier reruns `60404` / `119953` checks, `OK`;
`7` of `7` built-in mutations are caught, while reduced scan ranges and the
sampled e-invariance loop are not. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (Lemma E-FIX re-derived: at `(G+q,k+q)` the indicator is `[t >= K]`, `f_{k+q} = f_k` and `Delta` is `q`-periodic; the closed form is checked against the direct `z_t - P_t` for every `t in [0,G)`, not only at `t < q`); item 2 **PASS with repair** R-O3B6-4 (Theorem FIX-K re-derived zone by zone: `R2` unchanged, `R1`/`R3`/`R5` shift by a full period with every argument above `K`, `R4` gains one full period, and the added period gives `-2#{a : p_a = 1, p_{a-K} = 0}`; the equality case is re-derived in both directions; the proof's `G-2d = 3d+rho` is an equality only at `G0`, the general bound is `G-2d >= 3d+rho > K`; the identity is reproduced on every mask for `q <= 6`, `D0 <= 2`, every `rho`, every `K in (0,d)`, `690` forms); item 3 **PASS** (FIX-MONO and C-K-STEP follow from FIX-K and the audited `C = D + (T-D0) cut_A`; the equality case `minperiod(p) | gcd(q,K)` and the `T`-independence of `C - T(cut_A - 2N)` are checked on every mask); item 4 **PASS as labelled** (the base statement is only COMPUTED, not proved; the scan reproduces exactly `5982`/`13990` and `20097`/`59424` forms/zeros with the definitional defect; the three reduction attempts are refuted, not proved; `rho = 0` is the `q | m` case covered by `ROT-CLS-ZERO`); item 5 **PASS with repairs** R-O3B6-1, R-O3B6-5 (C2 and C3 reproduce exactly, `+2` at mask `5` and mask `1` with `D(5d) = -8`, `D(5d+rho) = -6`; C1's increment is `(3,4,4)` against `(4,4,4)` and the orbit witness `2,0` reproduces, but the note's `m = 25` sentence attributes `-1/2` to `{1,3}` as well as `{1,2}` (exact: `-1/2` on `{1,2}`, `15/2` on `{1,3}`, the balancing pair is `+1/2` on `{0,3}`), and the displayed `w(D0) = 4D0 1 + w(1)` is inconsistent at `D0 = 1` (the checked statement is the increment)); item 6 **PASS with repair** R-O3B6-3 (given the base on `k < G0`, RED covers `k <= 4d+rho` and FIX-K covers `k > G-d`, but the intermediate range is not covered for `T > 5D0`; the claim that the base alone remains is narrowed); item 7 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, the repaired statements of R-O3RC2-1..5, R-O3RC3-1..6, R-O3R4-1..7, R-O3R5-1..6 are used as repaired, no merged theorem contradicted); item 8 **PASS with caveats** (packet verifier rerun: `60404` checks default, `119953` with `--extended`, `OK`; `7/7` built-in mutations caught, but extra mutations of the scan ranges, the `t` range of the e-invariance loop and the `G`-independence check are not caught, and the `minperiod` mutation is a direct helper test; `O3` stays **OPEN**>>

**Progress, extension of the monotone family (2026-12-17, O3-base7 packet).**
The note [x10-o3-base7-506.md](x10-o3-base7-506.md) (branch
`research/506-s50-o3base7-20261217`, based on the audited base6 tip; exact
verifier [verify_506_x10_o3_base7.py](verify_506_x10_o3_base7.py), `129189`
checks, `OK`, about `70` s, `7/7` mutations caught, audited below) extends
the audited FIX-K family. **Theorem FIX-K-GEN (PROVED):** for
`K = G-k in (0, G-2d]`, i.e. every `k >= 2d` (not only `k > G-d`),
`D(G+q,k+q) - D(G,k) = -2 #{a : p_a = 1, p_{a-K} = 0} <= 0`, with equality
iff `minperiod(p) | gcd(q,K)`; the proof is the audited zone comparison, all
of whose hypotheses are implied by `K <= G-2d`. Consequently the middle
range `4d+rho < k <= G-d` at `T > 5D0` descends to the endpoint window
`k* in [2d, 2d+q)`, which is exactly scanned (`360` forms, no violation):
the middle-range value bound follows from the window, but the middle-range
kernel does not follow from monotonicity (the step's equality case is false
in the band `k < 2d`; witness `q = 4`, `D0 = 1`, `rho = 2`, `T = 5`, `k = 1`,
`p = 1100`). For the base statement, four statements are exactly scanned:
D-INV `D(G+q,d+q,k) = D(G,d,k)` for `k <= d` (`380` forms), MONO-ALL (the
sign for every `k`, `1808`), CORNER-G at `d = q` (`180`), and BASE-1 at
`D0 = 1` (`4364`, `q <= 13`, every `rho`, `k`, `p`: no positive value and no
off-orbit zero at `minperiod = q`). Given D-INV, CORNER-G, BASE-1 and
MONO-ALL, every instance with `T > 5D0` and `k <= d+(T-5D0)q` is proved to
satisfy `D <= 0`, with the base kernel at non-orbit `k`; the remaining case
is the base statement at `k > d`. The base at `T = 5D0` stays **OPEN**.
`ROT-CLS-(1)` for `q ∤ m` stays **OPEN**; **O3 stays OPEN; no leaf upgraded;
milestone 2 not complete.**

**Audit (2026-12-18, O3-base7 packet).** The note above is independently
audited in [x10-o3-base7-506-review.md](x10-o3-base7-506-review.md) §0 with
the independent exact verifier
[verify_506_x10_o3_base7_audit.py](verify_506_x10_o3_base7_audit.py)
(`13128835` checks in about `71`-`79` s at the default bounds, `30725325`
with `--extended`, written from scratch, no code shared with the packet
verifier; the definitional `n_11` defect on bitmask circular words). Lemma
E-FIX is re-derived and checked for every `t in [0,G)`; Theorem FIX-K-GEN is
re-derived zone by zone (the only hypothesis the comparison needs is
`K <= G-2d`) and reproduced on every mask for `q <= 5`, `D0 <= 2`, every
`rho` and every `K in (0,G-2d]` (endpoint included); FIX-MONO-GEN and
C-K-STEP-GEN are checked on every mask. The descent arithmetic is correct
and the window scan reproduces exactly (`360` forms, no violation), but
`T*` ranges over `[3D0,T-2D0]` while only `T in {5D0,5D0+1}` is scanned, and
the window form depends on `T`. The kernel does propagate along the chain,
contrary to the note's claim; the `k < 2d` witness is exact but outside the
chain. D-INV (`380`), MONO-ALL (`1808`), CORNER-G (`180`) and BASE-1
(`4364`) reproduce exactly and stay COMPUTED. Six repairs R-O3B7-1..6 are
applied to the note. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (Lemma E-FIX in `G`-free form re-derived: at `(G+q,k+q)` the threshold is `K`, `F`/`H` are `q`-periodic, and the closed form is checked against the direct `z_t - P_t` for every `t in [0,G)`, `1752` forms); item 2 **PASS with repair** R-O3B7-1 (Theorem FIX-K-GEN re-derived zone by zone: every hypothesis used is `x >= K`, exactly `K <= G-2d`; the identity, the sign and both directions of the equality case are reproduced on every mask for `q <= 5`, `D0 <= 2`, every `rho`, `T in {5D0,5D0+1}`, every `K in (0,G-2d]` including the endpoint, `1160` forms; the Sec. 3 sentence `m > 6d` is `m >= 6d`, equality at `T = 5D0`, `rho = 0`, which is the `rho = 0` SLIP-ZERO case); item 3 **PASS** (FIX-MONO-GEN and C-K-STEP-GEN follow from FIX-K-GEN and `C = D + (T-D0) cut_A`; the exact step and the `T`-independence of `C - T(cut_A - 2N)` are checked on every mask, `620` forms); item 4 **PASS with repair** R-O3B7-3 (the descent arithmetic `T* = max(5D0, ceil((K+2d-rho)/q))`, `k* in [2d,2d+q)` is correct and the window scan is reproduced exactly: `360` forms, no violation; but `T*` ranges over `[3D0,T-2D0]` and the window form depends on `T`, so the scan at `T in {5D0,5D0+1}` does not cover every endpoint); item 5 **PASS with repair** R-O3B7-4 (the witness `q = 4`, `D0 = 1`, `rho = 2`, `T = 5`, `k = 1`, `p = 1100` is exact: `D(G) = D(G+q) = -8`, `K = 21`, `K mod q = 1`, not invariant; it does show the equality case fails in the band `k < 2d`, but the descent chain never enters that band, and within it the FIX-K-GEN equality case makes the kernel propagate, so the claimed obstruction is refuted); item 6 **PASS** (D-INV `380`, MONO-ALL `1808`, CORNER-G `180`, BASE-1 `4364` reproduced exactly with the definitional defect, each labelled COMPUTED exact, not proved); item 7 **PASS with repair** R-O3B7-5 (the reduction proposition is correct, but for `q < k0 <= d` the text's `H2 then H3 then H4` is invalid; `H4` covers every `k0 in [1,G0)` directly; the stated conclusion is unchanged); item 8 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, no repaired claim reintroduced, no merged theorem contradicted); item 9 **PASS with caveats** (packet verifier rerun: `129189` checks, `OK`, `7/7` built-in mutations; all block range reductions are caught by the asserted form counts, but the one-sided `K_invariant` equality checks and a reduced mask loop are not caught); `O3` stays **OPEN**>>

**Progress, window reduction (2026-12-18, O3-base8 packet).** The note
[x10-o3-base8-506.md](x10-o3-base8-506.md) (branch
`research/506-s50-o3base8-20261218`, based on the audited base7 tip; exact
verifier [verify_506_x10_o3_base8.py](verify_506_x10_o3_base8.py),
`494759` checks, `OK`, about `2.5` min, `11/11` mutations caught,
audited below) proves two new statements and extends the scans. **Theorem
CORNER-G (PROVED** from the audited G-DIFF-POS): at `d = q`,
`0 <= k < q`, `D(G+q,q,k)-D(G,q,k) = -cut_A <= 0`, with equality iff `p`
is `k`-invariant (one of the four facts of the base7 reduction). **Lemma
COMP-INV (PROVED):** `D(1-p) = D(p)`, so the form matrix has zero row sums
and `D(p) = -sum_{a<b} M_ab (p_a-p_b)^2` on the cube. **Theorem
WINDOW-BASE (PROVED):** the endpoint window at every `T*` is dominated by
the window at `T = 5D0+1`, which equals the base form minus `cut_A`;
hence the endpoint window for every `T*` follows from the base statement,
and then the middle range `4d+rho < k <= G-d` is closed for every
`T > 5D0` with its kernel (Corollary MID-CLOSED; unconditional at
`rho = 0` by SLIP-ZERO). The window at `5D0+1` is not proved for
`rho > 0`. Still missing: MONO-ALL in the band `k < 2d` (exact equality
case unknown), D-INV and BASE-1; even all four give the base only at
`k <= d`, so the base on `k < G0` stays **OPEN**. `E-ID` is recomputed for
`q <= 4`, `m <= 18` (`42936` forms), not proved. `ROT-CLS-(1)` for
`q ∤ m` stays **OPEN**; **O3 stays OPEN; no leaf upgraded; milestone 2
not complete.**

**Audit (2026-12-18, O3-base8 packet).** The note above is independently
audited in [x10-o3-base8-506-review.md](x10-o3-base8-506-review.md) §0 with
[verify_506_x10_o3_base8_audit.py](verify_506_x10_o3_base8_audit.py)
(written from scratch, no code shared with the packet verifier; the
definitional `n_11` defect on `q`-periodic words; `455856` exact checks,
`OK`, about `13` s, `15` MB, `8/8` mutations). All nine packet items pass
with three repairs R-O3B8-1..3, applied to the note: (iii)'s single
`G`-step at `rho = 0` is at `m = 6d`, outside G-DIFF-POS, and is
SLIP-ZERO; `T* = max(5D0,...)` is floored at `5D0`, so the attained range
is `[5D0,max(5D0,T-2D0)]`, not `[3D0,T-2D0]`; and the E-ID scan is
`7 <= m <= 18`. WINDOW-BASE (both monotonicities, the identity and the
domination on every mask over the full `T*` range), MID-CLOSED
(conditional; unconditional and reproduced exhaustively at `rho = 0`),
CORNER-G (a different-method reproduction), COMP-INV/CUT-CRIT and the
`rho = 0` SLIP-ZERO base are reproduced by the independent verifier. The
labels are correct: D-INV, band MONO-ALL and BASE-1 stay COMPUTED, and
even with all four the reduction reaches the base only for `k <= d` at
`T = 5D0`, so the base on `k < G0` remains **OPEN**. `ROT-CLS-(1)` for
`q ∤ m` and O3 stay **OPEN**.

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3B8-1, R-O3B8-2 (WINDOW-BASE re-derived: (i) is FIX-K-GEN at fixed `K` with the right direction and scope, (ii) is G-DIFF-POS summed with `k <= G-d`, (iv) uses (ii) at fixed `k*`; reproduced on every mask for `q <= 5` ((iii)), `q <= 4` ((i), (ii), (iv)): `2288`/`4576`/`31656`/`1128` checks, `10056` equal steps all with `minperiod | gcd(q,K)`, strict domination exercised; but (iii)'s single step at `rho = 0` has `m = 6d`, outside G-DIFF-POS, and is SLIP-ZERO; and `T* = max(5D0, ...)` lies in `[5D0, max(5D0,T-2D0)]`, not `[3D0,T-2D0]`); item 2 **PASS** (MID-CLOSED re-derived: the only hypothesis is the base statement at `T = 5D0` (value and kernel), the two cases `T* = 5D0` and `T* > 5D0` are correct, the kernel propagates because every inequality is an equality, and the orbit condition is preserved since `k* = k (mod q)`; at `rho = 0` the base is SLIP-ZERO, reproduced exhaustively for `q <= 5`, `D0 <= 3`, `T in [5D0,5D0+2]`, every `k`, every `p`: `24804` forms, `7578` zeros, kernel exact; the middle range at `rho = 0` reproduced for `q <= 6`, `D0 <= 2`, `T in [5D0,5D0+3]`: `7680` middle forms, `3024` off-orbit zeros all at `minperiod < q`); item 3 **PASS** (CORNER-G proof re-derived line by line; reproduced by a different method, the definitional defect: `q <= 6`, every `rho`, `k < q`, `T in {5,6,7}`, `10344` mask checks, identity exact, `2544` equalities each iff `k`-invariant); item 4 **PASS** (COMP-INV proof re-derived (`N-2|X|_1`, `|S|_1 = 2|w|_1 = |T|_1`), CUT-CRIT re-derived; reproduced for `q <= 4`, `D0 <= 2`: `4128` complement checks, `1188` row sums zero, `4128` cut identities, and `D <= 0` exactly when the cut weight is `>= 0` on every mask); item 5 **PASS** (D-INV, band MONO-ALL and BASE-1 are labelled COMPUTED only and their ranges match the packet verifier; the narrowed claim is the base7 proposition's range `k <= d` at `T = 5D0`, and RED is vacuous there while FIX-K gives no upper bound on `D(G0,k)`, so no listed result covers `d < k < G0-d`); item 6 **PASS** (the R-O3B7-6 witness reproduces exactly: `q = 4`, `D0 = 1`, `rho = 2`, `T = 5`, `k = 1`, `p = 1100`, `D = -8,-8`, `K = 21`, not `K`-invariant; the b-form attempt at E-ID records no explicit counterexample); item 7 **PASS with repair** R-O3B8-3 (E-ID reproduced over the full packet range by a different method, the definitional lag defect and direct `e`, `Delta`: `42936` forms, no failure; the form count is reproduced from the loops; labelled COMPUTED, not proved; the scan is `7 <= m <= 18`, the lower bound was unstated); item 8 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, no earlier-audited claim reintroduced, no merged theorem contradicted); item 9 **PASS with caveats** (packet verifier rerun `494759` checks, `OK`, `128` s, `15` MB; `11/11` built-in mutations caught; my extra mutations: reduced ranges in B/C/E/F/H/J and the E step `k -> k+1` are caught, while a reduced `T` range in block D and removal of the COMP-INV, C-equality, G/H-kernel or window/base-nonpositivity assertions survive, the kernel branches being exercised with `17792`/`11772` off-orbit zeros); `O3` stays **OPEN**>>

**Progress, affine window reduction (2026-12-18, O3-base9 packet).** The
note [x10-o3-base9-506.md](x10-o3-base9-506.md) (branch
`research/506-s50-o3base9-20261218`, based on the audited base8 tip; exact
verifier [verify_506_x10_o3_base9.py](verify_506_x10_o3_base9.py),
`555947` checks, `OK`, about `3.9` min, `8/8` mutations caught, audited
below) proves a new reduction of the window part of the base. **Lemma
WIN-AFF (PROVED):** at the window `k = 2d+j` the base form is exactly
affine in `D0`, `D(D0) = D0 X + Y` with
`X = -(5/2)Q(j) - (3/2)Q(j-rho) + (1/2)Q(rho)` and `Y` an explicit boundary
form. **Lemma X-NSD (PROVED):** `X` is negative semidefinite as a quadratic
form for every `q`, `rho`, `j`, with kernel the words invariant under the
shifts `rho` and `j`; the proof is the trigonometric inequality
`5|1-y|^2 + 3|1-y/x|^2 >= |1-x|^2` on the unit circle (Lemma TRIG,
equality iff `x = y = 1`). Hence (Corollaries D0-MONO, WIN-RED, WIN-KERN)
`D` is nonincreasing in `D0` at the window, **the base at the window for
every `D0 >= 1` is equivalent to the corner `D0 = 1`** (BASE-1 at the
window, scanned `q <= 14`, still **OPEN**), and the window kernel for
`D0 >= 2` follows from the `D0 = 1` value bound. The window base is now
proved for `rho = 0` (imported SLIP-ZERO), `j = 0` and `j = rho` (closed
forms `-D0 Q(rho)`, `-2D0 Q(rho)`). Also proved: the same-`T` step
`D(G,k+q) - D(G,k) = Q(j) - Q(rho-j)` for `2d <= k <= G-d-q`, from
FIX-K-GEN and G-DIFF-POS (Lemma AP). No counterexample found; the base at
`T = 5D0` on `k < G0` stays **OPEN**, D-INV, band MONO-ALL and BASE-1 stay
COMPUTED, `E-ID` is not advanced, `ROT-CLS-(1)` for `q ∤ m` stays
**OPEN**; **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-18, O3-base9 packet).** The note above is independently
audited in [x10-o3-base9-506-review.md](x10-o3-base9-506-review.md) §0 with
[verify_506_x10_o3_base9_audit.py](verify_506_x10_o3_base9_audit.py)
(written from scratch, no code shared with the packet verifier; the
definitional `n_11` defect on `q`-periodic words; `6,260,798` exact checks,
`OK`, about `38` s, `16` MB). All eight packet items pass with five repairs
R-O3B9-1..5, applied to the note: the `rho = 0` line of WIN-AFF is
SLIP-ZERO's (at `G0 = 5d`, `m = 6d` is the boundary of the zone identity);
the off-window refutations are pinned (`q = 2`, `rho = 1`, `k = 1`,
`p = 10` has slope `-8` where `X = -4`, and `q = 3`, `rho = 1`, `k = 5`,
`p = 100` has `D = -9,-16,-24`, not affine); WIN-RED's quantifier is stated
over the family and the WIN-KERN sentence `minperiod | gcd(q,rho,j) < q` is
narrowed (`rho = j = 0` is the excluded orbit point `k = 2d`); Lemma AP
states `rho in [0,q)`; and "every block
asserts its exact form count" is narrowed to the scan blocks A-F. WIN-AFF,
TRIG, X-NSD, D0-MONO, WIN-RED, WIN-KERN and Lemma AP are re-derived line by
line and reproduced on every mask; the equivalence to the corner is correct
in both directions, the kernel half being conditional on the computed
BASE-1 at the window (`D(1) <= 0`, reproduced independently at `q <= 14`:
`1014` forms, `2174` non-orbit zeros all at `minperiod < q`); the closed
forms `-D0 Q(rho)`, `-2 D0 Q(rho)` and the `rho = 0` family are exact; the
same-`T` step and both of its imports are reproduced. `BASE-1` stays
COMPUTED, not proved; `ROT-CLS-(1)` for `q ∤ m` and O3 stay **OPEN**.

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3B9-1 (WIN-AFF, TRIG, X-NSD, D0-MONO, WIN-RED, WIN-KERN and Lemma AP re-derived line by line at their exact scope and imports; the rho = 0 line of WIN-AFF is SLIP-ZERO's, since G0 = 5d has m = 6d, the boundary outside the zone identity; reproduced with a from-scratch definitional n_11 verifier on every mask: WIN-AFF/D0-MONO 609 forms, X-NSD cube and kernel 384, closed forms 189, Lemma AP with both imports 975, window D(1) <= 0 at q <= 14 (1014 forms, 35950 zeros, 2174 non-orbit zeros all at minperiod < q), window kernel 609 forms with 978 non-orbit zeros, WIN-RED 695); item 2 **PASS with repair** R-O3B9-3 (both directions of the equivalence: value is WIN-RED from the proved X-NSD, kernel for D0 >= 2 is WIN-KERN from the computed D(1) <= 0; the computed statement is exactly BASE-1 at the window, D(1)(p) <= 0 for every binary q-periodic p at q <= 14; WIN-RED's quantifier is the family one, D(D0) <= 0 for every D0, the per-D0 reverse direction not being proved; the WIN-KERN sentence minperiod | gcd(q,rho,j) < q is narrowed, the case rho = j = 0 being the excluded orbit point k = 2d); item 3 **PASS** (j = 0 gives -D0 Q(rho), j = rho gives -2 D0 Q(rho), rho = 0 is SLIP-ZERO's -4D0 Q(j), all reproduced exactly with their kernels); item 4 **PASS with repair** R-O3B9-4 (Lemma AP re-derived from FIX-K-GEN at (G,k) and G-DIFF-POS at (G,k+q), the m = 6d boundary by SLIP-ZERO, both import steps checked separately; the statement needs rho in [0,q)); item 5 **PASS** (BASE-1 at the window reproduced independently at the full q <= 14 by a different method, polarization plus Gray-code cube enumeration of the definitional defect; labelled COMPUTED, not proved); item 6 **PASS with repair** R-O3B9-2 (the q = 2, rho = 1, j = 1, p = 10 witness -4 > -8 reproduces exactly; the off-window non-affinity is pinned at q = 3, rho = 1, k = 5, p = 100 with D = -9,-16,-24, and q = 2, rho = 1, k = 1, p = 10 has slope -8 where X = -4); item 7 **PASS** (ROT-CLS-(1) for q not dividing m and O3 stay OPEN, no leaf upgraded, no earlier-audited claim reintroduced, no merged theorem contradicted); item 8 **PASS with repair** R-O3B9-5 (packet verifier rerun 555947 checks, OK, 131 s, 13 MB, 8/8 built-in mutations; ranges match the note; extra mutations: the step sign flip and the defect/Q/X mutations are caught, while dropping the affine, X-kernel, closed-form mask-level or E-bound assertions survives, a reduced mask loop in A/C/D survives, and the F kernel assertion becomes a tautology under minperiod <= q; kernel branches exercised with 2174/978 non-orbit zeros)>>

**Progress, the window base PROVED (2026-12-18, O3-base10 packet).** The
note [x10-o3-base10-506.md](x10-o3-base10-506.md) (branch
`research/506-s50-o3base10-20261218`, based on the audited base9 tip; exact
verifier [verify_506_x10_o3_base10.py](verify_506_x10_o3_base10.py),
`756540` checks, `OK`, about `68` s, `9/9` mutations caught) proves
**BASE-1 at the window**, hence the window base for every `D0`, by a new
cut count. **Theorem WIN-BASE (PROVED):** for every `q >= 2`, `D0 >= 1`,
`rho`, `j` and every binary `q`-periodic `p`, at the window `k = 2d+j`,
`d = q D0`, `G = 5d+rho`,
`D = n_11(S,s) - n_11(T,s) <= -D0 Q(rho) <= 0`, with
`D = 0` iff `minperiod(p) | gcd(q,rho,j)`. The proof: `2D = cut_T - cut_S`
(`S` and `T` are anagrams), `cut_T = 4D0 Q(rho)`, and the four-block
decomposition `cut_S = 3D0 Q(rho) + R2 + R3 + R4` has `R3 = 0` at the
window and `R2 + R4 >= 3D0 (E_F + E_H) >= 3D0 Q(rho)` (weight bounds on the
arc multiplicities; `B_rho = A_{rho-j}(B_j - B_{j-rho})` for the last step).
The same argument gives the base at `T = 5D0` on `k in [2d, 3d+rho]`
(Theorem WIN-BASE-EXT). Consequences: the endpoint window at every `T*` is
now **proved** (Corollary END-WINDOW, from the audited WINDOW-BASE), and
the middle range is closed except when the descent lands at the base with
`k0 in (3d+rho, G0)` (Corollary MID-WINDOW). The base on `[1,2d)` and
`(3d+rho, G0)` at `T = 5D0` stays **OPEN** (no counterexample; the strong
bound is window-specific, pinned witness `q = 8`, `rho = 1`, `k = 2`,
alternating `p`: `D = 0`, `Q = 8`). `E-ID` and the E-system forcing stay
**OPEN**. For `ROT-CLS-(1)` with `q ∤ m`: at the lag `s = G-d`, `D_s != 0`
at non-orbit window `k` for primitive `p` at every `T* >= 5D0`; the rest is
**OPEN**. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-18, O3-base10 packet).** The note above is independently
audited in [x10-o3-base10-506-review.md](x10-o3-base10-506-review.md) with
[verify_506_x10_o3_base10_audit.py](verify_506_x10_o3_base10_audit.py)
(written from scratch, no code shared with the packet verifier; bitset
words and popcount cuts, the definitional `n_11` defect; `6,922,046` exact
checks default, `21,087,729` with `--wide`, `OK`, `14` MB). All six packet
items pass with three repairs R-O3B10-1..3, applied to the note and the
verifier: in Sec. 4.2 the intermediate bounds `w_a <= 3D0+2` and
`w'_a >= 5D0-2` are false (pinned: `q = 2`, `D0 = 1`, `rho = 1`, `K = 7`,
`w_0 = 7`; `q = 2`, `D0 = 2`, `rho = 0`, `K = 11`, `w'_0 = 6`), the
repaired bounds still give `w'_a >= 3D0`; in Sec. 5.2 the descent lands in
the window `[2d,2d+q)` only for `T* > 5D0` (at `T* = 5D0`, `k0` lies in
`[2d,4d+rho]`); and the verifier's docstring omitted Block F. WIN-BASE,
WIN-BASE-EXT, END-WINDOW and MID-WINDOW are re-derived line by line and
reproduced on every mask; an independent Gray-code hunt on the whole base
range `[1,G0)` (`q <= 10`, `D0 <= 4` and `q <= 12`, `D0 <= 2`) found no
counterexample. The base at `T = 5D0` on `[1,2d)` and `(3d+rho,G0)` stays
**OPEN**; `ROT-CLS-(1)` for `q ∤ m` and O3 stay **OPEN**.

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3B10-1 (WIN-BASE re-derived line by line: 2D = cut_T - cut_S from the anagram, cut_T = 4 D0 Q(rho), the four-block identity with R3 = 0 at the window and on [2d,3d+rho], the weight rearrangement, E_F + E_H >= Q(rho) from B_rho = A_{rho-j}(B_j - B_{j-rho}), and the kernel both ways; the one wrong step is Sec. 4.2's upper bound, w_a <= 3D0+2 and w'_a >= 5D0-2 being false (pinned: q = 2, D0 = 1, rho = 1, K = 7, w_0 = 7; q = 2, D0 = 2, rho = 0, K = 11, w'_0 = 6), while the repaired w_a <= 5D0+2 (a < rho), w_a <= 5D0 (a >= rho) with the totals still gives w'_a >= 3D0; reproduced on every mask by a from-scratch bitset verifier: the full window battery q <= 10, D0 <= 2 (339952 forms), the bound at q <= 11, D0 <= 2 (835568) and ad hoc q <= 14, D0 <= 2 (11206640), the definitional kernel q <= 12, D0 <= 2 (2015216), the weights with both bounds q <= 12, D0 <= 3; no counterexample in any scanned range, equality cases exercised); item 2 **PASS** (WIN-BASE-EXT: R3 = 0, the weight bounds at K in [2d,3d+rho], cut_T k-independent and the kernel reproduced for q <= 9, D0 <= 2, every k (278496 forms); the sharpness witness q = 8, rho = 1, k = 2, alternating p has D = 0, Q = 8, and at the same point w'_0 = 1 < 3D0, so the bound is provably false below 2d); item 3 **PASS with repair** R-O3B10-2 (END-WINDOW re-derived from the audited WINDOW-BASE (i)-(iv) and WIN-BASE, kernel by equality propagation; reproduced definitionally for q <= 6, D0 <= 2, T <= 5D0+2; MID-WINDOW re-derived with the descent bookkeeping, reproduced on the middle range; but the descent lands in the window [2d,2d+q) only for T* > 5D0, at T* = 5D0 it lands at k0 in [2d,4d+rho]; the ROT-CLS-(1) instance at the lag s = G-d follows for h < 2d, rho != 0, primitive p; still OPEN: the base at T = 5D0 on [1,2d) and (3d+rho,G0), the E-system forcing); item 4 **PASS with narrowing** (the NSD observation is reproduced exactly for q <= 8 (203 form matrices, all NSD) but is a finite observation, not a proof; Y is not NSD on the cube and M + L_rho is not NSD as a form (17 of 203 cases); D is not rotation invariant (q = 3, D0 = 1, rho = 1, j = 2, p = 001: -9 against -7 for 010); the weight argument fails outside [2d,3d+rho] as pinned; the b-form route is not completed; the "not diagonal in the interval basis" sub-claim was not reproduced); item 5 **PASS** (O3 stays OPEN, no leaf upgraded, milestone 2 not claimed complete, no earlier-audited claim reintroduced, no merged theorem contradicted); item 6 **PASS with repair** R-O3B10-3 (packet verifier rerun 756540 checks, OK, 90 s, 9/9 built-in mutations; ranges match the note; 10 of 12 statement-level mutations caught, the removed kernel-converse check and a weakened Block D pin survive; the docstring does not list Block F); O3 stays **OPEN**>>

**Progress, the base at `T = 5D0` PROVED (2026-12-18, O3-base11 packet).** The
note [x10-o3-base11-506.md](x10-o3-base11-506.md) (branch
`research/506-s50-o3base11-20261218`, based on the audited base10 tip; exact
verifier [verify_506_x10_o3_base11.py](verify_506_x10_o3_base11.py),
`10220492` checks, `OK`, under `2` min, `8/8` mutations caught) extends the
cut count of base10 beyond the window. **Theorem BASE-11 (PROVED):** at
`T = 5D0`, for every `q >= 2`, `D0 >= 1`, `rho`, every binary `q`-periodic
`p` and every `k in [1,G0)`, `D <= 0`, and a zero at a non-orbit `k` forces
`minperiod(p) < q`. The new ranges are `[1,q)` (residual inequality
`Delta_k <= 3 Q(k) + Hwin`), `[d,2d)` and `(3d+rho,4d+rho)` (weight bounds
`w_a, w'_a >= D0` with `E_F + E_H >= Q(rho)`), `[4d+rho,G0)` (`R3` plus the
weights), and the band `[q,d)` (the exact affine law
`D = -4 D0 Q(j) + c(k,p)` with `c <= (ceil(k/q)+1) Q(j)`); `[2d,3d+rho]` is
the audited WIN-BASE-EXT. Consequence: **the middle-range closure is
unconditional** (Corollary MID-CLOSED-U; the landing range
`k0 in [2d,4d+rho]` of R-O3B10-2 is covered). For `ROT-CLS-(1)` with
`q ∤ m`: at the lag `s = G-d`, primitive `p` and non-orbit `k` now have
`D_s != 0` for every `T >= 5D0` when `h < 2d`; `h >= 2d` and the E-system
forcing stay OPEN. `E-ID` is not advanced. **O3 stays OPEN; no leaf
upgraded; milestone 2 not complete.**

**Audit (2026-12-18, O3-base11 packet).** The note above is independently
audited in [x10-o3-base11-506-review.md](x10-o3-base11-506-review.md) with
[verify_506_x10_o3_base11_audit.py](verify_506_x10_o3_base11_audit.py)
(written from scratch; `10,389,281` checks default, `26,937,555` with
`--wide`, `15` MB peak). BASE-11 is re-derived range by range (value and
kernel), MID-CLOSED-U follows exactly, and three repairs are applied to the
note: the BAND-BOUND proof step, the R3-RANGE scope at `G = G0`, and the
ROT-CLS-11 case split (statements unchanged). An independent exhaustive
search finds no counterexample to BASE-11 for `q <= 11`, `D0 <= 3` or
`q <= 12`, `D0 <= 2`. `E-ID`, the E-system forcing, `h >= 2d` and `c = 3`
stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3B11-1, R-O3B11-2 (every range of Theorem BASE-11 re-derived: [1,q) by Lemma RESID, [d,2d) and (3d+rho,4d+rho) by the weight bounds with E_F+E_H >= Q(rho), [4d+rho,G0) by R3 and the pointwise |Delta_{a+k-rho}| <= |F(a)|+|H(a)|, [2d,3d+rho] the audited WIN-BASE-EXT, and the band [q,d) by AFF-D0 and BAND-BOUND; the BAND-BOUND proof's "at most 2 Q(j)" step is false for k >= q and is repaired by splitting k = (C-1)q+k2 and using E-SUM on the full periods and RESID on the remainder; R3-RANGE is scoped to G = G0, where it is used, since (iii) fails at G > G0; an independent exhaustive search finds no counterexample to BASE-11 (value or kernel) for q <= 11, D0 <= 3 (12,975,876 instances) or q <= 12, D0 <= 2 (15,851,392), with WEIGHTS, R3-RANGE, RESID, AFF-D0, BAND-BOUND and the exact BASE-BAND bound clean in the same runs); item 2 **PASS** (MID-CLOSED-U follows exactly: at T* = 5D0 the descent lands at k0 in [2d,4d+rho], inside BASE-11, at T* > 5D0 it is the audited END-WINDOW; kernel and orbit condition propagate; independently reproduced on the middle range for q <= 8, D0 <= 3); item 3 **PASS with repair** R-O3B11-3 (the fixed-k monotonicity for k >= 2d does not follow from FIX-K-GEN; the repaired case split -- G-DIFF-POS for k <= 4d+rho, the shifted FIX-K-GEN descent for k > G-d, MID-CLOSED-U for the middle range -- proves the same nonvanishing at the lag G-d; h >= 2d, E-ID, the E-system forcing and c = 3 stay OPEN); item 4 **PASS** (each failed-approach claim checked: the crude (7D0-C)Q(j)-E_H arithmetic, the non-affinity pin -9,-16,-24, the b-form route not completed, the exact NSD proof still open); item 5 **PASS** (O3 stays OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, no merged theorem contradicted); item 6 **PASS with caveats** (packet verifier rerun: default 10220492 checks OK, --wide 30967276 OK, --mutate 8/8; statement-level mutations: D <= -1 is caught, but removing the kernel assertion, A-EFIX, A-weights, E-affine or B-Hwin survives, as in earlier audits); `O3` stays **OPEN**>>

**Progress and exact obstructions (2026-12-18, O3-EID packet).** The note
[x10-o3-eid-506.md](x10-o3-eid-506.md) (exact verifier
[verify_506_x10_o3_eid.py](verify_506_x10_o3_eid.py), `80988` checks, `OK`,
`6/6` mutations caught) attacks the last inputs of the `ROT-CLS-(1)` route
at `q ∤ m` and separates them exactly. New structural lemma POS-CORR
(PROVED): the defect is a difference of one-position autocorrelations,
`D_s = C_V(s) - C_W(s) + C_{WV}(s-m) + C_{WV}(m-s) - 2 C_W(s-m)`, with `W`
the one-positions of `w` and `V` those of `v z`. `E-ID` (the exact
`q`-shift identity of the defect at a general lag, restated in Sec. 3.1) is
**PROVED for `rho = 0`** (Lemma E-RHO0: `D_{s+q}-D_s = -sum_c e_c e_{c+s}`)
and **OPEN for `rho != 0`**; it is not a polynomial identity in the gap
word `e` alone (pinned witness), which is the exact content of the recorded
`b`-form obstruction. A ring form exactly equivalent to E-ID is isolated
(Sec. 3.3). The E-system forcing is **PROVED for `rho = 0`** (Theorem
E-FORCE-0: the autocorrelation equations on a full period force `e = 0` by
the circulant/Fourier argument, hence `minperiod(p) | gcd(q,k) < q`) and
**OPEN for `rho != 0`**; the exact scan over every `u` finds no non-orbit
`k` with all `E_s = 0` for `m <= 40` (`2148` instances, `649180` forms) and
`m <= 50` (`7600` instances, `4917996` forms), extending the audited
`m <= 30` scan. For `ROT-CLS-(1)`: `h < 2d` is the audited Corollary
ROT-CLS-11; `h >= 2d` stays OPEN with the exact obstruction that the
witness lag `s0 = G-d` is `>= L` and the E-system cannot step from `s0`
back into `[1,L)` (it needs `s0 <= L-1`). `c = 3` is not started. **O3
stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-18, O3-EID packet).** The note above is independently
audited in [x10-o3-eid-506-review.md](x10-o3-eid-506-review.md) with
[verify_506_x10_o3_eid_audit.py](verify_506_x10_o3_eid_audit.py) (written from
scratch, no code shared with the packet verifier; `104507` checks default,
`1,686,787` with `--wide --deep`, `7/7` mutations caught, `15.5` MB peak). The
E-ID statement is the exact `q`-shift form the chain needs; POS-CORR, E-RHO0
and E-FORCE-0 are re-derived and correct; the ring form is exactly equivalent
to E-ID; the all-`u` scan is reproduced at `m <= 50` (`7600` instances,
`4,917,996` forms) and the `rho = 0` E-system search extends to `m <= 80`
(`30,208` instances, `72,401,688` forms) with no counterexample. Three repairs
are applied to the note: the redundant finite check in the E-FORCE-0 proof (the
Fourier argument is complete), the `rho` split of the E-scan counts, and the
route-necessity wording of Sec. 5. `E-ID` and E-FORCE for `rho != 0`,
`ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN.

AUDIT-STATUS: <<item 1 **PASS** (E-ID is exactly the q-shift expansion the O3 chain needs through E-SYSTEM: its range [0,G-q] contains [1,L-q-1] since G >= L, and E-RHO0 is its rho = 0 case; the pinned e-only witness reproduces exactly -- at m = 13, L = 11, d = 2, u = 10, q = 2, G = 11, rho = 1, k = 3, s = 0 the true shift D_q - D_0 is 0 while the e-only RHS is -2, and e' = (-1,0,1,0,...) sums to 0 but is not a difference of binary anagrams; E-ID independently reproduced for m <= 18 and extended to m <= 22); item 2 **PASS** (POS-CORR proof re-derived line by line: T contributes 2 C_W(s) + 2 C_W(s-m), S contributes C_W(s) + C_V(s) + C_WV(s-m) + C_VW(s-m), and C_VW(s-m) = C_WV(m-s); |V| = |W| holds because v z is a permutation of w; independently checked every u, k, s in [0,2m) at m <= 12); item 3 **PASS** (E-RHO0 proof re-derived: at rho = 0, q | m, w and e are q-periodic and Delta = 0, so the linear part vanishes termwise and the truncated quadratic window [G-s-q,G-s) is exactly one q-period; the boundary cases s = 0 and s = L-q are valid, and the full stated range 0 <= s <= L-q is independently checked at m <= 24, m <= 28 with --wide); item 4 **PASS with repair** R-O3E-1 (E-FORCE-0 proof correct: all E_s = 0 gives R(s) = 0 for 1 <= s <= q-1, the circulant is R(0) I, its eigenvalue at omega = 1 is |hat e(1)|^2 = (sum e)^2 = 0, hence R(0) = sum e^2 = 0 and e = 0, so minperiod(p) | gcd(q,k) < q because q does not divide k; no other eigenvalue is needed and there is no equality case; the flat-word check is redundant since the Fourier argument proves the lemma for every q and every real e; own exhaustive rho = 0 E-system search over every normal-form instance to m <= 80, 30208 instances and 72401688 forms, finds no non-orbit solution); item 5 **PASS with repair** R-O3E-2 (the ring form is exactly equivalent to E-ID: [x^t] (x^q-1)A = D_{t-q} - D_t, [x^t] (x^q-1)EE^- = B(t) - B(t-q), [x^t]x^G E^- Delta = sum_c Delta_c e_{G-t+c} and [x^t]x^q E Delta^- = sum_c Delta_c e_{t-q+c}, so ring LHS minus RHS = -(E-ID LHS minus RHS) term by term; checked for every instance m <= 13 and the three pins, every k and t, together with [x^s]A = D_s for 1 <= s < m; the RHS is Delta-only, i.e. the slip boundary, and it vanishes at rho = 0; the all-u scan is reproduced exactly at m <= 50: 7600 instances and 4917996 forms, no non-orbit k with all E_s = 0; the counts include rho = 0 -- the rho != 0 split is 1158/426744 at m <= 40 and 5090/3634590 at m <= 50, the rho = 0 split 990/222436 and 2510/1283406 -- so the rho != 0 attribution in Sec. 4.3 is narrowed); item 6 **PASS with repair** R-O3E-3 (E-ID and E-FORCE stay OPEN for rho != 0, ROT-CLS-(1) stays OPEN for h >= 2d, c = 3 is untouched, O3 stays OPEN, no leaf is upgraded and milestone 2 is not complete; no claim removed by an earlier audit is reintroduced -- E-SYSTEM is unconditional, R3-RANGE and BAND-BOUND are not restated, the fixed-k monotonicity of R-O3B11-3 is not used -- and no merged theorem is contradicted; the "only available bridge" / "a proof ... needs either" sentences of Sec. 5 are narrowed to a route observation, since no necessity is proved); item 7 **PASS with caveats** (packet verifier rerun unchanged: default 80988 checks OK, --mutate 6/6 caught, --wide 208652 checks OK, 15 MB peak; statement-level mutations in copies: removing the E-system assertion in Block E survives, removing the m <= 20 fast-defect cross-check survives, shortening Block F's autocorrelation range survives because R is even, while reducing the E-ID, E-RHO0 or ring t ranges and changing the pinned witness are caught by the asserted counts and pins; the value assertions and the built-in mutations are tight); `O3` stays **OPEN**>>

**Progress and exact reduction (2026-12-18, O3-ring packet).** The note
[x10-o3-ring-506.md](x10-o3-ring-506.md) (exact verifier
[verify_506_x10_o3_ring.py](verify_506_x10_o3_ring.py), `15192` checks
default, `183310` with `--wide`, `6/6` semantic mutations caught, `16` MB
peak) extends the audited `E-ID` range from `m <= 22` to `m <= 30` (every
`u`, every `k`, every `0 <= s <= G-q`; no counterexample) and reduces
`E-FORCE` for `rho != 0` to an explicit span identity of quadratic forms:
if `cut_A = sum_c (p_c - p_{c+k})^2` lies in the `Q`-span of
`{E_s = D_{s+q} - D_s : 1 <= s <= L-q-1}`, then the E-system forces the
`q`-orbit (PROVED, Theorem E-FORCE-SPAN). The span statement is verified
exactly for `504` instances (`q <= 6`, `D0 <= 2`, `T in {5D0, 5D0+1}`,
every `rho`, every non-orbit `1 <= k <= 2q`, `L` minimal and `L = G`), with
no counterexample; in each instance some single `E_s` is already a nonzero
multiple of `cut_A` (COMPUTED exact; e.g. `E_2 = cut_A/2` at `q = 3`,
`d = 3`, `G = 16`, `k = 2`, and `E_3 = cut_A/2` at `q = 6`, `d = 6`,
`G = 31`, `k = 2`). The span statement itself is not proved. A proved
implication records that `E-FORCE` implies `ROT-CLS-(1)` for **every** `h`
(Theorem EFORCE-ROTCLS), so the `h >= 2d` regime reduces to `E-FORCE`
too. `E-ID` and `E-FORCE` for `rho != 0` stay OPEN, `ROT-CLS-(1)` for
`h >= 2d` stays OPEN, `c = 3` is not started. **O3 stays OPEN; no leaf
**Audit (2026-12-18, O3-ring packet).** The note above is independently audited in [x10-o3-ring-506-review.md](x10-o3-ring-506-review.md) with [verify_506_x10_o3_ring_audit.py](verify_506_x10_o3_ring_audit.py) (written from scratch, no code shared with the packet verifier; `OK` about `22` s default, `34` s with `--wide`, `1.5` min with `--deep`, `9/9` statement-level self-tests, `15` MB peak). E-ID is reproduced to `m <= 30` and extended to `m <= 32`; the `504` span instances are reproduced by a different exact method (and extended to `912` at `q <= 7`); CUT-JQ, CUT-A-KERNEL, E-FORCE-SPAN and EFORCE-ROTCLS are re-derived and correct. Six repairs are applied to the note: B1's coverage, the `u = 0` exclusion in the E-ID counts, the E-SYSTEM side condition in EFORCE-ROTCLS, the `L`-dependence wording of the span statement, exact counterexamples for the two false identities, and the verifier description. `E-ID` and `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3R-1, R-O3R-2 (E-ID reproduced exactly with an independent list-based definitional verifier: `183310` checks over nonzero `u` at `m <= 30` -- the packet's count -- and `240966` including `u = 0`, plus `406744` at `m <= 32`; the audited `m <= 22` count `39152` is reproduced; the non-binary witness is `(0,-2)` exactly; the finite-word-period diagnosis is correct: `010` has finite period `2` but infinite period `3`, E-ID fails at `s = 0` with `q = 2` and holds with `q = 3`; but Block B1 only covers `13 <= m <= 16`, `L = G`, `u != 0`, so "the complete range `m <= 16`" is not what the verifier checks -- the audit covers every in-scope instance `m <= 16` (`960` anagram checks over `38` instances, no failure) and E-ID holds for every binary `z` at `m <= 13` (`32640` forms), so the anagram hypothesis is not needed); item 2 **PASS** (CUT-JQ re-derived: `cut_T = 2 sum_{t<m} |w_t - w_{t+s mod m}| = 2jQ(rho)` since `q | s` and `m = rho (mod q)`, and `cut_S` splits into `0 + Y_1 + cross_1 + cross_2`; CUT-A-KERNEL is the square sum with `minperiod | gcd(q,k)`; CUT-JQ independently checked for every `u` including `0`, `m <= 16`: `5852` forms); item 3 **PASS** (E-FORCE-SPAN is valid: the span identity at a primitive non-orbit `p` with all `E_s = 0` gives `cut_A(p) = 0`, hence `p` is `k`-invariant and `minperiod(p) | gcd(q,k) < q` because `q` does not divide `k`); item 4 **PASS with repairs** R-O3R-4, R-O3R-5 (`504` instances reproduced independently by exact elimination on evaluation vectors over all binary `p`, not symbolic matrices: `cut_A` in the span `504/504` and some single `E_s = c cut_A`, `c != 0`, `504/504`; the pins `E_2 = cut_A/2` at `q = 3`, `d = 3`, `G = 16`, `k = 2` and `E_3 = cut_A/2` at `q = 6`, `d = 6`, `G = 31`, `k = 2` are exact; `--deep` extends to `912` instances at `q <= 7` with the same result; the span statement is labelled COMPUTED, not proved; `D_{jq} = -j cut_A` and `E_{jq} = -cut_A` are correctly reported false, but no exact counterexample was given -- the audit's: at `q = 2`, `d = 2`, `G = 11`, `rho = 1`, `k = 1`, `p = 10`, `D_2 = 1 != -2 = -cut_A` and `E_2 = 2 != -2 = -cut_A`, while at `rho = 0` both hold); item 5 **PASS with repair** R-O3R-3 (EFORCE-ROTCLS is valid: lag-validity plus E-SYSTEM gives `E_s = 0` for `1 <= s <= L-q-1`, contradicting E-FORCE at primitive `p` and non-orbit `k`; the E-SYSTEM side condition `L-q-1 >= 1` is automatic since `q < m/6` and `L > 5m/6` give `L-q-1 > 2m/3-1 >= 1`; `ROT-CLS-(1)` is proved for `q | m` (ROT-CLS-ZERO) and `q` not dividing `m` with `h < 2d` (ROT-CLS-11), open for `q` not dividing `m` with `h >= 2d`, exactly as stated); item 6 **PASS** (O3 stays OPEN, `c = 3` not started, no leaf upgraded, milestone 2 not claimed complete, no repaired claim reintroduced, no merged theorem contradicted); item 7 **PASS with repair** R-O3R-6 (packet verifier rerun: default `15192`/`OK`, `--wide` `183310`/`OK`, `--mutate` `6/6`/`OK`; the counts match the note; but the claim that every block asserts its form count is false and a Block A E-ID failure is non-fatal -- flipping the `Delta` sign makes Block A print "caught at (13, 11, 2, 1, 1)" and the run still prints `OK` with exit `0`; surviving mutations: span range `q <= 5`, Block H `m <= 12`, B1 `m <= 14`, one `s` less in `eid_check`, dropping a ring pin, Block E accepting `c = 0`, weakening the Block F pin, dropping the span assertion, and the `m = 6d` boundary; the `in_span`-always-true mutation is caught only by `--mutate`); `O3` stays **OPEN**>>

**Progress and refutation (2026-12-18, O3-span packet).** The note
[x10-o3-span-506.md](x10-o3-span-506.md) (exact verifier
[verify_506_x10_o3_span.py](verify_506_x10_o3_span.py), `212144` form
evaluations against the definitional defect by default, `7/7` semantic
mutations caught, `16` MB peak) refutes the **general** span statement of
the O3-ring entry: at `q = 4`, `d = 4`, `G = 21`, `L = G`, `k = 19` the exact
ranks are `rank{E_s} = 3 < 4 = rank{E_s, cut_A}`, and at `q = 6`, `d = 6`,
`G = 31`, `L = G`, `k = 28` they are `6 < 7` (COMPUTED exact, a finite
refutation). The `k <= 2q` family of the entry above is reproduced (`504`
instances, `912` at `q <= 7`). The failure does not refute `E-FORCE`: at
those instances the common zeros of the `E_s` on the binary cube are only
the constant words, where `cut_A = 0`, so only the linear certificate fails.
The subfamily behind the scan is pinned exactly (COMPUTED, not proved):
`E_s = -cut_A` for `s = G (mod q)` in `[k, G-k-q]` (`rho != 0`) and in
`[q, G-q]` (`rho = 0`), with `E_{s+q} = E_s` on the overlapping range.
`E-FORCE` for `rho != 0` stays OPEN (no counterexample), `ROT-CLS-(1)` for
`h >= 2d` stays OPEN, `c = 3` is not started. **O3 stays OPEN; no leaf
upgraded; milestone 2 not complete.**

**Audit (2026-12-18, O3-span packet).** The note above is independently audited in [x10-o3-span-506-review.md](x10-o3-span-506-review.md) with [verify_506_x10_o3_span_audit.py](verify_506_x10_o3_span_audit.py) (written from scratch, no code shared with the packet verifier; `OK` about `43` s default, `2` min `51` s with `--wide --deep`, `16.4` MB peak). Every count is reproduced (`212144`/`1015216` form evaluations, `1180`/`2210` interior identities, `4441`/`9704` periodicity identities, `504`/`912` span instances), the four counterexamples are recomputed with exact ranks, and the zero sets at them are exactly the constant words. Five repairs are applied: the exactness of the interior and periodicity windows is family-bound (out-of-family witnesses `(3,3,16,11)` and `(3,3,16,8)`), the M-IND reduction of Sec. 3.3 has a gap (M-IND at the shifted instance needs `k <= d-q`, and the `d`-step periodicity is not available; witness `(3,3,2,1,13)`), the observed failing `G-k` set is narrowed, and the merged ring note's "the general span statement is still open" is narrowed to false in general for `k` near `G`. `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (the four counterexamples recomputed independently with exact rational ranks -- `(6,31,28)` is `6 < 7`, `(6,31,29)` `4 < 5`, `(4,21,19)` `3 < 4`, `(6,33,31)` `4 < 5` -- all in scope (`5m < 6L`, `G >= L`, binary `p`, non-orbit `k`) and outside the audited family (`k > 2q`); the `504`/`912` family reproduced exactly with a proportional witness in every instance and exact ranks at `q <= 5` (`244`)); item 2 **PASS** (at every counterexample the common binary zeros of the `E_s` are exactly the two constant words, with `minperiod = 1` and `cut_A = 0`, so the span failure does not refute `E-FORCE`; the note claims no more); item 3 **PASS with repairs** R-O3S-1, R-O3S-2 (the counts `1180`/`2210` and `4441`/`9704` and the set equality inside the family are reproduced independently, the pins `E_4 = E_7 = E_10 = -cut_A` and `E_7 = E_13 = E_19 = -cut_A` are exact, and both are labelled COMPUTED not proved; but the exactness sentences are family-bound: at `(3,3,16,11)` the window is empty yet `E_7 = -cut_A`, and at `(3,3,16,8)` the window is empty yet `E_1 = E_4`); item 4 **PASS with repair** R-O3S-3 (M-IND is labelled unproved and is reproduced on the pinned `18` comparisons and in a broader `2160`-comparison scan; but the reduction has a gap -- M-IND at the shifted instance `G' = s+d` needs `k <= d-q`, and `E_s(m') = E_{G'}(m')` needs a `d`-step periodicity at `m'` whose last step is never in the computed window; witness `(q,d,k,rho,s) = (3,3,2,1,13)`: `G' = 16 < s+q+k = 18`, `E_13` differs at `G = 16` and `G = 19`, while `E_16(16) = -cut_A`); item 5 **PASS with repairs** R-O3S-4, R-O3S-5 (E-FORCE-SPAN and EFORCE-ROTCLS are valid implications unaffected by the refuted premise; the observed `G-k` set `{2,3,5}` is not reproduced -- my scans give `{2,3}` at `L = G` and `{2,6}` at the minimal `L`; the merged ring wording "the general span statement is still open" is narrowed); item 6 **PASS** (`ROT-CLS-(1)` PROVED for `q | m` and `q ∤ m` with `h < 2d`, OPEN for `q ∤ m` with `h >= 2d`; `c = 3` not started; O3 stays OPEN; no leaf upgraded; milestone 2 not complete; no repaired claim reintroduced); item 7 **PASS with caveats** (packet verifier rerun: default `212144`/`OK`, `--wide --deep` `1015216`/`OK`, counts matching the note; `22` further mutations, `13` caught including the semantic ones, `9` survived: A check, B outside-window, C check, D span, D proportional, D range, E definitional, G admissibility, F zero-witness); `O3` stays **OPEN**>>

**Progress and two exact obstructions (2026-12-18, O3-mind packet; UNAUDITED).** The note [x10-o3-mind-506.md](x10-o3-mind-506.md) (exact verifier [verify_506_x10_o3_mind.py](verify_506_x10_o3_mind.py), `OK` about `1.5` min default and `5.5` min with `--deep`, `18` MB peak, `8/8` semantic mutations caught) has **not** been independently audited. It attacks the M-IND bridge and the `E-FORCE` zero set. (1) The M-IND bridge is **not closed**: the audited Theorem G-DIFF-POS is a kernel-lag comparison across `m` and `m+q` (`D_{G+q-d}` at `m+q` minus `D_{G-d}` at `m` equals `-cut_A`), not the same-instance form `D_{G+q} - D_G = -cut_A` used by the span-note reduction; the same-instance form is **REFUTED** exactly at `(q,d,G,k) = (4,8,45,14)`, `p = 0101` (`-4 != 0 = -cut_A`), and at the shifted instances of the reduction it also fails: with a valid lag and each instance's own residue, `55` of `121` exact checks fail (`55` of `55` on the `s = G (mod q)` slice; R-O3M-1 corrects the packet's `364`/`765`). Lemma INSERT (`b(G+q)` is `b(G)` with one `q`-period of `f_k` inserted at `m-k`) is PROVED. M-IND stays OPEN: the exact scan has no failure whenever `G >= s+q+k` (`30745` comparisons default, `54755` deep) and `13349`/`25887` failures outside. (2) `E-FORCE` for `rho != 0` is not settled. The strong containment "common zeros are `k`-invariant" is **FALSE**: at `(q,d,G,k,L) = (4,4,27,25,26)` and `p = 0101` all `E_s` vanish while `minperiod(p) = 2`, `cut_A(p) = 4`, `gcd(q,k) = 1`. The correct criterion (PROVED) is that `E-FORCE` at an instance is "no primitive common zero", and no primitive zero occurs in the scan (`0` of `12138` zeros default, `0` of `29876` deep; the `rho = 0` and `rho != 0` parts are kept distinct, and at `rho = 0` every zero is `k`-invariant as E-FORCE-0 implies). Theorem IDEAL-FORCE (PROVED: a certificate `cut_A = sum g_s E_s + sum h_i (p_i^2 - p_i)` implies `E-FORCE`) is instantiated by exact degree-2 certificates at the four span-failure instances (coefficients pinned) and is impossible at the counterexample instance at any degree. `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-18, O3-mind packet).** The note above is independently audited in [x10-o3-mind-506-review.md](x10-o3-mind-506-review.md) with [verify_506_x10_o3_mind_audit.py](verify_506_x10_o3_mind_audit.py) (written from scratch, no code shared with the packet verifier; `OK` about `100` s default and `6` min with `--deep`, `26` MB peak). Every finite count is reproduced by a different route (definitional circular defect, exact multilinear forms over the binary cube, independent exact RREF): `26852`/`67424` kernel-lag comparisons, `4780`/`38260` insertions, `30745`/`54755` M-IND comparisons inside the range with `13349`/`25887` failures outside, `5867`/`14482` zero-set instances with `12138`/`29876` zeros, `0` primitive zeros and `44`/`110` non-primitive containment violations, `4` degree-2 certificates with the same canonical coefficients (`11`/`41`/`44`/`42`) and exact polynomial identity at `(4,4,21,19)`, and the impossibility at `(4,4,27,25,26)`. Three repairs are applied: the shifted-instance tally (R-O3M-1: `55`/`121` with valid lags and the shifted residue, `55`/`55` on the reduction slice), the deep-mode pin gap (R-O3M-2: the exact solution tuple is unpinned in `--deep`), and the `E_16(16)` witness (R-O3M-3: boundary lag, not an `E_s`). `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (the kernel-lag reading of `G-DIFF-POS` is the audited one, `D(p) := D_s` at `s = G-d`, and `D(G+q) - D(G) = -cut_A` is reproduced independently in `26852` default / `67424` deep comparisons with no failure); item 2 **PASS with repair** R-O3M-1 (the same-instance reading is refuted exactly at `(4,8,45,14)`, `p = 0101`: `D_{G+q} - D_G = -4 != 0 = -cut_A`, and `6/16` at that instance; but the shifted-instance tally `364/765` is not the stated claim -- it reuses the unshifted `rho` and counts lags `G'+q >= m'` where `E_{G'}` is undefined; with each instance's own `rho` and a valid lag it is `55/121`, and `55/55` on the `s = G (mod q)` slice; the refutation and the `R-O3S-3` gap stand); item 3 **PASS** (`M-IND` stays OPEN; the exact symbolic scan reproduces `30745`/`13349` default and `54755`/`25887` deep, no failure inside `G >= s+q+k`, and every in-scope check lies in the E-system range); item 4 **PASS** (Lemma INSERT re-derived line by line; the exact check `4780`/`38260` reproduced); item 5 **PASS** (the note claims no closure; `R-O3S-3` stays in force); items 6-8 **PASS** (the criterion is the definition; the strong containment is false at `(4,4,27,25,26)`, `p = 0101`, re-checked definitionally: all `21` `E_s` vanish, `minperiod 2`, `cut_A 4`, `gcd 1`, not `k`-invariant; at `rho = 0` every scanned zero is `k`-invariant and `CUT-A-KERNEL` is not contradicted); items 9-12 **PASS** (no primitive zero, `0` of `12138`/`29876`; `IDEAL-FORCE` proof correct; the four degree-2 certificates re-solved independently with the same canonical coefficients `11/41/44/42` and verified on the cube, the one at `(4,4,21,19)` an exact polynomial identity; impossibility at `(4,4,27,25,26)` complete at any degree; `E-FORCE` for `rho != 0` stays OPEN); items 13-14 and scope **PASS** (`ROT-CLS-(1)` `PROVED` for `q | m` and `q ∤ m` with `h < 2d`, `OPEN` for `q ∤ m` with `h >= 2d`; `c = 3` not started; `O3` OPEN; no leaf upgraded; milestone 2 not complete; `eps = 1/20`; no new axiom, sorry or admit); item 9 of the packet (the verifier) **PASS with repair** R-O3M-2 (default and `--deep` rerun `OK`, `18.1`/`18.0` MB; `10` further mutations including statement-level ones all caught; every literal counted name is pinned in default, but `E_solution_4_4_21_19` is unpinned in `--deep`); the gap-map entry is accurate apart from R-O3M-1 and stays labelled `UNAUDITED` before this audit; `O3` stays **OPEN**>>

**Progress and a stratified certificate (2026-12-18, O3-dind packet; UNAUDITED).** The note [x10-o3-dind-506.md](x10-o3-dind-506.md) (exact verifier [verify_506_x10_o3_dind.py](verify_506_x10_o3_dind.py), `OK` about `4` min default and about `7` min with `--deep`, `15` MB peak, `9/9` semantic mutations caught) has **not** been independently audited. It attacks the one-step `D`-independence bridge and the stratified `E-FORCE` certificate. (1) The bridge is **not closed**: `D_s(m+q) = D_s(m)` as quadratic forms holds whenever `s + q <= G - k` in every scanned instance (`39791` checks default, `23048` deep, no failure) and fails outside, first at `(q,d,G,k,rho,s) = (3,3,20,1,2,20)` as confirmed definitionally; it is COMPUTED, not proved. At the shifted instance `G' = s+d` with lag `S = s+q` the same condition is `k <= d - 2q` (the `M-IND` variant needs `k <= d - q`, R-O3S-3), so even a proof would close the route only there. `M-IND` stays **OPEN** (no failure inside `G >= s+q+k`: `1831` default, `11527` deep; first difference outside `(2,2,14,1,0,13)`). The symmetry `D_s = D_{m-s}` is **FALSE** (first `(2,2,14,1,1)`), so the E-system chain cannot be propagated past `L-1` that way. (2) Theorem STRAT-FORCE is **PROVED** ([x10-o3-dind-506.md](x10-o3-dind-506.md) §3.1): for a proper divisor `t | q`, if `sep_t = sum_i (p_i - p_{i+t})^2` lies in `(E_s) + (p_i^2 - p_i)` then `E-FORCE` holds (at a binary common zero `sep_t = 0`, so `minperiod | t < q`). Exact certificates exist at every scanned prime-power instance (`2362/2362` default, `806/806` deep), with exact single-multiplier pins `E_1 = sep_1` at `(2,2,14,1,14)`, `E_2 = sep_1/2` at `(3,3,16,2,16)`, `E_3 = sep_2` at `(4,4,21,19,21)`, `E_3 = -sep_2` at `(4,4,27,25,26)`, `E_2 = -sep_1` at `(5,5,32,1,32)`. At `(4,4,27,25,26)` the plain certificate is impossible at any degree (at `p = 0101` all `E_s` vanish, `cut_A = 4`) yet the zero set is exactly the four `2`-periodic words. `Z` is a union of full minperiod strata in the `q <= 5` scan but **not** at `q = 6` (`6` instances, first `(6,6,38,3,37)`; the recorded `(6,6,38,9,37)` is narrowed by the independent audit R-O3D-1, 2026-12-19, since `k = 9` is not a violation at `G = 38`). No primitive zero occurs (`0` of `1972` zeros default, `0` of `2090` deep), so `E-FORCE` holds at every scanned instance, but `E-FORCE` for `rho != 0` stays **OPEN** in general. `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

AUDIT-STATUS: <<item 1 **PASS** (`D_s(m+q) = D_s(m)` for `s + q <= G - k` is COMPUTED exact, not proved: `39791` default and `23048` deep in-range checks all equal, recomputed independently with no in-range failure hidden); item 2 **PASS** (FALSE outside the range; counterexample `(3,3,20,1,2,20)` recomputed definitionally); item 3 **PASS** (`M-IND` OPEN; `1831`/`11527` checks inside `G >= s+q+k` with no failure, first difference outside at `(2,2,14,1,0,13)` where `G >= s+q+k` is false); item 4 **PASS** (the bridge is NOT CLOSED; the shifted-instance arithmetic gives exactly `k <= d - 2q`, verified); item 5 **PASS** (the symmetry `D_s = D_{m-s}` is FALSE, first counterexample `(2,2,14,1,1)`, recomputed exactly and not silently used elsewhere); item 6 **PASS** (Theorem STRAT-FORCE PROVED: at a binary `p`, all `E_s(p) = 0` implies `sep_t(p) = 0`, so `minperiod(p) | t < q` and `p` is not primitive, hence `E-FORCE` holds; binary-cube argument and case distinction sound); item 7 **PASS** (stratified certificates recomputed exactly at every scanned prime-power instance, `2362/2362` default and `806/806` deep; for prime-power `q` the single maximal proper divisor `q/ell` suffices); item 8 **PASS** (all five single-multiplier pins recomputed exactly, e.g. `E_3 = -sep_2` at `(4,4,27,25,26)`); item 9 **PASS** (the plain certificate at `(4,4,27,25,26)` is impossible at any degree: at `p = 0101` every `E_s` vanishes and `cut_A = 4`, so any certificate evaluates to `0 = 4`); item 10 **PASS** (the zero set there is exactly the four `2`-periodic words, recomputed exactly); item 11 **PASS** (no primitive common zero: `0` of `1972` zeros default, `0` of `2090` deep; scans non-vacuous, primitive test correct); item 12 **PASS with repair** R-O3D-1 (`Z` is a union of full minperiod strata at `q <= 5`, 0 violations, and false at `q = 6` with 6 violations; first instance corrected to `(6,6,38,3,37)` at stratum 3 -- the recorded `(6,6,38,9,37)` is wrong since `k = 9` is not a violation at `G = 38`); item 13 **PASS** (`E-FORCE` for `rho != 0` OPEN); item 14 **PASS** (`ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` OPEN); item 15 **PASS** (`c = 3` NOT STARTED); item 16 **PASS** (O3 OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, no new axiom/sorry/admit, exactly `eps = 1/20`); item 17 **PASS with repair** R-O3D-2 (independent audit verifier `OK` default and `--deep`, every count pinned and asserted, every block failure fatal, exact parsing not substring, non-vacuous, `9/9` further mutations caught including statement-level `sym_assert`); item 18 **PASS with repair** R-O3D-1 (this entry is accurate apart from the first-instance `k`, labelled `UNAUDITED`, and upgrades no label; `O3` stays `OPEN`)>>

**Progress and a proof of `D`-independence (2026-12-19, O3-dindfix packet; UNAUDITED).** The note [x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) (exact verifier [verify_506_x10_o3_dindfix.py](verify_506_x10_o3_dindfix.py), `OK` `167` s default with mutations and `246` s with `--deep`, `15` MB peak, `11/11` mutations caught) has **not** been independently audited. It carries out the period-sum computation over the three `q`-periodic runs of `b` that the previous entry's next-packet line asked for. Theorem D-IND is **PROVED** (x10-o3-dindfix-506.md §2): `D_s(m+q) = D_s(m)` as quadratic forms for every `1 <= s <= G-k`, via `b = b0 + c` (`b0 = f_k` periodic, `c` supported on the first and last runs), where every piece is `G`-independent and the period sum `rho_s` vanishes by reindexing. This strictly contains the recorded sufficient condition `s+q <= G-k` (reproduced exactly: `39791` default and `23048` deep in-range comparisons, no failure), and the range is sharp: at `(3,3,20,1,2,20)` (`K = 19`) `s = K` agrees and `s = K+1 = 20` fails (confirmed definitionally at `p = 011`, `-14` vs `-13`). Consequently **M-IND is PROVED** for its recorded range `G >= s+q+k` (§3; `11527` default / `10526` deep in-range comparisons, no failure; first difference outside `(2,2,14,1,0,13)`), superseding the OPEN status recorded above -- unaudited. The kernel-lag bridge is **CLOSED for `k <= d-q`** (§4, improving the recorded `k <= d-2q`): for `D0 >= 2`, `1 <= k <= d-q`, `s >= 4d+1`, at `G' = s+d` the audited G-DIFF-POS at kernel lag `s` plus D-IND at lag `s+q` give `E_s(m') = -cut_A` exactly (`81` shifted instances default / `168` deep, every side condition checked), and M-IND transfers it to every `G0 ≡ s+d (mod q)` with `s+q <= G0-k` (`81`/`168` transfers). `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay OPEN, `c = 3` is not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-19, O3-dindfix packet).** The note above is independently audited in [x10-o3-dindfix-506-review.md](x10-o3-dindfix-506-review.md) with [verify_506_x10_o3_dindfix_audit.py](verify_506_x10_o3_dindfix_audit.py) (written from scratch, no code shared with the packet verifier; exact sparse multilinear polynomials and the definitional `2m`-circular defect instead of evaluation vectors and `C2-DEFECT`; `OK` with mutations in about `7` min default, every deep block `OK` in chunks, `14.7` MB peak). Every finite count of the packet verifier is reproduced by the independent implementation: `9628` definitional checks, `37140` D-IND comparisons in range with no failure, the recorded `39791` range, `8051` decomposition instances (including the period change `(P1+P2)(m+q)-(P1+P2)(m) = rho_s`), `11527` M-IND comparisons, `81` bridge instances with every side condition and transfer. Theorem D-IND is re-derived line by line and `M-IND` follows without circularity. One repair is applied: R-O3DF-1 narrows verdict row 8 (only the `M-IND` input of the `k <= d-q` variant of R-O3S-3 is now proved; its `d`-step periodicity step is not). The R-O3S-3 witness `(3,3,2,1,13)` is outside the bridged range and stays unresolved. `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (Theorem D-IND re-derived line by line -- the three runs of `b`, the `G`-independence of every `R` piece, and `rho_s = 0` as an exact polynomial identity, including `(P1+P2)(m+q) - (P1+P2)(m) = rho_s` -- and recomputed definitionally with an independent verifier: `37140` in-range comparisons with no failure, `18534` of `37140` outside equal, first outside failure `(2,2,15,2,1,14)`); item 2 **PASS** (`M-IND` follows from D-IND at lags `s` and `s+q` with no circularity -- D-IND's proof never uses M-IND -- and the ranges match: `G >= s+q+k` is exactly `s+q <= G-k`; `11527` default / `10526` deep in-range comparisons, no failure, first difference outside `(2,2,14,1,0,13)`); item 3 **PASS with repair** R-O3DF-1 (every bridge step checked independently at the shifted instance -- G-DIFF-POS at kernel lag `s` gives the cross-instance identity, D-IND at lag `s+q` converts it to `E_s(m') = -cut_A`, and the transfer by M-IND steps is in range at every step -- `81` default / `168` deep instances, every side condition; `k <= d-q` is needed (at `k = d-q+1`, `6` of `18` shifted instances already fail), `s > 4d` is needed for the `m > 6d` hypothesis of G-DIFF-POS (the identity itself still held at `s = 4d` in the scan) and makes `L = G'` admissible, `D0 >= 2` is needed for the E-system range; the R-O3S-3 witness `(3,3,2,1,13)` has `D0 = 1` and `k = 2 > d-q = 0`, so it is outside the bridged range and stays unresolved; the row-8 phrase "the M-IND variant ... is now unconditional" is narrowed to its M-IND input); item 4 **PASS** (at `(3,3,20,1,2,20)`, `K = 19`: `s = 19` agrees and `s = 20` differs, definitionally at `p = 011` with `-14` vs `-13`, recomputed exactly); item 5 **PASS** (`E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay OPEN -- M-IND is an independence, not a non-vanishing, statement -- and `c = 3` is not started); item 6 **PASS** (O3 OPEN, no leaf upgraded, milestone 2 not complete, no repaired claim reintroduced, exactly `eps = 1/20`, no new axiom/sorry/admit); item 7 **PASS** (packet verifier rerun: default with `--mutate` `OK`, every pinned count reproduced, `11/11` mutations caught; every block result is fatal in `main` by AST, all `13` counted names are pinned, the checks are exact equalities not substrings, and the checks are non-vacuous: my independent verifier reproduces every count and further mutation tests catch the statement-level mutations, while range narrowings are caught by the pins; the full `--deep` run was killed twice from outside on the loaded machine, but every deep block passed individually); item 8 **PASS** (the O3-dindfix gap-map paragraph is accurate, labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN` and O3 stays `OPEN`); `O3` stays **OPEN**>>

**Progress, a limit reduction and a stratified containment (2026-12-19, O3-force packet; UNAUDITED).** The note [x10-o3-force-506.md](x10-o3-force-506.md) (exact verifier [verify_506_x10_o3_force.py](verify_506_x10_o3_force.py), `OK` with `--mutate` in about `5` min, `30738` checks, `6/6` semantic mutations caught) has **not** been independently audited. It attacks `E-FORCE` for `rho != 0`. Theorem E-FORCE-K is **PROVED** from the unaudited M-IND and BRIDGE/TRANSFER plus the audited G-DIFF-POS: for `D0 >= 2`, `1 <= k <= d-q`, at the least `s > 4d` with `s = G (mod q)`, `E_s = -cut_A` as forms (when `s <= L-q-1` and `k <= G-s-q`), so no primitive `p` makes all `E_s` vanish in that range (`84` exact instances). Theorem LIMIT-REDUCTION is **PROVED** from M-IND: `E-FORCE` at `(G,k)` follows from LIMIT-FORCE, i.e. from "no primitive binary `q`-periodic `p` has `L_s(p) = 0` for `1 <= s <= S0`", where `L_s(q,rho,k)` is the `m`-independent limit form, whenever `S0 <= L-q-1` and `G >= S0+q+k`. The limit statement is **COMPUTED** exact: for `q <= 8` and every non-orbit `k <= 2q`, the zero set at `S = 2q` is exactly the shift-`gcd(q,k)` locus (`280` cases, `0` exceptions) and `cut_gcd(q,k)` is in the span of the `2q` forms; for `q <= 6` and `k <= 10q` there is no primitive zero (`550` cases; the locus equality fails in `85` with extra non-primitive zeros). The `S0` maxima over `rho` and `k <= 2q` are `1, 1, 2, 5, 4, 9, 9` for `q = 2..8`. The strengthening "the low `E`-system `s = 1..q-1` already forces non-primitivity" is **REFUTED** exactly: `q = 8`, `rho = 1`, `k = 3`, `p = 10110110` is primitive with `E_s(p) = 0` for every `s = 1..7`. The census is extended to `40` instances with `44848` `(k,p)` forms and `6414` zeros: **`0` primitive zeros**; every zero satisfies `minperiod | gcd(q,k)` or `minperiod | gcd(q,G-k)` (`0` exceptions, each single alternative failing `102` times, a stratified containment that is COMPUTED, not proved); the zero set is symmetric under `k <-> G-k` (`1080` pairs, `0` asymmetric). Conjecture LIMIT-Z (the limit locus is the shift-`gcd` locus for every `q, rho, k`) is finite evidence here; a proof would settle `E-FORCE`. `E-FORCE` for `rho != 0` in general, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-19, O3-force packet).** The note above is independently audited in [x10-o3-force-506-review.md](x10-o3-force-506-review.md) with [verify_506_x10_o3_force_audit.py](verify_506_x10_o3_force_audit.py) (written from scratch, no code shared with the packet verifier; default `OK` in about `85` s, `--long` about `110` s, `6/6` mutations caught; every finite count reproduced: `280` limit-locus cases with span certificates, `550` extended cases with `85` not locus-equal, the `84` bridge instances, the full census `40`/`44848`/`6414`/`0` primitive zeros). Four repairs are applied: the audited labels of M-IND/BRIDGE/TRANSFER (R-O3F-1), the unproved `d`-independence of the limit form (R-O3F-2), the ledger's item-2 sentence (R-O3F-3) and the ordered pair count (R-O3F-4). `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3F-1, R-O3F-2 (E-FORCE-K re-derived line by line and independently recomputed: the side conditions `D0 >= 2`, `1 <= k <= d-q`, `s > 4d`, `s <= L-q-1`, `k <= G-s-q`, `m > 6d` all hold at the `84` pinned instances and `E_s = -cut_A` as forms; its only chain inputs are the audited M-IND/BRIDGE/TRANSFER (R-O3DF-1) and G-DIFF-POS; LIMIT-REDUCTION is valid at fixed `d`, but the `d`-free reading of `L_s` is not proved -- M-IND moves `G` at fixed `d` only, and `d`-independence is COMPUTED (packet Block C2 `d in {q,2q,3q}`; audit scan `1120` slices at `q <= 6`, no dependence)); item 2 **PASS** (LIMIT-Z is labelled a conjecture and assumed nowhere; LIMIT-REDUCTION takes LIMIT-FORCE as a hypothesis); item 3 **PASS** (the low-`E` refutation recomputed from the definitional pair counts: `q = 8`, `d = 8`, `G = 57`, `k = 3`, `p = 10110110` is primitive, `E_1 = ... = E_7 = 0`, `E_8 = 1 != 0`); item 4 **PASS** (the whole census reproduced by an independent definitional engine: `40` instances, `44848` forms, `6414` zeros, `0` primitive, `1976`/`4438` by `rho`, histogram `{1:5398,2:562,3:454}`, `102`/`102` single-alternative failures, `0` disjunction violations, `max |Z| = 10`, `1080` ordered `k <-> G-k` pairs and `0` asymmetric; the ranges are not vacuous); item 5 **PASS** (the stratified disjunction is COMPUTED in the census and listed as a conjecture in the epistemic class, with its evidence separated from the proofs); item 6 **PASS** (E-FORCE for `rho != 0` OPEN, ROT-CLS-(1) for `h >= 2d` OPEN, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit, no repaired claim reintroduced); item 7 **PASS with caveats** (packet verifier rerun `--mutate`: `OK`, `30738` checks, `6/6` caught, `5` min; counts pinned, block failures fatal, exact equality not substring; four further statement-level mutations survive: `F`'s `s` range cut to `1..2`, removal of the `D:mind` side-condition check, `C2`'s `d`-equality replaced by `True`, and `B`'s locus equality weakened to a subset); item 8 **PASS with repair** R-O3F-1 (the O3-force paragraph is accurate and upgrades no label, but calls M-IND/BRIDGE/TRANSFER unaudited although R-O3DF-1 audited them); `O3` stays **OPEN**>>

**Progress and a proof of `d`-independence (2026-12-19, O3-limit packet; UNAUDITED).** The note [x10-o3-limit-506.md](x10-o3-limit-506.md) (exact verifier [verify_506_x10_o3_limit.py](verify_506_x10_o3_limit.py), `OK` `30793` checks in about `45` s default, `--mutate` `OK` with `8/8` semantic mutations caught, `--deep` `OK` `52507` checks, `12.8` MB peak) has **not been independently audited**. It closes the `d`-independence step recorded as COMPUTED in R-O3F-2. Theorem FULL `d-IND` is **PROVED**: for every `q >= 2`, `d = q D0`, `G >= 1`, `1 <= k < G`, `rho = G mod q`, `m = G+d` and `1 <= s <= G-k`, the defect forms at `m` and at `m+q` (the same `G`, `k`, `s`, with `d` replaced by `d+q`) are equal; by the three-run decomposition of `b` every piece changes by a window sum over a `q`-periodic sequence, the windows cover one period, and the total reduces to the reindexing identity `sum_c A(c)(p_{c-s}+p_{c+s}+A(c+s)) = 0` (exact in every case class). Consequently Corollary `L-IND` holds: `L_s(q,rho,k)` is independent of `d` (and of `G` by M-IND), so `LIMIT-FORCE` and `LIMIT-Z` are now `d`-free statements and Theorem LIMIT-REDUCTION no longer depends on a computed fact. A self-contained per-piece proof is given for `k >= q`, `1 <= s <= min(d,G-k)` (Theorem PARTIAL `d-IND`: `S'_{j+s} = S_{j-s}` is the `k`-shift, `b(j+q) = b(j)` on the middle run, every window is a full period); the cases `k < q` and `s > d` rest on the full theorem's reduction. `LIMIT-Z` stays a **CONJECTURE**: at `S = 2q` the zero set equals the shift-`gcd(q,k)` locus and both `cut_gcd(q,k)` and `cut_k` lie in the span for `q <= 9` (deep `10`), every `rho`, non-orbit `k <= 2q` (`408`/`570` cases, `0` primitive zeros; previously `q <= 8`), the `S0` maxima stay `1, 1, 2, 5, 4, 9, 9`, and the extended scan `q <= 6`, `k <= 10q` stays `550` cases with `85` locus inequalities at `S = 2q` and `0` primitive zeros. The obstruction is recorded exactly: no closed form for `L_s`; `L_s` is not translation invariant (so the `E-FORCE-0` circulant argument does not apply); `L_{s+q} != L_s` in general; the fixed-instance span statement is false for `k` near `G` (R-O3S-5); the low-`E` route is refuted. `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-19, O3-limit packet).** The note above is independently audited in [x10-o3-limit-506-review.md](x10-o3-limit-506-review.md) with [verify_506_x10_o3_limit_audit.py](verify_506_x10_o3_limit_audit.py) (written from scratch, no code shared with the packet verifier; default `OK` (`32937` checks) in about `90` s, `--deep` `OK` (`33747` checks), `--mutate` `5/5` caught, about `15` MB peak). Theorem FULL `d-IND` is re-derived line by line and independently recomputed: the decomposition is exact, the per-piece changes are the stated window sums, and the total is the reindexing identity which vanishes, so Corollary `L-IND` is proved and LIMIT-REDUCTION is `d`-free (R-O3F-2 is closed). Six repairs are applied: R-O3L-1 the per-piece window description of Sec. 2.2, R-O3L-2 the sign in the vanishing display, R-O3L-3 a parenthetical reindexing claim, R-O3L-4 the per-piece proof of Theorem PARTIAL `d-IND` (steps 2-4 fail; the theorem is kept as a special case of FULL `d-IND`), R-O3L-5 the range of the "in particular `E_s`" sentence, R-O3L-6 the translation-invariance counterexample. `LIMIT-Z` stays a **CONJECTURE**; the `S = 2q` scan is reproduced in full (`408` cases at `q <= 9`, `570` at `q <= 10`, locus equality, both span certificates, `0` primitive zeros), as are the `S0` maxima/range sets and the extended scan (`550` cases, `85` locus inequalities, `0` primitive zeros). `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

<<item 1 **PASS with repairs** R-O3L-1..3, R-O3L-5 (Theorem FULL `d-IND` re-derived line by line: the eight-piece decomposition is exact, `Delta(P1+P2)`, `Delta R_lin`, `Delta R_t2` and `Delta R_cb0` are the stated period sums, `Delta R_t1` is `[d,min(d+q,s))` of `W A`, `Delta R_b0c`/`Delta R_cc` are `[0,q)`, `[0,d+q-s)` or empty, and the total is `sum_c W(c)(p_{c-s+rho}+p_{c+s+k})`, verified as a form identity in all three case classes and in a `q > G-k` slice; the final reindexing vanishes; independently recomputed with `8388` comparisons and the exact case pins `7214/930/244`, plus a broader deterministic scan at `q <= 8` with no failure; LIMIT-REDUCTION is now `d`-free, so R-O3F-2 is closed); item 2 **PASS with repair** R-O3L-4 (the range `k >= q`, `s <= min(d,G-k)` is correct and the theorem is true as a special case of FULL `d-IND`, but the per-piece proof is **not valid as written**: step 2's `S_{j-s} = pb(j-s)` fails for `j < s`, step 3's `b(j+q) = b(j)` needs `k = rho (mod q)`, and step 4's `pb(j+s) = pb(j-s+k)` needs `2s = k (mod q)` -- the audit verifier counts `408` and `604` failures among `992` comparisons -- so the self-contained claim is withdrawn); item 3 **PASS** (`L-IND` is the correct composition of FULL `d-IND` with the audited M-IND at `G >= s+q+k`; `11088` slices at `q <= 8`, `d in {2q,3q,4q}`, `s <= 2q` reproduced); item 4 **PASS** (`LIMIT-Z` is a labelled conjecture and is assumed nowhere; LIMIT-REDUCTION takes LIMIT-FORCE as a hypothesis); item 5 **PASS** (the exact evidence is reproduced in full: `408` cases at `q <= 9` and `570` at `q <= 10`, every rho and non-orbit `k <= 2q`, with locus equality, `cut_g` and `cut_k` in span, `0` primitive zeros and `|locus| = 2^g`; the `S0` maxima `1,1,2,5,4,9,9` and range sets; the extended scan `550` cases, `85` locus inequalities at `S = 2q`, `0` primitive zeros, extra zeros `0101`/`1010`; the ranges are not vacuous); item 6 **PASS with repairs** R-O3L-1..3 (the three case classes partition the possibilities and each occurs, the pins are asserted, and the total identity holds in every class; the prose window description of `R_t1`, the `S(s+rho-k)` display and the `F(c-s)+A(c+s)` parenthetical were wrong and are narrowed); item 7 **PASS with repair** R-O3L-6 (all earlier failed approaches are recorded as failed and none is used; the translation-invariance example was wrong -- corrected to `q=4`, `rho=1`, `k=2`, `L_1`: coefficient `4` on `p_0p_2` vs `3` on `p_1p_3` -- while the `539/1024` non-periodicity count is reproduced); item 8 **PASS** (`E-FORCE` for `rho != 0` OPEN, `ROT-CLS-(1)` for `h >= 2d` OPEN, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit, no repaired claim reintroduced); item 9 **PASS with caveats** (packet verifier rerun: default `OK` `30793`, `--mutate` `OK` `1541` checks `8/8`, `--deep` `OK` `52507`; counts pinned and asserted, every block failure fatal, exact equality not substring; further mutations: semantic ones are caught, statement weakenings survive by construction, and the mutation-target list is self-referential so a removed target is not detected); item 10 **PASS** (the O3-limit paragraph states the counts I reproduce, is labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN`); `O3` stays **OPEN**>>

**Progress on `LIMIT-Z` for `rho != 0`: an explicit `cut_k` certificate and the containment half proved (2026-12-19, O3-limitz packet; UNAUDITED).** The note [x10-o3-limitz-506.md](x10-o3-limitz-506.md) (exact verifier [verify_506_x10_o3_limitz.py](verify_506_x10_o3_limitz.py), `OK` `9784` checks in about `17` s default, `--deep` `OK` `17915` checks, `--mutate` `6/6` semantic mutations caught, about `15` MB peak) has **not been independently audited**. Theorem TAIL-CUT is **PROVED**: for every `q >= 2`, `rho in [0,q)`, `k >= 1`, `D0 >= 2` with `d = q D0 >= q+k`, and every `s >= 4d+1` with `s = rho (mod q)`, the `d`-free limit form satisfies `L_s(q,rho,k) = -cut_k` as quadratic forms modulo `p_i^2-p_i` -- an explicit one-term multiplier family for `cut_k` (no closed form for `L_s` is needed). The proof is the audited BRIDGE (R-O3DF-1) plus the audited M-IND (R-O3DF-1) plus the audited `L-IND` (R-O3L) at the instance `G' = s+d`; the R-O3S-3 range obstruction is removed by choosing `d >= q+k`, which `L-IND` allows. Consequently the limit zero set is **contained in the shift-`gcd(q,k)` locus** (Corollary LIMIT-CONTAIN; `LIMIT-FORCE(q,rho,k,S0)` with explicit `S0 <= 4d+q`), so `E-FORCE` is **PROVED** at every instance with `S0 <= L-q-1` and `G >= S0+q+k` (Corollary E-FORCE-RANGE via LIMIT-REDUCTION) and `ROT-CLS-(1)` for every `h` at the same instances (Corollary ROT-CLS-RANGE via EFORCE-ROTCLS), including `h >= 2d` whenever `L >= S0+q+1`. `LIMIT-Z` in full (zero set = locus) stays a **CONJECTURE**: the reverse inclusion is COMPUTED exact for `q <= 7`, `k <= 2q`, `s <= 6q` (deep `q <= 8`, `k <= 3q`, `s <= 8q`), and the eventual `q`-periodicity of `L_s` is COMPUTED (stabilization index at most `3q-1` in the deep scan). `E-FORCE` for `rho != 0` at every instance, `ROT-CLS-(1)` for `h >= 2d` at every instance and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-19, O3-limitz packet).** The note above is independently audited in [x10-o3-limitz-506-review.md](x10-o3-limitz-506-review.md) §0 with [verify_506_x10_o3_limitz_audit.py](verify_506_x10_o3_limitz_audit.py) (written from scratch, no code shared with the packet verifier; definitional `c = 2` engine, exact rational forms; default `OK` (`62506` checks) in about `6` s, `--long` about `18` s, `14.4` MB peak). Theorem TAIL-CUT and the explicit `cut_k` multiplier family are confirmed, as are the containment half of `LIMIT-Z`, `LIMIT-FORCE` with `S0 <= 4d+q`, and the `E-FORCE`/`ROT-CLS-(1)` range corollaries. Four repairs are applied to the note: R-O3LZ-1 (the `h >= 2d` inference needs `d >= q+k` at the instance; counterexample `(q,d,k,h,L) = (4,4,21,8,122)`), R-O3LZ-2 (the prefix equality does not follow from LIMIT-CONTAIN; only the reverse inclusion is computed), R-O3LZ-3 (the `539`/`1024` count is not R-O3L-6's), R-O3LZ-4 (the packet verifier's Block C uses `S0` for a `rho` that is not the instance's). `LIMIT-Z` stays a CONJECTURE; `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

AUDIT-STATUS: <<item 1 **PASS** (Theorem TAIL-CUT re-derived and independently recomputed definitionally at `324` instances with every side condition, `324` M-IND steps and `324` `L-IND` steps; the packet's `1120` Block A instances reproduced exactly; the `d >= q+k` choice is legitimate because `L_s` is `d`-free by R-O3L, and it removes the R-O3S-3 obstruction without the removed `d`-step periodicity; the Sec. 2.4 witness is exact `L_25(100) = -3 != -2 = -cut_5(100)`); item 2 **PASS with repair** R-O3LZ-1 (LIMIT-CONTAIN, `S0 <= 4d+q`, LIMIT-FORCE, E-FORCE-RANGE by the `d`-free LIMIT-REDUCTION and ROT-CLS-RANGE by EFORCE-ROTCLS are correct and independently scanned: `140` containment cases with `416` zeros all `k`-invariant and `0` primitive, `56` in-range `E-FORCE`/`ROT-CLS` instances with the instance's own `rho` and `0` failures, and the packet pins `273`/`714` and `(20,216,0,0)` reproduced; but the `h >= 2d` inference needs `d >= q+k`: `q = 4`, `d = 4`, `k = 21`, `h = 8`, `L = 122` has `h >= 2d`, `L >= S0+q+1 = 119`, `S0 = 114`, yet `G = 126 < 139 = S0+q+k`); item 3 **PASS with repairs** R-O3LZ-2, R-O3LZ-3 (`LIMIT-Z` stays a CONJECTURE assumed nowhere; the reverse inclusion is COMPUTED exact, non-vacuous, reproduced at `q <= 7` `S = 7q` and with the packet's exact pins `16656` checks, `s0` maxima `1,5,7,9,11,13`, `125` early mismatches; but LIMIT-CONTAIN does not give the prefix equality -- an independent scan finds it true at `S = 6q` in `182` packet cases and `110` cases at `q <= 6`, a separate finite statement -- and the `539`/`1024` count is not R-O3L-6's); item 4 **PASS** (the reverse inclusion is not claimed; the uncertified cut-window/slip analysis is documented); item 5 **PASS** (no closed form claimed; the uncertified reverse inclusion is unused; the Fourier/circulant, swap-symmetry, per-piece `d`-step, low-`E` and fixed-instance span obstructions stay recorded and unused); item 6 **PASS** (`LIMIT-Z` a conjecture, `c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/sorry/admit, no removed claim reintroduced); item 7 **PASS with caveats** R-O3LZ-4 (default `OK` `9784`, `--mutate` `6/6`, `--deep` `OK` `17915`; counts pinned, failures fatal, exact parsing, non-vacuous -- every packet pin reproduced by the independent engine; further statement-level mutations survive only when they remove or weaken a check or shift an invariant quantity; Block C's range assertions use `S0` for a `rho` that is not the instance's); item 8 **PASS with repair** (the entry is accurate, was labelled UNAUDITED, upgrades no label, `E16` stays OPEN; R-O3LZ-1 is propagated here and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

**Reverse inclusion of `LIMIT-Z` proved: the limit zero set is exactly the shift-`gcd` locus, and `E-FORCE`/`ROT-CLS-(1)` follow on an explicit instance range (2026-12-19, O3-revz packet; UNAUDITED).** The note [x10-o3-revz-506.md](x10-o3-revz-506.md) (exact verifier [verify_506_x10_o3_revz.py](verify_506_x10_o3_revz.py), `OK` `928261` checks in about `19` s default, `--mutate` `OK` `928270` checks with `8/8` semantic mutations caught, about `13` MB peak) has **not been independently audited**. Theorem REV-Z is **PROVED**: for every `q >= 2`, `rho in [0,q)`, `k >= 1`, `s >= 1` and every word of the shift-`gcd(q,k)` locus, the limit form `L_s(q,rho,k)` vanishes. The proof is an exact junction decomposition at `d = q`: with `B(a) = p_{a+rho} - p_a`, the defect splits as `D_s = L1(s) + L2(s)` for `1 <= s <= G-k`, where the start junction `L1` vanishes for every `p` (Lemma START-JUNCTION) and the end junction `L2` vanishes at the locus (Lemma END-JUNCTION, reduced to the `g`-periodic bracket identity `sum_a B(a)(p_{a-s}+p_{a+s}) + sum_a B(a)B(a+s) = 0`). Hence `D_s = 0` for `1 <= s <= G-k` at the locus (Theorem DEFECT-LOCUS), and `L_s(p) = 0` for every `s` by choosing `G >= s+q+k`. With the audited containment (Corollary LIMIT-CONTAIN of [x10-o3-limitz-506.md](x10-o3-limitz-506.md) §3.1), **`LIMIT-Z` is PROVED for every `q, rho, k`** (Theorem LIMIT-Z, [x10-o3-revz-506.md](x10-o3-revz-506.md) §4.2): the common zero set of all `L_s` is exactly the shift-`gcd` locus. Consequently **`E-FORCE` is PROVED** at every admissible instance with non-orbit `k` and `G >= q+k+1` (Corollary E-FORCE-ALL, by `LIMIT-REDUCTION` with `S0 = 1`) and **`ROT-CLS-(1)` for every `h`** at the same instances (Corollary ROTCLS-ALL by `EFORCE-ROTCLS`), including every `h >= 2d`. The exact remainder is `k in [G-q+1, G-1]` (`G-k in [1,q-1]`), where the reduction condition fails; it stays **OPEN**. `E-FORCE` for that remainder, the other O3 leaves and `c = 3` stay OPEN. (Repair R-O3RZ-1/R-O3RZ-2 after audit: the `S0 = 1` step is invalid -- `LIMIT-FORCE(q,rho,k,1)` is false -- so the `E-FORCE`/`ROT-CLS-(1)` consequences hold only for an `S0` that fits the instance, and `h >= 2d` is not established; the `LIMIT-Z` part is confirmed.) **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-19, O3-revz packet).** The note above is independently audited in [x10-o3-revz-506-review.md](x10-o3-revz-506-review.md) §0 with [verify_506_x10_o3_revz_audit.py](verify_506_x10_o3_revz_audit.py) (written from scratch, no code shared with the packet verifier; bitmask pair-count engine, exact Moebius form coefficients; default `OK` (`571577` checks) in about `30` s, `--mutate` `OK` (`571584` checks, `6/6` caught), `15.2` MB peak). The defect split at `d = q`, Lemma START-JUNCTION, Lemma END-JUNCTION (at the locus, with the `g`-periodic bracket checked exactly), Theorem DEFECT-LOCUS on exactly the window `1 <= s <= G-k` (sharp), Theorem REV-Z and Theorem LIMIT-Z (both inclusions) are confirmed. Two repairs are applied: R-O3RZ-1 (Corollary E-FORCE-ALL's `S0 = 1` step is invalid because `LIMIT-FORCE(q,rho,k,1)` is false: `q = 4`, `rho = 2`, `k = 1`, `p = 0011` has `L_1 = 0`; the corollary holds only in the `S0`-conditioned form) and R-O3RZ-2 (Corollary ROTCLS-ALL inherits it; `h >= 2d` is not established). `LIMIT-Z` is now proved for every `q, rho, k`; `E-FORCE` for `rho != 0` at every instance, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

AUDIT-STATUS: <<item 1 **PASS** (the split at `d = q` re-derived from `C2-DEFECT`: the run structure `b_j = B(j)` on `[0,q)`, `0` on `[q,m-k)`, `-B(-r)` at `m-r`, the slip identities `w_{(j-s) mod m} = p_{j-s} + [j<s]B(j-s)` and its `j+s` twin, `Q_s` split into start-start / end-end / cross with the cross pairs absent exactly for `s <= G-k`, and the `R_t1`/`R_t2` signs; verified with an independent engine at `15644` split instances, every piece against the definitional pair count; Lemma START-JUNCTION re-derived (`P(-s) = P(s)`, the two `B-B` sums are `P(s)`) and checked as an identity of forms for `q <= 8`, every `rho`, `s <= 3q`); item 2 **PASS** (Lemma END-JUNCTION re-derived: at the locus `p` and `B` are `g`-periodic, so each `r`-sum is `K = k/g` times one period, the two `P` terms cancel, and the remainder is the `g`-periodic bracket, zero by the same `S'-symmetry` argument; the bracket identity is checked as a form for `g <= 8`, and the off-locus witness `(q,k,rho,s,p) = (2,1,1,1,01)` reads `1`); item 3 **PASS** (Theorem DEFECT-LOCUS follows from items 1-2; the window `1 <= s <= G-k` is exactly the range the proof covers and is sharp: at `q = 2`, `k = 2`, `rho = 1`, `G = 13`, `p = 10`, `D_12 = 1` while every `s <= G-k = 11` vanishes; independently `109692` in-window evaluations plus `126` edge evaluations at `k in {G-1,G-2}`); item 4 **PASS** (Theorem REV-Z: for `G >= s+q+k` both `s` and `s+q` lie in the window, so `D_s = D_{s+q} = 0` and `E_s = L_s` by the audited `L-IND`; no periodicity, closed form or translation invariance is used; independently `12128` definitional evaluations at the least admissible `G`); item 5 **PASS** (Theorem LIMIT-Z: reverse inclusion is REV-Z, containment is the audited Corollary LIMIT-CONTAIN for `q ∤ k` and trivial for `q | k`, `g = q`; the scopes are compatible -- REV-Z needs no admissibility, LIMIT-CONTAIN needs `d >= q+k` which exists because `L_s` is `d`-free -- and no range condition is dropped); item 6 **PASS with repair** R-O3RZ-1 (the arithmetic `S0 = 1 <= L-q-1` is automatic since `q <= d <= h = m-L` gives `L-q-1 >= 2m/3-1 >= 1`, and `G >= q+k+1` is exactly `G >= S0+q+k` at `S0 = 1`; but `LIMIT-FORCE(q,rho,k,1)` is **FALSE**: at `q = 4`, `rho = 2`, `k = 1`, `p = 0011` (primitive, `k` non-orbit) one has `L_1(p) = 0`, and `(q,d,G,L) = (4,8,46,46)` is admissible and inside the claimed range; the audited TAIL-CUT certificate does not always fit either: at `q = 4`, `rho = 2`, `k = 29`, `G = 46` it needs `S0 = 146 > 13 = G-q-k`; the corollary is narrowed to the `S0`-conditioned statement, and its conclusion, while it held in every direct scan here, is not proved); item 7 **PASS with repair** R-O3RZ-2 (ROTCLS-ALL is derived from E-FORCE-ALL through the audited EFORCE-ROTCLS, so R-O3RZ-1 invalidates it; `h = m-L` is fixed at an instance, so the claim is a family statement over admissible `L`, and the `h >= 2d` part is not established; a direct scan of `34` `h >= 2d` instances with `320` primitive points found `0` E-system zeros and `0` lag-valid words); item 8 **PASS** (the note keeps `k in [G-q+1, G-1]`, `G-k in [1,q-1]`, OPEN: `k = G-q` is an orbit, LIMIT-REDUCTION has no positive `S0` there, E-FORCE-K does not reach it, the `k <-> G-k` symmetry is only computed and the fixed-instance span fails for `k` near `G` (R-O3S-5); no claim is made there); item 9 **PASS** (`c = 3` not started, O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/sorry/admit, no repaired claim reintroduced -- the `d`-step periodicity, the per-piece proof, the strong containment and the fixed-instance span all stay removed or unused); item 10 **PASS** (packet verifier rerun: default `OK` `928261`, `--mutate` `OK` `928270` with `8/8` caught, about `15` s, `14.5` MB; every count is an `expect` against `PINS`, `check` raises and `main` returns nonzero, all decisions are exact equalities with no substring test; non-vacuous: the independent engine reproduces Block B `357984`, checks the Block C bracket as a form identity in the same `408` cases the packet evaluates at `52212` points, and reproduces the whole Block G family `1553` instances / `32910` primitive words / `0` E-system zeros / `0` lag-valid; further mutations on copies: every semantic mutation is caught (`G` E-range and lag-range narrowed, primitive filter dropped, `E` sign flipped, `D` window narrowed, `E`/`A`/`C` ranges narrowed, `B` locus filter dropped, `F` prefix cut, `L1` range, `L2` quadratic term, `least_G` one step down), and only removals or weakenings of checks survive, as in every verifier of this chain); item 11 **PASS with repair** (the O3 paragraph is accurate on the reproduced figures, was labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN` and O3 stays `OPEN`; R-O3RZ-1 and R-O3RZ-2 are propagated and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

**Progress and a precise obstruction (2026-12-19, O3-s0 packet; UNAUDITED).** The note [x10-o3-s0-506.md](x10-o3-s0-506.md) (exact verifier [verify_506_x10_o3_s0.py](verify_506_x10_o3_s0.py), `OK` about `12` s default, `37` s with `--deep`, `7/7` semantic mutations caught, a few MB peak) has **not been independently audited**. It attacks the remainder `G-k in [1,q-1]` of `E-FORCE`. (1) `S0(q,rho,k)` depends only on `(q,rho,k)` (M-IND, L-IND), and the audited TAIL-CUT gives the explicit bound `S0 <= 4q*ceil((k+q)/q)+q <= 4k+9q` for `q ∤ k` (PROVED here, using CUT-A-KERNEL); no bound in terms of `G` exists. (2) **No `S0` bound can close the remainder**: there `G-q-k <= -1`, so LIMIT-REDUCTION's side condition `G >= S0+q+k` fails for every `S0 >= 1` (PROVED, exact arithmetic). (3) Theorem LOCUS-ZERO is **PROVED**: a binary `q`-periodic `p` invariant under both `k` and `G-k` has `z = rot_k(P) = P` and `b = 0`, hence `D_s = 0` for every `s` and `p` lies in every `Z_L`. (4) The converses are COMPUTED exact and stay CONJECTURES: at `L = G` the zero set is exactly `locus(gcd(q,k,G-k))` (`1080/1080` cases at `q <= 6`, `D0 <= 2`), at every `L` it is contained in `locus(gcd(q,k)) union locus(gcd(q,G-k))` (`2699/2699`), and the `k <-> G-k` symmetry holds (`2699` pairs, `0` asymmetric, extending the `1080` ordered pairs of the O3-force entry); `0` of `6414` zeros is primitive. (5) The reversal route is **REFUTED** exactly (`q = 3`, `d = 3`, `G = 22`, `k = 2`, `p = 100`, `s = 1`: `E_1 = -2` at `k` vs `-1` at `G-k` on `rev p`), and the `E` sequences are not permutations of each other (`15` comparisons with `k != G-k`, `0` equal multisets). (6) `E-FORCE` without `S0 = 1` is **PROVED** on a second range (Corollary E-FORCE-TAIL): at `L >= S_TAIL+q+1` and `G >= S_TAIL+q+k` with `S_TAIL = 4q*ceil((k+q)/q)+q`, by LIMIT-REDUCTION and EFORCE-ROTCLS. `E-FORCE` at the remainder, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay **OPEN**. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-19, O3-s0 packet).** The note above is independently audited in [x10-o3-s0-506-review.md](x10-o3-s0-506-review.md) with [verify_506_x10_o3_s0_audit.py](verify_506_x10_o3_s0_audit.py) (written from scratch, no code shared with the packet verifier; bit-mask shift-distance engine, default `OK` in about `8` s, `--deep` `OK` in about `20` s, `18.6` MB peak). Lemma S0-FREE, Theorem S0-BOUND, Proposition REMAINDER-UNREACHABLE, Theorem LOCUS-ZERO and Corollary E-FORCE-TAIL are confirmed, and every finite count is reproduced exactly (`5056`, `592`, `1324`, `2699`, `1080`, `2748`, `6414`). Six repairs are applied to the note: R-O3S0-1 the exact remainder set also needs `q ∤ k`; R-O3S0-2 the `q = 3`, `k = 8` example (`1` at `rho = 0, 1`, `7` at `rho = 2`); R-O3S0-3 the reversal boundary shift `c ≡ -r (mod d)`; R-O3S0-4 the `6414` zeros are the all-`L` total (`2476` at `L = G`); R-O3S0-5 the `--deep` `B-E` counts and the zero count are not pinned by the packet verifier; R-O3S0-6 the `L >= S_TAIL+q+1` condition of E-FORCE-TAIL. `E-FORCE` at the remainder, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (S0-FREE re-derived: `LIMIT-FORCE` is a predicate on `q`-periodic words, so the least `S0` is a function of `(q,rho,k)`; independently, `S0` is identical over `d in {q,2q,3q}` and three `G` classes in `60` default / `120` deep cases, with `E_s = L_s` asserted for every `s <= G-q-k`; no hidden `G`-dependence); item 2 **PASS with repair** R-O3S0-2 (S0-BOUND re-derived from the audited TAIL-CUT at `d0 = q ceil((q+k)/q)`, `s0` the least `s >= 4d0+1` with `s = rho (mod q)`: `L_{s0} = -cut_k` reproduced exactly in `120` cases at `q <= 5`, `S0 <= s0` at `q <= 5` with maxima `4,7,10,13`, and `4d0+q <= 4k+9q-4 < 4k+9q`; the `q = 3`, `k = 8` example is `1` only at `rho = 0,1` and `7` at `rho = 2`); item 3 **PASS with repair** R-O3S0-1 (REMAINDER-UNREACHABLE is exact: `G-q-k = t-q <= -1`, so no `S0 >= 1` satisfies `G >= S0+q+k`, and `k = G-q` is an orbit; but the exact remainder set also needs `q ∤ k`: `k in [G-q+1,G-1]` with `q ∤ k`, equivalently `G-k in [1,q-1]` and `q ∤ k`, since at `q = 3`, `G = 22` the word `k = 21` is an orbit in the range); item 4 **PASS** (the symmetry is exactly COMPUTED, not proved: the packet's `1324` default / `2699` deep `(k,G-k)` pairs are reproduced with `0` asymmetric; `30`/`45` are self-pairs `k = G-k`, and `10`/`62` pairs have `Z` a proper subset of `locus(g12)` -- the other equalities are between identical locus sets -- so the label COMPUTED is right and the evidence is thin but non-vacuous); item 5 **PASS with repair** R-O3S0-4 (Z-G-LOCUS is labelled a CONJECTURE and reproduced: `592/592` default, `1080/1080` deep at `L = G`; but the `6414` zeros quoted as evidence for `Z_G` are the all-`L` total: `Z_G` has `1224` default / `2476` deep zeros, all non-primitive); item 6 **PASS** (Z-UNION is labelled a CONJECTURE and reproduced exactly: `1324/1324` default, `2699/2699` deep; it is never used as proved); item 7 **PASS** (LOCUS-ZERO re-derived line by line: `g12 | G` and `g12 | rho`, so `Delta = 0`, `z = rot_k(P) = P` by the two shifts, `b = 0` from `q | d`, hence `D_s = 0`; independently `1224`/`2476` (case, locus word) checks with `z = P`, `b = 0`, every `D_s = 0`, and the converses `{b = 0} = locus(g12)` and the full `D`-system `= locus` in `592` cases); item 8 **PASS with repair** R-O3S0-3 (the witness is exact: at `q = 3`, `d = 3`, `G = 22`, `k = 2`, `p = 100`, `s = 1`, `E_1 = -2` at `k` and `-1` at `G-k` on `rev p = 001`; `r = m mod d = 1`, and `rev(w)` is the prefix of `rev(u)^infty` shifted by `c ≡ -r (mod d)`, verified in `4080` cases, while `d-r+1` works only in `128` degenerate cases; `d | m` implies `rho = 0` but not conversely, and at `r = 0` the reversal identity holds in `2208` checks); item 9 **PASS with repair** R-O3S0-6 (E-FORCE-TAIL is a correct consequence of S0-BOUND, LIMIT-REDUCTION and EFORCE-ROTCLS; `S0 <= S_TAIL` in `120` cases; the range is non-vacuous with `k > d-q` (e.g. `q = 2`, `d = 12`, `G = 74`, `L = 72`, `k = 11`) and `15` in-range instances were scanned directly for E-FORCE and ROT-CLS with `0` failures; it does not reach the remainder; the Corollary also needs `L >= S_TAIL+q+1`, missing in the verdict row and the gap map); item 10 **PASS** (`O3` OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit; `E-FORCE` at the remainder and `ROT-CLS-(1)` for `h >= 2d` stay OPEN, `c = 3` not started; no removed claim reintroduced -- `LIMIT-FORCE(1)` is explicitly recorded false (R-O3RZ-1) and R-O3S-5 is recorded); item 11 **PASS with repair** R-O3S0-5 (packet verifier rerun: default `OK` in `10.4` s, `--deep` `OK` in `40.6` s, `--mutate` `7/7` caught, `12.9` MB peak; every default count is pinned or asserted except the all-`L` zero count, but the `--deep` `B-E` counts and the all-`L` zero count are NOT asserted: narrowing the deep range to `q <= 5` still prints `OK`, and extending the `E` range by one form changes the zero count without failing; of `23` further mutations, `7` are caught and `16` survive, all either check removals, mutations indistinguishable on the scanned range (including the `E` sign, whose zero sets coincide there), or changes to unpinned counts); item 12 **PASS with repair** R-O3S0-6 (the O3-s0 entry states the reproduced counts, is labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN`; the E-FORCE-TAIL range needs `L >= S_TAIL+q+1`, and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

**Progress and an exact obstruction (2026-12-19, O3-zglocus packet; UNAUDITED).** The note [x10-o3-zglocus-506.md](x10-o3-zglocus-506.md) (exact verifier [verify_506_x10_o3_zglocus.py](verify_506_x10_o3_zglocus.py), `OK` about `18` s default, `90` s with `--deep`, `9/9` semantic mutations caught, `15` MB peak) has **not** been independently audited. It attacks `Z-G-LOCUS` at `L = G`, `q ∤ m`, `c = 2`, by the ideal-membership route. (1) Theorem IDEAL-EQUIV is **PROVED**: in the Boolean quotient `Q[p]/(p_i^2-p_i)` the ideal generated by the `E_s` is exactly the ideal of functions vanishing on `Z_L`, so `cut_g` lies in it iff `Z_L <= locus(g)`; hence an ideal certificate for `cut_{g12}` is **equivalent** to `Z-G-LOCUS`, not a weaker sufficient condition (Corollary EQUIV-ROUTE). (2) Theorem Z-RHO0 is **PROVED**: at `rho = 0`, for every admissible `L`, `Z_L = locus(gcd(q,k)) = locus(g12)`, by re-deriving the audited `E-FORCE-0` circulant argument (`E_s = -R(s)` for `1 <= s <= q-1`, `R` the `e`-autocorrelation, then `R(0) = 0` and `e = 0`) plus LOCUS-ZERO; consequently `q = 2` is **complete** (Corollary Q2-COMPLETE: every non-orbit `k` forces `G` even). (3) At `L = G`, `cut_{g12}` admits an exact certificate with multiplier degree `<= 2` at every one of the `1080` deep-family instances (`1044` at degree `0`, `36` at degree `2`, `0` at degree `1`; the degree-2 cases all have `min(k,G-k) in {2,3}`), with four certificates pinned coefficient by coefficient and re-evaluated at every binary `p` (COMPUTED exact). (4) Theorem TRANSFER-LOW is **PROVED**: a certificate using only `s <= G-q-k` stays valid at every `G' = G (mod q)`, `G' >= G`, by M-IND, since `g12` depends only on `(q,k,rho)`; `476` of the `592` default classes have such a certificate and are verified at `G+q`, `60` are the remainder `G-k in [1,q-1]` with no stable forms, `56` have stable support but no degree-2 certificate (COMPUTED exact). (5) The deep `B-E` counts and the all-`L` zero total are now **pinned in both modes** in the packet verifier (`B 592/1080`, `C/D/E 1324/2699`, zeros `2748`/`6414` with `1224`/`2476` at `L = G` and `0` primitive), closing R-O3S0-5. `Z-G-LOCUS` and `Z-UNION` stay **CONJECTURES** for `rho != 0`/general `L`, the `k <-> G-k` symmetry stays unproved for `L < G`, `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay OPEN, and `c = 3` is not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-19, O3-zglocus packet).** The note above is independently audited in [x10-o3-zglocus-506-review.md](x10-o3-zglocus-506-review.md) with [verify_506_x10_o3_zglocus_audit.py](verify_506_x10_o3_zglocus_audit.py) (written from scratch, no code shared with the packet verifier; default `OK` in about `17` s, `--deep` `OK` in about `157` s, `--mutate` `8/8`, `15` MB peak). Every scanned count is reproduced exactly (`592`, `1080`, `1324`, `2699`, `2748`, `6414`, `1224`, `2476`, `0` primitive, the per-`q` certificate table `1080 = 1044+36`, `476/60/56`), the four pinned certificates reproduce coefficient by coefficient with every single-coefficient change detected, `rho = 0` is checked at every admissible `L`, and the two R-O3S0-5 survivors are now caught. Four repairs are applied: R-O3ZG-1 the `q = 4` degree-2 parenthetical is one-directional (`24` instances have `min(k,G-k) in {2,3}`, `8` are degree-2), R-O3ZG-2 the R-O3S-5 citation is narrowed (it records `cut_A` span failures), R-O3ZG-3 "fraction-free" is corrected to exact rational elimination, R-O3ZG-4 the verifier docstring says nine mutations. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (Theorem IDEAL-EQUIV re-derived: in the product of fields every ideal is a product of `0`'s and fields, so the ideal generated by the `E_s` is exactly `I(Z_L)`; `cut_g` is a sum of squares vanishing exactly on `locus(g)`, so `cut_g in (E_s)` iff `Z_L ⊆ locus(g)`, and `I = (p_i - p_{i+g})` iff `Z_L = locus(g)`; Corollary EQUIV-ROUTE is correct; independently corroborated at `104` default / `114` deep instances (every `q <= 5`/`6`, both `D0`, every `rho`, two non-orbit `k`, both ends of the `L` range) by closing the `E_s` span under multiplication by the coordinates: the ideal has dimension `2^q - |Z_L|` and `cut_g` is in it iff `Z_L ⊆ locus(g)` for every `g | q`; the note claims no proof of `Z_G ⊆ locus(g12)` -- verdict rows 9-10 are OPEN and the `PROVED` labels are only IDEAL-EQUIV, EQUIV-ROUTE, Z-RHO0, Q2-COMPLETE, TRANSFER-LOW); item 2 **PASS with repair** R-O3ZG-1, R-O3ZG-2, R-O3ZG-3 (the per-`q` certificate table is reproduced exactly by an independent engine -- `20/80/178/314/488`, `1044` at degree `0`, `36` at degree `2`, `0` at degree `1`; all four pins reproduce coefficient by coefficient by the audit's own elimination -- `1`+`2`+`14`+`43` coefficients -- each identity is exact at every `p` and every `60` single-coefficient change is detected; the first degree-2 family instance of every `q` is extracted constructively and re-evaluated; the `q = 4` biconditional is false -- `24` instances have `min(k,G-k) in {2,3}`, only `8` are degree-2 -- and is narrowed, the R-O3S-5 sentence is narrowed to the `cut_A` target, and "fraction-free" is corrected); item 3 **PASS** (Z-RHO0 re-derived line by line: at `rho = 0` the linear part cancels and the quadratic window is one period, `E_s = -R(s)` for `1 <= s <= q-1`; the circulant is `R(0) I` with eigenvalues `|hat e(omega)|^2 >= 0`, at `omega = 1` it is `(sum e)^2 = 0`, hence `R(0) = sum e^2 = 0`, `e = 0` and `p` is `k`-invariant; the converse is LOCUS-ZERO; independently `E' = -2R(s)` at every `p` and `Z_L = locus(gcd(q,k))` at EVERY admissible `L` (`200`/`300` instances, `13840`/`45840` checks), and the `L >= 2q` scope is automatic in the regime; Q2-COMPLETE is correct -- at `q = 2` a non-orbit `k` forces `G` even); item 4 **PASS** (every `--deep` `B-E` count, the all-`L` zero total, `L = G`, primitive zeros, `L` values and instance count are in `PINS` and `pin`ned in both modes: `592`/`1080`, `1324`/`2699`, `2748`/`6414`, `1224`/`2476`, `0`, `55`/`87`, `28`/`40`; reproduced exactly; the two R-O3S0-5 survivors are caught -- deep range narrowed to `q <= 5` fails, `E` range +1 fails in deep (`6286 != 6414`) and default -- as are `D0 <= 1` and a changed deep pin, closing R-O3S0-5); item 5 **PASS** (Z-UNION is a CONJECTURE and the symmetry for `L < G` is OPEN; both are PROVED only at `rho = 0` and `q = 2`; no conjecture is labelled proved; reproduced `1324/1324`, `2699/2699`, `0` asymmetric); item 6 **PASS** (O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean file touched so no axiom/sorry/admit, no repaired claim reintroduced -- the reversal route is cited refuted, M-IND is used only in its proved range, LIMIT-FORCE(1) is not used); item 7 **PASS with repair** R-O3ZG-4 (packet verifier rerun: default `OK` `18` s, `--deep` `OK` `149` s, `--mutate` `OK` `9/9`, `15` MB; every count pinned or asserted, failures fatal, exact argument parsing, no substring test; `27` further mutations, `15` caught, `12` survived, all survivors check removals or count-preserving weakenings -- the `B` equality and the `H` equality are not distinguished from inclusions by the pins alone, and `M-IND` holds at `G+2q` too -- which the independent verifier covers by checking the exact predicates; the docstring's "eight" is corrected to nine); item 8 **PASS with repair** R-O3ZG-1 (the O3 paragraph is accurate on every reproduced figure except the `q = 4` biconditional, now narrowed, is labelled `UNAUDITED`, and upgrades no label -- O3 stays OPEN; the added NOTE line changes no label); `O3` stays **OPEN**>>

**Progress, a new proof and a refutation (2026-12-20, O3-sym packet; UNAUDITED).** The note [x10-o3-sym-506.md](x10-o3-sym-506.md) (exact verifier [verify_506_x10_o3_sym.py](verify_506_x10_o3_sym.py), `OK` about `45` s default, `146` s with `--deep`, `10/10` semantic mutations caught, `15.7` MB peak) has **not been independently audited**. It attacks the `k <-> G-k` symmetry at `L = G` and `Z-UNION` for `L < G`. (1) Lemma ID-D is **PROVED**: `D(x) = b(x) b(x^{-1})` in `Z[x,x^{-1}]/(x^m+1)`; its corollary D-M is `D_m = -sum_t b_t^2`. (2) Theorem D-ZERO is **PROVED**: the full `D`-system (`D_s = 0` for every `s`) is equivalent to `b = 0`, equivalent to `minperiod(p) | gcd(q,k,G)`, so its zero set is exactly `locus(g12)`, independent of `L`; the `D`-system zero set is therefore trivially symmetric in `k <-> G-k`. (3) By LOCUS-ZERO and D-ZERO, `Z-G-LOCUS` at `L = G` is exactly `E => D` at `L = G`, and the symmetry at `L = G` follows from it (Corollary SYM-RED; the converse is not claimed). (4) Lemma COMP-INV is **PROVED** (`p -> 1-p` preserves every `Z_L`), while rotation closure is **REFUTED** exactly at `q = 6` (`12` of `1364` words of `Z_lmin`; first witness `(q,d,rho,G,L,k,p) = (6,6,2,38,37,3,001001)`, `rot(p) = 100100` not in `Z_37`); it held at `q <= 5`. (5) The restriction property `p in Z_q(L) iff p in Z_{q'}(L)` on exact period `q' | q` words: the easy direction is **PROVED**, the reverse is COMPUTED exact (`17136` checks at `q <= 6`, `21620` at `q <= 7`, `0` exceptions). (6) The family counts are extended to `q <= 7` and reproduce the audited `q <= 6` counts exactly (`Z_G = locus(g12)` `1780/1780`, `Z-UNION` `4941/4941`, symmetry pairs `4941/4941`, `10898` zeros, `0` primitive, `Z_G = D`-system `1780/1780`). `Z-G-LOCUS`, `Z-UNION` and the symmetry for `L < G` stay **CONJECTURES**, `E-FORCE` for `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` stay OPEN, and `c = 3` is not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-20, O3-sym packet).** The note above is independently audited in [x10-o3-sym-506-review.md](x10-o3-sym-506-review.md) §0 with [verify_506_x10_o3_sym_audit.py](verify_506_x10_o3_sym_audit.py) (written from scratch, no code shared with the packet verifier; exact integer-convolution engine; default `OK` in about `54` s, `--deep` `OK` in about `2` min, `17.3` MB peak). Every analytical proof new here is confirmed (ID-D, D-M, D-ZERO, COMP-INV, the conditional SYM-RED, the easy restriction direction), every scanned count is reproduced exactly (`1780/1780` at `L = G`, `4941/4941` for `Z-UNION`, the symmetry pairs and the containment, `10898` zeros, `3876` at `L = G`, `0` primitive, `1780/1780` `Z_G = D`-system, `17136`/`21620` restriction checks, `12` of `1364` rotation failures at `q = 6` with the pinned first witness, `0` at `q <= 5`), and the packet verifier rerun `OK` in all three modes with `25` further mutations (`15` caught, the survivors being check removals or equality-to-inclusion weakenings that hold on the scanned range). Two repairs are applied to the note: R-O3SY-1 the `D`-system in Secs. 3.2-3.3 is the full one (the restricted `s = 1..G-1` system is not `locus(g12)` in general: at `(5,5,6,3,13)` all `D_s` for `s = 1..G-1` vanish while `D_11 = -4`), and R-O3SY-2 the easy restriction direction needs the explicit chaining step. `Z-G-LOCUS`, `Z-UNION`, the `L < G` symmetry and the reverse restriction stay CONJECTURES; `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS** (ID-D re-derived: in `Z[x,x^-1]/(x^m+1)`, `S = w - V = -b` and `T = w - w = 0`, so `D = S S^- - T T^- = b b^-`; independently reproduced by dense Laurent arithmetic at `288` small-`m` instances and coefficientwise at `44848` default / `134448` deep `(q,d,G,k,p)`); item 2 **PASS** (D-M re-derived at the `m` roots of `x^m = -1`: `sum_omega D(omega) = m D_0 - m D_m` and `sum_omega |b(omega)|^2 = m sum b_t^2`; `D_0 = 0`; `D_m = -sum b_t^2 = -#(b != 0)` reproduced at every scanned case); item 3 **PASS** (D-ZERO re-derived line by line: `(b) => (a)` is immediate, `(a) => (b)` evaluates `b b^- = |b|^2` at every root of `x^m+1` and uses `deg b < m`, and `(b) <=> (c)` is `b = Delta ++ e` with `Delta = 0` iff `minperiod | gcd(q,rho)`, `e = f_k` covering every residue since `G >= q`, `gcd(q,k,rho) = gcd(q,k,G) = gcd(q,k,G-k)`; zero set `= locus(g12)` independent of `L`; the `q <= 7` counts reproduced `1780/1780`, `10898` zeros, `0` primitive, `3876` zeros at `L = G`); item 4 **PASS with repair** R-O3SY-1 (SYM-RED is a correct conditional implication and no conjecture is a premise -- the verdict row says OPEN and the converse is not claimed -- but its "(equivalently Z-G-LOCUS)" uses the D-system `s = 1..G-1`, which is not `locus` in general: at `(5,5,6,3,13)` `p = 13` has `D_s = 0` for `s = 1..5 = G-1` while `D_11 = -4`; it is the full D-system (equivalently the single form `s = m` by D-M) that D-ZERO identifies with `locus`, and the restricted system coincides with it in the scan but that is computed, not proved); item 5 **PASS** (COMP-INV re-derived: `b' = -b`, `sum b = 0`, the linear part is unchanged and `Q' = Q`; complement closure reproduced on `2604` default / `4004` deep words of `Z_lmin`, `0` failures); item 6 **PASS** (rotation closure recomputed exactly: `0` failures at `q <= 5` (`1240` words), `12` of `1364` at `q = 6`, first witness `(6,6,2,38,37,3,9)` with `Z_37 = {0,9,18,45,54,63}` and `rot(9) = 36` not in `Z_37`, `0` of `1400` at `q = 7`); item 7 **PASS with repair** R-O3SY-2 (labels are right -- easy direction PROVED, reverse COMPUTED -- and the reverse scan is reproduced `17136` default / `21620` deep with `0` exceptions, but the easy-direction proof needs the chaining step: from `D_{r+q'} = D_r` for `1 <= r <= L-q'-1` one steps from `s+q` down to `s` in `q'` steps, all intermediate `r` in `[s, s+q-q']` inside the range; the written "`D` is `q`-periodic on `[1-q,S]`" does not by itself give `E_s` for `s+q > S`); item 8 **PASS** (every label checked: `Z-G-LOCUS`, `Z-UNION`, the `L < G` symmetry and the reverse restriction stay OPEN/CONJECTURE; the PROVED labels are only ID-D, D-M, D-ZERO, the D-system symmetry, COMP-INV, the easy restriction direction and the conditional SYM-RED); item 9 **PASS** (O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, no new axiom/sorry/admit, no repaired claim reintroduced -- reversal (R-O3S0-3), form permutations (R-O3S0), the `cut_A` span (R-O3S-5) and the ideal route (R-O3ZG) are cited as refuted/blocked, `LIMIT-FORCE(1)` is not used); item 10 **PASS with caveats** (packet verifier rerun: default `OK` `37` s, `--deep` `OK` `146` s, `--mutate` `OK` `10/10`; every total count is pinned in both modes, failures are fatal through `check()`, and there is no text parsing; of `25` further valid mutations `15` are caught and `10` survive, all survivors being check removals or `==` to `<=` weakenings that are indistinguishable because the equality holds on the scanned range -- `Z_G == Dfull` to `<=`, the symmetry `==` to `<=`, `A` `==` to `<=`, `in_system` `== 0` to `>= 0`, the `minperiod` range, complement forced true -- so the essential value-changing mutations are caught; the per-`q` `B0`/zero counts and the per-`q` rotation split of the note's table are not pinned by the packet verifier, though they are correct); item 11 **PASS with repair** R-O3SY-1 (the entry states the reproduced counts accurately, is labelled `UNAUDITED`, and upgrades no label -- `O3` stays OPEN, `E16` stays OPEN; the "`E => D`" phrasing is accurate only for the full D-system, and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

**Progress, a proof of the `k <-> G-k` bijection of zero sets and `E-FORCE` at the short end for `d >= 2q` (2026-12-20, O3-short packet; UNAUDITED).** The note [x10-o3-short-506.md](x10-o3-short-506.md) (exact verifier [verify_506_x10_o3_short.py](verify_506_x10_o3_short.py), `OK` about `65` s default, about `1.5` min with `--mutate` (`8/8` semantic mutations caught), about `2.5` min with `--deep`, a few tens of MB peak) has **not been independently audited**. It attacks the short-end remainder `G-k in [1,q-1]` of `E-FORCE`. (1) Theorem REFL is **PROVED**: with the word reflection `p'_j := p_{rho-1-j mod q}` (`rho = G mod q`, `p' = rot_{q-rho}(rev p)`, an involution preserving `minperiod`), one has `D_s(G,k,p) = D_s(G,G-k,p')` for every `s`, every binary `q`-periodic `p` and every `k in [1,G)`; the proof is the exact cyclic-word identity `rot_G(rev S) = S'` together with `rev T = T'`, using the reversal-evenness and rotation-invariance of `n_11`. Consequently the reflection bijects `Z_L(G-k)` onto `Z_L(k)`, and `E-FORCE` and `ROT-CLS-(1)` are equivalent at `k` and `G-k`. The stronger set equality `Z_L(k) = Z_L(G-k)` (computed in the O3-s0 packet) is reproduced (`480/480` cases) but not claimed as proved. This is the first proof of the `k <-> G-k` bijection (hence of the `E-FORCE`/`ROT-CLS-(1)` equivalence) for `L < G`; the O3-sym packet had reduced the stronger set equality to `E => D` at `L = G` only (R-O3SH-2). (2) Corollary SHORT-FORCE is **PROVED**: with `t = G-k`, `s0 := min{s >= 8q+1 : s = rho (mod q)} <= 9q`, if `s0 <= L-q-1` and `G >= s0+q+t` then `E-FORCE` and `ROT-CLS-(1)` hold at the instance (REFL + LIMIT-REDUCTION + TAIL-CUT at `t` + EFORCE-ROTCLS). Both side conditions hold **automatically for every `d >= 2q`** by exact arithmetic, so the short-end remainder is settled for every `D0 >= 2`. (3) The remaining short end is `d = q` outside those conditions: there REFL still reduces `E-FORCE` exactly to `E-FORCE` at `k = t <= q-1`, the exact `S0(q,rho,t)` maxima are COMPUTED as `1,2,3,5,5,9` for `q = 2..7` (deep `9` at `q = 8`), and a proved `S0(t) <= 4q` would close it at every instance with `G >= 5q+t`; it stays **OPEN**. `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` in general and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-20, O3-short packet).** The note above is independently audited in [x10-o3-short-506-review.md](x10-o3-short-506-review.md) §0 with [verify_506_x10_o3_short_audit.py](verify_506_x10_o3_short_audit.py) (written from scratch, no code shared with the packet verifier; bitmask pair-count engine; default `OK` in about `17` s, `--long` about `29` s, `--mutate` about `45` s, `15.3` MB peak). Theorem REFL and its bijection consequences, Corollary SHORT-FORCE with every side condition, the `S0(t)` maxima and the range arithmetic are confirmed, and the packet verifier reruns `OK` in all three modes (`18048`, `4032`, `480`, `480`, `0`, `90`, `25`, `210`; `8/8` mutations; `54528` identities and `34` for the `S0` sum with `--deep`). Three statements are narrowed: R-O3SH-1 (`S0` in terms of `G` cannot close the remainder; such a bound itself trivially exists), R-O3SH-2 (what is proved is the bijection, not the set equality), R-O3SH-3 (`q = 8` needs `--deep`). `E-FORCE` at the remainder, `ROT-CLS-(1)` for `h >= 2d` in general and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

AUDIT-STATUS: <<item 1 **PASS** (Theorem REFL re-derived by hand -- Lemma W-REFL, Lemma S-REFL in the three ranges of the `2m` circle, `T' = rev T` -- and independently recomputed: `18048` default / `54528` long cyclic-word identities, `5408` / `54528` definitional defect equalities for every `s` on the `2m` circle, and `64` inadmissible instances (`G < d`, `G = 1`, orbit `k`) confirm that no admissibility is needed); item 2 **PASS** (the `480` zero-set bijections `Z_L(k) = R(Z_L(G-k))` reproduced by an independent bitmask engine, with `480` set equalities and `0` proper; the two constant words always lie in `Z_L`, so the `480` nonempty cases are automatic and only `16` have a larger zero set -- the set-equality evidence is exact but thin; the set equality is not claimed as proved); item 3 **PASS** (all `90` short-end instances reproduced with every side condition, `L_{s0}(t) = -cut_t`, `E_{s0}(k)(p) = -cut_t(p')` and no primitive zero; the chain TAIL-CUT at `d' = 2q` -> LIMIT-FORCE at `s0` -> LIMIT-REDUCTION at `t` -> REFL -> EFORCE-ROTCLS -> REFL is valid at the audited scope, and `G > 5d` is automatic from `5m < 6L` and `L <= G`); item 4 **PASS** (the `S0(t)` maxima `1,2,3,5,5,9` for `q = 2..7` and `9` at `q = 8`, the `210` range checks and the `70` covered `d = q` cases reproduced, each `S0` re-evaluated at a second `G` class and agreeing; the maxima pin does not determine the individual `S0(q,rho,t)` -- replacing `t` by `t+1` in Block E survives); item 5 **PASS with repair** R-O3SH-1 (the arithmetic is exact: `s0 <= 9q`, `G_0 = s0+q(5D0-8) >= s0+q+t`, `L-q-1 >= 9q` at `D0 = 2` and `>= 14q` at `D0 = 3`, and `S0 <= 4q` would give `G >= S0+q+t` and `L-q-1 >= 4q`, checked exactly for `q <= 200`; but "no bound on `S0` in terms of `G` can exist" is literally false: a `G`-dependent upper bound trivially exists -- what is impossible is satisfying the reduction condition at the remainder); item 6 **PASS with repair** R-O3SH-1 (the plain-reversal route is recorded as refuted with the witness `q = 3`, `d = 3`, `G = 22`, `k = 2`, `p = 100`, `s = 1` (`E_1 = -2` vs `-1` on `rev p`, and `p' = rot_{q-rho}(rev p) = p` there, so REFL compares `k = 2` with `t = 20` at the same word) and not used; the set equality is recorded COMPUTED not proved; the fixed-instance span is recorded false for `k` near `G` (R-O3S-5) and not used); item 7 **PASS** (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean/axiom/sorry/admit in the diff, and no claim removed by an earlier audit is reintroduced -- `LIMIT-FORCE(1)` (R-O3RZ-1), plain reversal (R-O3S0-3), the span (R-O3S-5), the per-piece `d`-step proof (R-O3L-4) and the set equality stay unused or unproved); item 8 **PASS with caveats** (packet verifier rerun: default `OK` in `44` s, `--mutate` `OK` `8/8`, `--deep` `OK` (`54528`, `E = 34`), `13.5` MB peak; every count is pinned in a `pins` dict and the block-name set is checked, every failure is fatal through `check` and `main`, and there is no text parsing; further mutations of the packet verifier: reflect offset, plain reversal, dropped `G` rotation, `cut_k` for `cut_t` and the `E` parameter are caught, while narrowing Block B's `s` loop, removing Block C's primitive check and replacing the bijection `Z == RZ2` by the set equality `Z == Z2` survive); item 9 **PASS with repair** R-O3SH-2 (the O3-short paragraph states the reproduced figures, is labelled `UNAUDITED` and upgrades no label -- `E16` stays `OPEN`; but "This is the first proof of the symmetry for `L < G`" overstated: what is proved is the bijection, not the set equality `Z_L(k) = Z_L(G-k)`; narrowed); `O3` stays **OPEN**>>

**Progress, a computed separator identity and the conditional closure of `d = q` (2026-12-20, O3-s0bound packet; UNAUDITED).** The note [x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (exact verifier [verify_506_x10_o3_s0bound.py](verify_506_x10_o3_s0bound.py), `OK` about `38` s default, about `54` s with `--deep`, `15` MB peak, `8/8` semantic mutations caught) has **not** been independently audited. It records the exact identity `L_{q+rho}(q,rho,t) = -cut_t` (COMPUTED for every `rho` and every `t < q`, `q <= 9`, `--deep` `q <= 11`), whose proof would give `S0(q,rho,t) <= q+rho <= 2q-1`, hence `S0 <= 4q` and, with Theorem REFL and LIMIT-REDUCTION, `E-FORCE` and `ROT-CLS-(1)` (every `h`) at every admissible `d = q` instance with non-orbit `k`. The `rho = 0` case is PROVED from the audited Lemma E-RHO0; the exact hit set and the exact `S0` values are COMPUTED (maxima `1,2,3,5,5,9,9` for `q = 2..8`). The general identity is **OPEN**: the `d = q` junction split is proved only at locus words, TAIL-CUT needs `d >= q+k`, BRIDGE needs `k <= d-q`, `G-DIFF-POS` is a cross-instance identity, and the fixed-instance span fails for `k` near `G` (R-O3S-5). `E-FORCE` for `rho != 0` in general, `ROT-CLS-(1)` for `h >= 2d` in general and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-20, O3-s0bound packet).** The note above is independently audited in [x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md) with [verify_506_x10_o3_s0bound_audit.py](verify_506_x10_o3_s0bound_audit.py) (written from scratch, no code shared with the packet verifier; exact integer-convolution engine; `OK` in about `20`-`33` s default, about `70` s with `--deep`, `12/12` semantic mutations caught, `17.8` MB peak). Every computed count is reproduced exactly (`240`/`59384` and `440`/`376824` identity coordinates, `1400` lags with `260` hits, `112`/`168` exact `S0` values with maxima `1,2,3,5,5,9,9`, `18,666,200` range checks) and the `168` `S0` values agree case by case with the packet's table. Six repairs are applied to the note: R-O3SB-1 Theorem D-Q-COND is narrowed to `min(k,G-k) <= q-1` (the proof needs `t = G-k in [1,q-1]`; at the admissible non-orbit `(8,8,44,44,21)` neither reduction applies), R-O3SB-2 the exact `S0` values are not pinned per case, R-O3SB-3 the `E` total is not asserted, R-O3SB-4 the `rho = 0` proof range is extended, R-O3SB-5 the non-orbit side condition of the reduction parameter is recorded, R-O3SB-6 ID-CUT is labelled a CONJECTURE. `E-FORCE` for general `k` at `d = q`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; nothing is upgraded.**

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3SB-4 (the identity `L_{q+rho}(q,rho,t) = -cut_t` is reproduced for every `rho` and every `t < q` by an independent exact engine: `240` cases / `59384` coordinates at `q <= 9` and `440` / `376824` at `q <= 11`, exactly the packet's pins, with the hit set and `S0` table also reproduced; the `rho = 0` proof from Lemma E-RHO0 is re-derived, E-RHO0 is rechecked at its instance scope (`1440` forms) and the slice at `s = q,2q,3q,4q`; the proof's explicit range `s <= L-q` is extended to every `s` with `q | s`, choosing `L = G` large enough since `L_s` is `(G,d)`-free); item 2 **PASS with repair** R-O3SB-1 (Theorem D-Q-COND is clearly CONDITIONAL on ID-CUT; at the remainder `t = G-k in [1,q-1]` every side condition is exact -- `G > 5q`, `L >= 5q+1`, `S0 <= q+rho <= 2q-1`, `S0 <= L-q-1`, `G >= S0+q+t`, and `t` non-orbit because `q ∤ t` and `q ∤ (G-t) = q ∤ k`; but "every non-orbit k" is not proved: the proof needs `t < q`, and at the admissible non-orbit `(q,d,G,L,k) = (8,8,44,44,21)` the computed `S0(q,rho,k) = 20` gives `G = 44 < 49 = S0+q+k` and `G < 51 = S0+q+t`, so neither reduction applies; the theorem is narrowed to `min(k,G-k) <= q-1`); item 3 **PASS with repair** R-O3SB-6 (ID-CUT is not claimed proved -- the title says the general case is OPEN, verdict rows 5 and 8 are CONDITIONAL/OPEN and the ledger says Conjecture -- and the explicit CONJECTURE label is added at the statement); item 4 **PASS with repair** R-O3SB-2 (the hit set is reproduced exactly -- `1400` lags, `260` hits, `62592` coordinates, `0` exceptions at `q <= 6` -- and the exact `S0` table for all `112`/`168` values with maxima `1,2,3,5,5,9,9` agrees case by case with the packet's table, with `S0 <= q+rho` in every case; but "pinned per case" is false: the packet verifier pins only the count and the maxima, so the full table is pinned only by the audit verifier's digest); item 5 **PASS** (the failed approaches are recorded and none is used: the general-`p` junction split is locus-only (END-JUNCTION false off locus at the pinned `(2,1,1,1,01)`), TAIL-CUT needs `d >= q+k`, BRIDGE needs `k <= d-q`, the same-instance `G-DIFF-POS` form is refuted exactly at `(4,8,45,14)`, `p = 0101` (`D_{G+q}-D_G = -4`, `cut_A = 0`), the fixed-instance span fails near `G` (R-O3S-5), the set equality is not claimed (only the REFL bijection), and no closed form or `L_{s+q} = L_s` periodicity is used); item 6 **PASS** (O3 stays OPEN, no leaf upgraded, milestone 2 not complete, `E-FORCE` and `ROT-CLS-(1)` not claimed unconditionally, exactly `eps = 1/20`, no new axiom/sorry/admit, no repaired claim reintroduced -- `LIMIT-FORCE(1)` is not used, the set equality and the fixed-instance span stay unproved, and the `d`-step periodicity of R-O3S-3 is not revived); item 7 **PASS with repairs** R-O3SB-2, R-O3SB-3 (packet verifier rerun: default `OK` in `19` s, `--deep` `OK` in `32` s, `--mutate` `8/8` caught, `15.2` MB peak; every failure is fatal through `check` and `main`, the argument parsing is exact membership and no substring test is used; but the `E` range-check total is not pinned -- narrowing `G` from `5q+1` to `5q+2` still prints `OK` -- and the exact `S0` values are not pinned -- a `2q` cap and a weakened `S0 = 2q` also survive; the A-D and M pins do catch `q`-range, `cut_t`, primitive-filter, hit-predicate and `s`-range changes, and the independent verifier reproduces every pin with `12/12` mutations caught); item 8 **PASS with repair** R-O3SB-1 (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED` and upgrades no label -- `E16` stays `OPEN` -- but it repeats the "every admissible `d = q` instance with non-orbit `k`" overclaim now narrowed by R-O3SB-1; this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

**Progress and a precise obstruction (2026-12-21, O3-ID-CUT packet; UNAUDITED).** The note [x10-o3-idcut-506.md](x10-o3-idcut-506.md) §0 (exact verifier [verify_506_x10_o3_idcut.py](verify_506_x10_o3_idcut.py), `OK` about `30` s default, about `34` s with `--deep`, `8/8` semantic mutations caught, `18.2` MB peak) has **not been independently audited**. It attacks ID-CUT of the O3-s0bound entry above and the middle `k` range at `d = q`. (1) ID-CUT is **not proved for general `q`**: it stays a **CONJECTURE**; the only proved case is `rho = 0` (imported audited, from Lemma E-RHO0), and the identity is COMPUTED exact on the full cube for every `rho` and `t < q` at `q <= 9` (`q <= 11` deep), reproducing the O3-s0bound pins. The exact obstruction is recorded: the `d = q` junction split is locus-only (END-JUNCTION false off locus at `(2,1,1,1,01)`), TAIL-CUT needs `d >= q+k`, BRIDGE needs `k <= d-q`, `G-DIFF-POS` is cross-instance (the same-instance form is refuted at `(4,8,45,14)`, `p = 0101`: `-4 != 0 = cut_A`), the fixed-instance span fails (`(4,4,21,21,19)`: exact rank `3 < 4`), and there is no closed form for `L_s`. (2) The middle `k` range (`min(k,G-k) >= q`) stays **OPEN**: no bound on `S0(q,rho,k)` that settles it is proved (S0-BOUND's `4k+9q` reaches only `G >= 5k+10q`); at `(8,8,44,44,21)` (whose `rho = 44 mod 8` is `4`) the exact values are `S0(8,4,21) = 4` (so the reduction condition `G >= S0+q+k` holds there) and `S0(8,5,21) = 20` (the value quoted in the O3-s0bound review, whose witness sentence uses `rho = 5`); at middle `k` no `cut_t` matches `L_{q+rho}` (`240` of `256` coordinates at `t = k mod q`). The narrowing R-O3SB-1 itself is untouched. (3) `c = 3` is **NOT STARTED**. `E-FORCE` for `rho != 0` in general, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Audit (2026-12-21, O3-ID-CUT packet).** The note above is independently audited in [x10-o3-idcut-506-review.md](x10-o3-idcut-506-review.md) §0 with [verify_506_x10_o3_idcut_audit.py](verify_506_x10_o3_idcut_audit.py) (written from scratch, no code shared with the packet verifier; a group-ring big-integer autocorrelation engine; `OK` in about `16` s default, about `32`-`37` s with `--deep`, `--packet-mutations` `OK` with `11` caught and `6` pinned survivors, `21.3` MB peak). Every computed count is reproduced exactly (`240`/`59384` and `440`/`376824` identity coordinates, the `rho = 0` slice at `s = q,2q,3q,4q`, `1400` lags with `260` hits, `112`/`168` exact `S0` values with maxima `1,2,3,5,5,9,9` and the full table pinned entry by entry, `18,666,200` range checks, the middle-`k` profile with `S0(8,4,21) = 4` and `S0(8,5,21) = 20`, the `G-DIFF-POS` refutation, the span ranks `3 < 4`), the middle-`k` witness is genuine and only computed conclusions are drawn from it, and the packet verifier reruns `OK` in all three modes. Three text repairs are applied: R-O3IC-1 `LIMIT-Z` is a CONJECTURE, not proved for every `q, rho, k` -- only Corollary LIMIT-CONTAIN is proved (R-O3LZ-2) -- corrected in Sec. 1 and the ledger; R-O3IC-2 ID-CUT implies `LIMIT-FORCE(q,rho,t,q+rho)`, the converse is not proved, so "Equivalently" is narrowed; R-O3IC-3 the necessity sentence "What a proof needs is one of" is narrowed to a route observation. ID-CUT stays a CONJECTURE, the middle `k` range stays OPEN, `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3IC-2, R-O3IC-3 (ID-CUT is stated exactly and explicitly labelled a **CONJECTURE** at the statement and in the verdict table; the only proved case, `rho = 0`, is stated in the repaired R-O3SB-4 form for every `s >= 1` with `q | s`, and the computed case is exactly `q <= 9` / `q <= 11` deep; but "Equivalently `LIMIT-FORCE(q,rho,t,q+rho)` holds" is only an implication: ID-CUT gives it, the converse is not proved, and the sentence is narrowed; the necessity sentence "What a proof needs is one of" in Sec. 2.4 is also narrowed to a route observation, since no necessity is proved); item 2 **PASS** (every exact computation is reproduced by the independent group-ring engine: `240`/`59384` identity coordinates default and `440`/`376824` deep, the `rho = 0` slice at `s = q,2q,3q,4q` (`112`/`12304`), the exact hit set (`1400` lags, `62592` coordinates, `260` hits), the exact `S0` table entry by entry (`112`/`168`, maxima `1,2,3,5,5,9,9`, `S0 <= q+rho` everywhere), the `18,666,200` range checks and the `(8,7,47,41)` witness, the middle-`k` mismatch profile, the `G-DIFF-POS` refutation `-4 != 0` and the span ranks `3 < 4`); item 3 **PASS** (the witness `(8,8,44,44,21)` is admissible -- `m = 52`, `5m = 260 < 264 = 6L`, `G = L` -- and non-orbit, `rho = 4`, `min(k,G-k) = 21 >= q`; `S0(8,4,21) = 4` and `S0(8,5,21) = 20` are exact, and the note draws only the computed conclusions: no `cut_t` matches at middle `k`, the reduction condition holds at the instance's `rho = 4` and fails at `rho = 5`, and R-O3SB-1's narrowing is proved from `t < q`, not from the witness); item 4 **PASS with repair** R-O3IC-1 (every import is used at its audited scope in repaired form -- D-Q-COND conditional and narrowed, REFL bijection only, LIMIT-REDUCTION `d`-free, E-RHO0 with R-O3SB-4, EFORCE-ROTCLS with R-O3R-3 -- and no claim removed by an earlier audit is used, but the sentence "`LIMIT-Z` is proved for every `q, rho, k`" reintroduces the claim removed by R-O3LZ-2: full `LIMIT-Z` is a CONJECTURE and only Corollary LIMIT-CONTAIN is proved; the sentence and the ledger's import list are corrected); item 5 **PASS** (all recorded obstructions are checked against the audited notes and none is used: the locus-only junction split with END-JUNCTION false off locus at `(2,1,1,1,01)`, TAIL-CUT needing `d >= q+k`, BRIDGE needing `k <= d-q`, the cross-instance `G-DIFF-POS` with its same-instance form refuted at `(4,8,45,14)`, the fixed-instance span failure near `G` (R-O3S-5), the set equality not claimed (only the REFL bijection), no closed form and no `L_{s+q}` periodicity, and the word-rotation reduction; none is retried); item 6 **PASS** (`O3` and `E16` stay **OPEN**, no leaf is upgraded, milestone 2 is not complete, exactly `eps = 1/20` is used, `c = 3` is not started, there is no Lean file, axiom, `sorry` or `admit`, and the ledger's Result, Epistemic class, Assumptions, Evidence, Failed approaches and Recommended next packet rows agree with what is computed); item 7 **PASS** (packet verifier rerun: default `OK` in `21` s, `--deep` `OK` in `35` s, `--mutate` `OK` `8/8`, `18.4` MB peak; every count is pinned in `PINS` and asserted, every block failure is fatal through `check`/`main`, argument handling is exact list membership, and no substring test is used; `17` further mutations on copies are pinned in the audit verifier: `11` caught and `6` survivors, every survivor being a valid alternative (`G += 2q`), a weaker true check (`S0 = 2q`, `min(k,G-k) >= q-1`), a shorter span row range or a removed assertion -- none turns a checked statement into a false one; the full `S0` table is pinned only in the audit verifier, so R-O3SB-2 stays in force); item 8 **PASS** (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED` and upgrades no label -- `E16` stays `OPEN` -- and this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

**Progress, a finite reduction and no closure (2026-12-21, O3-forceshort packet; UNAUDITED).** The note [x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (exact verifier [verify_506_x10_o3_forceshort.py](verify_506_x10_o3_forceshort.py), `OK` about `1` min default, about `2.5` min with `--deep`, `10/10` semantic mutations caught, `17.7` MB peak) has **not been independently audited**. It attacks the short-end remainder `G-k in [1,q-1]`, `q ∤ k`, of `E-FORCE`. (1) Lemma BASIS-2 is **PROVED**: a multilinear form of degree `<= 2` is determined by its `1+q+q(q-1)/2` values on the weight-`<= 2` points, and `L_s` and `cut_t` are such forms (`C2-DEFECT` plus Lemma E-FIX), so the `ID-CUT` identity `L_{q+rho} = -cut_t` is checked **completely** at a much larger range: `q <= 20` (`q <= 22` with `--deep`), `2660` cases / `362558` coordinates (`3542` / `577346` deep), against the audited `q <= 11`. `ID-CUT` stays a **CONJECTURE** (R-O3SB-6). (2) Lemma PERIOD is **COMPUTED exact**: `L_{s+q} = L_s` for every `s >= t` (`q <= 12`, `q <= 14` deep, `19591`/`35945` form equalities), sharp at `s = t-1` (`1925`/`3731` non-periodic pairs). Hence (Proposition FINITE-SYSTEM, **PROVED** from PERIOD) the infinite limit system at `t` is the finite system `{L_1,...,L_{q+t-1}}`, and the missing input is exactly `S0(q,rho,t) <= q+t-1`. With that bound, Corollary SHORT-CLOSE (**PROVED**, every side condition checked, `18,666,200` range checks at `q <= 200`) gives `E-FORCE` and `ROT-CLS-(1)` at every admissible `d = q` remainder instance; the bound is sharper than the audited `4q` target (at `q = 8`, `t = 7`, `G = 41` the `4q` target needs `G >= 47` and fails, the new one needs `G >= 29`). (3) The exact `S0` table is extended to `q <= 11` (`330`/`440` values, maxima `1,2,3,5,5,9,9,13,13,17`, agreeing at `q <= 8` with the audited table), every value `<= q+t-1`, which **verifies** the `d = q` remainder for `q <= 11`. The bound for general `q` stays **OPEN**: `ID-CUT` is unproved, `LIMIT-Z` is a CONJECTURE, `LIMIT-FORCE(1)` is false (R-O3RZ-1), `TAIL-CUT` needs `d >= q+k`, `BRIDGE` needs `k <= d-q`, the `d = q` junction split is locus-only and the fixed-instance span fails near `G` (R-O3S-5). `c = 3` is not started. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3FS-3, R-O3FS-4, R-O3FS-6 (the ranges and side conditions are exact: `PERIOD` is `s >= t` for `t < q`, `FINITE-SYSTEM` is proved only from `PERIOD`, and `SHORT-CLOSE` needs `L <= G` plus `t` non-orbit, which follows from `t < q` and `q ∤ k`; `E-FORCE` for `rho != 0` at `G-k in [1,q-1]`, `q ∤ k`, stays **OPEN** for general `q` -- only `d = q` with `q <= 10` (`q <= 11` deep) is verified, `d >= 2q` is the audited `SHORT-FORCE`, and `rho = 0` is `E-FORCE-0`; the concrete instance `(13,13,66,66,60)` is decided: the audit computes `S0(13,1,6) = 1 <= 18`, so `SHORT-CLOSE` applies, and the note is narrowed); item 2 **PASS** (every exact computation reproduced by the independent form engine: `A` `168/168/42256`, `B` `2660/362558` with all `2660` identities equal as whole forms, `C` `19591/1925/55`, `D` `330` exact `S0` values with the pinned maxima, digest and argmax, `E` `18,666,200`, `F` `1392/4950`, `G` the two instances and `80` REFL pairs; deep `B` `3542/577346`, `C` `35945/3731/78`, `D` `440`); item 3 **PASS** (every used import is at its audited scope in repaired form -- `LIMIT-REDUCTION` `d`-free, `REFL` bijection only, `M-IND`/`L-IND` as proved, `EFORCE-ROTCLS` R-O3R-3, `E-RHO0` with R-O3SB-4 -- and no removed claim is reintroduced: `LIMIT-FORCE(1)` is recorded false, `LIMIT-Z` is a conjecture, the set equality and the fixed-instance span stay unproved, and the `d`-step periodicity is not used; unused listed theorems are harmless); item 4 **PASS with repair** R-O3FS-5 (no obstruction is used or retried; the unrestricted periodicity refuted earlier -- `539` of `1024` at `q = 8` -- is now recorded, and `PERIOD` is the restricted statement `s >= t`, `t < q`); item 5 **PASS** (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`, `c = 3` NOT STARTED); item 6 **PASS** (packet verifier rerun: default `OK`, `--deep` `OK`, `--mutate` `10/10`, peak about `17` MB; every count is pinned, every block failure is fatal through `check`/`main`, arguments are exact membership with no substring test, and the checks are non-vacuous; `16` further mutations on copies: `12` caught, the `4` survivors are the sufficient `S0` cap, two weaker true checks and the valid `limit_G` step `2q`); item 7 **PASS** (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED`, and upgrades no label -- `E16` stays `OPEN` and O3 stays `OPEN`; the `q = 11` maximum is `--deep` only); `O3` stays **OPEN**>>

**Proof of the two remaining inputs of the short end of `d = q` (2026-12-21, O3-period packet; UNAUDITED).** The note [x10-o3-period-506.md](x10-o3-period-506.md) (exact verifier [verify_506_x10_o3_period.py](verify_506_x10_o3_period.py), `OK` about `14` s default, about `70` s with `--deep`, `10/10` semantic mutations caught, `17.6` MB peak) has **not been independently audited**. It proves both inputs left open by the O3-forceshort entry above. (1) Lemma E-ID-BAND is **PROVED**: `D_{s+q}-D_s` equals the band difference plus the `Delta` boundary, by the exact slip decomposition of the linear part (the `T` difference cancels the `b`-`Delta` sum, the `V` term is `q`-shift invariant, and the two `phi` windows cancel). (2) Theorem LIMIT-FORM is **PROVED**: for every `s >= k`, `L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))`, all terms `q`-periodic in `s`; hence Lemma PERIOD is **PROVED** for every `q` (indeed every `k >= 1`, `s >= k`), the threshold being sharp (`168`/`330` non-periodic cases at `s = k-1`). (3) Theorem ID-CUT is **PROVED** for every `q`: `L_{q+rho} = -cut_k` for every `k <= q+rho` (the `rho = 0` case was already audited; the identity was a CONJECTURE). (4) Corollary S0-BOUND-STRONG is **PROVED**: `S0(q,rho,t) <= min(q+rho, q+t-1)` for `t < q` (the finite system contains `-cut_t`, by `s = q+rho` or by PERIOD at `s = rho`, and `cut_t` has no primitive zero). (5) Corollary SHORT-CLOSE-ALL is **PROVED** on the audited SHORT-CLOSE imports: `E-FORCE` and `ROT-CLS-(1)` (every `h`) at every admissible `d = q` remainder instance; with the audited SHORT-FORCE the short end `G-k in [1,q-1]`, `q ∤ k` is settled for every `d`. (6) Theorem TAIL-LOCUS is **PROVED**: the zero set of `{L_s : s >= k}` is exactly the shift-`gcd(q,k)` locus; `LIMIT-Z` in full stays a **CONJECTURE**, now equivalent to the reverse inclusion at `s < k` (`28880`/`33560` evaluations at `q <= 8`, no failure; `172016`/`193168` with `--deep` at `q <= 10`; repair R-O3PR-4 after audit: the printed `1316`/`4438` are not reproducible from the committed verifier). The middle `k` range at `d = q`, `E-FORCE` for general `k`, `ROT-CLS-(1)` for `h >= 2d` there and `c = 3` stay OPEN. **O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3PR-2 (Lemma PERIOD re-derived: Theorem LIMIT-FORM `L_s = -R(s) + sum_j Delta_j (F(s+j) - F(rho-s+j))` for `s >= k` has every term `q`-periodic in `s`, so `L_{s+q} = L_s`; Lemma E-ID-BAND is re-derived line by line by the slip decomposition `b = Delta ++ e`, with the `V` term `q`-shift invariant, the `T` difference cancelling the `b Delta` sum, the two `phi` windows equal, and `U_{s+q}-U_s = -sum_{a<q} e_{G-s-q+a} Delta_a`; one slip is corrected in the LIMIT-FORM proof: `phi = -Delta(u)`, not `-Delta(u-rho)`, since `G = rho (mod q)`; the threshold `s >= k` is exact and fails at `s = k-1` (`168` default, `330` deep); the general-`d` E-ID is not reopened); item 2 **PASS** (S0-BOUND-STRONG re-derived: by PERIOD the finite system `{L_1,...,L_{q+t-1}}` contains `-cut_t`, by `s = q+rho` when `rho <= t-1` or by `L_rho = L_{q+rho}` when `rho >= t`, and `cut_t` has no primitive zero by CUT-A-KERNEL, so `S0 <= q+t-1`, and the same with the single form `L_{q+rho}` gives `S0 <= q+rho`; independently the exact `S0` table at `q <= 9` has `240` values, maxima `1,2,3,5,5,9,9,13` and digest `494612219877234458`, exactly the packet's `--deep` pins, with `S0 <= q+t-1` in every case); item 3 **PASS** (SHORT-CLOSE-ALL is SHORT-CLOSE with its hypothesis discharged by S0-BOUND-STRONG, not assumed: `S0 <= 2q-2 <= 4q <= L-q-1`, `G >= 5q+1 >= S0+q+t`, `t` non-orbit, and the chain `LIMIT-REDUCTION -> REFL -> EFORCE-ROTCLS` at audited scopes); item 4 **PASS** (packet verifier rerun default/`--deep`/`--mutate` all `OK`, `10/10`; every published pin reproduced independently by pin arithmetic: `A 6896/216952`, `B 4590/160614`, `C 4590`, `D 330/12804/1974/2609`, `E 168`, `F 120/120`, `H 2304`, `I 28880/33560`, `sharp 168`, and `572/30602` by formula; the independent exact form engine confirms the identities at wider ranges: E-ID-BAND `q <= 8`, LIMIT-FORM and PERIOD `q <= 9` with `k <= 2q`, ID-CUT `q <= 11` with `k <= 2q`, TAIL-LOCUS both ways at `q <= 8` with `I` `28880`/`33560` and deep `172016`/`193168`, range arithmetic `79600`/`319200`); item 5 **PASS** (every used import is at its audited repaired scope -- `M-IND`/`L-IND` for the limit form, `E-FIX`, `C2-DEFECT`, `BASIS-2`, `CUT-A-KERNEL`, `LIMIT-REDUCTION` `d`-free, `REFL` bijection only, `EFORCE-ROTCLS` R-O3R-3, `SHORT-CLOSE` with R-O3FS-4 -- and no removed claim is reintroduced: `LIMIT-FORCE(1)`, the same-instance `G-DIFF-POS`, the fixed-instance span, plain reversal, the set equality and the unrestricted periodicity are recorded and unused, and `LIMIT-Z` is a CONJECTURE); item 6 **PASS** (the failed approaches are recorded and none is used or retried; PERIOD is the restricted `s >= k`, not the refuted unrestricted periodicity); item 7 **PASS with repair** R-O3PR-1 (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean/axiom/`sorry`/`admit`, `c = 3` NOT STARTED; the header sentence saying the reduction condition cannot hold in the middle range is false at `(8,8,44,44,21)` with `rho = 4`, `S0 = 4`, `44 >= 33`, and is narrowed); item 8 **PASS with caveats** (exact membership parsing, pins compared with `==`, every block failure fatal, no substring test, non-vacuous; `19` further mutations on copies: `16` caught, `3` pinned survivors, a still-true `locus size` weakening, a removed LIMIT-FORM check whose counts do not change, and the provably sufficient `S0` cap `2q`); item 9 **PASS with repair** R-O3PR-4 (the O3 paragraph is labelled `UNAUDITED` and upgrades no label, but its `1316`/`4438` "computed cases" are not reproducible -- the committed Block I gives `28880`/`33560` default and `172016`/`193168` deep -- and are corrected; the scaling-route sentence is narrowed by R-O3PR-3); `O3` stays **OPEN**>>

AUDIT-STATUS: <<Independent audit `o3periodaudit-20261223` (2026-12-23), [x10-o3-period-506-review.md](x10-o3-period-506-review.md) (independent stdlib verifier [verify_506_x10_o3_period_audit.py](verify_506_x10_o3_period_audit.py), no code reuse): item 1 **PASS with repair** R-O3PD-2 (E-ID-BAND slip bookkeeping and LIMIT-FORM/ID-CUT algebra re-derived line by line; LIMIT-FORM side-condition wording clarified, conclusions unchanged; PERIOD/ID-CUT/S0-BOUND-STRONG/TAIL-LOCUS proved as stated; LIMIT-Z remains CONJECTURE, middle k range/c=3 OPEN/NOT STARTED); item 2 **PASS** (short end proved only on audited imports; no whole-c2/O3 closure; c=3 NOT STARTED; O3/E16 OPEN); item 3 **PASS** (audited/repaired imports only; LIMIT-FORCE(1) false/unrestricted periodicity refuted/rotation not used/LIMIT-Z conjecture respected); item 4 **PASS with repair** R-O3PD-1 (stale branch/commit metadata corrected); item 5 **PASS** (packet verifier default+`--mutate` `10/10` OK; audit verifier confirms A 6896/216952, B/C 2898/82782 sharp/nonperiod 112 at q<=8, D 330/12804/2609/1974, E 168 maxima (1,2,3,5,5,9,9) digest 1036796964742550547, F 120/120, G 79600, H 28880/33560/48624, mutations 5/5); O3 stays **OPEN**, E16 stays **OPEN**.>>

**Progress, reduction and obstructions, no closure (2026-12-21, O3-ed packet; UNAUDITED).** The note [x10-o3-ed-506.md](x10-o3-ed-506.md) (exact verifier [verify_506_x10_o3_ed.py](verify_506_x10_o3_ed.py), default `OK` about `34` s, `--deep` `OK` about `8` min, `7/7` semantic mutations caught, peak memory far below `1.5` GB) has **not been independently audited**. It attacks `E => D` at `L = G`. (1) Lemma PERIOD-WINDOW is **PROVED**: from the `E`-system at `L = G` the defect is constant on each residue class modulo `q` inside `[1,G-1]`. (2) Corollary CUT-LAG is **PROVED** from the audited `ID-CUT` and `L-IND`: an `E`-zero word gives `cut_k = 0` at every accessible lag `s = rho (mod q)` with `k <= s` and `s+q <= G-k`. (3) Corollary ONE-CUT: if the accessible cut's gcd divides the other, `E => D` follows; **PROVED at `d = q`**, **CONDITIONAL on `L-IND` for `d > q`**. (4) Lemma TWO-CUT-OBSTRUCTION is **PROVED**: the lag intervals for `k` and `G-k` are disjoint, so `ID-CUT` can never supply both cuts; the route stops when one does not suffice. (5) The cut route is exactly insufficient at `(q,rho,d,G,k) = (10,2,10,62,57)`: the `E`-span contains only `cut_5` while the `E`-zero set is the two constants; and at `(12,1,12,85,6)`: only `cut_6`, again two constants (**COMPUTED exact**). (6) The cone route alone is insufficient (Lemma CONE-INSUFFICIENT, **PROVED exact**): `P(t) = 10-t-t^{-1}` at `m = 5` is `8+|1-t|^2 >= 8` at every root of `x^5 = -1` while `P_1 = -1`; the autocorrelation cone gives only `|D_{G+t}-D_{d-t}| <= sum b^2` (Lemma PSD-BOUND, **PROVED**). (7) The full `L = G` scan is extended to `q <= 12` (**COMPUTED exact**): `16,105,264` cases, `26,188` `E`-zero, `0` with `D_m != 0`, reproducing the audited `2476`/`3876` at `q <= 6`/`q <= 7`; no counterexample to `Z-G-LOCUS` at `L = G`. `Z-G-LOCUS` stays a **CONJECTURE**; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete.

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3ED-1..3 (`E => D` at `L = G` stays **OPEN**, not proved and not refuted; `PERIOD-WINDOW`, `CUT-LAG` from the audited `ID-CUT` and `L-IND`, `ONE-CUT` at `d = q` and `TWO-CUT-OBSTRUCTION` are re-derived and correct; R-O3ED-2 narrows the `k <= 2q-1` arithmetic to the family `G >= 6d+2`; no counterexample in an independent exact search over `G in (5d,6d+2)` at `q <= 10` (`674,584` + `4,450,072` instances, `0` bad)); item 2 **PASS with repairs** R-O3ED-1, R-O3ED-3 (the ordinary autocorrelation is not `D_u - D_{u+m}`; the correct signed-shift identity `c_u = D_u - D_{u+m} = <b,P_u b>` gives `|c_u| <= sum b^2` by Cauchy-Schwarz, so the displayed cone bound is re-proved; the middle coefficient of `P = 10-t-t^{-1}` is `+10`, and the gap polynomial `-x^5 P` has middle coefficient `-10`); item 3 **PASS** (the lag intervals are disjoint); item 4 **PASS** (packet verifier default `OK` `19` s, `--deep` `OK` `4` m `36` s, `--mutate` `OK` `7/7`, peak `15.8` MB; the independent engine reproduces every per-`q` count, `16,105,264` cases / `26,188` `E`-zero / `0` bad, `2476`/`3876`, `CUT-LAG` `1162`/`148,440`/`0`, and the exact spans rank `11` cuts `{5}` and rank `13` cuts `{6}` with both zero sets the two constants); item 5 **PASS with repair** R-O3ED-4 (imports at audited scope, `REFL` bijection only, `SYM-RED` conditional and unused, no removed claim reintroduced; `M-IND` is OPEN in x10-o3-mind-506.md but PROVED in x10-o3-dindfix-506.md, R-O3DF-1); item 6 **PASS**; item 7 **PASS** (`O3`/`E16` OPEN, no leaf, milestone 2 not complete, `eps = 1/20`, no axiom/sorry/admit, `c = 3` not started); item 8 **PASS with caveats** R-O3ED-5..6 (pins exact and fatal; `12` further mutations, `9` caught, `3` survivors -- the exact `E` forms and the `D`-zero count are not pinned by their counts alone; `span_and_zero`'s elimination is not exact in general though its pinned values are correct; the cone mutation is the tautology `1 != -1`); item 9 **PASS with repair** R-O3ED-7 (the paragraph is `UNAUDITED` and upgrades no label, but "full `L = G` scan" is the O3-s0 family with `G` the least `>= 6d+2`, the timings are load-dependent (measured `19` s/`4` m `36` s) and `7/7` includes one tautology); `O3` stays **OPEN**>>

**Progress, an exact degree-2 ideal certificate and an instance closure (2026-12-21, O3-ideal packet; UNAUDITED).** The note [x10-o3-ideal-506.md](x10-o3-ideal-506.md) (exact verifier [verify_506_x10_o3_ideal.py](verify_506_x10_o3_ideal.py), `OK` about `23` s, `--mutate` `7/7` caught, peak memory far below `1.5` GB) has **not been independently audited**. It settles the span-obstruction instance `(q,rho,d,G,k) = (12,1,12,85,6)` of [x10-o3-ed-506.md](x10-o3-ed-506.md) §4.2, where `g_12 = gcd(12,6,79) = 1`. (1) A **degree-2 ideal certificate** `cut_1 = sum_s g_s E_s` in `R_q = Q[p]/(p_i^2-p_i)` is **PROVED exact** and PINNED: `666` nonzero terms, `s` in `{1,2,3,4,5,6,7,9,68,69,70,71,72}`, each `g_s` multilinear of degree `<= 2`, coefficient heights at most `12` decimal digits, checked at every one of the `4096` binary `p` and independently rechecked through the definitional `C2-DEFECT` formula rather than the bit engine. (2) **Degree 2 is minimal**: degree `0` fails by exact `Fraction` elimination (rank `13`, `cut_1` outside the span), and degree `<= 1` fails by an exact integer dual `y` (`y.(p^alpha E_s) = 0` for all `936` columns with `|alpha| <= 1`, while `y.cut_1 = 2`). (3) Consequently `E => D` holds at the instance; independently, `E_13 = -cut_6` exactly (the audited Theorem ID-CUT at `k = 6`, `s = 13`, and directly at all `4096` words), so an `E`-zero word is `6`-periodic, and the exhaustive check of the `64` six-periodic words leaves only the two constant words. (4) The general `K = G-k` slip argument for the central band is **NOT** obtained: the certificate needs the boundary forms `s = 68..72` near `K = G-k = 79` (dropping `s = 72` breaks the identity), but no argument at `K` is proved for general parameters. `Z-G-LOCUS` stays a **CONJECTURE**; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete.

AUDIT-STATUS: <<Independent audit `o3idealaudit-20261221` (2026-12-21), [x10-o3-ideal-506-review.md](x10-o3-ideal-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_ideal_audit.py](verify_506_x10_o3_ideal_audit.py), no shared code, `OK` default, `--mutate` `17/17`, `--rank` `OK`, peak `53` MB, under `1.5` GB and `20` min): overall **PASS with repairs** (R-O3ID-1 to R-O3ID-3; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete): item 1 **PASS** (the `666`-term certificate `cut_1 = sum_s g_s E_s` is re-expanded exactly at all `4096` binary `p` by an independent word-list engine and again through the definitional `C2-DEFECT` formula; every published statistic is reproduced -- `13` values of `s`, per-`s` counts `79,78,77,72,75,74,72,31,25,26,31,9,17`, degrees `13/133/520`, height `12`; degree `0` fails by exact `Fraction` elimination with rank `13`, and `cut_1` and `D_m` are outside the span; the degree-`1` integer dual has `9` terms, `936` annihilations and value `2`; modular rank `698` modulo each of `2^31-1`, `2^31-19`, `32003` is reproduced); item 2 **PASS** (the `K = G-k` slip argument is **not** obtained and is recorded OPEN; dropping `s = 72` breaks the identity at exactly `3262` words, and each of `s = 68,69,70,71` is essential too, with `2764,3216,2176,2930` failing words); item 3 **PASS** (the packet verifier reruns `OK` in `21.6` s and `--mutate` `7/7` in `39.2` s at `28.3` MB; the independent verifier recomputes every exact count of the note and the ledger, and the lift narrative is descriptive and not needed by any proof); item 4 **PASS with repair** R-O3ID-1 (every import is at its audited scope in repaired form -- `TWO-ARC-CLASS` (R-TWOARC-1..5), `C2-FORM`/`C2-DEFECT` (R-O3RC2-1), Lemma E-FIX, Theorem D-ZERO as the full `D`-system (R-O3SY-1), `LOCUS-ZERO`, Theorem REFL as the bijection only (R-O3SH-2), the conditional Corollary SYM-RED applied where its hypothesis is proved, and Theorem IDEAL-EQUIV/Corollary EQUIV-ROUTE (R-O3ZG-1..4) -- and no removed claim is reintroduced: the pure cone argument, both cuts from `ID-CUT`, the `q = 6` rotation argument, plain reversal and form permutations are all recorded as insufficient/refuted and unused; but `ID-CUT` is a **CONJECTURE** for general `q` (R-O3SB-6, R-O3IC-2), proved only at `rho = 0` and computed at `q <= 9` (`q <= 11` deep), while the note calls it "audited, PROVED for every q" and lists it among audited theorems -- not proved at `q = 12`; the instance identity `E_13 = -cut_6` is checked directly at all `4096` words, so the conclusion does not depend on it; the note is narrowed in every such place); item 5 **PASS** (the failed approaches are recorded and none is used or retried: cone insufficiency, the two-cut obstruction, the rotation refutation at `q = 6`, plain reversal and form permutations); item 6 **PASS** (`O3` and `E16` stay OPEN, no leaf is upgraded, milestone 2 is not complete, exactly `eps = 1/20` is used, there is no Lean file, axiom, `sorry` or `admit`, and `c = 3` is not started); item 7 **PASS with caveats** (the packet verifier's `PINS` are literal and asserted and every block failure is fatal through `check`/`main`, there is no text parsing and the checks are non-vacuous; `15` further mutations on copies: `13` caught -- `E` lag, `E` sign, rotation `G-K`, `v` from the head, `T = w + v`, target `cut_2`, dropping `s = 72`, an `ezero` pin, the `E_13` sign, `mono_val` `all` to `any`, `SMAX` narrowed, the degree space truncated, a dual coefficient changed -- and `2` survivors, both explained: the six-periodic count pin is computed with the same predicate so a `5`-periodic variant survives (the `E`-zero set check `{0,4095}` still covers the conclusion), and removing the test-only mutation block survives by construction; the per-`s` counts, the degree split and the exact constant term are pinned only in this audit verifier); item 8 **PASS with repair** R-O3ID-1 (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED` and upgrades no label -- `O3` stays OPEN and `E16` stays OPEN -- but its "the audited Theorem ID-CUT at `k = 6`, `s = 13`" must be read as the `ID-CUT` conjecture with the identity checked directly; this AUDIT-STATUS is appended); `O3` stays **OPEN**>>

**Progress, an exact degree-2 certificate at the second span-obstruction instance, and the exact state of the stratum `K = G-k` question (2026-12-21, O3-ideal2 packet; UNAUDITED).** The note [x10-o3-ideal2-506.md](x10-o3-ideal2-506.md) (exact verifier [verify_506_x10_o3_ideal2.py](verify_506_x10_o3_ideal2.py), default `OK` about `33` s, `--deep` `OK` about `90` s, `8/8` semantic mutations caught, `19.4` MB peak) has **not been independently audited**. It settles the second span-obstruction instance `(q,rho,d,G,k) = (10,2,10,62,57)` of [x10-o3-ed-506.md](x10-o3-ed-506.md) §4.1, where `g_12 = gcd(10,57,5) = 1`. (1) A **degree-2 ideal certificate** `cut_1 = sum_s g_s E_s` in `R_q = Q[p]/(p_i^2 - p_i)` is **PROVED exact** and PINNED: `303` nonzero terms, `s` in `{1,...,7,48,49,50,51}`, each `g_s` multilinear of degree `<= 2`, coefficient heights at most `27` decimal digits, checked at every one of the `1024` binary `p` and independently rechecked through the definitional `C2-DEFECT` formula. (2) **Degree 2 is minimal**: degree `0` fails by exact `Fraction` elimination (rank `11`, `cut_1` outside the span), and degree `<= 1` fails by exact elimination in the degree-`<= 3` coefficient space (`561` columns, rank `110`). (3) Consequently `E => D` holds at the instance; independently `E_12 = -cut_5` exactly, so an `E`-zero word is `5`-periodic, and the exhaustive check of the `32` five-periodic words leaves only the two constant words. (4) The general `K = G-k` / `g_1`-stratum question (does `E`-zero on `locus(g_1)` force `b = 0`?) is **NOT settled**: the note proves the exact reformulation `Z_L ∩ locus(g_1) ⊆ locus(g_12)`, the trivial cases, and that at `g_1 = q` it is the `q | k` case of `Z-G-LOCUS` (**OPEN**); exact scans at `q <= 9` (`514,944` stratum words with `--deep`) find no counterexample, and the `K` band is exactly where no limit-form input reaches. `Z-G-LOCUS` stays a **CONJECTURE**; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete.
AUDIT-STATUS: <<Independent audit `o3ideal2audit-20261221` (2026-12-21), [x10-o3-ideal2-506-review.md](x10-o3-ideal2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_ideal2_audit.py](verify_506_x10_o3_ideal2_audit.py), no shared code, `OK` default about `25`-`30` s, `--deep` `OK` about `2` min, `15/15` packet mutations caught, peak `23.5` MB, under `1.5` GB and `20` min): overall **PASS with repairs** (R-O3ID2-1 to R-O3ID2-4, caveats R-O3ID2-V1..V2; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete): item 1 **PASS** (the `303`-term certificate `cut_1 = sum_s g_s E_s` is re-expanded exactly at all `1024` binary `p` by an independent engine and again through the definitional `C2-DEFECT` formula; every published statistic is reproduced -- `11` values of `s`, per-`s` counts `56,55,54,53,33,35,6,4,1,5,1`, degrees `10/66/227`, height `27`, digest pinned; the representative `g_7` is exact; degree `0` fails with rank `11` and `cut_5` in the span, degree `<= 1` fails with `561` columns and rank `110`; the instance arithmetic `G = m-d`, `rho = G mod q`, `q | d`, `5m < 6L`, `G > 5d`, `g_1 = 1`, `g_2 = 5`, `g_12 = 1` is exact); item 2 **PASS with repairs** R-O3ID2-1, R-O3ID2-4 (the question is correctly recorded OPEN: the reformulation is `Z_L ∩ locus(g_1) ⊆ locus(g_12)`, not `locus(g_2)`; on the stratum they agree since `minperiod | g_1`; the trivial cases, the `g_1 = q` reduction to the `q | k` case of `Z-G-LOCUS` and the no-limit-form argument are re-derived; the count of constraining forms is `max(0,min(k-1,G-q-1))`, not always `k-1`, and at the instance all `51` forms are in the `K` band); item 3 **PASS** (packet verifier rerun: default `OK` `32.7` s, `--deep` `OK` `138` s, `--mutate` `OK` `8/8` `23.4` s; the independent verifier reproduces every pin: `124928` engine checks, `52224` `C2-DEFECT` checks (all `s`, not `4` probes), `1024` certificate evaluations twice, `303` terms, the `32`-word stratum, ranks `11`/`110`, and the stratum scan `8259/105072/32562/0` default and `16908/514944/100158/0` deep with `0` PERIOD-WINDOW mismatches); item 4 **PASS** (every import is at its audited scope -- `TWO-ARC-CLASS` R-TWOARC-1..5, `C2-FORM`/`C2-DEFECT` R-O3RC2-1, Lemma E-FIX, `D-ZERO` as the full `D`-system R-O3SY-1, `LOCUS-ZERO`, `REFL` bijection only R-O3SH-2, the conditional `SYM-RED`, `IDEAL-EQUIV`/`EQUIV-ROUTE` R-O3ZG-1..4, `PERIOD-WINDOW` R-O3ED, `LIMIT-FORM` R-O3PR-2 -- and `ID-CUT` is treated as a CONJECTURE, used nowhere, with the disagreement between R-O3ID-1 and R-O3PR-2 explicitly not relied on; no removed claim is reintroduced); item 5 **PASS** (the seven recorded failed approaches are in repaired form and none is used or retried); item 6 **PASS** (`O3`/`E16` OPEN, no leaf, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`, `c = 3` not started); item 7 **PASS with caveats** R-O3ID2-V1..V2 (the packet verifier's pins are literal and asserted, failures are fatal through `check`/`main`, there is no text parsing and the checks are non-vacuous; `15` further mutations of the packet, including statement-level ones, are all caught; but the Block B `D`-system loop is `s = 1..M-1` and omits the decisive `s = M` (the pinned count is nevertheless correct: the audit's full system also gives `{0,1023}`), and `--mutate` only prints the caught count without asserting it); item 8 **PASS** (the O3 paragraph reproduces the figures, is labelled `UNAUDITED`, upgrades no label -- `O3` and `E16` stay OPEN -- and its `g_12` reformulation is the correct one; this `AUDIT-STATUS` is appended); `O3` stays **OPEN**>>

**Progress, the general-`d` band identity proved (2026-12-22, O3-band packet; UNAUDITED).** The note [x10-o3-band-506.md](x10-o3-band-506.md) (exact verifier [verify_506_x10_o3_band.py](verify_506_x10_o3_band.py), default `OK` `59593` checks in a few seconds, `--deep` `OK` `211709` checks in about `1` min, `--mutate` `7/7` semantic mutations caught, a few tens of MB peak) has **not been independently audited**. It proves the general-`d` band identity requested by the O3-KG entry. (1) Lemma TOP-WINDOW is **PROVED**: for every `q >= 2`, `d = q D0`, `G > 5d`, every `k >= q` and every `p` in the stratum `locus(gcd(q,k))`, the top `q`-window sum is `sum_{y=G-q}^{G-1} D_y = cut_rho/2`; the proof sums the slip decomposition `D = V + T + U + Q` over the window, where `sum V = 0` (one period of the `q`-periodic linear part, `sum b = 0`), `sum U = 0` on the stratum, and the `T` and `Q` coefficients cancel by `sum Delta = 0`, leaving `-sum_{u<j} Delta_u Delta_j = cut_rho/2`. (2) Theorem BAND-GEN is **PROVED**: for every `d = q D0`, `q | k`, `G >= 2k+q-1`, `sum_{s=K-q+1}^{G-q-1} E_s = cut_rho/2`, since the telescoped second window is `d`-independent by the audited Theorem D-IND and vanishes at `d = q` by TOP-WINDOW plus the audited Theorem KG-band. (3) Corollary CLAIM-S-BAND is **PROVED**: an `E`-zero stratum word has `cut_rho = 0`, hence `b = 0` by Theorem D-ZERO; this is Theorem KG-band for every `d = q D0`, not only `d = q`. (4) The remaining `K` band at `d = q` (`G < 2k+q-1`) is **NOT closed**: the exact edge identity `D_K = 0`, `D_{K+q} = -cut_rho` on the stratum is recorded as Conjecture K-EDGE (**COMPUTED exact**, `2696` instances at `q <= 5`, no counterexample; `6792` with `--deep`), and it would settle Claim S at `d = q` for `q | k`, `k >= 2q` in one line; no proof is obtained, and it is a stratum statement only (off-stratum witness `(2,2,12,3,(0,1))`: `D_K = 9`, `E_K = 2`, `cut_rho = 0`). `Claim S` in general and its `g_1 = q` case (the `q | k` case of `Z-G-LOCUS` at `L = G`) stay **OPEN**/CONJECTURE. `O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete.

AUDIT-STATUS: <<Independent audit `o3bandaudit-20261222` (2026-12-22), [x10-o3-band-506-review.md](x10-o3-band-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_band_audit.py](verify_506_x10_o3_band_audit.py), no shared code, exact form engine over the Boolean ring, `OK` default/deep/mutate, `13.7` MB peak): item 1 **PASS with repair** R-O3BD-1 (Lemma TOP-WINDOW re-derived line by line -- the slip decomposition, `sum V = 0`, `sum U = 0` on the stratum, the `T`/`Q` cancellation and the stratum substitution giving `-sum_{u<j} Delta_u Delta_j = cut_rho/2` -- and recomputed as an exact polynomial identity at `1839` instances (`2205` deep), including the smallest class `G = 5d + rho` the packet does not scan; one support sentence is corrected: `b` is supported on `[0,d) u [m-k,m)`, not `[0,d) u [K,G)`; Theorem BAND-GEN is re-derived: the band is in the `E`-system range, the telescoping identity, `w1 = cut_rho/2`, `w2(d) = w2(q)` by the audited D-IND at every `s <= G-k`, `w2(q) = 0` by the audited KG-band identity, all four steps also checked as forms at `408` instances; Corollary CLAIM-S-BAND follows); item 2 **PASS** (the remaining `K` band is correctly left OPEN: Conjecture K-EDGE is labelled COMPUTED exact, not proved, and the audit reproduces its exact counts per `q` -- `80, 248, 672, 1696, 4096` at `q <= 6`, `9600` at `q = 7` -- the packet's `2696`/`6792` exactly, as points and as form identities (`210`/`285` instances), plus the off-stratum witness `(2,2,12,3,(0,1))` with `D_K = 9`, `E_K = 2`, `cut_rho = 0`; the one-line implication from K-EDGE to Claim S at `d = q` is correct); item 3 **PASS** (packet verifier rerun: default `OK (59593 checks)` in `8` s, `--deep` `OK (211709 checks)` in `44` s, `--mutate` `OK`, `12.7` MB peak; the independent verifier recomputes every claimed identity in its own families -- `1839` TOP-WINDOW form identities, `408` BAND-GEN, `1326` E-zero words of a different family, the K-EDGE table -- and its own pins are exact); item 4 **PASS** (every import used at its audited scope in repaired form -- `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO as the full `D`-system (R-O3SY-1), Theorem LOCUS-ZERO, Theorem D-IND (R-O3DF-1), Theorem KG-band (R-O3KG-1) -- and `ID-CUT`/`LIMIT-Z` are not used; no removed claim is reintroduced: `LIMIT-FORCE(1)` false, rotation arguments refuted at `q = 6`, plain reversal and form permutations, the locus-only junction split, the fixed-instance span and the `d`-step periodicity are all recorded as failed and unused); item 5 **PASS**; item 6 **PASS** (`O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`, `c = 3` not started); item 7 **PASS with repairs** R-O3BD-5 (pins literal and asserted, every block failure fatal through `check`/`main`, arguments parsed by exact list membership, no substring test, non-vacuous; `18` further mutations: `14` caught, `4` survivors all explained -- the shortened `k` range is equivalent because `k = G-1` is skipped, the slip-sign flip survives because every Block B instance has `Delta = 0`, and the two K-EDGE halves are redundant while `D_K = 0` holds on the range); item 8 **PASS** (the O3 paragraph is accurate, labelled `UNAUDITED`, and upgrades no label -- `O3` and `E16` stay OPEN; R-O3BD-2 and R-O3BD-3 are appended here); `O3` stays **OPEN**>>

**Progress, one proved band range of the `K = G-k` stratum argument (2026-12-22, O3-KG packet; UNAUDITED).** The note [x10-o3-kg-506.md](x10-o3-kg-506.md) (exact verifier [verify_506_x10_o3_kg.py](verify_506_x10_o3_kg.py), default `OK` `57527` checks about `2` min, `--deep` `135167` checks about `3`-`5` min, `5/5` semantic mutations caught, a few tens of MB peak) has **not been independently audited**. It attacks the general `K = G-k` question of the O3-ideal2 entry: does `E`-zero on the `g_1`-periodic stratum force `b = 0`? (1) The stratum slip structure is re-derived: `b = Delta ++ e`, `e` supported on `[K,G)`, `e_{K+i} = -Delta_i`, `e_x = -Delta(x-rho)`, so `b` is determined by `Delta` and `b = 0` iff `Delta = 0` (PROVED). (2) **Theorem KG-band (PROVED HERE)**: for `d = q`, `q | k` and `G >= 2k+q-1`, summing the audited Lemma E-ID-BAND over the band `s in [K-q+1, G-q-1]` gives `sum E_s = cut_rho/2`, so every `E`-zero `p` has `cut_rho = 0`, hence `minperiod(p) | gcd(q,rho) = g_12` and `b = 0`. This is a new subcase of `Z-G-LOCUS` at `L = G` (the chain had only `q = 2` and `rho = 0`); the range is needed, as just outside it the band sum differs from `cut_rho/2` at a pinned instance (COMPUTED exact). The general-`d` case stays **OPEN**: no general-`d` band identity is available. (3) No refutation: the exact scan `q <= 10`, `D0 <= 2`, `T in {5D0+2,7D0}`, every `rho`, every `k`, every stratum word gives `13,884` instances, `686,584` stratum words, `100,898` `E`-zero words and `0` with `b != 0` (COMPUTED exact, not a proof). (4) The span census in the `q | k` case finds `cut_rho` in the exact span of the `E_s` in `350/350` instances at `q <= 6` (`474/474` at `q <= 7`), with `cut_1 = 2(E_18+E_19+E_20)` pinned at `(4,1,4,25,4)` (COMPUTED exact), so in that case the linear span is not the obstruction. `Claim S` in general and the `q | k` case of `Z-G-LOCUS` stay **OPEN**/CONJECTURE. `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete.


**Progress, `K`-EDGE proved and the `q | k` case of `Z-G-LOCUS` at `L = G` (2026-12-22, O3-KEDGE packet; UNAUDITED).** The note [x10-o3-kedge-506.md](x10-o3-kedge-506.md) (exact verifier [verify_506_x10_o3_kedge.py](verify_506_x10_o3_kedge.py), `OK` `1134235` checks in about `19` s default, `2599632` with `--deep`, `9/9` semantic mutations caught, `12.6` MB peak) has **not been independently audited**. It proves **Conjecture K-EDGE** of the O3-band entry in a stronger form: for every `q >= 2`, every `d = q D0`, every `G >= 1`, every positive multiple `k` of `q` with `k < G` and every binary `q`-periodic `p`, `D_s = 0` for every `1 <= s <= K = G-k` and `D_{K+q} = -cut_rho` (Theorem K-EDGE). The proof is a block split of `D_s` into start-block, tail-block, their quadratic parts and the cross pairs: Lemma START-VANISH (every `p`), Lemma TAIL-VANISH (on the stratum, `q | k`, by summing `q`-periodic summands over `k`), and Lemma CROSS (`Q_ST = -cut_rho` at `s = K+q`, `Q_ST = Q_TS = 0` for `s <= K`). It does not use `D-IND`, `ID-CUT`, `LIMIT-Z`, `E-FORCE` or `ROT-CLS-(1)`, so the requested extension to `d > q` is included directly and `G > 5d` is not needed by the theorem. Consequently (Corollary CLAIM-S-QK) every `E`-zero `p` at `q | k`, `k >= 2q`, has `cut_rho = 0` and `b = 0`, i.e. **the `g_1 = q` case of Claim S and the `q | k` case of `Z-G-LOCUS` at `L = G` are proved for every `d = q D0`** (with the audited `CLAIM-S-BAND` for `k = q`). The `g_1 < q` part of Claim S, `Z-G-LOCUS` for `q ∤ k`, `Z-UNION`, `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay **OPEN**. **`O3` stays OPEN, `E16` stays OPEN, no leaf upgraded, milestone 2 not complete.**

AUDIT-STATUS: <<Independent audit `o3kedgeaudit-20261222` (2026-12-22), [x10-o3-kedge-506-review.md](x10-o3-kedge-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_kedge_audit.py](verify_506_x10_o3_kedge_audit.py), no shared code, standard library only, `OK` `419815` checks default, `12/12` own mutations, `12.9` MB peak): item 1 **PASS with repair** R-O3KE-1 (START-VANISH re-derived line by line and recomputed exhaustively over `p` at `58236` split checks; the statement was missing `q | d` -- false as stated at `q=2, d=1, G=3, k=2, p=(0,1), s=1` where the start sum is `2` -- and is narrowed, which loses nothing since `q | d` in the setting); item 2 **PASS** (TAIL-VANISH re-derived: the tail slip `b_{m-r} = -Delta_{-r}`, the wrap `w_{m-r+s} = p_{rho+s-r} - [r<=s] Delta_{s-r}`, the partial-sum cancellation and the full-period sum with `F_q(s-rho) + F_q(-s) = 0`; the stratum hypothesis is unused but harmless); item 3 **PASS with repair** R-O3KE-2 (CROSS re-derived: `Q_TS` empty, `Q_ST` empty for `s <= K`, and at `s = K+q` the range `j in [d-q,d)` with `Q_ST = -cut_rho`; the written `b_{j+s} = e_{j+K}` has an out-of-range index when `j+K >= G`, the correct position is `e_{j+s-d}`, and the value `-Delta_j` is unchanged); item 4 **PASS** (the assembly uses exactly START+TAIL+CROSS, no block-split case is missing, all hypotheses `q >= 2`, `d = q D0`, `G >= 1`, `q | k`, `k < G` are used, and the conclusion is exact: `D_s = 0` for `1 <= s <= K` and `D_{K+q} = -cut_rho`, verified definitionally at `58236` lags including `k = q` and `G < 5d`); item 5 **PASS** (CLAIM-S-QK follows: `K` is in the `E`-system range, `E_K = -cut_rho`, then `minperiod | g_12` and D-ZERO gives `b = 0`; it claims only the `g_1 = q` case of Claim S, with `k = q` imported from CLAIM-S-BAND; `232` `E`-zero words at `k >= 2q` and `264` at `k = q` all satisfy the conclusion); item 6 **PASS** (the narrowing `68570d2f` changes only three description lines -- `d in {q,2q}` for the lemma blocks, `d in {q,2q,3q}` for the theorem block, three `G` per `d` in Block F -- and each matches the verifier); item 7 **PASS** (packet verifier rerun: default `OK (1134235 checks)` in `11` s, `--deep` `OK (2599632 checks)` in `26` s, `--mutate` `9/9` in `13` s, `12.7` MB peak; the independent verifier recomputes `419815` checks in its own families, including `G < d`, `k = q`, all lags `s <= K+q`, the two pinned `D` prefixes, D-ZERO on the full `D`-system and LOCUS-ZERO); item 8 **PASS** (every import is used at its audited scope in repaired form -- TWO-ARC-CLASS, C2-FORM/C2-DEFECT, the E-system, Lemma E-FIX, Theorem D-ZERO as the full `D`-system, Theorem LOCUS-ZERO, CLAIM-S-BAND -- and no removed claim is reintroduced: `LIMIT-FORCE(1)` is not used, rotation arguments are recorded as refuted at `q = 6`, `ID-CUT`/`LIMIT-Z`/`D-IND` are not used); item 9 **PASS** (`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom, `sorry` or `admit`); item 10 **PASS with repairs** R-O3KE-3, R-O3KE-4, R-O3KE-5 (pins literal and asserted, every block failure fatal through `check`/`main`, arguments parsed by exact list membership, non-vacuous; of `20` further mutations `15` are detected and the survivors are explained -- the widened `E` range and `cut` without the square are equivalent, and Block B's instances are degenerate for the slip sign, so a sign flip survives there; the status line counted two lemmas instead of three and Block G's `k = G-q` edge case does not exist, both narrowed); item 11 **PASS** (the O3 paragraph is accurate, labelled `UNAUDITED`, and upgrades no label -- `O3` and `E16` stay OPEN -- and this `AUDIT-STATUS` is appended); `O3` stays **OPEN**>>

**Progress, the `K` window of K-EDGE at every `d = q D0` via `d`-IND, and its exact boundary (2026-12-22, O3-KEDGE2 packet; UNAUDITED).** The note [x10-o3-kedge2-506.md](x10-o3-kedge2-506.md) (exact verifier [verify_506_x10_o3_kedge2.py](verify_506_x10_o3_kedge2.py), default `OK` (`876`, `71800`, `96932`, `37700`, `15456`, `308`) in about `10` s, `--deep` `OK` in about `2` min `26` s, `--mutate` `11/11` semantic mutations caught, `12` MB peak) has **not been independently audited**. It carries out the `K`-window extension of the O3-KEDGE entry through the independence route. (1) **Theorem K-IND is PROVED**: `D_s(G+d) = D_s(G+q)` for every `1 <= s <= K = G-k`, every `d = q D0`, every `1 <= k < G` and every binary `q`-periodic `p`, by `D0-1` iterations of the audited Theorem FULL `d-IND` (`D_s` independence of `d`, R-O3L-1..6); it needs no `q | k`, no stratum and no `G > 5d`. The note keeps the two independence statements apart: FULL `d-IND` (change `d`) is not D-IND(G) (change `G`, R-O3DF-1), and at `(2,2,15,2,14)`, `p = (0,1)` the `G`-shift gives `1` vs `0` while the `d`-shift gives `1` vs `1` (COMPUTED exact). (2) **Theorem K-EDGE-EXT is PROVED** for `q | k`, `k < G` and every `d = q D0`: `D_s = 0` for `1 <= s <= K` (K-IND plus the audited K-EDGE at `d = q`) and `D_{K+q} = -cut_rho` (the audited K-EDGE at `d`, R-O3KE); the verifier checks both clauses definitionally at `37700` lags over `93` instances (`159152` over `163` deep, `1038`/`3286` words with `cut_rho != 0`). (3) **The exact boundary**: `s = K+q` is outside FULL `d-IND` (`s <= K`). For the `G`-shift D-IND the smallest instance `(2,2,2,1)` fails first at `s = K+q = 3`, `p = (0,1)`, with `D_3 = 2` versus `3` (`s = K` and `s = K+1` agree); at `(3,3,20,1)`, `p = 011` the recorded `K+1` sharpness is `7 = 7` then `-14` vs `-13` (COMPUTED exact). For the `d`-shift no failure occurs beyond `K` in the scanned family (`15456` comparisons), so the all-lag Conjecture `d-IND-ALL` stays **OPEN** (finite evidence only; the audited proof's `R_t1` window can reach the last run for `s > K`, and no cancellation is proved). `Claim S` at `1 < g_1 < q`, `Z-G-LOCUS` at `L = G` for `q ∤ k`, `Z-UNION`, `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` and `c = 3` stay **OPEN**/**NOT STARTED**. **`O3` stays OPEN, `E16` stays OPEN, no leaf upgraded, milestone 2 not complete.**

AUDIT-STATUS: <<Independent audit `o3kedge2audit-20261222` (2026-12-22), [x10-o3-kedge2-506-review.md](x10-o3-kedge2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_kedge2_audit.py](verify_506_x10_o3_kedge2_audit.py), no shared code, standard library only, `OK` `PA 876`, `PB 71800`, `PD 96932`, `PC 37700/93/1038`, `PE 15456`, `PF 308` and the wider `WB 92800`, `WD 125512`, `WC 35328/103/1134`, `WE 18740`, `WX 35840`, `WK 212684`, `WL 90832` in `4` s, `--deep` `OK` with the packet's deep pins `299568/604876/159152/163/3286`, `--mutate` `12/12`, `15` further packet mutations with `12` caught and `3` explained survivors, `12.9` MB peak): item 1 **PASS** (Theorem K-IND re-derived line by line: induction on `D0`, base `D0 = 1` trivial at `d = q`, and the step is Theorem FULL `d-IND` at the instance `(G, d-q, k)` with the same lag `s`, exactly its audited scope `1 <= s <= G-k`, fixed `G, k, q, s` and `D_s` independence of `d` (R-O3L-1..6); no other hypothesis is used; K-EDGE-EXT (a) is K-IND composed with the audited K-EDGE (a) at `d = q`, and (b) is K-EDGE (b) at `d`; independently `212684` K-IND comparisons and `125512` induction steps on a different family, no failure); item 2 **PASS with repair** R-O3KE2-2 (the exact boundary is reproduced with my own engine: at the smallest instance `(q,d,G,k) = (2,2,2,1)`, `s = 1` and `s = 2` agree for every `p`, and at `s = K+q = 3` the values are `2` versus `3` for `p = (0,1)` and `(1,0)` while the constant words agree `0 = 0`; the sentence is narrowed to record that; the `(3,3,20,1)`, `p = 011` sharpness `7 = 7` then `-14` versus `-13` is reproduced); item 3 **PASS with repair** R-O3KE2-1 (packet verifier rerun: default `OK`, `--deep` `OK`, `--mutate` `OK` `11/11`; every published count is reproduced by an independent bit-mask definitional engine: `876`, `71800`, `96932`, `37700` over `93` instances with `1038` nonzero cuts, `15456`, `308`, both pinned `D` arrays, and the deep `299568`, `604876`, `159152` over `163` with `3286`; my wider family gives `92800`, `125512`, `35328` over `103` with `1134`, `18740`, `35840` with no failure; but the Sec. 4 `d`-shift paragraph said the family had `1 <= k < G` while the verifier scans at most six `k` per instance -- scanning every `k` in the same `q, D0, G` range gives `90832` comparisons, not `15456` -- so the family description is narrowed); item 4 **PASS** (every import is used at its audited scope in repaired form -- TWO-ARC-CLASS, C2-FORM/C2-DEFECT, FULL `d-IND`, K-EDGE, CLAIM-S-QK with CLAIM-S-BAND at `k = q` -- and no removed claim is reintroduced: `LIMIT-FORCE(1)` is not used, rotation arguments are recorded as refuted at `q = 6`, and `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` and D-IND(G) are not used as inputs); item 5 **PASS** (every recorded failed approach is checked against its repair note and none is used or retried; the restricted/full `D`-system distinction R-O3SY-1 is respected); item 6 **PASS** (`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean file, axiom, `sorry` or `admit`, `c = 3` not started); item 7 **PASS** (counts literal and asserted, every block failure fatal through `check`/`main`, arguments parsed by exact membership, non-vacuous -- `1038` nonzero cuts in the reproduced range; the `pin` helper prints instead of failing when a pin name is missing, so a removed pin line survives, as my `F` total-pin mutation shows; of `15` further packet mutations `12` are caught and the `3` survivors are explained -- the `dd+q` step is still true by FULL `d-IND`, and the other two remove or weaken a check); item 8 **PASS** (the O3 paragraph states the reproduced figures, is labelled `UNAUDITED`, and upgrades no label -- `O3` and `E16` stay OPEN; the measured default time is `19` s rather than "about `10` s", a load-dependent timing); `O3` stays **OPEN**>>

**Progress, Claim S proved and the boundary of the `q | k` case of `Z-G-LOCUS` (2026-12-22, O3-CLAIM packet; UNAUDITED).** The note [x10-o3-claim-506.md](x10-o3-claim-506.md) (exact verifier [verify_506_x10_o3_claim.py](verify_506_x10_o3_claim.py), default `OK` `[692, 568, 640, 14, 976, 11470, 36, 1]` in about `1.5` s, `--mutate` `9/9` semantic mutations caught, a few tens of MB peak) has **not been independently audited**. It settles the `g_1 < q` part of `Claim S` and states exactly what the `q | k` case of `Z-G-LOCUS` gives. (1) **Claim S is PROVED for every `g_1`** (Theorem CLAIM-S): for every `q >= 2`, `d = q D0`, `G > 5d`, `L = G`, every `k in [1,G)` and every `E`-zero `p` with `minperiod(p) | g_1`, one has `b = 0`. Two new routes cover it. For `k >= q+1`, **Theorem K-EDGE-STRAT is PROVED**: the audited `K`-EDGE block split is extended from `q | k` to every `k >= q` on the stratum, because Lemma TAIL-VANISH still vanishes when the period-`q` full sum is replaced by the period-`g_1` one (the summand is `g_1`-periodic and `k` is a multiple of `g_1`), and Lemma CROSS still gives `Q_ST = -cut_rho` at `s = K+q` since the index difference is a multiple of `g_1`; then `E_K = -cut_rho` is in the `E`-system. For `k < q`, **Theorem CLAIM-S-LOW is PROVED** by Lemma SLIDE, `E_s = sum_{t<h} F_{s+t g_1}` with `h = q/g_1` and `F_r = D_{r+g_1}-D_r`: `E`-zero forces `F_s = F_{s+q}`, `K`-EDGE at `q' = g_1` gives `F_r = 0` for `r <= K-g_1`, and since `K-g_1 >= q-1` the periodicity propagates the zeros to every `r <= G-g_1-1`; the audited `q | k` result at `q' = g_1` then gives `b = 0`. The `g_1 = q` case remains the audited Corollary CLAIM-S-QK. (2) The **`q | k` case of `Z-G-LOCUS` at `L = G`** is the audited `Z_G = locus(g_12)` (Theorem ZGLOCUS-QK, R-O3KE), with explicit linear certificates `cut_rho = -E_K` for `k >= 2q` and `cut_rho = 2 sum_{s=K-q+1}^{G-q-1} E_s` for `k = q`. Its natural strengthening to **every admissible `L` is REFUTED exactly**: at `(q,d,G,k,L,p) = (2,2,17,2,16,01)` (`m = 19`, `5m = 95 < 96 = 6L`, `rho = 1`, `g_12 = 1`, `minperiod(p) = q = 2`) every `E_s` with `1 <= s <= L-q-1 = 13` vanishes while `cut_rho = 2` and `b` is supported at `{0,1,17,18}` with values `(-1,1,1,-1)`; `L = 16` is the smallest admissible `L`, `q = 2` the smallest possible, and `G = 17` is the smallest in the exact scan (`q <= 4`, `D0 <= 2`, `G < 17`, every `rho`, every `k` with `q | k`, every admissible `L`, pinned in the verifier). This does not affect the `L = G` conjecture. `Z-G-LOCUS` for `q ∤ k` stays a **CONJECTURE**; `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete.

**Progress, exact slip identities and the central-band obstruction (2026-12-22, O3-slip packet; UNAUDITED).** The note [x10-o3-slip-506.md](x10-o3-slip-506.md) (exact verifier [verify_506_x10_o3_slip.py](verify_506_x10_o3_slip.py), default `OK` in about `10` s, `--deep` `OK` in about `2` min, `--mutate` `OK` `8/8` semantic mutations caught, a few tens of MB peak) has **not been independently audited**. It attacks the direct `K = G-k` slip argument for the central band (`min(k,G-k) >= q`) at `L = G`, `c = 2`. (1) Lemma SLIP-SHAPE is **PROVED**: `e_x = F_k(x)` on `[0,K)`, `e_x = F_K(x)` on `[K,G)` with `F_a(x) = p_{x+a}-p_x`, and `b = Delta ++ e`. (2) Lemma SLIP-NORM is **PROVED**: if `q | k` the start half of `e` vanishes and `sum_{x>=K} e_x^2 = (k/q) cut_K`; if `q | K` the tail half vanishes and `sum_{x<K} e_x^2 = (K/q) cut_k`. (3) Lemma TAIL-K is **PROVED**: `D_K = Lin_TT(K) + Q_TT(K)` for every `p`, from the audited START-VANISH and CROSS; the tail sum is what K-EDGE proves vanishes on the stratum. (4) Theorem UNION-EQUIV is **PROVED** at `L = G`: `Z-G-LOCUS` implies `Z-UNION`, and `Z-UNION` plus Claim S at `k` and at `G-k` (Theorem CLAIM-S, [x10-o3-claim-506.md](x10-o3-claim-506.md) §6, UNAUDITED, via Theorem REFL) implies `Z-G-LOCUS`; so modulo Claim S the central-band question is exactly `Z-UNION`. (5) The **exact obstruction** is `E-FORCE` (no primitive `E`-zero word at `rho != 0`): for primitive `p` both cuts are positive and `locus(g_1)` contains no primitive word when `q ∤ k`, so the edge identity has no instance; the edge identity is a stratum identity, with the off-stratum witness `(q,d,G,k,p) = (2,2,12,3,(0,1))`, `D_K = 9`, `D_{K+q} = 11`, `E_K = 2`, `cut_rho = 0` (not `E`-zero, so not a `Z-UNION` counterexample). (6) Exact scans are extended: `q <= 10`, `D0 = 1`, `G in {6q+1,6q+2,6q+3}`, every `k`, every `p` gives `2394` `E`-zero words (`90, 150, 174, 186, 330, 258, 342, 438, 426` for `q = 2..10`) with `0` primitive outside `locus(g_12)`, `0` outside `locus(g_12)` and `0` outside `locus(g_1) u locus(g_2)` (**COMPUTED exact**). The K-window statement `(KS)` (`E_s = 0` for `s <= min(K+q,G-q-1)` implies `D_K = 0`) holds at `7614` window-zero cases (**COMPUTED exact**, no proof), and there is no uniform edge-cut formula: the exact identities at pinned instances are `E_K = 0` at `(3,1,19,5)`, `E_K = (3/2)cut_k - cut_K` at `(4,1,25,6)`, `E_K = (3/2)(cut_k - cut_K)` at `(5,1,31,7)` and `E_K = cut_k - cut_K` at `(6,1,37,8)`. `Z-UNION` and `Z-G-LOCUS` at `L = G` stay **CONJECTURES**, `E-FORCE` stays **OPEN**, `O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete.

AUDIT-STATUS: <<Independent audit `o3slipaudit-20261222` (2026-12-23), [x10-o3-slip-506-review.md](x10-o3-slip-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_slip_audit.py](verify_506_x10_o3_slip_audit.py), no shared code, standard library only, exact integer bitsets, `OK` default `6.9` s, `--mutate` `10/10`, `--deep` `64.7` s, `12.9` MB peak): item 1 **PASS with repair** R-O3SL-1 (`TAIL-K` is a stratum lemma: the block split of `D_s` by the support of `b` uses the stratum support `[0,d) u [m-k,m)`, and off the stratum `D_K != Lin_TT(K)+Q_TT(K)`; exact counterexamples `(2,2,4,3,(0,1))` with `D_K = 1`, `Lin_TT+Q_TT = 0` and, in the O3 regime, `(2,2,12,3,(0,1))` with `D_K = 9`, `Lin_TT+Q_TT = 2`; the lemma holds at every stratum word, `11978` further checked; `SLIP-SHAPE` is re-derived and reproduced at `1712` points over every `p` of four pins, `SLIP-NORM` in both orientations at `384`, and `UNION-EQUIV` is correct: (a) immediate from `g_12 | g_1, g_2`, (b) uses `Claim S` at `k` and at `G-k` (the reflection `p'_j = p_{rho-1-j}` is the audited bijection `REFL`, `minperiod` preserving, and `g_1' = g_2` at the reflected instance) then the full `D`-system `D-ZERO`; the primitive content of `Z-UNION` is exactly `E-FORCE` and the `rho = 0` exception is correctly delegated to `Z-RHO0`); item 2 **PASS** (the exact obstruction is the open `E-FORCE`, not a counterexample; the off-stratum witness `(2,2,12,3,(0,1))` reproduces definitionally: `D_K = 9`, `D_{K+q} = 11`, `E_K = 2`, `cut_rho = 0`, not `E`-zero); item 3 **PASS** (packet verifier rerun default/`--deep`/`--mutate` all `OK`, `8/8`; my independent engine reproduces every packet pin -- engine `1848`, slip-shape `1712`, norm `384`, cut identities `120`, `E` per-`q` `90,150,174,186,330,258,342,438,426` and `2394` total, witness `1`, `7614` window-zero cases); item 4 **PASS with repair** R-O3SL-2 (imports `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E`-system, `E-FIX`, `D-ZERO` (full system, R-O3SY-1), `LOCUS-ZERO`, `K-EDGE`, `CLAIM-S-QK`, `CLAIM-S-BAND`, `REFL` (bijection only), `Z-RHO0`, `Q2-COMPLETE`, `START-VANISH`/`TAIL-VANISH`/`CROSS` at their audited scopes in repaired form; `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)`, `D-IND` are not used, `LIMIT-FORCE(1)` is not used, rotation arguments are not used, the plain reflection `D_s = D_{m-s}` is not used; the `CLAIM-S`/`K-EDGE-STRAT` citation is conservative `UNAUDITED` with a stale "pending R-O3CL-1..2"); item 5 **PASS** (every failed approach is recorded and none is used); item 6 **PASS** (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean change and no `axiom`/`sorry`/`admit`); item 7 **PASS with caveats** R-O3SL-3..4 (counts pinned and fatal on failure, exact equality everywhere, non-vacuous: every pin reproduced independently; `14` further mutations, `10` caught, `4` explained survivors -- one is only exercised under `--mutate` where it is caught, two mutate deliberately wrong values that stay wrong, and extending the `E` range by one leaves the pinned counts unchanged; caveats: membership parsing silently ignores `--deeep`, and the `E`-range endpoint is unpinned); item 8 **PASS with repair** R-O3SL-1 (the paragraph is labelled UNAUDITED, upgrades no label, `E16` and `O3` stay OPEN, and every count matches; the `TAIL-K` sentence mirrors the note and is corrected by R-O3SL-1; the timings are load-dependent -- measured `8.1` s and `59.7` s -- and the peak is measured `13.1` MB)>>

**NOTE (2026-12-23, O3-middle packet; UNAUDITED).** [x10-o3-middle-506.md](x10-o3-middle-506.md) §0 (exact verifier [verify_506_x10_o3_middle.py](verify_506_x10_o3_middle.py), default `OK`, `--deep` `OK`, `--mutate` `10/10`, about `11` MB peak) re-proves the reverse inclusion of `LIMIT-Z` independently of Theorem REV-Z by the `E-ID-BAND` case split (at the locus `L_s = 0` for every `s >= 1`, not only the prefix `s < k`), proves `S0(q,rho,k) <= q+k-1` for `q ∤ k` from ID-CUT and CUT-A-KERNEL (exact scanned maxima `3q-2`), and at `d = q` covers the middle `k` range outside a window of at most `2q-1` values for admissible `L` and non-orbit `k` (`E-FORCE` and `ROT-CLS-(1)`). The recorded status of `LIMIT-Z` is inconsistent -- PROVED in R-O3RZ and in the revz audit, CONJECTURE in R-O3LZ-2/R-O3IC-1 and in [x10-o3-period-506.md](x10-o3-period-506.md) §5.3 -- the note documents the conflict in §1.2 and changes no label; the window stays OPEN. `E16` stays `OPEN`; `O3` stays `OPEN`.

**NOTE (2026-12-23, O3 short-end reconciliation; UNAUDITED).** [x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) §2 reads the short-end record: the remainder `G-k in [1,q-1]`, `q ∤ k` has no remaining named sub-item, because [x10-o3-period-506.md](x10-o3-period-506.md) §5.2 proves `SHORT-CLOSE-ALL` at `d = q` (PERIOD, ID-CUT and `S0 <= q+t-1` are all proved there, audit R-O3PD PASS) while `SHORT-FORCE` covers `d >= 2q`. The OPEN rows of [x10-o3-fend-506.md](x10-o3-fend-506.md) §0 are stale: they do not cite the period packet, and no note refutes it. No label is changed; `E16` stays OPEN because the middle window `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` stays OPEN. The packet's exact verifier is `verify_506_x10_o3_forceshort2.py` (default `OK`, `--deep` `OK`, `4/4` semantic mutations caught).

AUDIT-STATUS: <<Independent audit `o3forceshort2audit-20261223` (2026-12-23), [x10-o3-forceshort2-506-review.md](x10-o3-forceshort2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_forceshort2_audit.py](verify_506_x10_o3_forceshort2_audit.py), no shared code, standard library only, own definitional tuple engine plus the published limit form, `OK` default `4.0` s `154247` checks, `--deep` `OK` `5.3` s `299821` checks, `14.6` MB peak): item 1 **PASS** (the record reconciliation of Sec. 2.3 reads the merged record correctly -- the period audit `6af4df39` (09:11) is newer than the fend note `cb776394` (08:11) and its audit `d8f1a969` (08:40), the fend rows do not cite it, the m2-stat-core sentence predates it at `582b67ec` (06:09), and no later note refutes PERIOD/ID-CUT/S0-BOUND-STRONG/SHORT-CLOSE-ALL -- so the judgement 'stale labels' is supported; the `S0 <= s0` arithmetic of Sec. 3 is re-derived line by line: `s0 = k + ((rho-k) mod q)`, S0-BOUND-MID at `q ∤ k`, LIMIT-FORCE at `s0`, and the two hypotheses are exactly LIMIT-REDUCTION's `S0 <= L-q-1` and `G >= S0+q+k`; Lemma BOUNDARY-S0's two equivalences and the interval complement are exact; block D counts only the `G` side, and the missing `L` side is automatic by the arithmetic and is checked at every covered instance by the audit verifier with `0` failures); item 2 **PASS with repair** R-O3FS2-1 (NONORBIT-S0 is stated OPEN and not proved; no whole-`c=2` closure; `c=3` NOT STARTED; LIMIT-FORCE(1), unrestricted periodicity and rotation closure are recorded and unused; but Lemma NONORBIT-COVER's proof cited MID-COVER-S0 after proving `G >= S0+q+k`, while its hypothesis is `s0 <= G-q-k` with `s0 = k+delta` -- false at `(q,rho,G,k) = (4,0,21,10)` where `s0 = 12 > 7`; the repair routes through LIMIT-REDUCTION at `S0`, which is exactly the same reduction and keeps the conclusion); item 3 **PASS** (`O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, the branch changes only docs and a stdlib Python verifier, no Lean, axiom, `sorry` or `admit`); item 4 **PASS with repair** R-O3FS2-2 (packet verifier rerun default `OK 42649139`, `--deep` `OK 254310`, `--mutate` `4/4`, `11.5` MB peak; every pin is reproduced by the audit verifier -- `A 5208/22008`, `B 240/330` maxima `(1,2,3,5,5,9,9,13)/(1,2,3,5,5,9,9,13,13)` digests `1101527312327223081`/`2158045671333637497`, `C 336/504` rows and witnesses `58`/`4`, `D 57816/12276/712` (deep `115427/25382/712`), `E 31799804`, `F 21173600` -- and the note's block-F count is clarified: `21,173,600` is the verifier's counting convention, `10,727,493` conditions are evaluated); `O3` stays **OPEN**, `E16` stays **OPEN**.>>

**NOTE (2026-12-23, O3 non-orbit `S0` packet; UNAUDITED).** [x10-o3-nonorbit-506.md](x10-o3-nonorbit-506.md) (exact verifier [verify_506_x10_o3_nonorbit.py](verify_506_x10_o3_nonorbit.py), default `OK` `710805` checks about `13` s, `--deep` `OK` `3129747` about `28` s, `8/8` semantic mutations caught, `11.5` MB peak) proves Theorem FRONT-FORM (for `1 <= s <= k-q-1`, `L_s = -R(s)+X(s)-X(rho-s)+X(rho+s-k)-RD(s)+RD(k-s)`) and hence that the prefix forms at `k >= 2q` depend only on `k mod q` (Corollary K-RED), proves `S0(q,0,k) <= q-1` for every `q ∤ k` by a Parseval argument on the audited Lemma E-RHO0, and **REFUTES Conjecture NONORBIT-S0** of the forceshort2 entry: at `q = 12` the non-orbit pairs `(rho,k) = (2,20), (2,30), (2,32), (10,28), (10,30)` have primitive common zeros of `L_1..L_{q-1}` with exact `S0 = 12,20,24,20,20` (the maximum over the `242` non-orbit pairs is `24 = 2q`; no counterexample at `q <= 11`, complete for every `k >= q`, or at `q = 13` with `--deep`). So the `S0 <= q-1` target is false and Lemma NONORBIT-COVER can no longer cover the window as a class; at `rho = 0` its hypothesis is now a theorem, so at `rho = 0` the window is covered for `G >= 6q-3` (on the audited imports). No `k`-uniform non-orbit `S0` bound better than the audited `S0 <= q+k-1` is proved; the window stays OPEN. No label is changed; `E16` stays `OPEN`; `O3` stays `OPEN`.

AUDIT-STATUS: <<Independent audit `o3nonorbitaudit-20261223` (2026-12-23), [x10-o3-nonorbit-506-review.md](x10-o3-nonorbit-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_nonorbit_audit.py](verify_506_x10_o3_nonorbit_audit.py), no shared code, standard library only, own list-based definitional engine cross-checked against an independent bit-mask engine, `OK` default `41018` checks `17.8` s, `--deep` `OK` `101528` `32.9` s, `--mutate` `8/8`, `13.3` MB peak): item 1 **PASS with repair** R-O3NO-1 (Theorem FRONT-FORM's region split re-derived: `C2_s = X(s)` since `s+j <= s+q-1 < A`; every `C3` index is in the `H` region since `s+q-k <= -1`; the band split at `x0 = A-s-q` and at `A` gives `B_s = -R(s)+Y(s)-RH(s)` from the three `q`-window telescopings, and the RD form follows by expanding `H = F - Delta`; the parenthetical `x <= G-s-q-1 < A (as s >= 1)` is false -- `s <= k-q-1` gives `G-s-q > G-k` -- repaired in the note, conclusion unchanged; the `q = 12` witnesses are genuine: at `(rho,k) = (2,20),(2,30),(2,32),(10,28),(10,30)` the words `923,403,403,403,403` are primitive, all `L_1..L_11` vanish definitionally at the least `G`, at `G+q` and at `d = 2q`, the least witnesses are `923/403/403/403/403` with `4/24/24/24/24` survivors, exact `S0 = 12,20,24,20,20`, maximum `24 = 2q` over `242` pairs and exactly those five above `q-1`); item 2 **PASS** (NONORBIT-S0 is reported REFUTED, not proved, and no scan at `q <= 11` or `q = 13` deep finds a counterexample, so `q = 12` is least; Theorem NONORBIT-S0-RHO0 re-derived by the Parseval step `|E_i|^2 = C(0)` and `E_0 = 0`; the data suggestions `S0 <= 2q` and `S0 <= 3q-2` are explicitly unproved); item 3 **PASS** (no whole-`c=2` closure, `c = 3` NOT STARTED, and LIMIT-FORCE(1), unrestricted periodicity and rotation closure are recorded and unused; LIMIT-Z is cited only as context); item 4 **PASS** (`O3`/`E16` stay **OPEN**, exactly `eps = 1/20`, and the branch changes only two research documents, one gap-map NOTE and one stdlib verifier -- no Lean, `axiom`, `sorry` or `admit`); item 5 **PASS** (packet verifier rerun default `OK 710805`, `--deep` `OK 3129747`, `--mutate 8/8`; every pin is reproduced by the audit verifier -- `A 18800/69488`, `B 770/1400`, `C 1680/5752` (`2520/13816`), `D 770/670612` (`1058/3029332`), `E`, `F` maxima `1,2,3,5,5,9,9` and non-orbit/orbit maxima `(1,1,2,3,4,5,6)`/`(4,7,10,13,16,19,22)`, `G 12928`, `H 60/55/54`). `O3` stays **OPEN**, `E16` stays **OPEN**.>>

**NOTE (2026-12-23, O3 `k`-uniform `S0` packet; UNAUDITED).** [x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) §0 (exact verifier [verify_506_x10_o3_kuniform.py](verify_506_x10_o3_kuniform.py), default `OK` `88208` checks about `2.2` s, `--deep` `OK` about `2.4` s, `7/7` semantic mutations detected, `14.3` MB peak) proves Theorem FRONT-POLY (in the front range `L_s = [x^s] (x^k-1)(1-x^(rho-k))W`, so the front forms are `q`-periodic) and Theorem FRONT-ZERO (one full front period at `k >= 2q+1` has exactly the binary zeros whose Fourier support lies in `locus(g_1) u locus(g_2)`), hence `S0 <= q` when `g_1 | g_2` or `g_2 | g_1`; it proves Corollary TAIL-G2 (`S0 <= k + gcd(q,k-rho) - 1` for non-orbit `k >= 2q+1`, improving the audited `S0 <= q+k-1`), and **REFUTES every `k`-uniform non-orbit `S0` bound**: at `q = 12`, `rho = 2` the primitive word `403 = 000110010011` has a vanishing full front period, so `S0 >= k-q` for every `k = 6 (mod 12)`, and the exact values are `S0(12,2,k) = 20, 32, 44` at `k = 30, 42, 54` (the first reproducing the audited pin). The suggested `S0 <= 2q` and `S0 <= 3q-2` are therefore not `k`-uniform; the remaining `S0` route is the `k`-dependent `S0 <= G-q-k`, which stays OPEN. No label is changed; `E16` stays `OPEN`; `O3` stays `OPEN`.

AUDIT-STATUS: <<Independent audit `o3kuniformaudit-20261223` (2026-12-23), [x10-o3-kuniform-506-review.md](x10-o3-kuniform-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_kuniform_audit.py](verify_506_x10_o3_kuniform_audit.py), no shared code, standard library only, own two-arc definitional engine cross-checked against its own re-implementation of E-ID-BAND, `OK` default `63724` checks `1.6` s, `--deep` `OK` `63797`, `--mutate` `5/5`, `13` MB peak): item 1 **PASS** (the six term coefficient multipliers are re-derived and summed exactly -- the first three to `M_tail = a^-1 b (a-1)^2`, the last three to `-(a-1)(b-1)`, the total to `M_front = (a-1)(1-b a^-1)` -- and checked in the ring at `1323` instances; `FRONT-POLY` is reproduced against my own definitional two-arc `E_s` at `15360` instances, `FRONT-PERIOD` at `2064`, `TAIL-POLY` at `16260`; `FRONT-ZERO` is re-proved from `V_j = M_j |hat p(j)|^2` and confirmed by exact cyclotomic divisibility at `3448` cases; the exact data is reproduced by full enumeration: `S0(12,2,k) = 20, 32, 44 = k-q+2` at `k = 30, 42, 54`, `403` primitive with first nonzero lag `20` at `k = 30`, the census `24,24,24,0,0,0` at the `q = 12` pins and `(204,200,4,0)` at `q <= 9`); item 2 **PASS with repair** R-O3KU-2 (`NO-UNIFORM` is a proved refutation, not a bound, `TAIL-G2` is `k`-dependent, and `S0 <= 2q`/`3q-2` are labelled refuted as `k`-uniform statements; but the Sec. 6 sentence "union words have `S0 >= k-q`" asserts an unconditional lower bound that is proved only in the front range `k >= 2q+1` and is false below it at an admissible window instance `(q,d,G,L,k) = (5,5,26,26,9)` with `S0 = 1 < 4 = k-q`; the sentence is restricted, no label changes); item 3 **PASS** (no whole-`c=2` closure -- the middle window stays OPEN -- `c = 3` NOT STARTED, and `LIMIT-FORCE(1)`, unrestricted periodicity, rotation closure and the `q-1` route are recorded and unused; `LIMIT-Z` is not assumed by any proof); item 4 **PASS** (`O3`/`E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, and the branch changes only two research documents, one gap-map NOTE and one stdlib verifier -- no Lean, `axiom`, `sorry` or `admit`); item 5 **PASS with repairs** R-O3KU-1, R-O3KU-3 (packet verifier rerun default `OK 88208`, `--deep` `OK 88208`, `--mutate 7/7`; every pin was independently reproduced -- `A 15360`, `B 2064`, `T 58692`, `C (204,200,4,0)` / `(285,273,12,0)`, `C12 6`, `D 6`, `E 288`, `F 11792`, `G (-2,-1)`, `H (20,32,44)` -- but block `T`'s pin was `None` despite the note's claim that every block value is pinned, and the `--mutate` path returned success even with a survivor; both are repaired). `O3` stays **OPEN**, `E16` stays **OPEN**.>>

**NOTE (2026-12-23, O3 front-period packet; UNAUDITED).** [x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) §0 (exact verifier [verify_506_x10_o3_frontperiod.py](verify_506_x10_o3_frontperiod.py), default `OK` `78982` checks about `2.5` s, `7/7` semantic mutations detected, `11.7` MB peak) proves **Theorem MID-LAG** from the audited chain: for every `q ∤ k` with `k >= 2q+1`, `S0(q,rho,k) <= k`, i.e. the first nonzero coefficient after the front is at lag at most `q`; the mechanism is `T_k = T_s0 = L_s0 = -cut_k != 0` at a primitive union word (the tail is `g_2`-periodic by TAIL-SUPPORT and ID-CUT is exact at `s0`), which improves the audited `S0 <= q+k-1` and the merged `S0 <= k+g_2-1`. Corollary MID-COVER-LAG covers the window whenever `2k <= G-q`; in the pinned sample (`q <= 24`, `G = rho+6q`, `L = G`) that is `2300` of `8803` window instances against `1078` for MID-COVER-S0. Exact data: at `q = 12` the lag maxima are `g_2-2` (`2`/`4`) and at `q = 20` the lag reaches `8`; the pattern and the value `S0 = k-q+2` at `q = 12`, `rho = 2` are data, not theorems. A constant lag bound stays OPEN: it needs a middle-range identity, and the middle forms are not functions of `W`. No label is changed; `E16` stays `OPEN`; `O3` stays `OPEN`.

AUDIT-STATUS: <<Independent audit `o3frontperiodaudit-20261223` (2026-12-23), [x10-o3-frontperiod-506-review.md](x10-o3-frontperiod-506-review.md) (audit verifier [verify_506_x10_o3_frontperiod_audit.py](verify_506_x10_o3_frontperiod_audit.py), no code reuse, stdlib only, definitional pair-histogram engine, `OK` `60480` checks `5.9` s `11.6` MB): item 1 **PASS with repair** R-O3FP-1 (Theorem MID-LAG re-derived line by line from FRONT-ZERO, TAIL-SUPPORT, TAIL-POLY, ID-CUT and CUT-A-KERNEL at their audited scopes -- `T_k = T_s0 = L_s0 = -cut_k != 0` at a primitive union word -- and reproduced definitionally at `q = 12` on all `96` union words and exhaustively for `q <= 7`; the `W` display is stated on `P = w[:G]` instead of the `q`-periodic `p` and is repaired; Corollary MID-COVER-LAG re-derived from MID-LAG and the audited LIMIT-REDUCTION, with `E-FORCE` checked definitionally at the strict instance `(5,5,31,31,12,1)` where MID-COVER-S0 does not apply); item 2 **PASS** (no `c = 2` closure -- the middle window stays OPEN -- `c = 3` NOT STARTED, and `LIMIT-FORCE(1)`, unrestricted periodicity at `q = 8`, rotation closure at `q = 6` and the `q-1` route are recorded and unused; `EFORCE-ROTCLS` is applied only as the audited implication from the proved `E-FORCE`); item 3 **PASS** (`O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`; the branch changes only two research documents, one gap-map NOTE and one stdlib verifier); item 4 **PASS with repair** R-O3FP-2 (packet verifier rerun default `OK 78982` in `2.2` s `11.5` MB and `--mutate 7/7`; every block value is pinned in `PINS`, every failure is fatal through `check`/`main`, the argument test is exact membership and the checks are non-vacuous; `17` further mutations on copies: `10` caught, the `7` survivors being `5` check removals, `2` weaker true checks (`ck >= 0`, the `S0` cap `k-1`) and one valid `G`-shift; the primitive-word count `4092` in the note's block E description is wrong, it is `4020`, and is not pinned by the packet verifier -- corrected in the note and pinned in the audit verifier). `O3` stays **OPEN**, `E16` stays **OPEN**.>>

**NOTE (2026-12-23, O3 middle-range identity packet; UNAUDITED).** [x10-o3-midid-506.md](x10-o3-midid-506.md) §0 (exact verifier [verify_506_x10_o3_midid.py](verify_506_x10_o3_midid.py), default `OK` `165985` checks about `4` s, `8/8` semantic mutations detected, `12` MB peak) proves **Theorem MID-ID**, the explicit middle-range identity for `E_s` at `s = k-r`, `1 <= r <= q` (the `E-ID-BAND` boundary `G-s-q in [A-q+1, A]`), in terms of the `q`-periodic `f, h, Delta` and the correlations `Phi(k-r)`, `C(k-r)` plus `r`-term partial sums, and **Corollary BLOCK-SUM**, the same summed over the middle block; it also proves **Proposition RHO0-MID** (`rho = 0` gives `M_j = -Phi(k-q+j)` exactly) and records the zero-window mechanism that would give `S0 <= k-q+g_2-2` there (vacuous at `rho = 0`, where no primitive union word exists). Exact data at `q = 12` with the exact rational union test: `100` span words and `24` primitive union words per pair, `sum_j M_j = cut_k/2` on every span word, first-nonzero lag maximum `g_2-2 = (2,4,4,2)`. If the span identity or the block zero-set statement is proved, then `S0 <= k-1` for every `q ∤ k`, `k >= 2q+1`; neither is proved, and the plain block sum is not always nonzero (`rho = 0`). No label is changed; `E16` stays `OPEN`; `O3` stays `OPEN`.

AUDIT-STATUS: <<Independent audit `o3mididaudit-20261223` (2026-12-23), [x10-o3-midid-506-review.md](x10-o3-midid-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_midid_audit.py](verify_506_x10_o3_midid_audit.py), no shared code, standard library only, own bit-rotation pair counter cross-checked against a naive loop, own exact span solver, `OK` `521899` checks `8.6` s `12.0` MB): item 1 **PASS** (Theorem MID-ID re-derived line by line -- the two band splits at `A-k+r-q` and `A-k+r`, the `q`-window `f f` difference `-Phi(k-r)`, the `x' = x+q` shift of the `f h` sum giving `sum_{x=A}^{A+r-1} f_x h_{x+k-r}`, `h_x - f_x = -Delta_{x+k-rho}`, `C2_s = C(k-r)` and the `C3_s` split at `j = q-r` -- and reproduced by my own engine at the `126000` packet checks (`73164` nontrivial), `582216` on a wider family and `336456` at the exact boundary hypothesis `G >= 2k+q`, no failure); item 2 **PASS with repairs** R-O3MI-1, R-O3MI-2, R-O3MI-3 (both bounds are stated OPEN and only the implications from MID-HALF/MID-LOCUS to `S0 <= k-1` are claimed, and both implications are re-derived; the `rho = 0` mechanism is correctly recorded as vacuous by Lemma RHO0-UNION; but MID-HALF/MID-LOCUS were quantified over `k >= 1` although `M_j = L_{k-q+j}` is undefined for `k < q`, so they are restricted to `k >= 2q+1`, with no counterexample in an extended scan at every `k >= q`, `q <= 6`; the Sec. 4.2 period-sum display misses the factor `q/g_2` (the zero conclusion stands); and the "Delta is not periodic on the span" sentences are weakened -- at `(q,k) = (12,30)` `64` of the `100` span words have `Delta` `g_1`-periodic and `16` have it `g_2`-periodic); item 3 **PASS** (no `c = 2` closure, `c = 3` NOT STARTED, the refuted routes `LIMIT-FORCE(1)`, unrestricted periodicity, rotation closure and the `q-1` route recorded and unused, `LIMIT-Z` not assumed); item 4 **PASS** (`O3`/`E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, the branch changes only two research documents, one gap-map NOTE and one stdlib verifier -- no Lean, `axiom`, `sorry` or `admit`); item 5 **PASS with repair** R-O3MI-4 (packet verifier rerun default `OK 165985`, `--mutate 8/8`; every pin reproduced by my own engine -- `A 126000`, `B 19440`, `C 19440`, `D_census ((2,30,100,24),...)`, `D_ident 400`, `D_lag (2,4,4,2)`, `E (30,66)`, `D_offspan (-1,6)`; the lag maximum's `if l is not None` filter silently hid a vanished primitive block and is removed, pin and count unchanged); `O3` stays **OPEN**, `E16` stays **OPEN**.>>

### O4. `X10'` decoder remainder at `B = L` (E22)

**Statement.** An `O(nL)` slice decoder with a `VERIFY_u` certificate on the
three pieces of x10-decoder §6.2, plus the full `(P-sound)` (`B > L`) for the
new slice branches (the guard half is E20, the slice half is O5).
Precisely, `H_10 \ VC` is the disjoint union

```
(RES \ H_R1)
u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
u (NP1-home \ VC),
```

and each piece needs `(P-complete)` plus a slice certificate; the guard half
of `(P-sound)` for `|S| > L` is already supplied by `Psi_long` (E20).

**Slice.** `R0 = {h = L}`, `L >= 400`; for `L < 400` the slice is covered by
the `SHORT` tag 10 (x10-decoder §7, short-read-shared-verify-506.md).

**Already ruled out.** The fixed-width `k`-mer spectrum cannot determine every
primitive truth (linear-time-full-read-decoder-506.md Theorem B, audited). The
joint 9-mer spectrum is obstructed on two open pieces at once
(x10-np1-506.md, audited: a certified pair with equal 9-mer spectra in
different pieces). The all-lag FFT front end is `O(nL log L)` under a labelled
convolution conjecture (composition3 §7.3). Spectrum plus pair data is not
complete (reflection mates at `L = 15`, x10-decoder §7 item 2). The `Psi_U`
guard route is refuted (E21). The ungated Euler branch is refuted in full by
(I-REF) (x10-decoder §1.3), and the dispatch ACAG branch is also refuted in
full (shared-verify-composition §5). The three-`C` remainder `R_rem u N_rem` is
explicitly still open (x10-cand3-r1-506.md, x10-cand3-r1-next-506.md), and
the near-periodic `B = L` pieces have their own open marginal band
(shared-verify-composition §5).

**Progress, not a closure (2026-12-13).** The decoder-half note
[x10-decoder-half-506.md](x10-decoder-half-506.md) §0.2 proves, at
`B = L` and `L >= 16`, that the new order-16 branch `out_inv16` is
promise-certified on `H^(15) = {k* <= 15}` with `c_q = C_0 = 10^18` and
`O(nL)` work, so the slice `{k* = 15}` is closed by I16 at that scope
(the `k* <= 14` part was already covered by the imported branches). The
independent audit
[x10-decoder-half-audit-506.md](x10-decoder-half-audit-506.md) §0 passes
the mathematics with repairs, which are applied in the note's §10; the
repaired note is not re-audited. The remainder `T_16`, the `NP1-home`
piece and the `SUPERLIN` piece at `k* >= 16` stay **OPEN**: the note
proves no `O(nL)` decoder for any of them. The note is not
Lean-checked, so this leaves O4's label OPEN.

**Audited progress, not a closure (2026-12-13, order-16 packet).** The
order-16 note [x10-t16-506.md](x10-t16-506.md) §3.2 is independently
audited in [x10-t16-audit-506.md](x10-t16-audit-506.md) §0, **PASS with
repairs**, R1-R8 applied on `research/506-s50-t16audit-20261213`, not
re-audited. It proves the order-16 Eulerian lift `out_eu16` (tag `20`,
which is free: the registry above registers `0`-`19` and leaves `15`
free) promise-certified on `E_16` with `c_q = C_0 = 5 x 10^18`, worst-case
`O(nL)` and slice `(P-sound)`. Since `E_15 subset E_16` (its Proposition
2.1), the part of `T_16` inside `E_16` - in particular all of
`E_15 cap T_16` - is decoded, and `T_16 \ E_16` remains. Its Theorem O16
rules out every fixed-order inversion/Eulerian spectrum branch on `T_16`
(the four-marker family, modulo the recorded `REFL` reading) and every
dense inversion with a constant uniform in `k`: a method obstruction, not
a general lower bound. The note's remainder display needed repair R1
(the NP1-home and SUPERLIN pieces must be intersected with `E_16^c`), and
its verifier's below-gate `O(nL)` needed repair R2. O4 stays **OPEN**:
`T_16 \ E_16`, the `NP1-home` and `SUPERLIN` pieces at `k* >= 16`, and
the full `(P-sound)` for `B > L` are not closed. (The decoder-half note is
part of `origin/optimal-noisy` at `7c9a8635`; it is not on
`main` and not Lean-checked.)

**Audited progress, not a closure (2026-12-13, `X10'` remainder packet).**
The remainder note [x10-remainder-506.md](x10-remainder-506.md) (branch
`research/506-s50-x10rem-20261213` at `1863b2db`) is independently audited
in [x10-remainder-audit-506.md](x10-remainder-audit-506.md): **PASS with
repairs R-1--R-4** (R-1 the family definition in Theorem C1, R-2 the `ceil`
step in Theorem C2, R-3 the recorded `C2odd`/`C3neq` readings, R-4 a vertex
count), applied on `research/506-s50-x10remaudit-20261213`; the repaired
note is not re-audited. It proves, at `B = L` and `L >= 400`:

- `NP1-home cap E_16 != empty` at `L = 2000` (`S_NP`, in `P`) and
  `SUPERLIN cap {k* >= 16} cap E_16 != empty` at `L = 400` (`S_SING`, in
  `U`), so the `E_16^c` intersections of the remainder display (repair R1
  above) cannot be dropped;
- `E_16 cap T_16 \ E_15 != empty` at `L = 400` (`S400`, with `k* = 200`,
  `Phi_16 = 1`, `Phi_15 > 1`);
- two method obstructions on `T_16 \ E_16`: no exact-recovery
  tensor-inversion branch of order `k(L)` (dense or sparse) is
  `(P-complete)` on `T_16` at a gate `<= C N*` for any fixed `C`
  (Theorem C1), and the alignment statistic fails `(H)` on the
  four-marker family (Theorem C2);
- binary census `L = 17, 18` (and the imported `L = 19, 20` rows,
  recomputed in the audit): every `k* >= 16` word is in `E_15 cap E_16`.

None of this closes O4: `T_16 \ E_16`, `P \ E_16`, `U \ E_16` and the full
`(P-sound)` for `B > L` remain open, so O4 stays **OPEN**.

**Audited progress, not a closure (2026-12-13, circuit-likelihood
packet).** The note
[x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md) is
independently audited in
[x10-circuit-likelihood-audit-506.md](x10-circuit-likelihood-audit-506.md):
**PASS with repairs R-1--R-7** (applied; the repaired note is not
re-audited). At `B = L`, `L >= 400`, it proves:

- `F_m subset T_16 \ E_16` for `m >= 182` (modulo the recorded
  `REFL`/`C2odd`/`C3neq` readings): `F_m` is a family of
  `Theta(L^3)` primitive rotation classes (four `C`'s, `A`-runs
  `>= m-1`, `L = 11m`) sharing one order-`k` spectrum for every
  `k <= m`, so `Phi_16 >= |F_m|` and `T_16 \ E_16` is nonempty;
- `P \ E_16` and `U \ E_16` are nonempty, by the exact literal words
  `S_P` (`L = 8800`) and `S_U` (`L = 2002`), so all three pieces of the
  remainder display are witnessed nonempty as differences;
- a method obstruction: no branch of the named circuit-list likelihood
  family `CL` (read-dependent order, tensor-inversion `Dhat_k` with the
  realised-order gate `C_B(k) L (ln2)(u+1)`, canonical explicit circuit
  list, whole-read likelihood argmax, `O(nL)`) is `(P-complete)` on
  `T_16` at gate `<= C N*` for any fixed `C`.

This is not a general lower bound, and it proves no decoder: the note's
`CL` is one named family, and read-guided circuit search, implicit
circuit scoring, other graph estimators with another certificate and
non-circuit-list statistics are outside it. `T_16 \ E_16`, `P \ E_16`,
`U \ E_16` and the full `(P-sound)` for `B > L` remain open, so O4 stays
**OPEN**.

**Audited progress, not a closure (2026-12-13, `X10'` remainder order-16
blindness).** The note [x10-pu-remainder-506.md](x10-pu-remainder-506.md)
(branch `research/506-s50-x10pu-20261213` at `aaf90791`) is independently
audited in
[x10-pu-remainder-audit-506.md](x10-pu-remainder-audit-506.md): **PASS
with repairs R-A1--R-A7** (applied on
`research/506-s50-x10puaudit-20261213`; the repaired note is not
re-audited). At `B = L` it proves:

- Lemma 2.1 (blindness): if two truths of length `L` have equal order-`k`
  spectra and distinct classes, then no exact-estimate branch (output a
  function of `Dhat_k` and coins independent of the reads and truth) with
  `Pr[Dhat_k != D_k] <= 2^-v` is `(P-complete)` on a home class
  containing both, because `min Pr[correct] <= 1/2 + 2^-v`;
- `D_16(S_0) = D_16(S_18)` literally, and `S_0`, `S_18` (the
  `20`-periodic `A^19 C` with one reflected `C` defect) are distinct
  rotation classes in `P \ E_16`, for every `L` a multiple of `20` with
  `4000 <= L <= 4^9`;
- `S_U`, `S_U'` (three isolated markers at `0,100,300` resp.
  `0,100,500`) are distinct rotation classes in `U \ E_16` with equal
  `D_16`, for every `L >= 2000`.

So the exact order-`16` (and every lower order) spectrum family is not
`(P-complete)` on `P \ E_16` or `U \ E_16` at any gate, and a decoder for
either piece must use information beyond the order-16 spectrum. This is a
method obstruction for one family, not a general lower bound, and it
proves no decoder: neither piece gains a slice `(P-sound)`, so O4 stays
**OPEN**.

**Audited progress, not a closure (2026-12-13, anchor-consensus packet).**
The note [x10-anchor-506.md](x10-anchor-506.md) (branch
`research/506-s50-x10anchor-20261213` at `bc4144f6`) is independently
audited in [x10-anchor-audit-506.md](x10-anchor-audit-506.md): **PASS with
repairs R-A1--R-A9** (R-A1--R-A7 applied on
`research/506-s50-x10anchoraudit-20261213`; the constant repairs
R-A10--R-A12 are recorded there but not applied in that entry; they are
applied in the 2026-12-14 repair entry below; the repaired note is not
re-audited). At `B = L` it proves, for the `SING` part of `U \ E_16`:

- the home class is not empty: `SING cap H^(16)` is nonempty exactly for
  `2 <= L <= 3^16+16` (the upper bound is a counting argument, the
  construction a de Bruijn segment plus one unique letter);
- `ANCHOR` is `(P-complete)` on `SING cap H^(16)` for `L >= 16` and
  `L >= 400` with the repaired `N_q = 4L(u+2) <= 6 x 10^8 N*`,
  worst-case `O(nL)` after the hash-lookup repair, error `<= 2^-u` on that
  slice; the audit records that the recorded constants do not close at
  `u = 3,4` at the unrepaired `N_q = 3L(u+2)` nor at `L = 16`, and that
  `ANCHOR` always abstains for `2 <= L <= 15` (so the unrepaired Theorem A is
  false there);
- the slice `(P-sound)` on `H^(16)` (Theorem A'), after the consensus
  repair R-A5;
- exact A-rich obstructions on the pair `S_U`/`S_U'` of
  [x10-pu-remainder-506.md](x10-pu-remainder-506.md) (both `SING \ H^(16)`,
  `A^16` `1952` times, anchor mean `15.534073668...n` vs non-anchor
  `0.280512929...n > n/4`, max-match locator failure `0.354368068... > 7/20`
  even with exact anchors) and the exact marker-gap ratio
  `3249L/(L+59)^2` (above `1` only for `L <= 3129`).

None of this closes O4: `U cap H_SING16` is not known to be nonempty (the
literal `S_SING` of [x10-remainder-506.md](x10-remainder-506.md) has
`k* = 200`), a decoder for `A`-rich `SING` is not known, `T_16 \ E_16`,
`P \ E_16` and `U \ E_16` are untouched, and the full `(P-sound)` for
`B > L` remains open. O4 stays **OPEN**.

**Repair applied, not a closure (2026-12-14, anchor-consensus repair
packet).** The note [x10-anchor-506.md](x10-anchor-506.md) is repaired on
`research/506-s50-x10anchorfix-20261213` (based on the audit branch at
`980ed78e` with `origin/optimal-noisy` merged) by R-A8 and R-A10--R-A12;
Section 9 of [x10-anchor-audit-506.md](x10-anchor-audit-506.md) records the
repair while its Section 0 verdicts stand unedited. The repaired Theorem A
is `(P-complete)` on `SING cap H^(16)` at `B = L` for **every `L >= 17`**
(not only `L >= 400`) with `N_q = 4L(u+2) <= 6 x 10^8 N*`, worst-case
`O(nL)`, error `<= 2^-u` split as
`2^-(u+1) + 2^-(u+2) + 2^-(u+3) + 2^-(u+3)`: the non-anchor mean is
`p0 = 4895006685782884121/81920000000000000000 = 0.059753...` by
per-distance counts (the audit's overcount was `0.175750...`), and the
located probability is
`p_loc = 2019089894973348173767/2621440000000000000000 = 0.770221... >= 3/4`
for `L >= 17`. `L = 16` is **not** `(P-complete)`: for `S = A^15 C` the
located probability is `0.442158... < 1/2`, so `ANCHOR` abstains. The slice
`(P-sound)` on `H^(16)` (Theorem A') is unchanged. None of this closes O4:
`U cap H_SING16` is still not known to be nonempty, `A`-rich `SING` is
still undecoded, `T_16 \ E_16`, `P \ E_16`, `U \ E_16` are untouched, and
the full `(P-sound)` for `B > L` remains open. O4 stays **OPEN**.

**Audited partial progress, not a closure (2026-12-14, `X10'` rest packet).**
The note [x10-rest-506.md](x10-rest-506.md) (branch
`research/506-s50-x10rest-20261214` at `4b1d9231`) is independently audited in
[x10-rest-audit-506.md](x10-rest-audit-506.md) (exact verifier
`verify_506_x10_rest_audit.py`). At `B = L`, `L = 32`, the literal witness
`S = C A^15 D A^15` is confirmed in `U cap H_SING16` (primitive, `SING`,
`k* = 16`, `H^(16)`, not `H_R1` and so not `A`; the `H_V`, `H_ACAG^bal`,
`A_dag`, `NP1-home` classes are vacuous at `L = 32`), so **`U cap H_SING16` is
nonempty at `L = 32`** - the literal nonemptiness this section recorded as not
known is settled by one explicit word. The note's stronger claim that `S` lies
in `E_16^c` is **refuted by the audit**: `Phi_16(S) = 1` exactly (BEST theorem
with `t_w = 1`, `prod (outdeg-1)! = 1`, `prod mult! = 1`, and brute-force
circuit enumeration agreeing), so `S in E_16`; the step "two
non-cyclically-equal `A^15` excursions give `Phi_16 >= 2`" is invalid, and
Lemma 2.2 of [x10-remainder-506.md](x10-remainder-506.md) applies with `m = 1`
and predicts uniqueness. Hence the witness lies in the already-decoded `E_16`
branch, `U cap H_SING16 cap E_16^c` is still not known to be nonempty, and the
"part of `U \ E_16` inside `H^(16)`" is not certified nonempty. `A`-rich
`SING` is still undecoded, `T_16 \ E_16`, `P \ E_16`, `U \ E_16` are untouched,
and the full `(P-sound)` for `B > L` remains open. O4 stays **OPEN**.

**Repair and targeted `E_16^c` search (2026-12-14, `X10'` rest repair packet).**
The note [x10-rest-506.md](x10-rest-506.md) is repaired on
`research/506-s50-x10restfix-20261214` per the audit: Theorem 1 is restated as
`S in U cap H_SING16 cap E_16` (the `E_16^c` half is withdrawn; `Phi_16(S) = 1`
by BEST and brute force) and the unsupported "certifies the part of
`U \ E_16` inside `H^(16)`" clause is withdrawn;
[x10-rest-audit-506.md](x10-rest-audit-506.md) keeps its FAIL verdicts and
gains a dated repair record. The repair note
[x10-rest-fix-506.md](x10-rest-fix-506.md) (exact verifier
`verify_506_x10_rest_fix.py`, 64 checks) exhibits `S' = C A^15 G A^16` at
`L = 33` with `S' in U cap H_SING16` and `Phi_16(S') = 2` exactly (BEST theorem
and brute-force enumeration agree), so `U cap H_SING16 cap E_16^c` is
**nonempty at `L = 33`** and the possible inclusion
`H_SING16 cap U subset E_16` is refuted. The targeted search over `A`-run
words with at most two non-`A` letters found no witness for `17 <= L <= 32`.
No `L >= 400` witness is found: a structured family at `L = 435` satisfies
every other membership but lies in `A_dag` (exact unique-9-mer false-match
weight `350267247782597/10077696000000000 < 1/20`), hence is not in `U`.
Since `L = 33 < 400` is in the `SHORT` range and no `L >= 400` member is known,
`U cap H_SING16 cap E_16^c` remains **open at `L >= 400`** and O4 stays **OPEN**.

**Audited progress on one piece, not a closure (2026-12-14, break-rate
packet).** [x10-pe16-506.md](x10-pe16-506.md) (branch
`research/506-s50-x10pe16-20261214` at `9e1b022b`) gives a
promise-certified branch at `B = L`, `L >= 2000`, on `NP1-home` with
`C_0 = c_q' = 1.575 x 10^12` and worst-case `O(nL)`: `(P-complete)` is the
imported near-periodic Theorem 2.1, and `(P-sound)` is new (Theorem A of the
note). Since `P \ E_16 subset NP1-home`, the `P \ E_16` piece of the
remainder gains both halves at `B = L` for this branch. It is independently
audited in [x10-pe16-audit-506.md](x10-pe16-audit-506.md) (PASS with repairs
R-A1--R-A6: the letter-count test must be centred at the channel image
`(14/15)m_b + L/60`, the norm argument needs the anagram case, the
concentration budget needs the `2^3` union factor, and the branch-local
tests belong to `out_q`, not to the shared `VERIFY_u`). The repaired note is
re-audited in [x10-pe16-reaudit-506.md](x10-pe16-reaudit-506.md) (PASS with
repairs R-B1--R-B2: the letter-count Bernstein exponent is `3n/(32L)`, not
`3n/(8L)`, and the budget still holds; `VERIFY_u` wording). `T_16 \ E_16`, `U \ E_16`, the full `(P-sound)` for `B > L`,
and the composition of the branch into the selector remain open. O4 stays
**OPEN**.

**Explicit `L >= 400` instance, verified finite (2026-12-14, `X10'` big-`E_16` packet; audited PASS in [x10-big-e16-audit-506.md](x10-big-e16-audit-506.md); supersedes the
"no `L >= 400` member is known" sentence above).**
[x10-big-e16-506.md](x10-big-e16-506.md) (exact verifier
`verify_506_x10_big_e16.py`, 45 checks) exhibits an explicit DNA word at
`L = 435` in `U cap H_SING16 cap E_16^c`: `k* = 16`, `SING` (`T` once),
`H^(16)` with `H^(15)` failing, `R1mult` failing, `A_dag` excluded
exhaustively over all 163 unique 9-mers (exact minimum false-match weight
`5668322603/103680000000 > 1/20`), and `Phi_16 = 2` (BEST theorem with
`t_w = 2` by Matrix-Tree, corroborated by enumerating the 8 pairing systems
of the three branch vertices, 2 of them single cycles). `A_dag` is defined at
`400 <= L <= 4^9`, so the check is at the class's own scope; `H_ACAG^bal`
and `NP1-home` are vacuous at `L = 435` and `H_V subset H_R1`. A second
instance at `L = 441` has `Phi_16 = 5`. Hence the sub-question "is
`U cap H_SING16 cap E_16^c` nonempty at `L >= 400`" is answered **yes** at
two explicit lengths and `H_SING16 cap U subset E_16` is refuted; no family
for infinitely many `L` is given, and no decoder
consequence follows (`T_16 \ E_16`, `P \ E_16`, `U \ E_16` and the full
`(P-sound)` for `B > L` are untouched). O4 stays **OPEN** as a leaf.

**Progress, not a closure (2026-12-14, `U \ E_16` packet).** The note
[x10-ue16-506.md](x10-ue16-506.md) (exact verifier `verify_506_x10_ue16.py`,
63 checks) works on `U \ E_16` at `B = L`. It proves the three-piece
reduction of that set (the classes `E_16` and `H^(16)` are incomparable:
`W33` is in `H^(16) \ E_16` and an `A`-run word at `L = 27` is in
`E_16 \ H^(16)`), re-derives the exact marker and break means
`(14/15)m_b + L/60` and `29/300 + (196/225)D_p/L` from the literal read law,
and proves a force-`SING` step from the marker count at
`n = 3150 L (u+2)` with the exact four-letter Bernstein union. It then proves
two method obstructions with exact pairs: a marker-count-only branch cannot
be `(P-complete)` on `U \ E_16` (`S_U`, `S_U'`, equal counts, distinct
classes), and no branch whose estimator uses only reversal-invariant
statistics - in particular the break-rate test at any lags - can be
`(P-complete)` there (`S_U` and its reversal; also `W33` and its reversal at
`L = 33`). It proves no decoder: the only complete slice certificate on a
sub-piece of `U` is the imported `ANCHOR` one on `H_SING16`. `U \ E_16` stays
**OPEN**, and O5 is unchanged.

**Progress, not a closure (2026-12-15, orient packet; audited PASS with
repairs R-O1--R-O9 in [x10-orient-audit-506.md](x10-orient-audit-506.md),
repairs re-audited PASS with repairs in
[x10-orient-reaudit-506.md](x10-orient-reaudit-506.md)).**
[x10-orient-506.md](x10-orient-506.md) (exact verifier
`verify_506_x10_orient.py`, 58 checks) proves at `B = L`, `L >= 400`, with
completeness constant `C = 2 x 10^10` and worst-case `O(nL)`: the ordered-pair mean law
`mu_p = (1/L)[alpha^2 L + alpha beta(m_a+m_c) + beta^2 N_p]` from the literal
read law with `alpha = 1/60`, `beta = 14/15`; the reversal-transpose law
`N_p(rev S)(a,c) = N_p(S)(c,a)`; McDiarmid concentration for the candidate
query at candidate-derived lags `Lambda(g)` (`|Lambda| <= 37`, union factor
1184) at `n = 200L(u+2)`. The wrapped `ANCHOR` branch (`ANCHOR` at `u+2` plus
the `VERIFY_ORIENT` filter: force-`SING`, letter counts, ordered pairs at
`Lambda(g)` within tolerance `196/(675L)`) is `(P-complete)` on `H_SING16`,
hence on `U cap H_SING16 cap E_16^c` (Theorem COMP), and rejects the reversal
rival `[rev S]` whenever `Gamma(S) >= 1` (Theorem REV; verified finite on
`S_U` lag 100, `W33` lag 16, and the `L = 435`/`441` witnesses at lag 1 with
`Gamma = 8`, and their reversals). Exact obstructions: a primitive pair at
`L = 33` in `SING \ H^(16)` with equal counts and equal pair matrices at every
lag of `Lambda(g*)` (steps 2--4 cannot prove `(P-sound)` there; ordered
triples at `(1,5)` separate the pair finitely); an all-lag-symmetric word
whose reversal is a distinct class (pair statistics at every lag cannot
separate it from its reversal); single-lag-100 equality for `S_U`/`S_U'`
separated at candidate lag 400 (also at 500, 1500, 1600; audit repair R-O9).
No decoder for `U cap (H^(16))^c` is
proved (the statistic is a verifier, not an estimator), and the full
`(P-sound)` clause stays open, so **O4 stays OPEN**.

**Progress, not a closure (2026-12-15, triple packet; audited PASS with
repairs R-T1--R-T2 in [x10-triple-audit-506.md](x10-triple-audit-506.md)).**
[x10-triple-506.md](x10-triple-506.md) (exact verifier
`verify_506_x10_triple.py`, 44 checks) takes up the orient packet's
`(P-sound)` residual at `B = L` and answers the ordered-triple question
negatively inside the bounded pattern class, with the orient claims
re-derived or labelled unaudited rather than imported. It proves the
general subset-expansion pattern mean under the literal read law
(triple case displayed; orient pair law as `k = 2`), conditional
McDiarmid budgets (natural `Lambda`-derived triples at `n = 1000L(u+2)`,
yardstick `10^11`, `O(nL)`), and the exact triple gap separating the
orient `L = 33` pair at offsets `(0,1,6)` (cell `(G,A,G)`, gap
`931/37125`, finite). Its Theorem OBS is a diagonal obstruction: for
every fixed `k, M, gamma` and every deterministic candidate-only rule
outputting at most `M` offset sets, there are `L >= 400` (rule-dependent)
and `S in SING \ H^(16)`, wrong `g*`, with equal counts, equal pair
counts at `Lambda(g*)`, equal `k`-pattern counts at all of `R(g*)`, hence
identical centres, and acceptance of `g*` under `S` with probability
`>= 1 - 2^{-(u+1)}` at `n = O(L(u+2))`; explicit `L = 600` Golomb-marker
instance for the natural rule. Scope: bounded deterministic
candidate-derived pattern-frequency verifiers only — no claim that the
wrapped `ANCHOR` branch is unsound, no decoder for `U cap (H^(16))^c`,
no general lower bound. No decoder and no `(P-complete)` on
`U \ E_16` is proved, O4 is unchanged, so **O4 stays OPEN**.

**Progress, not a closure (2026-12-15, anchor-off packet; audited PASS with
repairs R-AO1--R-AO5 in
[x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md)).**
Off-home `ANCHOR` on `SING \ H^(16)` cannot be `(P-complete)`: on the
`L = 600` witness the anchor set contains two distinct words with `c` at the
same offset (exact means above `n/4`, with a truth-window Bernoulli bound
and a valid `[0,L]` Chernoff exponent), so the chain check fails and
`ANCHOR` abstains (Section 4 of
[x10-anchor-off-506.md](x10-anchor-off-506.md)). On `S_U` the exact means
are also above `n/4` but the audit did not accept the displayed Chernoff
exponent; `A^399 C` abstains at the located gate in Monte Carlo (the audit
reproduces a located fraction of about `0.0025`, evidence only). The
`U \ E_16` decoder gap is unchanged; O4 stays **OPEN**.

**Progress, not a closure (2026-12-15, anchor-su packet; audited PASS with
repairs R-1--R-4 in [x10-anchor-su-audit-506.md](x10-anchor-su-audit-506.md)).**
[x10-anchor-su-506.md](x10-anchor-su-506.md) (exact verifier
`verify_506_x10_anchor_su.py`, 46 checks) proves a position-count
concentration theorem off-home: for a 16-mer `w` with no partial period, the
per-read position count `X` satisfies `X <= L/16` and `Var(X) <= E[X]`
(overlapping occurrences impossible; disjoint windows are independent only
given the read start), so Bernstein bounds
`P[count(w) <= n/4]`. Applied to `S_U` (`w = C G A^14`,
mean `0.280512...`, exponent `(u+2) * 2.399...`) this closes the `S_U`
second-word threshold step that the anchor-off re-audit left open: the chain
clash at `S_U` is now proved exactly as for the `L = 600` witness (whose
second word gets the elementary exponent `377.67...`). The note also records
the exact shift-mass identity `R = sum_{d != 0} r_d`, `r_d =
sum_j K(W_j^(d), W_j)`, and `P[located at d] <= r_d`, with the vote identity
inside a hit span; it does not bound the bad-vote mass beyond the crude
`R < 0.440443...` threshold. No decoder and no `(P-complete)` on `U \ E_16` is
proved, O4 is unchanged, so **O4 stays OPEN**.

**Progress, not a closure (2026-12-15, shift-mass packet; unaudited).**
[x10-shiftmass-506.md](x10-shiftmass-506.md) (exact verifier
`verify_506_x10_shiftmass.py`, 66 checks plus note-text checks) takes up the
bad-vote shift mass on `U \ E_16` at `B = L`. It re-proves the exact
identity `R(S) = sum_{d != 0} r_d` with `r_d = sum_j K(W_j^(d), W_j)` and
`P[located at d] <= r_d`, and the vote margin
`E[G_r] - E[V_r] >= n(R_0 - R)`, `R_0 = 0.440443...`. Its Theorem S is a
promise-certified located `ANCHOR` decoder on the explicitly defined subclass
`H_SM = {S in U cap SING cap E_16^c : R(S) <= 1/4, mean_S(w) <= 3/16 for every
competing c-word}`: `N_q = 32L(u+2) <= 4.4 x 10^9 N*`, failure `2^-u`,
worst-case `O(nL)`, certificate `g`. The subclass is nonempty outside
`H^(16)`: the literal `L = 451` word `S451` is checked in
`U cap SING cap E_16^c` with `k* = 19`, `Phi_16 = 2`, `R = 0.026337...`. The
`R > 1/4` part of `U \ E_16` (e.g. `S_U`, `R = 241.503...`), the `U \ SING`
parts and `B > L` remain open, and no impossibility for vote-based decoders
is proved, so O4 stays **OPEN**.

**Independent audit (2026-12-15).** [x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md)
(exact verifier `verify_506_x10_shiftmass_audit.py`) audits the shift-mass
packet without using its verifier as evidence. The exact shift-mass identity
and the located-mass bound PASS; the vote margin PASSES (it uses the
FKG-free bound, not the unproved FKG step of the anchor-off vote lemma);
Theorem S's interface statement, `N_q` comparison and `O(nL)` accounting
PASS with repairs, but its failure bound is **FAIL**: the displayed Bernstein
exponent is not implied by the stated variance bound (at `L = 400`, `u = 3`,
`m = 1` the justified exponent is `12`, below `23.411...`), even the
displayed formula drops below its target at `L = 1517`, and `B_2(L) > 1/4`
for `L >= 1677`. The `S451` memberships PASS with a decimal repair
(`0.054680`, not `0.054671`), and the imports are at audited scopes.
**O4 stays OPEN.**

**Repair (2026-12-15, shiftmassfix packet; unaudited).**
[x10-shiftmass-repair-506.md](x10-shiftmass-repair-506.md) records the
repair of Theorem S in [x10-shiftmass-506.md](x10-shiftmass-506.md)
(exact verifier `verify_506_x10_shiftmass_repair.py`). The statement is
unchanged (same `H_SM`, same `N_q = 32L(u+2)`, same failure bound
`2^-u`, `(P-complete)` on `H_SM` only); the proof is repaired by a
sharper second moment for a word position count in terms of its least
partial period, per-class least-period bounds, the `(S3)` cap combined
with the explicit `B_m(L)` bounds in a cap/finite split uniform in
`L >= 400`, and an unconditional oracle-localisation form of the margin
step. `S451` membership is rechecked under the unchanged definition.
The `R > 1/4` part of `U \ E_16`, the `U \ SING` parts, `B > L` and full
slice `(P-sound)` remain open, so **O4 stays OPEN**.

**Independent re-audit of the repair (2026-12-15, shiftmassreaudit packet).**
[x10-shiftmass-reaudit-review-506.md](x10-shiftmass-reaudit-review-506.md)
(exact verifier `verify_506_x10_shiftmass_reaudit.py`, written from the
definitions and sharing no code with the author's verifiers) independently
re-audits the Theorem S repair. Lemma 4.2a is re-derived and survives
exhaustive DNA and binary toys; Lemma 4.2b's `h_min(m)` table is reproduced
from chain-length subset sums and checked on all binary 16-mers (every class
`m = 1..16` is covered and attained); the per-class Bernstein exponent,
`B_eff`, the `L1(m)` table and all 5219 finite-range instances
`400 <= L < L1(m)` are recomputed exactly with rational log bounds, and the
cap/finite split covers every `L >= 400`, `u >= 3`; Lemma 2.4/`E4'`/`E5'` are
unconditional and nothing downstream uses the old conditional form; every
audit repair is answered and `S451` is rechecked in `H_SM` outside `H^(16)`.
Two minor repairs are applied (the `q16` decimal `0.440215` -> `0.440126`,
and the missing `B_m` comparison step). The `R > 1/4` part of `U \ E_16`, the
`U \ SING` parts, `B > L` and full slice `(P-sound)` remain open, so **O4
stays OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (applied on this review branch); every packet item passes after the repairs.>>

**Exact obstruction for located-vote decoders, not a closure (2026-12-15,
O4-decoder packet; unaudited).** The note
[x10-o4-decoder-506.md](x10-o4-decoder-506.md) (exact verifier
`verify_506_x10_o4_decoder.py`) takes up the `R > 1/4` part of
`U \ E_16` at `B = L` via the packet's option (3). On the named class
`S_U^(L)` (`T, C, G` at `0, 100, 300`, `A` elsewhere; in `U \ E_16`
for every `L >= 2000` by the audited pu-remainder entry above) it
proves a spaced-block joint bound: a located read has at most one
non-special block hit, the at least `floor(L/16)-3` non-special
blocks are independent Bernoulli(`p1`) hits given the read start
with `p1 = (4/15)(19/20)^15`, so one read is located with
probability at most `Pr[Bin(floor(L/16)-3, p1) <= 1]`. Consequently
every located-vote decoder (any function of the oracle-located
reads, abstaining on empty - in particular `ANCHOR`/`ANCHOR-SM`
consensus with perfect anchors) outputs `[S_U^(L)]` with
probability `< 7/8` at `u = 3`, `n = 160L` (at most `1/2` for
`L >= 2032`), and `< 7/8` at every fixed gate `n = K L (u+2)` for
`L >= 16*(128 + floor(9K/56))`; no such decoder is `(P-complete)`
on this class at any such gate. This is a method obstruction for
the named family only: non-located estimators, longer anchor
windows, `U \ SING`, the rest of the `R > 1/4` part, `B > L` and
the selector composition remain open, and no leaf is upgraded.
**O4 stays OPEN.**

**Independent audit of the located-vote obstruction (2026-12-15, O4-decoder
audit packet).** [x10-o4-decoder-review-506.md](x10-o4-decoder-review-506.md)
(exact verifier `verify_506_x10_o4_decoder_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-decoder-506.md](x10-o4-decoder-506.md): **PASS with repairs R1-R3**
(applied on the review branch). The class import `S_U^(L) in U \ E_16`
(audited pu-remainder), the spaced-block lemmas (at most three special
blocks; independent Bernoulli(`p1`) hits with
`p1 = (4/15)(19/20)^15 = 16*57^15/60^16`; located implies at most one block
hit), the binomial bound and the exact `9/10` ratio are confirmed, and the
every-fixed-gate threshold `L0(K) = 16*(128 + floor(9K/56))` is rechecked
exactly for `K = 1..3000`. Five exhaustive toys with clustered, wrap-around
and dense markers (different from the author's) confirm the per-start
inequality `P[located | x] <= Pr[Bin(N(x), p1)]`; no counterexample was
found. Repairs: R1 records that `S_U^(L)` is not in `H^(16)` (`A^16` occurs
`L-48` times) and belongs to the second-stage region
`U cap (H^(16))^c cap E_16^c`; R2 corrects the gate direction of
`(P-complete)` (`N_q <= K L(u+2)`, not `n >= K L(u+2)`); R3 fixes two
wording slips. This is still a method obstruction for the named family
only, not a lower bound, and **O4 stays OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (applied on this review branch); every packet item passes after the repairs.>>

**Progress, not a closure (2026-12-15, non-located bounded-lag pair packet;
unaudited).** The note
[x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) (exact verifier
`verify_506_x10_o4_nonloc.py`) takes up the hard part of
`U \ E_16` at `B = L` with a non-located estimator. It defines the sparse
class `H_300` (`T, C, G` singleton markers on an `A` background with
directed gaps `T -> C` and `C -> G` in `[1, 300]`; `L >= 2000`), which
contains the family `S_U^(L)` in `U cap (H^(16))^c cap E_16^c`, and proves
the branch `PAIR300` (letter counts plus ordered-pair statistics at lags
`1..300` only; no read is located) is `(P-complete)` on `H_300` at
`N_q = 1000 L (u+2) <= 10^11 N*` with worst-case work at most `1210 nL`,
and slice `(P-sound)` at `B = L` with `C_0 = 10^11` (on the good event
every output is correct for every length-`L` truth). This closes the
named class `H_300` at the slice only: gaps beyond `300`, more markers,
non-`A` background, `U \ SING`, full `(P-sound)` for `B > L`, and the
selector composition beyond the slice remain open.
**O4 stays OPEN.**

**Independent audit (2026-12-15, non-located bounded-lag pair audit).**
[x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md) §0
(exact verifier `verify_506_x10_o4_nonloc_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-nonloc-506.md](x10-o4-nonloc-506.md): **PASS with repair R1**
(`n = 0` guard, applied on the review branch). It confirms length
blindness and worst-case work at most `1210 nL` for `n >= 1` (exact
count `n(1204L-180600)+604+L <= 1206 nL`); the pair mean law, the `17/L`
variance bound, both
Bernstein coefficients and the `604`-test union budget; `N_q =
1000 L (u+2) <= 10^11 N*` from the audited `N*` lower bound and
`ln L > 2`; and the slice `(P-sound)` at `B = L` for every length-`L`
truth, not only `H_300`. `S_U^(L) in H_300` is checked literally at
`L = 2000, 2001, 2048, 4096` (the `U` and `E_16^c` memberships remain
audited imports), and the packet is consistent with the located-vote
obstruction because `PAIR300` never locates a read. `B > L`, gaps beyond
`300`, more markers, non-`A` background and the selector composition
remain open. **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1 (applied on this review branch); every packet item passes after the repair.>>

**Progress, not a closure (2026-12-15, O4 h-guard packet; unaudited).**
The note [x10-o4-hguard-506.md](x10-o4-hguard-506.md) (exact verifier
`verify_506_x10_o4_hguard.py`) composes the audited `PAIR300` branch
with the audited whole-read guard `Psi_long` at exponent `u+3` on its
candidate, giving `PAIR300G`. It proves (modulo those audited imports)
`(P-complete)` on `H_300` at
`N_q^G = 2^29 L (u+3+ceil(log2 L)) <= 10^18 N*` for every `B >= L`,
`L >= 2000`, and full `(P-sound)` uniformly in `B >= L` with
`C_0 = 2^205` (integer exponent) / `2^210` (general `delta`), at
worst-case `O(nL)` work; the guard's `h > L` half is imported audited,
and a population computation shows the slice proof's spacing step
fails for `h > L`. The class stays `H_300` (gaps at most `300`):
gaps beyond `300`, more markers, non-`A` background, `U \ SING`,
`L < 2000` decoding, and the selector registration of the composite
verifier remain open. **O4 stays OPEN.**

**Independent audit (2026-12-15, O4 h-guard audit).**
[x10-o4-hguard-review-506.md](x10-o4-hguard-review-506.md) §0 (exact
verifier `verify_506_x10_o4_hguard_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-hguard-506.md](x10-o4-hguard-506.md): **PASS with repairs
R1-R2** (applied on the review branch). It confirms every import at its
audited scope (`PAIR300` at `B = L`; `Psi_long` completeness at `h = L`
and the existential strong guard for all `h > L` from SG-LONG + SG-2L),
the `u+3` budget split, `N_q^G = 2^29 L(u+3+ceil(log2 L)) <= 10^18 N*`
from `X5(3)`/`X5(1)`/`X2'(c)`, the `h = L` and `h > L` cases of
Theorem GS with the `(M1)/(M2)` subset steps, the `2^205`/`2^210`
general-`delta` conversion, the `h = L+1` population example, and
worst-case `O(nL)` length-blind work. R1 replaces the example's weak
`2 tau_L` letter margin by the exact `< tau_L` (and fixes its sign).
R2 limits the discharge to the `(P-sound)` item: selector registration
is still open. `H_300` remains the only class; **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (applied on this review branch); every packet item passes after the repairs.>>

**Progress, not a closure (2026-12-15, O4 widening packet; unaudited).**
The note [x10-o4-wide-506.md](x10-o4-wide-506.md) (exact verifier
`verify_506_x10_o4_wide.py`) widens the candidate stage of the audited
guarded branch `PAIR300G` to `PAIRW` and composes it with the same audited
`Psi_long` guard at exponent `u+3`, giving `PAIRWG`. It proves (modulo
those audited imports) `(P-complete)` on the named class
`WIDE = H1000^TCG u H1000^TGC u H4_151,300` at
`N_q^G = 2^29 L (u+3+ceil(log2 L)) <= 10^18 N*` for every `B >= L`,
`L >= 2000`, and full `(P-sound)` uniformly in `B >= L` with
`C_0 = 2^205` (integer exponent) / `2^210` (general `delta`), at
worst-case `O(nL)` work (`PAIRW` stage at most `11100 nL`). `WIDE`
strictly contains `H_300` (fixed lag bound `1000` in both
three-singleton cyclic orders, plus a four-marker `T, C, G, C`
subclass with gaps in `[151,300]`) and contains `S_U^(L)` for every
`L >= 2000`. Gaps above `1000`, other marker patterns or counts,
non-`A` background, `U \ SING`, a lag bound growing with `L`,
`L < 2000` decoding, and the selector registration remain open.
**O4 stays OPEN.**

**Independent audit (2026-12-15, O4 widening audit).**
[x10-o4-wide-review-506.md](x10-o4-wide-review-506.md) §0 (exact
verifier `verify_506_x10_o4_wide_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-wide-506.md](x10-o4-wide-506.md): **PASS with repair R1**
(applied on the review branch). It confirms the three disjoint
subclasses `WIDE = H1000^TCG u H1000^TGC u H4_151,300` (strictly
containing `H_300`, containing `S_U^(L)` at every `L >= 2000`), the
`PAIRW` classification in both marker orders and for four markers, the
`502/L` variance bound at every lag `1..1000` (`d <= L/2`), the
`5504`-test union budget, the slice gate `20000 L(v+2) <= 2*10^12 N*`,
the cross-exclusion identities `L + a1`/`L + r1`, `N_q^G = 2^29
L(u+3+ceil(log2 L)) <= 10^18 N*`, the full `(P-sound)` guard
composition for `B >= L` at `2^205`/`2^210`, and the worst-case
`11012 nL <= 11100 nL` length-blind work. R1 records the implicit
position range `a1 + a2 < L` (resp. `r1 + r2 < L`) of Definition 3.1.
Gaps above `1000`, other marker patterns, non-`A` background,
`U \ SING`, growing lag bounds, `L < 2000` and the selector
registration remain open. **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1 (applied on this review branch); every packet item passes after the repair.>>

**Progress, not a closure (2026-12-15, O4 selector-registration packet; unaudited).**
The note [x10-o4-reg-506.md](x10-o4-reg-506.md) (exact verifier
`verify_506_x10_o4_reg.py`) registers the audited `PAIRWG` branch in
the selector as an envelope extension under the free tag `15`, with
the shared `(g,c)` core and its own audited check (`PAIRW` recompute
plus `Psi_long` at exponent `u+3`) behind saturated header caps:
on branch outputs the shared `VERIFY_u` then agrees with
`VERIFY^{PW}_u`, so the audited `(P-complete)` on `WIDE` at
`10^18 N*` and full `(P-sound)` at `2^205`/`2^210` transfer verbatim.
The branch joins the `FULLREAD` family (gate `n >= G_= L (ti+b)`,
`L >= 2000`), `s = 4` and the final constant `C = 2^4149` unchanged
(`k = 5 -> 6` at `L >= 2000`, absorbed by `k+1 <= 7 <= 16`;
affordability `125 * 2^205`, `125 * 10^18 << 2^4148`), and the
unconditional set of the composed selector grows by exactly `WIDE`
(Theorem REG there): on `WIDE`, in particular on `S_U^(L)`, the
whole algorithm now outputs the truth with probability at least
`1 - delta` at `n >= 2^4148 N*`, with no other branch able to
override a correct `PAIRWG` output by a wrong accepted word outside
the union-bounded bad events, in worst-case `O(nL)` work. Gaps above
`1000`, other marker patterns, non-`A` background, `U \ SING`,
`L < 2000` decoding and the rest of `X10'` remain open.
**O4 stays OPEN.**

**Independent audit (2026-12-15, O4 selector-registration audit).**
[x10-o4-reg-review-506.md](x10-o4-reg-review-506.md) §0 (exact verifier
`verify_506_x10_o4_reg_audit.py`, written from the definitions and
sharing no code with the author's) audits
[x10-o4-reg-506.md](x10-o4-reg-506.md): **PASS with repair R1**
(applied on the review branch; R1 only lets the author's tag scan skip
review notes, which discuss tags without registering them). It confirms
that tag `15` is the unique free tag in `0`-`20` and that no existing
tag implies `VERIFY^{PW}` (tag `0` would transfer only
`(P-complete)`, tag `10` caps `L < 400`), that `WIDE subset R0` makes
`FULLREAD` the right family, the envelope fit at tag `15`, `k = 5 -> 6`
with `k+1 = 7 <= 16 = 2^4` at the design `s = 4`, and the
`125`-factor affordability (`125 * 2^205`, `125 * 10^18`,
`125 * 2^210` all far below `2^4148`; the old `SHORT` term
`125 * 2^4140 < 2^4147` still binds). `PAIRWG`'s imported
`(P-sound)` holds for every truth at this scale, not only on `WIDE`, so
outside the union of the seven bad events every accepted certificate is
correct and the selector order is irrelevant. Work is `O(nL)`
including the new branch, and the estimator uses neither `h` nor `B`.
The unconditional set grows by exactly `WIDE`; no leaf is upgraded and
**O4 stays OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1 (applied on this review branch); every packet item passes after the repair.>>

**Progress, not a closure (2026-12-15, O4-next packet; unaudited).**
The note [x10-o4-next-506.md](x10-o4-next-506.md) (exact verifier
`verify_506_x10_o4_next.py`) characterises the residual exactly at
`L >= 2000`: `U_aud'''` is empty at the slice, so
`U \ (E_16 u U_aud''' u WIDE) = {k* >= 16, Phi_16 > 1, in SUPERLIN
(recorded readings) outside NP1-home u A, outside WIDE}` (Theorem
CHAR there; the non-`SING` summand is under the recorded readings),
with explicit checked members `Snext` at `L = 4000` and `S4G` at
`L = 2000`. It widens `PAIRWG` to `PAIRWG2` (lag bound `2000` for
the three-singleton classes at `L >= 4000`, plus the repeated-`G`
four-marker class `H4G_151,300`), `(P-complete)` on
`WIDE2` strictly containing `WIDE` at `10^18 N*` and fully
`(P-sound)` uniformly in `B >= L` at `2^205`/`2^210`, worst-case
`O(nL)`, length-blind, registered by reusing tag `15` in the same
`FULLREAD` slot (`k = 6`, `s = 4`, `C = 2^4149` unchanged; Theorem
REG2 there), so the unconditional set grows to
`U_aud''' u WIDE2`. It also proves a fixed-lag obstruction
(Theorem OBS there): every fixed lag bound `D` is defeated within
the named fixed-lag present-set family by gaps `(D+1, 1, ...)`, in
particular gaps above `2000` defeat `PAIRW2` itself. Gaps above
`2000`, other marker patterns, non-`SING` pieces, `L < 2000`
decoding and the rest of `X10'` remain open. **O4 stays OPEN.**

**Independent audit (2026-12-15, O4-next audit).**
[x10-o4-next-review-506.md](x10-o4-next-review-506.md) §0. Verdicts
(exact verifier `verify_506_x10_o4_next_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-next-506.md](x10-o4-next-506.md): **PASS with repairs R1-R4**
(applied on the review branch). Theorem CHAR's slice emptiness
`U_aud''' cap H_10(L) = empty` at `L >= 2000` and the exact residual
are confirmed (the recorded-readings caveat is honest and confined to
the non-`SING` summand); Lemma 4.1 gives `2003/8000 <= 1002/4000` at
`d = 2000, L = 4000`; the type-`BG` forcing, `N_q^G <= 10^18 N*`, the
full `(P-sound)` at `2^205`/`2^210`, worst-case `O(nL)` and length
blindness are confirmed; tag `15` is correctly reused in the same
`FULLREAD` slot with `k = 6`, `s = 4`, `C = 2^4149`; Theorem OBS is
confirmed as a limit of the named fixed-lag present-set family only,
not a general lower bound. **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (applied on this review branch); every packet item passes after the repairs.>>

**Progress, not a closure (2026-12-15, O4 growing-lag packet; unaudited).**
The note [x10-o4-grow-506.md](x10-o4-grow-506.md) (exact verifier
`verify_506_x10_o4_grow.py`) proves a growing-lag impossibility for
a stated natural kind (Theorem GROW-IMP there): no direct-scan
present-set front end with read-independent per-lag read subsets
can be `(P-complete)` on the words with gaps `(d, 1, ...)` for all
`d <= B(L)` within worst-case `O(nL)` work unless
`B(L) <= 6*10^6 C_w c_q` for all `L >= 20000` (quantitatively
`B(L) <= K'(1 + (ln L)/u)` at fixed `u`), via a per-lag lower tail
bound forcing `E[r_d] >= (49/12500) L u` reads per lag at the
completeness gate. In particular the tag-`15` slot cannot be
widened to a growing lag bound inside that kind at any fixed
constants; `PAIRWG2` at lag bound `2000` remains. Front ends
outside the kind (convolution at `O(nL log L)`, content-adaptive
or position-sampling variants) are untouched. **O4 stays OPEN.**

**Independent audit (2026-12-15, O4 growing-lag audit).**
[x10-o4-grow-506-review.md](x10-o4-grow-506-review.md) §0 (exact
verifier `verify_506_x10_o4_grow_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-grow-506.md](x10-o4-grow-506.md): **PASS with repairs
R-A1-R-A8** (applied on the review branch; the repaired note is not
re-audited). Theorem GROW-IMP, its quantifiers, the `49/12500 L u`
gate necessity and the final constants are confirmed; kind DS
covers the `PAIRW2` stage of `PAIRWG2` (tag `15`, `FULLREAD`, work
`<= 20000 nL`) with repairs to its precision; Lemma LT's used range
`R >= 288000` is sound after narrowing the unproved small-`R`
branch and correcting the `1/7` display to `1/2000`, the Gaussian
Taylor direction and the tail exponent. **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-A1-R-A8 (applied on this review branch); every packet item passes after the repairs.>>

**Progress, not a closure (2026-12-16, O4 position-list packet; unaudited).**
The note [x10-o4-lagpl-506.md](x10-o4-lagpl-506.md) (exact verifier
`verify_506_x10_o4_lagpl.py`) decomposes the `GROW-IMP` proof into the
seven properties (P1)-(P7) it uses about kind DS, and proves a precise
obstruction (Theorem GROW-IMP-PL there) for the strictly wider kind
DS+: content-independent subsets, exact `Zbar` statistics,
position-list evaluation (forward/backward, arbitrary side choice),
present-set decisions. No DS+ front end with worst-case work
`<= C_w nL` is `(P-complete)` on the words with gaps `(d, 1, ...)` for
all `d <= B(L)` at gate `<= c_q N*` unless
`B(L) <= 10^9 C_w c_q` for all `L >= 20000` (the full-loop property
(P3) is dropped at a factor `<= 150`; (P1)/(P5)/sequential choice and
(P2)/(P4) are droppable only by leaving the kind, with the proof
breaking at Lemma LT / implication (1); one `T`-conditioned
enrichment computation is labelled heuristic). This is a method
obstruction for DS+ only, not a general lower bound, and no decoder
outside DS/WIDE2 is constructed. **O4 stays OPEN.**

**Independent audit (2026-12-16, O4 position-list audit).**
[x10-o4-lagpl-506-review.md](x10-o4-lagpl-506-review.md) §0 (exact
verifier `verify_506_x10_o4_lagpl_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-lagpl-506.md](x10-o4-lagpl-506.md): **PASS with repairs
L-A1-L-A3** (applied on the review branch; the repaired note is not
re-audited). The decomposition (P1)-(P7) of what `GROW-IMP` uses
about kind DS matches the audited proof (including R-A1-R-A8);
Theorem GROW-IMP-PL, its constants `K_PL = 6250000000/7` and
`37500000000/49`, and the instantiation
`u = max(3600, ceil(6 ln L))` are confirmed; the
`15000 L(u+ln L)` gate and the imports are at their audited scopes.
Repairs: the DS+ clause-2 cost floor now also admits the full double
loop (so DS and `PAIRW2` are really contained); the min-side display
used `Var(X-Z) <= Var X + Var Z`, which fails (exact covariance
`-3203701/1125000` at `L=20000`, `d=5000`, `H_1`), and now uses
`Var(X-Z) <= 2(Var X + Var Z)` with the sufficient inequality
`9L^2 >= 40000 L + 40000`, the conclusion `L/200` unchanged; the
fixed-`u` display is completed for `u < 6 ln L` from the uniform
bound. **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** L-A1-L-A3 (applied on this review branch); every packet item passes after the repairs.>>

**Progress, not a closure (2026-12-16, O4 sequential-elimination packet; unaudited).**
The note [x10-o4-seq-506.md](x10-o4-seq-506.md) (exact verifier
`verify_506_x10_o4_seq.py`) takes the bandit-style route recommended by
the position-list audit. It defines the class SEQ-TC: front ends that
scan a fixed lag set, choose **fresh** read subsets adaptively from all
past lag statistics, compute exactly the target-pair `Zbar_d^{T,C}`,
evaluate by full loop or position list (min-side cost floor), and decide
by **any** rule. Relative to the `GROW-IMP` decomposition (P1)-(P7) it
drops (P1) content-independence, (P3) full-loop cost, (P4) present-set
decisions and (P6) sequential independence, and keeps (P2), (P5), (P7).
Proved: the per-read KL bound `739/(1200 L)` in both directions
(Lemma INFO), the exact per-lag KL budget
`KL(P||Q) = sum_e E_P[r_e KL_e(P,Q)]` (Lemma BANDIT-KL) and its
two-point form (Theorem KLB). The tempting single-lag attribution
("place the reference truth outside the scanned range so only arm `d`
differs") is **refuted exactly at `L = 8`**: the target-pair counts do
coincide at the other scanned lags (Lemma SD), but the full per-step
laws do not. A `D = O(1)` conclusion follows only under the
explicit off-diagonal information bound (Info-Off) and a diagonal
upper bound (Info-Upper), both **conjectures** here (exact `L = 8`
ratio `<= 0.0023`); conditionally on both,
`D - 1 <= 8.7*10^6 (Kappa+1) U C_w c_q` and
`D - 1 > 45000 (Kappa+1) U C` implies `N_q > C N*` at the instantiated
`u` (repaired constants; the audit below withdrew the original
`5.4*10^6` / `2.7*10^4` forms). No unconditional
lower bound for adaptive sequential elimination is proved. This is a
method obstruction for SEQ-TC only, **not a general lower bound**, and
no decoder is constructed. **O4 stays OPEN.**

**Independent audit (2026-12-16, O4 sequential-elimination audit).**
[x10-o4-seq-506-review.md](x10-o4-seq-506-review.md) §0 (exact
verifier `verify_506_x10_o4_seq_audit.py`, written from the
definitions and sharing no code with the author's) audits
[x10-o4-seq-506.md](x10-o4-seq-506.md): **PASS with repairs
S-A1-S-A7** (applied on the review branch; the repaired note is not
re-audited). The SEQ-TC definition, the (P1)-(P7) drop/keep table
against the repaired lagpl decomposition, Lemma INFO
(`KL >= 739/(1200L)` both ways), Lemma SD, Lemma BANDIT-KL for the
per-read target transcript, Theorem KLB at fixed `n >= N_q`, and the
exact `L = 8` refutation of single-lag attribution are confirmed
after narrowing the theorems to target-measurable policies and
repairing the variance proof. Corollary 6.2 as originally stated
**fails**: its proof inverted Lemma INFO's lower bound where an
upper bound is needed; the repaired corollary is conditional on
(Info-Off) and the new conjecture (Info-Upper) with constants
`8.7*10^6 (Kappa+1) U C_w c_q` / threshold `45000 (Kappa+1) U C`.
No unconditional adaptive lower bound is proved. **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** S-A1-S-A7 (applied on this review branch); item 4 fails as written and is repaired by narrowing to (Info-Off) + (Info-Upper).>>

**Progress, not a closure (2026-12-16, O4 information-budget packet; unaudited).**
The note [x10-o4-info-506.md](x10-o4-info-506.md) (exact verifier
`verify_506_x10_o4_info.py`, `268` exact checks) tests the two missing
steps (Info-Off) and (Info-Upper) that the repaired Corollary 6.2 is
conditional on. It quotes both conjectures exactly as the audit needs
them, proves a new exact `e = 1` cycle/mixture identity (Lemma I1:
the start-averaged linear count law is an exact mixture of the
`O(L*K)` cycle-count law), and reports exact rational KL intervals at
all reachable small `L` (`L <= 32` full `(d,e)` matrices): every
off-diagonal ratio is far below `1` (max `0.0023` at `L = 8`,
shrinking with `L`; no counterexample), while the diagonal `L*KL`
grows (`2.8` at `L = 8` to `18.8` at `L = 32`, `e = 1`). Float
computation at `e = 1` to `L = 65536` shows `L*KL` peaking at `~1110`
near `L = 4096` and declining toward `~700`, consistent with
(Info-Upper) with `U` of order `10^3` — evidence only, not a proof.
Neither step is proved or refuted; Corollary 6.2 stays conditional;
no decoder is constructed. **O4 stays OPEN.**

**Independent audit (2026-12-16, O4 information-budget audit).**
The note [x10-o4-info-506.md](x10-o4-info-506.md) (exact verifier
`verify_506_x10_o4_info.py`, `268` exact checks) is independently
audited in [x10-o4-info-506-review.md](x10-o4-info-506-review.md) §0
(exact verifier `verify_506_x10_o4_info_audit.py`, `8072` checks,
written from the definitions and sharing no code with the author's):
**PASS with repairs** R-AUD1-R-AUD3 (applied on this review branch;
the repaired note is not re-audited). Lemma I1 is proved and exactly
confirmed (including exhaustive per-read counting); the off-diagonal
mean equality is exact with the second-order mechanism derived; all
exact numbers reproduce (max ratio `0.00223`, diagonal `L*KL`
`2.82 -> 18.83`); the float table spot-checks match with
evidence-only labelling intact. Section 5 was committed truncated
mid-sentence and is repaired by narrowing (R-AUD1, R-AUD3); the
reverse-orientation wording is narrowed (R-AUD2). Both steps stay
conjectures, Corollary 6.2 stays conditional, and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-AUD1-R-AUD3 (applied on this review branch); the repaired note is not re-audited.>>

**Progress, not a closure (2026-12-16, O4 upper-bound packet; unaudited).**
The note [x10-o4-upper-506.md](x10-o4-upper-506.md) (exact verifier
`verify_506_x10_o4_upper.py`, `169` exact checks) continues the
information-budget line on the two missing SEQ-TC steps (Info-Off) and
(Info-Upper). Proved: the chain decomposition of the one-read count law
at the slice (the count is a sum of independent residue-chain counts,
Lemma U1) and KL subadditivity over the chains (Lemma U2). Verified
finite (`L <= 32`): the exact mean structure (the start-averaged mean is
the same for every `d != e` including `D'`, and the diagonal exceeds it
by exactly `98(L-e)/(225L)`, i.e. the `Zbar` gap is exactly
`tau_P = 98/(225L)`), the exact diagonal KL intervals (`L*KL` `2.82,
7.59, 18.83` at `e = 1`), pointwise domination of every off-diagonal
term by the diagonal, and the `e = 1` cycle identity. Computed float
(general `e`, `L <= 1024`): `L*KL` decreases in `e`, is largest at
`e = O(1)` and between two fifths and a half at `e = L/4`, so a single
`U` of order `10^3` is plausible. Two routes are blocked and the
obstruction measured: the chi-square between the two diagonal laws is
`2.70, 3.42, 3.78` at `L = 64, 128, 256` (`Theta(1)`, not `O(1/L)`), so
no `KL <= chi-square` argument can reach `U/L`; and the chain-product
bound measures `Theta(1)` (`1.019` at `L = 64`, `e = 1`), showing no
`1/L` decay. The dense-rate argument of the paper does not transfer to
this class. Both steps stay **conjectures**, Corollary 6.2 stays
conditional, and **O4 stays OPEN.**

**Independent audit (2026-12-17, O4 upper-bound audit).**
The note [x10-o4-upper-506.md](x10-o4-upper-506.md) (exact verifier
`verify_506_x10_o4_upper.py`, `169` exact checks) is independently
audited in [x10-o4-upper-506-review.md](x10-o4-upper-506-review.md) §0
(exact verifier `verify_506_x10_o4_upper_audit.py`, `2620` checks,
written from the definitions and sharing no code with the author's):
**PASS with repairs** U1-A1, U2-A1, U-A2 (applied on this review
branch; the repaired note is not re-audited). Lemma U1 is correct with
the success state repaired to `0` (exhaustive brute force at `L = 4, 6,
8`); Lemma U2 is correct per start and the pooled use adds the
convexity step; every exact finite value reproduces (the mean structure
also at `L = 32` for all `e`, not only `e = 1, 2`; `L*KL` `2.82, 7.59,
18.83`; pointwise domination; the `e = 1` cycle identity); the float
rows at `L = 128, 256` reproduce (the `L = 512` row was not reproduced
in this environment), with the `e = L/4` ratio narrowed to
`0.3865`/`0.4218`; the chi-square (`2.7035, 3.4168, 3.7791`) and
chain-product (`1.0194`, `0.9273` against `0.7072`, `0.8805`)
measurements reproduce. Both steps stay conjectures, Corollary 6.2
stays conditional, and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** U1-A1, U2-A1, U-A2 (applied on this review branch); the repaired note is not re-audited.>>

**Progress, not a closure (2026-12-17, O4 Fisher-information packet;
unaudited).** The note [x10-o4-fisher-506.md](x10-o4-fisher-506.md) (exact
verifier `verify_506_x10_o4_fisher.py`, `232` exact checks) takes the
Fisher-information direction on (Info-Upper). Proved: the exact pooled
mean of the count, `E[C_e | H_d] = (L-e)(alpha^2 + alpha beta/2 +
beta^2([d=e]+1)/(2L))` (Lemma F3), whose `+1` is the reverse orientation
(the reverse complement of `H_d` has `L-3` letters `T` and its `G` is
followed at distance `e` by an `A` for every `e`); the diagonal gap is
again exactly `98(L-e)/(225L)`, and the mean is `~L/128.6`, not
`L/3600`, so the mean-shift Fisher baseline is only `U ~ 12`. Also
proved: `KL <= log(1+chi2)` (Lemma F1) and the Poisson chi-square
identity (Lemma F2). Verified finite (`L <= 32`): Lemma F3 on the exact
laws, the exact diagonal KL intervals (`L*KL` `2.82 -> 18.83` at
`e = 1`), the exact chi-square (`0.51`-`2.02`) and the
`KL <= log(1+chi2)` inequality. Computed float (`e = 1`, `L <= 8192`):
the diagonal curve is independently reproduced (`225.4, 418.7, 689.3`
at `L = 256, 512, 1024`, matching the accepted information note) and
extended (`974.9, 1109.8, 996.0`); the chi-square is
`3.78, 3.63, 3.15, 2.35, 1.34, 0.51`, so `L*chi2` peaks near `5.5*10^3`
and the chi-square route is **not** blocked in order (the `Theta(1)`
reading is not established: `chi2 = 0.51` at `L = 8192`) but needs the
full laws; the per-step KL along `d` is `0.54`-`0.81` for the step
`(1,2)` and `~10^-7`, `~10^-13` for `(2,3)`, `(3,4)`, so a telescoping
chain is dominated by the single step across `d = e` and does not
contract. The per-count decomposition shows the `k = 0` term exceeds the
total KL (`P(C_e=0)` is `0.365` under `H_{D'}` and `0.037` under `H_1` at
`L = 1024`), so the sparse-Poisson local model is not yet the right one
at computable `L`. (Info-Upper) stays a **conjecture**, Corollary 6.2
stays conditional, and **O4 stays OPEN.**

**Independent audit (2026-12-17, O4 Fisher-information audit).**
The note [x10-o4-fisher-506.md](x10-o4-fisher-506.md) (exact verifier
`verify_506_x10_o4_fisher.py`, `232` exact checks) is independently
audited in [x10-o4-fisher-506-review.md](x10-o4-fisher-506-review.md) §0
(exact verifier `verify_506_x10_o4_fisher_audit.py`, `201` checks,
written from the definitions and sharing no code with the author's):
**PASS with repairs** F-A1-F-A5 (applied on this review branch; the
repaired note is not re-audited). Lemma F3 is re-derived exactly (the
`+1` reverse term) and needs `L >= 5`: it fails at `L = 4`, `d = 2`,
`e = 1` (`29/1200` against `421/1200`); the mean is `~L/124.1` (not
`L/128.6`), the mean-shift baseline `~11.8` and the gap `98(L-e)/(225L)`
are confirmed. Lemmas F1/F2 hold with their hypotheses. Every exact value
reproduces (`L*KL` `2.82 -> 18.83`, chi-square `0.51 -> 2.02`, the ten KL
intervals); the float `e = 1` curve reproduces at all six `L` (`225.4,
418.7, 689.3, 974.9, 1109.8, 996.0`), the peak at `L = 4096` and
`chi2 = 0.51` at `L = 8192` included. The chi-square route is narrowed:
`chi2` is bounded above by `3.78` but is still `0.51` at `L = 8192`, so it
is not shown to be `O(1/L)` and the route stays blocked in order unless
it is. The per-step range is `0.32-0.81` (not `0.54-0.81`), and the
crossing step in the telescoping direction (`KL(H_2||H_1)`) is also
within `0.1%` of the target, so the no-contraction conclusion is scoped to
the naive telescoping. The `k = 0` atom carries more than the whole KL and
is dominated by the forward orientation (`0.729` against `5.5*10^-9` at
`L = 1024`), so the sparse-Poisson reading stays heuristic and
unconfirmed. (Info-Upper) stays a **conjecture**, Corollary 6.2 stays
conditional, and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** F-A1-F-A5 (applied on this review branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-17, O4 full-count-law packet; unaudited).**
The note [x10-o4-law-506.md](x10-o4-law-506.md) (exact verifier
[verify_506_x10_o4_law.py](verify_506_x10_o4_law.py)) works with the full
exact count law, the zero atom split by orientation. Proved: the exact
two-component decomposition at `L = m e` (Lemma L1), the pooled law is
`(1/2)(u_d (x) gA^{e-3} + v_d (x) gT^{e-3})` with `u, v` the start-averaged
marker laws and `gA, gT` the all-`A`/all-`T` chain laws, checked exactly
against the full window DP. Verified finite: the all-`e` diagonal table at
`L <= 32`, the exact anchor `L*KL = 974.886250494` at `L = 2048, e = 1`
(rigorous interval, width `8.2*10^-67`), and `L*KL = 95.062268` at
`L = 256, e = 64`. Computed float (validated exactly at `L <= 256`): the
diagonal at `e = L/4` to `L = 8192`, where `L*KL` is still rising
(`565`; superseded by the exact peak and decline, see the second-packet
entry below), so the diagonal family does not refute (Info-Upper) and
does not prove it either. The documented obstruction is the missing uniform
second-order local limit expansion at bulk mean `lambda = L/3600 >= 5.5`.
(Info-Upper) stays a **conjecture**, Corollary 6.2 stays conditional, and
**O4 stays OPEN.**

**Independent audit (2026-12-17, O4 full-count-law audit).**
The note [x10-o4-law-506.md](x10-o4-law-506.md) is independently
audited in [x10-o4-law-506-review.md](x10-o4-law-506-review.md) §0 (own
exact verifier [verify_506_x10_o4_law_audit.py](verify_506_x10_o4_law_audit.py),
`406` exact checks, no shared code): **PASS with repairs** R-L1-R-L5
(applied on this audit branch; the repaired note is not re-audited).
Lemma L1 is re-derived and holds as an exact identity in 127 independent
`(L,e,d)` cases, including `e = 3`, `e = L` and marker-coincidence cases;
all `23` table entries reproduce with rigorous log intervals; both
anchors reproduce (`L*KL = 974.886250494` with an own interval of width
`1.3*10^-149`, and `95.062268` at `L = 256, e = 64`); the float table and
the `e = 1` floats reproduce. The exact `L = 4096, e = 1` value is
`1109.8428627876` (the packet's exact run was killed), so the rise to the
peak is exact and only the decline is float. Repairs: R-L1 the committed
verifier runs at 60 digits with a `10^-50` margin, so its width is
`8.2*10^-47`, not `8.2*10^-67`; R-L2 the worst-case bulk mean is `4.2` at
`e = L/4`, not `5.5`; R-L3 the marker laws have `O(m)` support; R-L4
`k_t <= 3`; R-L5 the verifier checks the zero-atom dominance, not the
split identity. The projection-dual failed approach is not recorded on
the branch. (Info-Upper) stays a **conjecture**, Corollary 6.2 stays
conditional, and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-L1-R-L5 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-17, O4 diagonal count-law second packet;
unaudited).** The note [x10-o4-law2-506.md](x10-o4-law2-506.md) (exact
verifier [verify_506_x10_o4_law2.py](verify_506_x10_o4_law2.py)) pushes the
exact count-law computation past the float frontier. Computed exact
(certified intervals, not floats): the `e = L/4` family of `L*KL` from
`L = 256` to `L = 65536`, including the conjecture's threshold `L = 20000`
and the bulk-mean points `lambda = 4, 6`; it **peaks at `L = 8192`**
(`564.8591463703`) and then **declines** (`547.95, 531.11, 521.83` at
`16384, 32768, 65536`), so the `e = Theta(L)` family is bounded by `565`
on that range and does not grow - the earlier float reading "still
rising" was limited to `L <= 8192` and is superseded. Also exact: at
`L = 8192` the values `913.09, 844.37, 732.85, 564.86` for
`e = L/32, L/16, L/8, L/4` (decreasing in `e`), and the `e = 1` curve to
`L = 4096` (`1109.8428627876`, the maximum exact value known). The exact
`e = 1` value at `L = 8192` remains resource-limited (killed by the
environment's resource limit in every attempt, also with two processes).
The exact Taylor analysis at `e = L/4` locates the missing input of
(Info-Upper): the second-order term is `chi^2/2` with `KL/T_2` in
`[0.76, 0.85]`, the exact `chi^2` is consistent with `~1430/L` but is
**not proved** `O(1/L)`, and `max |p/q - 1| = 2.025 > 1` is outside the
termwise geometric region. (Info-Upper) stays a **conjecture**,
Corollary 6.2 stays conditional, and **O4 stays OPEN.**

**Independent audit (2026-12-17, O4 diagonal count-law second-packet
audit).** The note [x10-o4-law2-506.md](x10-o4-law2-506.md) is
independently audited in
[x10-o4-law2-506-review.md](x10-o4-law2-506-review.md) §0 (own exact
verifier
[verify_506_x10_o4_law2_audit.py](verify_506_x10_o4_law2_audit.py),
`76` exact checks, no shared code): **PASS with repairs** R-A1-R-A4
(applied on this audit branch; the repaired note is not re-audited).
All twelve `e = L/4` rows reproduce exactly (`95.0622683203187` to
`521.8313945016136`; in five rows the last printed digit is a float
rounding, R-A1), as do the three further `L = 8192` lags
(`913.0888258589, 844.3722484650, 732.8482950688`) and `e = 1` at
`L = 1024, 2048, 4096` (`689.3274350342168, 974.8862504942775,
1109.8428627876213`; the last printed digit differs, R-A1). The
third-order column is `-T_3`, not `-T_3/6` (R-A2), and the
direct-convolution check is in the audit's verifier, not the committed
one (R-A3). The "still rising" float reading of
[x10-o4-law-506.md](x10-o4-law-506.md) is superseded there by a dated
note (R-A4). The `e = 1` value at `L = 8192` remains resource-limited.
(Info-Upper) stays a **conjecture**, Corollary 6.2 stays conditional,
and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-A1-R-A4 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>
**Progress, not a closure (2026-12-17, O4 chi-square-route packet; unaudited).**
The note [x10-o4-law3-506.md](x10-o4-law3-506.md) (exact verifier
[verify_506_x10_o4_law3.py](verify_506_x10_o4_law3.py)) attacks (Info-Upper) through
`KL <= log(1+chi^2) <= chi^2`, which needs `L*chi^2` bounded; it does **not** prove that
bound. Proved: the exact reduction of the forward chi-square to the kernel of the bulk
convolution power, `chi^2 = sum_{j,j'>=1} c_j c_{j'} T_{j,j'}` with
`T_{j,j'} = sum_k A_{k-j}A_{k-j'}/A_k`, `A = gA_m^{e-3}` (Lemma X1); and
`T_{j,j'} >= (1199/1200)^2` in the displayed entries (Lemma X3, from log-concavity and
Markov). Computed exact: at `e = L/4` the pooled `L*chi^2` is
`213.71, 423.61, 741.54, 1132.46, 1423.58, 1429.61` at `L = 256..8192`, and
`N*(S_1-1) = 1200.84` at `N = 20`, decreasing toward `1200`. The missing input is an explicit `C_{j,j'}` with
`T_{j,j'}(N)-1 <= C_{j,j'}/N`. A float scan over `e = L/m`, `m = 4..32`, shows the peak
of `L*chi^2` growing with `m` (`1429.6, 2400.2, 3391.6, 4209.6`) and the peak of `L*KL`
growing (`564.9, 743.3, 891.0, 987.9`), `e = 1` still giving the largest exact value
(`1109.8428627876` at `L = 4096`); whether these peaks stay bounded is open.
(Info-Upper) stays a **conjecture**, Corollary 6.2 stays conditional, and
**O4 stays OPEN.**

**Independent audit (2026-12-17, O4 chi-square-route audit).**
The note [x10-o4-law3-506.md](x10-o4-law3-506.md) is independently
audited in [x10-o4-law3-506-review.md](x10-o4-law3-506-review.md) §0 (own
exact verifier [verify_506_x10_o4_law3_audit.py](verify_506_x10_o4_law3_audit.py),
`354` exact checks, no shared code): **PASS with repairs** R-X3-1-R-X3-11
(applied on this audit branch; the repaired note is not re-audited). The
residue-chain decomposition is checked against a direct full-read DP;
Lemma X1 and Lemma X2 exactly on instances; Lemma X3's proof and its
exact instances; and the pooled `L*chi^2` at `e = L/4` reproduces
independently at `L = 256..4096`
(`213.71, 423.61, 741.54, 1132.46, 1423.58`; `L = 8192` not reproduced,
resource-limited) as does the `S_1` table. Repairs: R-X3-1 the Lemma C0
proof used the wrong Jensen weights (the lemma is true with weights
`p`); R-X3-2 the Lemma X1 positivity hypothesis; R-X3-3 `U'_0, V'_0 > 0`
in Lemma X2; R-X3-4 the Lemma X3 scope `j, j' <= 3` and its
side-information reading; R-X3-5 `1/Var(gA_4) = 12960000/10793 =
1200.778`, not `1200`; R-X3-6 the `L = 1024` pooled/forward agreement is
`5.4*10^-4`; R-X3-7 the reverse-only value is `2.6*10^-11` (the
`1.3*10^-11` is not reproduced); R-X3-8 the missing input is narrowed to
the two-sided `|T_{j,j'}(N)-1| <= b_j b_{j'}/N` (the one-sided form does
not suffice); R-X3-9 there is no Lemma X4; R-X3-10 only
`L = 256..1024` are exact in the note; R-X3-11 the Gaussian heuristic.
(Info-Upper) stays a **conjecture**, Corollary 6.2 stays conditional,
and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X3-1-R-X3-11 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-17, O4 law4 packet; unaudited).**
The note [x10-o4-law4-506.md](x10-o4-law4-506.md) (exact verifier
[verify_506_x10_o4_law4.py](verify_506_x10_o4_law4.py), `3016` exact checks, `8` of
`8` mutations caught) attacks the two-sided (MI) of the repaired law3 Section 6 at
`e = L/4` (`m = 4`, `N = e-3`, `A = gA_4^N`). Proved: the exact Riccati
recurrence `rho(k) = k p_0/(p_1(N-k+1) + p_2(2N-k+2) rho(k-1))` for the ratios
`rho(k) = A_{k-1}/A_k` (Lemma Q1); the binomial comparison
`A_k >= s^N Bin(N, p_1/s)_k` with the exact counterexample
`A_2 > s^2 B_2` at `N = 2` to its reverse (Lemma Q2); the whole `j = 0` row of
(MI) with `b_0 = 1` (Lemma Z0, `T_{0,j} = 1 - tau_j` and `N tau_j <= 1`); the
lower half `T_{j,j'} >= (1-tau_j)(1-tau_{j'})` of (MI) for every pair
(Lemma Z2); and `U'_0, V'_0 >= (39/400)^{3(m-1)}` uniformly on the family
(Lemma Z3, `7.9*10^-10` at `m = 4`; exact values `0.322088, 0.286460` at `d = e`
and `0.974392, 0.286521` at `d = e+1`, `e = 64`). Computed exact: with
`b_j^2 = sup_{3 <= N <= 20, 50, 100} N(T_{j,j}-1)` (`1201.32, 1.31062*10^6,
3.20289*10^9, ...` for `j = 1..9`) the two-sided (MI) holds on that whole range
for every `j, j' <= 9`; the supremum is at `N = 3` for `j <= 6`. **Not proved:
the upper half for `j, j' >= 1`** (the missing input is a two-sided ratio estimate
in the far tail: the plain binomial upper bound is false, the MGF route needs
the unproved Gaussian second-difference inequality and `N >> 1200(j+j')^2`, and
Chernoff/Markov lose a factor `R_1(M) ~ 10^{15} N`); goal 3 stays conditional.
(Info-Upper) stays a **conjecture**, Corollary 6.2 stays conditional, and
**O4 stays OPEN.**

**Independent audit (2026-12-18, O4 law4 audit).**
The note [x10-o4-law4-506.md](x10-o4-law4-506.md) is independently
audited in [x10-o4-law4-506-review.md](x10-o4-law4-506-review.md) §0 (own
exact verifier
[verify_506_x10_o4_law4_audit.py](verify_506_x10_o4_law4_audit.py),
`11506` exact checks, about `35 s`, `15 MB` peak memory, `6` of `6`
mutations caught, no shared code): **PASS with repairs** R-X4-1-R-X4-12
(applied on this audit branch; the repaired note is not re-audited). The
`e = 64` values `0.322088, 0.286460, 0.974392, 0.286521` reproduce by an
independent full-zero-atom route, as do `b_j^2` (`1201.32, 1.31062*10^6,
...`), the supremum locations (`N = 3` for `j <= 6`; `4, 4, 5` for
`j = 7, 8, 9`), the two-sided (MI) on the whole range for **both** bulk
laws `gA_4` and `gT_4`, the Chebyshev lower half for every pair
`j, j' <= 9`, the Riccati recurrence to `N = 100`, and the exact
counterexample `A_2 = 142495206 > 116596804 = s^2 B_2`. Repairs: R-X4-1
Lemma Z3's product identity is false (the conclusion is reproved at
`m = 4`, the only case used); R-X4-2 `N tau_j <= 1` fails for `j > M`
(exact at `N = 3, j = 9`) and the sum display lacked `60^{-4N}`; R-X4-3
`rho` is nondecreasing, not nonincreasing (the same slip as in law3's
Lemma X3, whose conclusion is correct); R-X4-4 three `j = 1` table entries
(`1201.15, 1201.07, 1200.80` at `N = 4, 5, 50`); R-X4-5 `2000` pair checks
(not `2700`) and `3016` exact checks (not `3007`); R-X4-6 the companion
verifier checks `gA_4` only; R-X4-7 the exact `e = 512` coefficients decay
far faster than their bound, so `S_c = 24.43` (dominated by `j = 1`, not
`j = 9`) and the conditional bound is `9.0*10^12` with the proved `u_0` or
`2.3*10^4` with the exact `U'_0, V'_0` (not `2*10^27` / `10^12`); R-X4-8
`R_1(M) = 10798 N` (not `10^{15} N`); R-X4-9-R-X4-12 minor corrections.
(Info-Upper) stays a **conjecture**, Corollary 6.2 stays conditional, and
**O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X4-1-R-X4-12 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-18, O4 law5 packet; unaudited).** The note
[x10-o4-law5-506.md](x10-o4-law5-506.md) (exact verifier
[verify_506_x10_o4_law5.py](verify_506_x10_o4_law5.py), `3015` exact checks,
`9` of `9` mutations caught) restates the two-sided (MI) at `e = L/4`
(`m = 4`, `N = e-3`, `A = gA_4^N`) at its audited scope and adds: the exact
counterexample to the plain binomial upper bound with its exact integer values
`A_2 = 142495206 > 116596804 = s^2 B_2`; the Gaussian second-difference
inequality `log R_1(k) <= (k-mu)/V` checked as labelled computational evidence
for all `k` at `N = 3..200` (worst margin `-3.212` at `N = 200, k = 1`) and
at `k = 1` for `N = 3..5000` (tightest margin `-0.000648` at `N = 1201`), never
used as a premise; and the exact diagnosis of why a direct Riccati induction
stalls (the recurrence puts `rho(k-1)` in the denominator, so an upper bound on
`rho(k-1)` yields a lower bound on `rho(k)`, not an upper bound). The upper half
of (MI) for `j, j' >= 1` remains **not proved**; `(Info-Upper)` stays a
**conjecture**, Corollary 6.2 stays conditional, and **O4 stays OPEN.**

**Progress, not a closure (2026-12-18, O4 law6 packet; unaudited).** The note
[x10-o4-law6-506.md](x10-o4-law6-506.md) (exact verifier
[verify_506_x10_o4_law6.py](verify_506_x10_o4_law6.py), `101` exact checks,
`4` of `4` mutations caught, about `20` s) attacks the upper half of (MI) by
the Fourier route. Proved: the exact `|phi|^2` identity for a three-term bulk
law and the exponential bound `|phi(t)| <= exp(-c t^2)` on `|t| <= pi` with
`c = p_1(p_0+p_2)/5 ~ 1.66497*10^-4` for `gA_4`; the Cauchy remainder
`C_rem < 4.52*10^-10` for `log phi` at `|t| <= 1`; and an explicit lattice
local limit theorem with error
`Eta(N,K) = exp(K^2/2 + Ee(N,K)) - 1`, effective (`< 1`) at `N0 = 60000`,
`K = 1`. The obstruction is structural: `N Ee(N,1) >= 23 sqrt(N)` because
the third cumulant `kappa_3 = 1077901/1296000000` is non-zero, so this route
gives only `T_{j,j'} - 1 = O(N^(-1/2))` and can never give the `O(1/N)` of
(MI) (the exact `N Ee(N,1)/sqrt(N)` is `25.34, 24.82, 23.80, 23.65` at
`N = 60000, 10^5, 6*10^5, 10^6`). Exact computation on `3 <= N <= 200` gives
`b_j^2 = sup N(S_j-1) = 1201.3237, 1.3106*10^6, ..., 6.5093*10^31` for
`j = 1..9` (both bulk laws) and the two-sided (MI) table is verified for
`3 <= N <= 100`, all `j, j' <= 9`; the conditional `L chi^2` constant with
the proved coefficient bounds is `3.95*10^27` (the exact `c_j` of audit
R-X4-7 give far smaller values). The exact gap is `200 < N < 60000`. The
upper half of (MI) for `j, j' >= 1` remains **not proved**; `(Info-Upper)`
stays a **conjecture**, Corollary 6.2 stays conditional, and **O4 stays
OPEN.**

**Independent audit (2026-12-18, O4 law5 + law6 audit).** The notes
[x10-o4-law5-506.md](x10-o4-law5-506.md) and
[x10-o4-law6-506.md](x10-o4-law6-506.md) are independently audited in
[x10-o4-law6-506-review.md](x10-o4-law6-506-review.md) §0 (own exact
verifier [verify_506_x10_o4_law6_audit.py](verify_506_x10_o4_law6_audit.py),
`3564` exact checks, about `40 s`, no shared code): law5 **PASS** (all five
proved lemmas, the `U'_0, V'_0` values and the Riccati obstruction
re-derived); law6 **PASS with repairs** R-X6-1-R-X6-10 (applied in the
note's Section 11 and in law5 Section 6; the repaired notes are not
re-audited). The `|phi|^2` identity, the exponential constant `c =
p_1(p_0+p_2)/5`, the Cauchy remainder and the corrected LLT error
(`Ee(60000,1) = 0.114608`, `Eta(60000,1) = 0.8489 < 1` instead of `0.829`)
reproduce; the `sqrt(N)` obstruction holds with the corrected cubic
constant `> 25`; the `b_j^2` suprema on `3 <= N <= 200` and the two-sided
(MI) table on `3 <= N <= 100` reproduce for both bulk laws. The upper half
of (MI) for `j, j' >= 1` remains **not proved**; `(Info-Upper)` stays a
**conjecture**, and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X6-1-R-X6-10 (applied on this audit branch); law5 passes as written apart from the shared display repair R-X6-7, and every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-18, O4 law7 packet; unaudited).** The note
[x10-o4-law7-506.md](x10-o4-law7-506.md) (exact verifier
[verify_506_x10_o4_law7.py](verify_506_x10_o4_law7.py), `43584` exact checks
(audit R-X7-6: the note said `43582`), about 3 min 35 s; its `--mutations`
mode aborts on a stale mutation after six caught) attacks the upper
half of (MI) by the second-order Edgeworth route. Proved: the exact
decomposition `T_{j,j'} = E_G[r_j r_{j'} E_{k-j} E_{k-j'}/E_k]` with
`E_k = A_k/G_k`; the second-order Edgeworth with an explicit exponential
remainder (the Taylor part `O(N^{-3/2})`; repair R-X7-1: without the
spurious `(nmax+1)!` in the Cauchy term, `Ee(60000,1) = 0.1218` and
`Ee(10^6,1) = 4.41*10^-4`, so the earlier `2.15*10^-3` and `1.01*10^-5` are
not established); the exact fact that the odd `n = 3` correction does
**not** cancel in `T_{j,j'}-1` (its Gaussian coefficient is
`-3 c_3 jj'(j+j')/V^{3/2}`, i.e. `-1.44*10^6/N^2` at `(1,1)`, six orders of
magnitude above the exact `N^{-2}` coefficient `1.21`, so it cancels against
the other terms of the same order, not against `1/V`); the Gaussian main term
`e^{jj'/V}` alone exceeds the `(MI)` margin for `N < 29763` with `b_1 = 35`
(and for `N < 1321802` with `b_1^2 = 1201.3237`; `N_main` is *increasing*
when `b_1` is sharpened, repair R-X7-5); the Cramer tail
`A_k <= exp(-N I(k/N))` with the exact rate `I`; and the Fisher identity
`S_1 - 1 = I_d + A_0 - 2 A_M` (with the last atom, R-X7-4). The claimed
uniform Fisher bound `S_1 <= 1207.2195...` for every `N` from
`I_d(P*Q) <= I_d(P)` is **not proved**: the convolution step is false
(`P = Q = (1/2,1/2)` gives `I_d(P*P) = 3/8 > 0 = I_d(P)`) and the constant
is computed exact only on `1 <= N <= 40`; Theorem 7.5 is **retired** in
[x10-o4-law8-506.md](x10-o4-law8-506.md). Exact: the
two-sided (MI) table on `3 <= N <= 200` for both bulk laws, with
`b_1 = 35, b_2 = 1145, b_3 = 56595, ..., b_9 = 8068046294131618`. With the
explicit remainder the certified `N0'` is far beyond exact reach: the
`n = 5` floor alone is `343.6... K^5 N^{-3/2}`, so at `K = 4` it exceeds
the `(1,1)` margin below `N = 2.1*10^8` ([x10-o4-law8-506.md](x10-o4-law8-506.md));
the Gaussian-main-term gap is `200 < N < 29763` with `b_1 = 35` and
`200 < N < 1321802` with the sharpest `b_1^2 = 1201.3237`.
The upper half of (MI) for `j, j' >= 1` remains **not proved**;
`(Info-Upper)` stays a **conjecture**, Corollary 6.2 stays conditional, and
**O4 stays OPEN.**

**Independent audit (2026-12-18, O4 law7 audit).** The note
[x10-o4-law7-506.md](x10-o4-law7-506.md) is independently audited in
[x10-o4-law7-506-review.md](x10-o4-law7-506-review.md) §0 (own exact
verifier [verify_506_x10_o4_law7_audit.py](verify_506_x10_o4_law7_audit.py),
`43766` exact checks, about `2m30`, no shared code): **PASS with repairs**
R-X7-1-R-X7-6 (applied in the note's Section 11; the repaired note is not
re-audited). Confirmed: the `q_3, q_4` Edgeworth coefficients and
`C_rem`; `N_main` both with `b_1 = 35` (`29763.96...`) and with
`b_1^2 = 1201.3237` (`1321801.87...`); the odd-correction identity
`-3 c_3 jj'(j+j')/V^{3/2}`; the Cramer bound with its exact rate; and the
two-sided `(MI)` table on `3 <= N <= 200` for **both** bulk laws with
exactly the displayed `b_j`. The companion verifier prints `43584` checks
(not `43582`) in 3 min 35 s (not `2m20`), and its `--mutations` mode
aborts on a stale mutation after six caught. Theorem 7.5 is **FAIL as
stated**: its convolution inequality is false (`P = Q = (1/2,1/2)` gives
`I_d(P*P) = 3/8 > 0 = I_d(P)`) and the uniform constant is only computed
exact on `1 <= N <= 40`; Theorem 7.1's Cauchy remainder needs the
`(nmax+1)!` removed (`Ee(60000,1) = 0.1218`, not `< 3*10^-3`). The upper
half of (MI) for `j, j' >= 1` remains **not proved**; `(Info-Upper)` stays
a **conjecture**, Corollary 6.2 stays conditional, and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X7-1-R-X7-6 (applied on this audit branch); every packet item passes after the repairs except item 5, Theorem 7.5, which is FAIL as stated and is repaired by narrowing it to a finite computation, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-18, O4 law8 packet; unaudited).** The note
[x10-o4-law8-506.md](x10-o4-law8-506.md) (verifier
[verify_506_x10_o4_law8.py](verify_506_x10_o4_law8.py), `10` of `10`
statement-level mutations caught) works on the same `B = L`, `e = L/4` slice.
Proved: Proposition 8.1, the reduction of the two-sided (MI) for every pair to
the diagonal bounds `Var_A(A_{K-j}/A_K) <= b_j^2/N` (the `j = 0` row is Lemma
Z0 and the lower half is Lemma Z2). Computed exact: all 55 pairs of the (MI)
table on `3 <= N <= 40` for both bulk laws by the integer coefficient
recurrence; `N(S_1-1) = 1201.323686...` at `N = 3`; the true `N^{-2}`
coefficient in `(1.21,1.22)` at `N = 1000`. Computed certified interval: (MI)
for every pair at every `N` in `[41,3000]` and at the ladder
`5000, 10^4, 2*10^4, 5*10^4, 10^5` for both laws, and at `N = 10^6` with its
`--far` flag (`N(S_1-1) = 1200.778283...`, `43 MB` peak); the stream is
`O(N)` time and `O(N)` digits per `N`, stopped at `k = N+1` where the forward
recurrence has no cancellation, with the top coefficients exact and the
omitted middle bounded by Theorem 7.4 (Cramer). Theorem 7.5 is retired (the
convolution step is false and a uniform constant could not give the `1/N`
order). The repaired Edgeworth constants do not close the gap: the `n = 5`
floor is `343.6... K^5 N^{-3/2}`, so at `K = 4` the central error alone
exceeds the `(1,1)` margin `24.2217/N` for every `N < 2.1*10^8`, and with the
crude Cramer tail no `K <= 20` closes at `N = 10^4, 10^6, 10^8`. The upper half
of (MI) for `j, j' >= 1` remains **not proved**; `(Info-Upper)` stays a
**conjecture**, Corollary 6.2 stays conditional, and **O4 stays OPEN.**

**Independent audit (2026-12-18, O4 law8 audit).** The note
[x10-o4-law8-506.md](x10-o4-law8-506.md) is independently audited in
[x10-o4-law8-506-review.md](x10-o4-law8-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_law8_audit.py](verify_506_x10_o4_law8_audit.py),
`14880` exact checks, 395 s default, 36 MB, no shared code): **PASS with
repairs** R-X8-1-R-X8-6 (applied in the note's Section 9; the repaired note
is not re-audited). Confirmed: the exact all-pairs table on `3 <= N <= 40`
for both bulk laws, the `b_j` and their suprema on `3 <= N <= 200`,
`N(S_1-1) = 1201.323686...` at `N = 3`, the `N^{-2}` coefficient `1.2122...`
at `N = 1000`, (MI) at 61 sampled points of `[41,3000]`, the ladder and
`N = 10^6`, the kernel values `1200.779494 / 1200.778294 / 1200.778283`,
the Edgeworth floor `343.6`, the crossover `2.11*10^8`, both `N_main`
values and the finite `S_1` table. Repaired: the Markov scope and the
`b_j b_{j'} >= 2` step of Proposition 8.1 (R-X8-1), the "exact" `N^{-2}`
label (R-X8-2), the error-bound itemisation (R-X8-3),
`C_rem = 3.2695...*10^{-3}` and the crossover reading (R-X8-4), the
Gaussian tail magnitude (R-X8-5) and the naive-recurrence wording (R-X8-6).
Theorem 7.5 is retired and no merged claim relies on it. The upper half of
(MI) for `j, j' >= 1` remains **not proved**; `(Info-Upper)` stays a
**conjecture**, Corollary 6.2 stays conditional, and **O4 stays OPEN.**

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X8-1-R-X8-6 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-18, O4 law9 packet; unaudited).** The note
[x10-o4-law9-506.md](x10-o4-law9-506.md) (verifier
[verify_506_x10_o4_law9.py](verify_506_x10_o4_law9.py), 12 of 12 mutations
caught) works on the same `B = L`, `e = L/4` slice. Proved: the exact
reformulations of `S_1` (the shifted form, the chi-square identity
`S_1 - 1 = chi^2(A(. - 1) || A) + A_0 - 2 A_M`, `E_A[rho] = 1 - A_M`, the
shift identity, and the mgf identity
`sum_k A_k e^{c(k-N mu)} = e^{-cN mu} phi(c)^N`); and Proposition 9.3, the
half-step saddle point: if `rho(k) <= exp((k - 1/2 - N mu)/V + eta)` for all
`k` then `S_1 <= e^{2 eta} exp(1/V + N sum_{r>=3} kappa_r (2/V)^r/r!)`. The
half-step Gaussian value `e^{1/V}` is exact for the Gaussian and
`1 + 1/V` for the Poisson. Computed certified interval: even with
`eta = 0` the saddle-point bound is below `1 + 1225/N` only from
`N = 110450` (above at 110449, margin `2.4*10^-11`; below at 110450,
margin `-2.0*10^-9`), which improves the Edgeworth route's `2.1*10^8` by
three orders of magnitude but is still a route-level bound. The comparison
is then refuted: `max_k (log rho(k) - Phi(k)) = 0.182191863...` at `N = 3000`
(exact rational brackets, `k = 3`), `0.0591...` at `N = 10^4` and
`0.0199...` at `N = 3*10^4` (certified stream), so `N * max` is
`546.6, 591.4, 599.6` and does not vanish; with that `eta` the conditional
bound exceeds the target at the three computed points, so a first-order
saddle point cannot close the gap. The exact value has
`N(S_1-1) = 1/kappa_2 + 1.21/N + ...`: the `N^{-2}` coefficient is a
cancellation among Edgeworth terms that a uniform pointwise comparison
cannot see (the obstruction). Proved: Theorem 9.4, the Riccati
denominator bound `S_1 <= (p_0/p_1)^2 (E X^2/N^2 + 2 E X^3/N^3 +
Q E X^4/N^4) + (N p_1/p_2)^2 (2N+1) e^{-N(4c-(psi(4)-1))}` with `c = 1/16`
and `Q = 3.2711...`, which is `<= 1 + 1225/N` for every `278 <= N <= 57401`
(computed exact) and fails at `277` and `57402`. The certified `(MI)` table
is extended to every `N` in `[41,4000]` and the ladder `5000..10^5`, both
bulk laws, with `N(S_1-1) = 1200.779494...` at `N = 1000` and
`1200.778294...` at `N = 10^5`. Hence `S_1 <= 1 + b_1^2/N` holds for every
`3 <= N <= 57401` (proved or certified) and the diagonal bound remains
**not proved** for `N >= 57402`; `(Info-Upper)` stays a **conjecture**,
Corollary 6.2 stays conditional, and **O4 stays OPEN.**

**Independent audit (2026-12-18, O4 law9 audit).** The note
[x10-o4-law9-506.md](x10-o4-law9-506.md) is independently audited in
[x10-o4-law9-506-review.md](x10-o4-law9-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_law9_audit.py](verify_506_x10_o4_law9_audit.py),
80626 exact checks, 79.7 s default, 37 MB peak, no shared code with the
author's): item 1 (Lemma 9.1) **PASS**; item 2 (Lemma 9.2) **PASS**; item 3
(Proposition 9.3 and the crossover) **PASS with repair R-O4L9-5** (the
comparison hypothesis is for `1 <= k <= M`, not every `k` with `A_k > 0`);
item 4 (the obstruction) **PASS with repairs R-O4L9-1, R-O4L9-2**
(`N(S_1-1) = 1200.778686...` at `N = 3000`, not `1208.23`; the `H_3`
increment is `-599.6/N`, not `-54.7/N`; the comparison is false at
`N = 3000`, `k = 3` by an exact rational bracket, and `e^{2 eta}` exceeds
`24.2217/N` at all three computed points); item 5 (Theorem 9.4) **PASS**
(the range `[278, 57401]` recomputed exactly at every `N`, both endpoints
failing, the worst margin `-2.086e-9` at `57401`); item 6 (the certified
table) **PASS with repairs R-O4L9-3, R-O4L9-4** (the `gT_4` rows used
`gA_4`'s Cramer rate; after the repair `[41,600]` passes both laws, and the
audit's own stream certifies 151 points of `[41,4000]` and the ladder
points `1000, 5000, 10^5`); item 7 (scope) **PASS**; item 8 (the verifier)
**PASS with repairs R-O4L9-3, R-O4L9-4**, with the substring pins and the
dead `else` branch recorded, the note's `12 of 12` mutations corrected (14
defined, 13 caught), and the default run and `--pin 10^5` killed by the
environment. No leaf is upgraded; `(Info-Upper)` stays a **conjecture** and
**O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L9-1-R-O4L9-5 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-18, O4 law10 packet; unaudited).** The note
[x10-o4-law10-506.md](x10-o4-law10-506.md) (verifier
[verify_506_x10_o4_law10.py](verify_506_x10_o4_law10.py), `756` exact checks
in the default run, `9` of `9` statement-level mutations caught) proves the
diagonal bound `S_1(N) <= 1 + b_1^2/N` (`b_1 = 35`) for **every** `N >= 4001`
and both bulk laws (Theorem 10.2), hence with the certified table for every
`N >= 3`: the open range `N >= 57402` of the law9 note is closed for the
diagonal. The route is a sharpened Riccati moment bound: the two-step lower
bound `l(k-1)` for `rho` keeps the `p_2` denominator term to first order; a
Bernstein-certified polynomial majorant `h_5 <= g` on `[0,1/8]`; the exact
`1/(1-x)^2` truncation; the discrete correction `q = 1/2`; and a final
polynomial certificate `(1 + 1224/N - F(N)) N^18 >= 0` for `N >= 4001`,
checked coefficientwise on `G(4001+u)` in exact rational arithmetic. The
majorant constant at the mean is `0.999999931426...` (below `1`) for `gA_4`,
where the law9 truncation is `1.0003708...` (above `1`), and the tail
`3 (p_1/p_2)^2 N^3 e^{-lam N}` with `lam > 1/40` is below `1/N`. Hence the
`(1,1)` entry of (MI) holds for every `N >= 3`. The `j >= 2` diagonals are
only certified on `[4001,10^7]` (finite Bernstein certificates), so the
two-sided (MI) is **still not proved**; `(Info-Upper)` stays a
**conjecture**, Corollary 6.2 stays conditional, and **O4 stays OPEN.**
Computed certified interval: the ladder points `N = 10^4, 2*10^4, 5*10^4`
are re-certified by the repaired final law9 verifier (`16.5 s`, `45.2 s`,
`148.0 s`, both laws, all pairs), completing the ladder `5000..10^5` with the
final revision (`10^6` by the law8 stream, `43 MB`); the sweep of
`[41,4000]` costs `O(N)` per `N` (`75.9 s` for `[2042,2100]`), so the rest is
left to the proof above.

**Independent audit (2026-12-18, O4 law10 audit).** The note
[x10-o4-law10-506.md](x10-o4-law10-506.md) is independently audited in
[x10-o4-law10-506-review.md](x10-o4-law10-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_law10_audit.py](verify_506_x10_o4_law10_audit.py),
`3333` exact checks, 3.6 s default, no shared code): item 1 (Theorem 10.2)
**FAIL**; item 2 (Lemma 10.1) **PASS**; item 3 (Lemma 10.4) **FAIL**; item 4
(Lemma 10.5) **PASS**; item 5 (Lemmas 10.6/10.7) **FAIL** / **PASS**; item 6
(the final certificate) **FAIL**; item 7 (Corollary 10.3) **FAIL**; item 8
(scope) **PASS with repairs**; item 9 (the ladder) **PASS** (rerun: 17.0,
47.6, 145.3 s; the law8 `10^6` run at 43 MB); item 10 (the verifier) **PASS
with repairs**. The central defect: the displayed `g` of Lemma 10.4 is not
the `g(k)` of the Riccati chain (the exact limit is
`p_2p_0x(2-x)/(p_1^2(1-x)^2+p_2p_0x(2-x))`), so Lemma 10.6 fails (exact
counterexample at `N = 4001`, `k = 500`); with the exact `g` the majorant
constant at the mean is `1.000000000038...` (`gA_4`) and
`1.000007979...` (`gT_4`), above 1, and the final certificate's leading
coefficient is negative. What stands: Lemma 10.1, Lemma 10.5, Lemma 10.7,
the tail, the exact `[3,40]` table, the exact `S_1(4001) =
1.300119616...`, and the ladder re-certification. `(D1)` is proved or
certified on `[3,57401]` and open for `N >= 57402`. No leaf is upgraded;
`(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **FAIL** for the Theorem 10.2 proof (R-O4L10-1-R-O4L10-7 applied on this audit branch); the note merges only as a narrowed partial note, and O4 stays **OPEN**.>>

**Fix packet (2026-12-19, O4 law10 fix; unaudited).** The note
[x10-o4-law10-506.md](x10-o4-law10-506.md) and its verifier
[verify_506_x10_o4_law10.py](verify_506_x10_o4_law10.py) are repaired after
the audit at `3d81c13b`, and the failed theorem is decided: **Theorem 10.2 is
narrowed, not proved.** `S_1(N) <= 1 + 1225/N` is proved or certified exactly
on `3 <= N <= 57401` (law9 Theorem 9.4 and its certified table) and **open for
`N >= 57402`**; the note adds no `N` to that range. New mathematics: the
Riccati chain is the exact continued fraction `G_k = w_k/(1+G_{k-1})` with
alternating truncations, and every finite even truncation is a valid
pointwise majorant whose mean constant is `1 + c_j > 1` exactly, with
`c_j/c_{j-2} -> (W(mu)/(1+G(mu))^2)^2` (for `gA_4`: `c_2 =
1.271956544...*10^{-11}`, then a factor `3.432...*10^{-8}` per two steps).
Hence no finite-depth Riccati majorant yields a nonnegative polynomial
certificate (Theorem 10.9), which rules out the Riccati-stability direction;
the weighted second-order analysis is what is left. The verifier runs `6792`
exact checks in 4.3 s (`--quick` without the text pins), catches `14` of `14`
statement-level mutations including the five that survived the audit, and
`--long` adds the exact `S_1(4001)` certified bracket (`14797` checks, 107 s,
21 MB). `(D1)` on `[3,57401]`, `Var_1 <= b_1^2/N` only on `[3,4000]`; `(MI)`
for `j >= 1` beyond the certified range remains **not proved**;
`(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.** The repair is
**unaudited**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L10F-1–R-O4L10F-8 (the note's repair is unaudited; this re-audit is independent); every packet item passes after the repairs, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-19, O4 law11 packet; unaudited).** The note
[x10-o4-law11-506.md](x10-o4-law11-506.md) (exact verifier
[verify_506_x10_o4_law11.py](verify_506_x10_o4_law11.py), 10215 exact checks
in about 1.3 min, 14 of 14 statement-level mutations caught) works on the same
`B = L`, `e = L/4` slice with the weighted second-order route recommended by
the law10 fix re-audit. Proved: the exact weighted identity
`S_1 = sum_k A_k rho(k+1)`, so `S_1 - 1` is an `A`-integral of the increments
with a sign, not a pointwise majorant; the majorant
`rho(k+1) <= rhoB(k+1)/(1+t_2(k+1)) <= Q_0(k/N) + Q_1(k/N)/N + Q_2(k/N)/N^2`
on `k <= floor(N/4)`, using the second even continued-fraction truncation
`t_2 <= G_k` (law10 Lemma 10.3) and the exact ratio
`w_{k+1}/W(k/N) = 1 - N/((N-k+1)(2N-k))`; the moment evaluation
`E[Poly(X/N)] = sum_q sum_r Q_q[r] E[X^r]/N^{r+q}`; the Bernstein
nonnegativity of `Q_0, Q_1, Q_2` on `[0,2]`; and the Cramer tail. The exact
Laurent coefficients give `N(E[Poly]-1) = 1200.779550... + 4.258652.../N + ...`
for `gA_4` (the `1/N` coefficient is `1/kappa_2 = 1200.778282...` up to
`1.268*10^-3`), an exact rational certificate at `N = 200`, and hence
**Theorem 11.7**: `S_1(N) <= 1 + 1225/N` for every `N >= 200`, both bulk
laws. With the exact base range `3 <= N <= 199` (exact for `N <= 40`,
exact fixed-point integers with an explicit truncation bound for
`41 <= N <= 199`), **Theorem 11.8** states `(D1)` on `3 <= N <= 33670873`
(and on `3 <= N <= 107994201411` for `gA_4` alone) and **Corollary 11.9**
the `(1,1)` entry `Var_1 <= b_1^2/N` on that range. The range beyond is
**open**: the majorant has a positive constant term `c_0 = Poly(mu)-1`
(`2.24*10^-10` for `gA_4`), so `N(E[Poly]-1)` grows linearly and the
certificate ends at `N_max = floor((1225-c_1-K/200-T_0)/c_0)` (exact;
`33670873` for `gT_4`), and no polynomial majorant of the limit can have
`c_0 < 0` (at the mean the limit majorant equals `1` exactly). The `j >= 2`
diagonals of (MI) are still unproved (the same identity for `R_j` is not
carried out), so `(MI)` is **not** proved; `(Info-Upper)` stays a
**conjecture**, Corollary 6.2 stays conditional, and **O4 stays OPEN**. The
note is **unaudited**; its `(D1)` claim is not independently verified yet.

**Independent audit (2026-12-19, O4 law11 audit).** The note
[x10-o4-law11-506.md](x10-o4-law11-506.md) is independently audited in
[x10-o4-law11-506-review.md](x10-o4-law11-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_law11_audit.py](verify_506_x10_o4_law11_audit.py),
`21177` exact checks, about `3.3` min, `30 MB`, no shared code; `12` of `12`
own mutations caught): item 1 (Theorem 11.7) **PASS with repairs
R-O4L11-1, R-O4L11-2** (the exact range is reproduced: `N_max =
107994201411` / `33670873` from the monotone bound `c_0 N + c_1 + K/200 + T_0
<= 1225`, holding at `N_max` and failing at `N_max+1`; the displayed
monotone-bound derivation and the displayed certificate are corrected - the
certificate `6.004...` is the bound divided by `N` and compares with
`1225/200`, not `1225`); item 2 (Lemma 11.1) **PASS**; item 3 (Lemma 11.2,
with the imported Lemma 10.3 re-derived) **PASS**; item 4 (Lemma 11.3)
**PASS with repair R-O4L11-3** (the expansion is `(x+1/N)(A_0 + A_0 B_1/N)`);
item 5 (Lemmas 11.4-11.6) **PASS**; item 6 (the Bernstein certificate)
**PASS**; item 7 (the negative statement) **PASS**; item 8 (Theorem 11.8,
Corollary 11.9) **PASS with repair R-O4L11-4** (the corollary's displayed
proof `N(S_1-1) <= eval_lau(N)+T_0 = 6.004...` is false; the corrected
argument uses the slack at `N_max`, `3.92*10^-11` / `4.68*10^-6`, and
`2N tau_1 <= 2*200*(1/2)^200`); item 9 (scope) **PASS**; item 10 (the
verifier) **PASS with repair R-O4L11-5** (rerun `10249` checks in `78` s,
`11` of `11` mutations; recorded: `[G2]` checks the unscaled Laurent value,
four pins are substring tests, and five further statement-level slackenings
survive). No leaf is upgraded; `(Info-Upper)` stays a **conjecture** and
**O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L11-1-R-O4L11-5 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-19, O4 law12 packet; unaudited).** The note
[x10-o4-law12-506.md](x10-o4-law12-506.md) (exact verifier
[verify_506_x10_o4_law12.py](verify_506_x10_o4_law12.py), `10487` exact checks
in about `35` s, `11` of `11` statement-level mutations caught) works on the
same `B = L`, `e = L/4` slice and extends the weighted identity of the law11
packet from `S_1` to `R_j`: with `R_j(k) = A_{k-j}/A_k`,
`S_j = sum_k A_k R_j(k+j) = sum_k A_k prod_{i<=j} rho(k+i)` and
`S_j - 1 = -sum_{k>M-j} A_k + sum_{k<=M-j} A_k (R_j(k+j)-1)` for every
`j >= 1` (Lemma 12.1; `j = 1` is Lemma 11.1). The shifted factor majorant
`rho(k+i) <= Poly_1((k+i-1)/N)` (the audited law11 polynomial, applied at
`k+i-1 <= floor(cN)`) multiplies to `Poly_j`, and a two-piece tail keeps the
Markov factor from growing with `j`. With the `b_j` of law8 and an exact
rational certificate (constant term `c_0(j) = Q_0(mu)^j - 1`, exact `c_1`, a
crude absolute bound `K_ub`, tail `T_0`), `S_j <= 1 + b_j^2/N` holds on
`3 <= N <= N_max(j)` and `Var_j <= b_j^2/N` on `3 <= N <= N_max(j)-1` for
every `j = 2..9` and both bulk laws, with `N_max(j)` between `18343020975`
(`gT_4, j = 2`) and `32277387901602820329578717219961366841354`
(`gA_4, j = 9`); every `N_max(j)` exceeds the law11 `j = 1` range
`33670873`. Hence the two-sided (MI) holds on `[3, 33670873]` for every pair
`0 <= j, j' <= 9` and both bulk laws (law11 for `j = 1`, Lemma Z0 for
`j = 0`, Proposition 8.1 for the pairs). The obstruction is structural:
`c_0(j) > 0`, so each diagonal ends at a finite `N_max(j)`, and the limit
majorant at the mean is exactly `1`, so every polynomial majorant has
`c_0 >= 0`; a majorant touching at the mean is not constructed. `(MI)`
remains **open** beyond `33670873` (and beyond `N_max(j)` for each `j >= 2`),
`(Info-Upper)` stays a **conjecture**, Corollary 6.2 stays conditional, and
**O4 stays OPEN.** The decoder remainder of `X10'` (E22) and the full
`(P-sound)` for `B > L` are untouched.

**Independent audit (2026-12-19, O4 law12 audit).** The note
[x10-o4-law12-506.md](x10-o4-law12-506.md) is independently audited in
[x10-o4-law12-506-review.md](x10-o4-law12-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_law12_audit.py](verify_506_x10_o4_law12_audit.py),
`12359` exact checks, 4 min 28 s, about `60` MB, no shared code): item 1
(Lemma 12.1) **PASS**; item 2 (the product majorant, the tail and the
certificate) **PASS with repairs R-O4L12-1, R-O4L12-2** (all `16` `N_max`
reproduce exactly and the certificate holds at each and fails at
`N_max+1`; every `b_j` pinned; the displayed monotone-tail claim is false,
exact counterexample `gT_4, j = 2, N = 203` with ratio `2.2548...`, and is
narrowed to `N*Tail_j(N) <= e^{3/2} T_0(j)`, under which `4` endpoints
shrink but all still exceed `33670873`; the `r_8`/`r_2` bounds were cited in
the wrong direction); item 3 (`(MI)` on `[3, 33670873]`) **PASS**; item 4
(the obstruction) **PASS**; item 5 (scope) **PASS**; item 6 (the verifier)
**PASS with repair R-O4L12-3** (rerun `10487` checks in 30-37 s, 11 of 11
mutations; recorded: the count is not asserted, the `b_j` table is not
pinned, `K <= K_ub` is checked only at `j = 2`, and several
statement-level slackenings survive); item 7 (the gap map) **PASS with
repair R-O4L12-4**. No leaf is upgraded; `(Info-Upper)` stays a
**conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L12-1-R-O4L12-4 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-19, O4 law13 packet; unaudited).** The note
[x10-o4-law13-506.md](x10-o4-law13-506.md) (exact verifier
[verify_506_x10_o4_law13.py](verify_506_x10_o4_law13.py), `6399` exact checks
in about `7` min, `12` of `12` statement-level mutations caught) takes the
touching-majorant route recommended by the law12 review. Proved: the
two-sided comparison `-E(x_k)/N-E_2/N^2 <= G_k-G_inf(k/N) <= 0`
(`E = 1/4+6x/5`, `E_2 = 3`) for `N >= 200`, hence the exact gap
`rho(t) <= f_inf(t/N)(1-1/(4N))`; the touching majorants
`Q_0 = T_10(f_inf at mu) + 100 (x-mu)^12` (so `Q_0(mu) = 1 = f_inf(mu)`,
`Q_0'(mu) = f_inf'(mu)`, `Q_0''(mu) = f_inf''(mu)`), `Q_1 = 0`,
`Q_2 = 2105.43` (`gA_4`) / `35.66` (`gT_4`), with `Q_0 >= f_inf` on
`[1/200, 0.255]` and `Q_0 >= 0` on `[1/4, 2.005]` by exact Bernstein
certificates; and the Laurent certificate for every `j = 1..9` and both bulk
laws with `c_0(j) = Q_0(mu)^j-1 = 0` **exactly** (no `N_max` cap) and
`c_1+K/N_0+T_0' <= b_j^2` (tightest `gA_4, j = 1`: `1216.783423 <= 1225`).
Consequently the two-sided `(MI)` holds for every `N >= 3` on this slice
(the analytic range `[200,infinity)` plus the exact base `[3,199]`), which
upgrades the imported `[3, 33670873]` range to all `N`, and the `L chi^2`
constant of law8 Section 7 becomes unconditional in `(MI)`. This note does
not close O4: the decoder remainder of `X10'` (E22) and the full
`(P-sound)` for `B > L` are untouched, so **O4 stays OPEN** and
`(Info-Upper)` is not upgraded.

**Independent audit (2026-12-19, O4 law13 audit).** The note
[x10-o4-law13-506.md](x10-o4-law13-506.md) is independently audited in
[x10-o4-law13-506-review.md](x10-o4-law13-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_law13_audit.py](verify_506_x10_o4_law13_audit.py),
`22046` exact checks in 88 s, 28 MB, no shared code): item 1 (the touching
majorant and the Laurent certificate) **PASS with repairs R-O4L13-2,
R-O4L13-3, R-O4L13-6** (every `c_0 = 0` exactly, every `c_1`, `K` and
certificate value reproduces, tightest `gA_4, j = 1`: `1216.783423 <= 1225`;
the Taylor part is degree 10, and the `F_2` bound was not rigorous as
displayed); item 2 (the comparison and the gap) **PASS with repair
R-O4L13-1** (the lemma is true and the gap verified exactly at `N = 200,
201`, but `97/125 <= N eta_k` is false; corrected proof checked exactly);
item 3 (`(MI)` for every `N`, base range) **PASS with repairs R-O4L13-4,
R-O4L13-5** (the tail extension needs `Poly_j >= 1`; the `tau` step is a
Markov bound, not Theorem 13.8); item 4 (the `L chi^2` arithmetic) **PASS**;
item 5 (scope) **PASS**; item 6 (the verifier) **PASS with repair
R-O4L13-7** (`[D1]`/`[D2]` do not test Lemma 13.2's steps, `[J]` does not pin
the certificate column or `b_j^2`, four statement-level slackenings
survive); item 7 (this entry) **PASS**. No leaf is upgraded;
`(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L13-1-R-O4L13-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-19, O4 decoder-remainder packet;
unaudited).** The note [x10-o4-dec-506.md](x10-o4-dec-506.md) (exact
verifier [verify_506_x10_o4_dec.py](verify_506_x10_o4_dec.py), `66778`
exact checks in the default run, `11` of `11` statement-level mutations
caught) restates E22 exactly from the merged record and adds: Lemma 3.2,
the exact-count strengthening (on the good event the bounded-lag pair
statistics determine the exact cyclic pair counts, because the tolerance
is exactly half the mean spacing `beta^2/L`; every present-set test is a
test of exact counts); a new decoder `ADM` on the home class `H_adm(D)` (a
letter `x` of multiplicity `1` and every non-background position within
cyclic distance `D(L)` of it, `D(L) = 1000` at `2000 <= L < 4000` and
`2000` at `L >= 4000`), with `(P-complete)` at `10^13 N*` (Theorem 5.1),
slice `(P-sound)` for every length-`L` truth (Theorem 6.1), full
`(P-sound)` through the audited `Psi_long` guard at `2^205`/`2^210`
(Theorem 7.2), and registration at the free tag `21` keeping `C = 2^4149`,
`s = 4`, `k = 7` at `L >= 2000` (Theorem 8.1); `WIDE2 subset H_adm(D(L))`
for every `L >= 2000` (Proposition 9.1), strictly (Proposition 9.2); the
class is limited by far markers (Proposition 9.3) and a repeated anchor of
multiplicity `>= 3` is ambiguous with an exact pair of distinct classes
sharing the full pair pattern (Proposition 9.4). E22 stays **OPEN** (the
pieces outside `H_adm(D)`, the non-`SING` parts, `L < 2000` and the full
`(P-sound)` bookkeeping), and `O4` stays **OPEN**.

**Independent audit (2026-12-19, O4 decoder-remainder audit).** The note
[x10-o4-dec-506.md](x10-o4-dec-506.md) is independently audited in
[x10-o4-dec-506-review.md](x10-o4-dec-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_dec_audit.py](verify_506_x10_o4_dec_audit.py),
`67389` exact checks in about `2.5` s, about `19` MB, no shared code; `8` of
`8` own mutations caught): item 1 (the E22 statement) **PASS**; item 2
(Lemma 3.2) **PASS**; item 3 (the class, `ADM`, Theorems 5.1/6.1/7.1/7.2/8.1,
constants, tag, cost, composition) **PASS with repairs R-O4D-1-R-O4D-4**
(the merged `D(L)` convention; the `D = L/2` antipodal case at `L = 2000,
4000`; the Lemma 7.1 ratio; the Theorem 8.1 gate); item 4
(Propositions 9.1-9.2) **PASS with repair R-O4D-1**; item 5
(Propositions 9.3-9.4) **PASS with repairs R-O4D-5, R-O4D-7**; item 6
(scope) **PASS**; item 7 (the verifier) **PASS with repair R-O4D-6** (the
author verifier's text pins are substring tests and 11 of 20 statement
mutations still survive them after the added parser); item 8 (this entry)
**PASS with repair R-O4D-1**. No leaf is
upgraded; `(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4D-1-R-O4D-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-20, O4 slice-remainder packet;
unaudited).** The note [x10-o4-slice-506.md](x10-o4-slice-506.md) (exact
verifier [verify_506_x10_o4_slice.py](verify_506_x10_o4_slice.py)) works on
the first piece `RES \ H_R1` of E22, split as `H_T u R_res` by
[x10-res-506.md](x10-res-506.md) Section 7. It adds: the BEST candidate
bound `|C(T)| <= E! 2^E` for the rotation classes sharing one `10`-mer
multiset, `E = L - |supp D_9|` (Lemma 4.1), so `E = O(1)` gives `O(1)`
candidates; the `E <= 1` spectrum-level class with a unique realization
(Theorem 3.4), decoded by the audited `9`-mer front end plus whole-read
`10`-mer thresholds whose exact constants are pinned (`Q1 = 1581186115547/3840000000000 < 1/2`);
and an exact collision at `L = 2000`: two primitive words of the piece with
identical `9`-mer spectra, identical `10`-mer multisets and identical
labelled pair counts at **every** lag, in distinct rotation classes
(Theorem 5.1), which proves that pair statistics of any number of lags
cannot separate the candidate list on this piece. The tag-`22`
certificate interface is fixed and proved `O(nL)`, slice `(P-sound)` and
`(P-complete)` under separation (Theorem 6.1). The remaining content is
exactly: a separating `O(1)` family that is not pair-only, an `O(nL)`
candidate enumeration at the yardstick (Lemma 4.1 gives it for `E = O(1)`),
the `E <= 1` intersection with the piece, and the `B > L` bookkeeping.
None of this closes E22: the piece is not decoded, `H_T` remains the only
closed part of it, and O4 stays **OPEN**.

**Independent audit (2026-12-20, O4 slice-remainder audit).** The note
[x10-o4-slice-506.md](x10-o4-slice-506.md) is independently audited in
[x10-o4-slice-506-review.md](x10-o4-slice-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_slice_audit.py](verify_506_x10_o4_slice_audit.py),
`27660` exact checks in about `4` s (`24` MB; `--long` `67681`), no shared
code): item 1 (Lemma 4.1, the
`E = O(1)` candidate generation) **PASS**; item 2 (the `E <= 1` class,
Theorem 3.4 and the front end with every constant) **PASS with repairs
R-O4SL-4, R-O4SL-5** (the per-read mean is `mu(U)`, not `mu(U) L`; the constants `Q1`,
`p`, the four Bernstein coefficients and `T22 <= 3 x 10^12 N*` all reproduce
exactly); item 3 (the collision) **PASS with repair R-O4SL-1** (the displayed
`N_d(G,C)` formula was wrong; the collision itself is verified independently
at `L = 2000`: equal `9`-mer spectra, equal `10`-mer multisets, equal labelled
pair counts at every one of the `1999` lags, distinct rotation classes, and
membership in `RES \ H_R1` under the recorded readings); item 4 (scope)
**PASS with repair R-O4SL-2** (Lemma 4.2's "`M = O(1)` is forced" is wrong:
`O(M K L) = O(nL)` at `n = O(L polylog L)` allows `M = O(L polylog L)`; the
pair-only refutation and the "method class, not the leaf" scope stand);
item 5 (tag `22`) **PASS with repair R-O4SL-3** (`check_22` is deterministic
`O(nL)` and `(P-complete)` with the enumeration bound, but `(P-sound)` is
proved only for `E(T_S) <= 1`: the threshold classification fails for general
`S`, exact counterexample `S = A^{1999}C`, `U = A^9G`; the general clause
stays **OPEN**); item 6 (the `9`-mer excess census) **PASS** (the correction
is real and every reported number uses it); item 7 (failed approaches)
**PASS with R-O4SL-2**; item 8 (scope) **PASS**; item 9 (the verifier)
**PASS with repairs R-O4SL-6, R-O4SL-7** (the check counts are now asserted;
`15` of `20` statement-level mutations still survive its substring pins, which
the audit verifier's exact parser covers); item 10 (this entry) **PASS**. No
leaf is upgraded; `(Info-Upper)` stays a **conjecture** and O4 stays
**OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4SL-1-R-O4SL-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-20, NP1-home tag packet; unaudited).**
[x10-o4-np1-506.md](x10-o4-np1-506.md) (exact verifier
[verify_506_x10_o4_np1.py](verify_506_x10_o4_np1.py)) works on the third
piece `NP1-home \ VC` of E22 at `B = L`. It builds the extension tag `23`
`NPD` of the shared verifier: the payload is the canonical folding profile
`(p, V, c_0, a)` of `g` plus the exact break count `br_p` and noisy letter
counts, and `check_23` recomputes all of them (the profile from `g`, the
`9`-mer spectrum against the estimated spectrum, the break rate against
`mu_1 = 29/300 + 392/(225L)`, the counts against `(14/15)m_b(g) + L/60`),
with caps first and every count exact. It proves that the check is fixed,
deterministic, length-blind and `O(nL)` (Theorem 2.1) and that acceptance
implies the payload is the exact profile (Theorem 3.1). At the branch
level it imports the audited `(P-sound)` of the break-rate branch at
`C_0 = 1.575 x 10^12` (which uses neither (ALIGN) nor (NOBIAS)) and the
audited folding `(P-complete)` at `c_q = 3.15 x 10^11`; the tag's extra
front end puts `out_23`'s `(P-complete)` at `C_0` as well. It then proves
that tag-level soundness (the selector interface) is exactly a word
statement, profile rigidity `RIG` (Theorem 5.1), that `(ALIGN)`/`(NOBIAS)`
do not imply it (Theorem 5.2), and that `RIG` is **REFUTED** at
`L = 2000`: two one-defect `16`-periodic words with equal `9`-mer spectra,
equal letter counts and distinct rotation classes (Section 6.3; `24`
child pairs up to swapping, the pinned one checked directly; their
`10`-mer multisets differ). So the tag `23` is not certified at the
selector interface, and a sound tag needs a statistic beyond these; the
`10`-mer multiset separates the pinned pair, but its exact classification
is not proved. O4 stays **OPEN**: `RIG` is refuted, the selector composition
is open, `B > L` is open, and the other two pieces of E22 are untouched.

**Independent audit (2026-12-20, NP1-home tag audit).** The note
[x10-o4-np1-506.md](x10-o4-np1-506.md) is independently audited in
[x10-o4-np1-506-review.md](x10-o4-np1-506-review.md) §0. Verdicts (own
verifier [verify_506_x10_o4_np1_audit.py](verify_506_x10_o4_np1_audit.py),
written from the definitions with no shared code): item 1 (tag `23`,
exact recomputation, `O(nL)`, composition) **PASS with repairs
R-O4NP-3, R-O4NP-5, R-O4NP-9** (the `M >= 123` justification; tag `23` is
a registry extension of the merged tags `0`-`9`, not a change of
`VERIFY_u`; the tags `21`, `22` are audited registrations); item 2
(the imported `C_0`/`c_q` constants and `out_23`'s `(P-complete)` at
`C_0`) **PASS with repair R-O4NP-2** (the exponent budget); item 3
(Theorem 5.1) **PASS with repair R-O4NP-1** (the iff is for the selector
interface's soundness clause, not Definition P's branch `(P-sound)`);
item 4 (Theorem 5.2) **PASS with repair R-O4NP-4** (non-equivalence and no
proof route, not a proved non-implication); item 5 (`RIG` refuted at
`L = 2000`) **PASS** (the pinned pair and all `24` child pairs up to
swapping, `48` directed, reproduce exactly, and every one has distinct
`10`-mer multisets); item 6 (the exact verification) **PASS with repairs
R-O4NP-7, R-O4NP-8** (the exponential upper tail and the vacuous census
contiguity check in the author verifier; counts re-pinned, exact parsing
supplied by the audit verifier, `20` of `20` statement-level note
mutations caught); item 7 (failed approaches) **PASS**; item 8 (scope)
**PASS**; item 9 (this entry) **PASS with repair R-O4NP-6** (the
"higher-order statistic" sentence narrowed). No leaf is upgraded;
`(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4NP-1-R-O4NP-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-20, O4 higher-order and tag-composition packet; unaudited).** The note [x10-o4-ho-506.md](x10-o4-ho-506.md) (exact verifier [verify_506_x10_o4_ho.py](verify_506_x10_o4_ho.py), `25497` exact checks in about `100` s default, `25470` with `--mutations`, `25498` with `--long`, `25471` with both, about `350` MB peak, `11` mutation checks caught (a mix of semantic and constant-level)) has **not** been independently audited. Part I proves the `10`-mer multiplicity decomposition of one-defect words (Lemma 2.1), rigidity below the window length (Theorem 2.2) and a partial one-defect `10`-mer rigidity at `p <= 10` (Theorem 2.3; its unconditional form is refuted, R-O4H-1), and two obstructions: for every `p >= 30` an explicit pair at `L = p^3` refutes `RIG10` (Theorem 2.4), and for every fixed lag family there is a pair of distinct classes agreeing on the `9`-mer spectrum, the `10`-mer multiset, the letter counts and every labelled pair count at those lags (Theorem 2.5). The extension tag `24` `HOM10` is defined and proved `O(nL)` (Theorem 2.6) but is **not** certified (Theorem 2.7); the general `10`-mer classification stays open. Part II: the pe16 break-rate branch wrapped with `Psi_long` is promise-certified in Definition P's sense for every `B >= L` ((P-sound) at `2^210`, (P-complete) on `NP1-home` at `10^18`; Theorems 3.2, 3.3) and is composed into the selector as the eighth `FULLREAD` branch (`k = 8`, `s = 4`, `C = 2^4149` unchanged; Theorem 3.4), so the selector's proved-correct set gains `NP1-home` at `L >= 2000`. This composition is at the branch-output level only: the tag-level certificate is still blocked by the audited `RIG` refutation (R-O4NP in force), the other two pieces of E22 are untouched, and the slice half of the full `(P-sound)` for `B > L` (E22 item 4) is O5's. **O4 stays OPEN; E22 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

**Independent audit (2026-12-20, O4 higher-order and tag-composition audit).** The note [x10-o4-ho-506.md](x10-o4-ho-506.md) is independently audited in [x10-o4-ho-506-review.md](x10-o4-ho-506-review.md) §0 with its own verifier [verify_506_x10_o4_ho_audit.py](verify_506_x10_o4_ho_audit.py) (written from the definitions, no shared code; `186624` checks default, `248996` with `--long`, `183778` with `--mutations`, `246150` with both; under `30` MB peak). Verdicts: item 1 (the Result claims) **PASS with repairs R-O4H-1, R-O4H-4-R-O4H-6, R-O4H-8** -- Theorem 2.3 is **false as stated** (at `p = 10`, `M = 21` two one-defect words with equal counts and `10`-window multisets in distinct classes) and is narrowed, Theorem 2.7's negative clause is narrowed for predicates that read `[g]`, `check_24` gains `n >= L` and the front-end gate, and the census column is relabelled; item 2 (Theorems 2.4, 2.5) **PASS with repairs R-O4H-2, R-O4H-3** (the distinctness reason fails at `delta = p/2` though the children are distinct; Theorem 2.5's `p` choice is enlarged so `L > max(Lambda)`); item 3 (the `p = 17` pair) **PASS** (the child lift fails exactly, and the pair is not used as a refutation); item 4 (the `9`-window argument) **PASS** (the audited `p = 16` collision is exact); item 5 (pair-only separation) **PASS** (the slice collision has equal labelled pair counts at every lag and lies in `RES \ H_R1` at `L = 2000`); item 6 (tag `23`) **PASS** (`RIG` is cited in its repaired interface form, R-O4NP in force); item 7 (Theorem 2.7) **PASS with repair R-O4H-4**; item 8 (scope) **PASS**; item 9 (the verifier) **PASS with repair R-O4H-7** (the four counts reproduce, but `[I]` is substring, `--mutations` skips `[A]`, the "semantic" mutations are mixed and the vacuous pins remain; exact parsing is supplied by the audit verifier); item 10 (this entry) **PASS with repair R-O4H-9**. No leaf is upgraded; `(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4H-1-R-O4H-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O4 order-3 statistics and read-side classification packet; unaudited).** The note [x10-o4-ho2-506.md](x10-o4-ho2-506.md) (exact verifier [verify_506_x10_o4_ho2.py](verify_506_x10_o4_ho2.py), `32011` exact checks default, `64003` with `--mutations`, `32021` with `--long`, well under one minute default, peak memory well under 1 GB) works on the first piece `RES \ H_R1` of E22 at `B = L`, `L >= 2000`. Section 2 (Goal 1) proves an order-3 separation statement with exact parameters: on the exact pair-statistics collision of [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 (two primitive words in `RES \ H_R1` at `L = 2000`, distinct rotation classes, identical `D_9`, identical `D_10`, identical letter counts and identical labelled pair counts at every lag), the triple `(C,C,C)` at offsets `(100,400)` has count `1` in one word and `0` in the other (Theorem 2.3, computed exact; all `16 x 1999 = 31984` pair-count equalities and both triple counts asserted exactly). General order-3 separation of all of `RES \ H_R1` is **open**; no fixed-order separation of the whole piece is proved. Section 3 (Goal 2) states and proves the exact read-side classification on the remainder: `k`-mer spectra, pair counts at fixed lags and triple counts at fixed offset pairs are all estimable in worst-case `O(nL)`; pair-only statistics (any lags) are **insufficient** (Theorem 5.1 of the slice note, imported audited); `10`-mer multiset plus any fixed lag family of pair counts is **insufficient** on `NP1-home` (Theorem 2.5 of [x10-o4-ho-506.md](x10-o4-ho-506.md), imported audited; on `RES \ H_R1` it follows from the pair collision); order-3 triple counts at `(100,400)` **separate** the displayed pair (computed exact); fixed-order separation of the whole piece is **open**. Section 4 (Goal 3) states the `B > L` requirements conditionally (slice half O5/E23 **OPEN**, guard half `Psi_long` E20 **PROVED-AUDITED**, sound tag certificate on the full remainder not proved); no `B > L` proof is claimed. Section 5 (Goal 4) states exactly what is proved and what remains: O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete; `(Info-Upper)` stays a **conjecture**. No leaf is upgraded; no claim removed by an earlier audit is reintroduced. `verify_506_x10_o4_ho2.py` blocks [A]-[G], `--mutations` and `--long`.

**Independent audit (2026-12-21, O4 order-3 statistics and read-side classification audit).** The note [x10-o4-ho2-506.md](x10-o4-ho2-506.md) is independently audited in [x10-o4-ho2-506-review.md](x10-o4-ho2-506-review.md) §0 with its own verifier [verify_506_x10_o4_ho2_audit.py](verify_506_x10_o4_ho2_audit.py) (written from the definitions, no shared code; `32088` exact checks, about `5` s and `47` MB, under the `1.5` GB limit; exact whole-statement pins of the note, `21` statement-level mutations required to be caught). The companion verifier reruns at `32011` default, `64003` with `--mutations` and `32021` with `--long`. Verdicts: item 1 (the order-3 theorem) **PASS with repairs R-O4H2-1-R-O4H2-3** -- the case analysis is complete and the instance recomputes to `1` vs `0`, but the pair total was `32000` not `31984`, the triple statement is already slice Remark 5.1b, and `order <= 2` needs the rotation-invariance qualifier; item 2 (the classification) **PASS with repair R-O4H2-4** -- the `10`-mer-plus-pairs insufficiency is on `NP1-home`, not `RES \ H_R1` (where it follows from the pair collision); item 3 (`B > L`) **PASS with repair R-O4H2-5** (typography; the statement is conditional and matches E22); item 4 (imports) **PASS** after R-O4H2-4, no removed claim reintroduced; item 5 (scope) **PASS**; item 6 (the verifier) **PASS with repair R-O4H2-6** -- the counts reproduce and failures are fatal, but the totals are not asserted, the script pins no note text, and one counted mutation is vacuous; item 7 (this entry) **PASS with repair R-O4H2-4**. No leaf is upgraded; `(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4H2-1-R-O4H2-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O4 order-5 separating-family packet; unaudited).** The note [x10-o4-sep2-506.md](x10-o4-sep2-506.md) (exact verifier [verify_506_x10_o4_sep2.py](verify_506_x10_o4_sep2.py), `2083` exact checks default, `2096` with `--mutations`, `2087` with `--long`, `2100` with both, `23` s default and `3` min `15` s with both, well under `1.5` GB) attacks the beyond-pair family on `RES \ H_R1` at `B = L`. It proves an order-`k` separating theorem (Theorem 4.1 there): for `2 <= k <= L`, the full order-`k` profile separates every circular DNA word that uses at most three letters and has two distinct letters `a,b` with `m_a, m_b <= k` and aperiodic cross-difference multiset `{b-a}`; at `k = 5` the displayed `L = 2000` collision pair of [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 belongs to it (Corollary 4.2 there), giving a second, order-`5` route to its separation. It also proves (Theorem 2.1 there) that full order-`k` separation of a class is exactly the absence of non-congruent `k`-homometric pairs in it, and (Theorem 3.3 there) that a `k`-homometric pair of finite sets would give `k`-homometric words in `H_10` at every length where the marker words are primitive. Exact parameters: the five-point pattern `(C,C,C,A,A)` at offsets `(0,100,400,500,700)` has count `1` in `S` and `0` in `S'` (margin exactly `1`), while the four-point all-`C` pattern at `(0,100,400,600)` already separates at order `4` and the five-point all-`C` pattern is `0` vs `0`. The dilation family `S, S^(a)` (`a = 3,7,9,11` a unit) keeps the `9`-mer spectrum and the `R1mult` failure but is broken by the pair counts at `20`-`24` lags, so it is no blind pair. Exhaustive exact censuses find no non-congruent `5`-homometric circular word at binary `p = 10` and `p = 14` or DNA `p = 7` and `p = 9`, and none at the searched set-deck sizes, while the order-`2` pair deck already collides at binary `p = 8` (the base case). Whole-piece order-`5` separation of `RES \ H_R1` is not proved and the family is not refuted: the note stops at that documented obstruction. The other two pieces of E22 and the full `(P-sound)` for `B > L` are untouched, so O4 stays **OPEN** and E22 stays **OPEN**.

**Independent audit (2026-12-21, O4 order-5 separating-family audit).** The note [x10-o4-sep2-506.md](x10-o4-sep2-506.md) is independently audited in [x10-o4-sep2-506-review.md](x10-o4-sep2-506-review.md) §0 with its own verifier [verify_506_x10_o4_sep2_audit.py](verify_506_x10_o4_sep2_audit.py) (written from the definitions, no shared code; `18799` checks default, `18906` with `--mutations`, `18813` with `--long` (the combined count is the exact sum `18920`, verified in components), `22` MB peak default and `84` MB with `--long`; exact whole-line pins of the note and statement-level mutations). The companion verifier reruns at `2083` default, `2096` with `--mutations`, `2087` with `--long` and `2100` with both. Verdicts: item 1 (Theorem 4.1) **PASS with repair R-O4S2-1** -- the hypotheses are exactly those the proof uses and none is vacuous, but `k <= L` and `a != b` were missing (the theorem is false at `L = 2`, `k = 5`, `AC` vs `AA`); item 2 (Corollary 4.2) **PASS** -- `S` satisfies every hypothesis (`m_C = m_G = 4`, `Delta = 50 + (P-P)` aperiodic, `5 <= 2000`); item 3 (Theorem 2.1) **PASS with repair R-O4S2-2** -- the full-profile statement is correct, the general clause is false (`L = 5`, `K = {AAAAC, AAACC}`) and is narrowed; item 4 (Theorem 3.3) **PASS with repairs R-O4S2-3, R-O4S2-4** -- the inheritance is correct (checked end to end at `k = 2` with the classic homometric pair at `L = 101`), but marker disjointness and directness of the sums were missing (Lemma 3.1 is false without directness); item 5 (exact computations) **PASS** -- every count reproduced independently; item 6 (imports) **PASS with repair R-O4S2-6**; item 7 (failed approaches) **PASS**; item 8 (scope) **PASS**; item 9 (the verifier) **PASS with repair R-O4S2-5** -- counts pinned and failures fatal, but `[I]` is substring (all `17` statement-level note mutations survive it) and one `[H]` base case is vacuous; item 10 (this entry) **PASS**. No leaf is upgraded; `(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4S2-1-R-O4S2-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O4 `ADM`-composition packet; unaudited).** The note [x10-o4-adm-506.md](x10-o4-adm-506.md) (exact verifier [verify_506_x10_o4_adm.py](verify_506_x10_o4_adm.py), `254963` exact checks default and `1895521` with `--long` at the target commit (`255018`/`1895576` after this audit's repairs), about `4` s default and about `43` s with `--long`, about `17` MB peak) composes the audited `ADM` branch (tag `21`, `ADM` at `10^13 N*`, `c_q = 10^18`, `C_0 = 2^205`/`2^210`, repairs R-O4D-1--R-O4D-7 in force) into the shared-verify selector and proves the selector-level slice `(P-sound)` at `B = L` for every length-`L` truth: at `k = 7`, `s = 4`, `u = ti+4` and `n >= 2^4148 N*(L,L,delta)` the probability of a `VERIFY_u`-accepted non-rotation is at most `k 2^-u <= delta` (Theorem 4.2 there), and the selector is correct on `U_aud''' u WIDE2 u H_adm(D)` at the slice with `C = 2^4149` unchanged (Theorem 4.3, Corollary 4.4). The slice `(P-sound)` is re-derived with the sharp constant `10^13` (Theorem 3.1). Section 5 records the exact obstruction: at the audited envelope `C_0,q, c_q <= 1.4 x 10^13` and constant `C = 2 x 10^15` of [shared-verify-composition-506.md](shared-verify-composition-506.md) §4 the branch does not fit (`2^205 > 1.4 x 10^13`, `10^18 > 1.4 x 10^13`, `125 * 2^205 > 2 x 10^15`; even the sharp slice accounting needs `6.25 x 10^15`, a factor `25/8`, and the `(P-complete)` side `1.25 x 10^20`), so the registration is only possible at the larger merged constant. The general `H_10` clause stays open (`H_adm(D)` is a proper subset of `H_10`), the other two pieces of E22 are untouched, `L in [400, 2000)` is not covered by `ADM`, and the `B > L` bookkeeping is O5 (E23). O4 stays **OPEN**; E22 stays **OPEN**; no leaf is upgraded and milestone 2 is not complete.

**Independent audit (2026-12-21, O4 `ADM`-composition audit).** The note [x10-o4-adm-506.md](x10-o4-adm-506.md) is independently audited in [x10-o4-adm-506-review.md](x10-o4-adm-506-review.md) §0 with its own verifier [verify_506_x10_o4_adm_audit.py](verify_506_x10_o4_adm_audit.py) (written from the definitions, no shared code; `13370` checks default and `35690` with `--long`; exact whole-statement pins with occurrence counts and statement-level mutations). The companion verifier reruns `254963` (default) and `1895521` (`--long`) at the target commit, `16/16` statement mutations caught; the recorded `1895381` does not reproduce, and the recorded `254823` was wrong. Verdicts: item 1 (tag-`21` registration at `10^13 N*`) **PASS with repair R-O4A-2** (the audited gate is at `2^-v`, `v = u+3`, not `2^-u`; the selector's completeness uses `N_q^G <= 10^18 N*(2^-u)`, so no hypothesis is strengthened); item 2 (slice `(P-sound)` at `B = L` for all length-`L` truths) **PASS** (re-derived line by line: `2 tau_L = beta/L`, `2 tau_P = beta^2/L`, the Bernstein coefficient `2401/25366800`, the union `32004 < 2^16`, the `25*10^13 <= 2^205` conversion; the general `H_10` clause stays open); item 3 (the obstruction at `C = 2 x 10^15`) **PASS** (`2^205 > 2 x 10^15` and `10^18 > 2 x 10^15` already block it by monotonicity at `delta = 2^-u`; `125`/`625` are sufficient-route displays; the ratio `25/8` and the completeness quotient `62500` are exact); item 4 (`O(nL)` work) **PASS** (`24 D n L <= 48000 nL` at `D <= 2000`, plus `nL` and `O(L)` placement, `k` constant); item 5 (exact computations) **PASS with repair R-O4A-6** (`--long` is `1895521`, not `1895381`; the independent verifier recomputes the constants, the read law, the census, the real-scale instances and the `m = 3` homometry); item 6 (imports in repaired form) **PASS with repairs R-O4A-1--R-O4A-4** (the repeated-anchor statement is `m = 3` only, the lag bound is the merged `D(L)`, no removed claim reappears); item 7 (failed approaches recorded) **PASS**; item 8 (scope) **PASS** (O4 and E22 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom/`sorry`/`admit`); item 9 (the verifier) **PASS with repair R-O4A-6** (counts now quoted correctly; the author's total is printed, not asserted, which is recorded as a limitation; `14` further statement-level mutations are all caught by the audit parser); item 10 (this entry) **PASS with repair R-O4A-6**. Repairs R-O4A-1--R-O4A-5 are in the note (`s = ceil(log2(k+1)) = 4` is false, `ceil(log2 8) = 3`; `k = 6` should be `5` at `400 <= L < 2000`; the shift factor at `s' = 3` is `25`; the `10^13` gate is at `2^-v`; `2^161.2...` is between `2^161` and `2^162`). The repaired note is unaudited. O4 stays **OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is upgraded and milestone 2 is not complete.
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4A-1-R-O4A-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O4 connected-anchor packet; unaudited).** The note [x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) (exact verifier [verify_506_x10_o4_pcomp.py](verify_506_x10_o4_pcomp.py), `27979` exact checks default, `28140` with `--mutations`, `83183` with `--long`, about `9`, `9` and `17` s, well under `100` MB and the `1.5` GB limit) takes up the recommended residual outside `H_adm(D)` and enlarges the audited anchor decoder `ADM` of [x10-o4-dec-506.md](x10-o4-dec-506.md) (repairs R-O4D-1--R-O4D-7 in force) to the connected-anchor class `H_chain(D)`: `H_10` words with a nonempty singleton set `A`, a background `b` such that every non-`b` position is within `D` of some singleton, and the graph on `A` at distance `D` connected (`H_adm cap {G_D connected} subset H_chain`; the classes are incomparable, `H_adm \ H_chain` being nonempty at `L = 2002`, and the `L = 5000` witness `T 0, C 1000, G 2500, 3500` is in `H_chain` and not in `H_adm`). The decoder `ADM2` recovers the multiplicities and the exact `D`-bounded pair counts, places the singletons in one frame from the pair counts between singletons, merges all anchors' placements and fills the one remaining letter; the note proves it `(P-complete)` on `H_chain(D)` at `N_q = 10^5 L(u+5) <= 10^13 N*(B,L,2^-v)`, `v = u+3`, slice `(P-sound)` for every length-`L` truth at `10^13 N*(L,L,2^-v)`, fully `(P-sound)` through the audited `Psi_long` guard at `2^205`/`2^210`, in at most `48001 nL`, and registers it at the free tag `25` (`k = 8` with the current family, `s = 4`, `C = 2^4149` unchanged). Two exact obstructions bound the extension: two singleton anchor components farther than `D` apart cannot be aligned by the `D`-bounded pair counts (`W_q = T 0, C q` and `W_{q'}` have the same multiplicities and the same exact pair counts at every `d <= D`, distinct classes, for any `q != q'` in `[D+1, L-D-1]`), and the no-singleton part is not decoded even by the full pair pattern at all lags (the `L = 8` pair `AAAACACC`/`AAAACCAC` and the classical homometric `L = 20` pair have identical full pair patterns and distinct classes). E22 stays **OPEN**: the parts outside `H_chain(D)`, the non-`SING` parts, `L in [400, 2000)` and the `B > L` slice half (O5/E23) are untouched, no leaf is upgraded, and **O4 stays OPEN**.

**Independent audit (2026-12-21, O4 connected-anchor audit).** The note
[x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) is independently audited in
[x10-o4-pcomp-506-review.md](x10-o4-pcomp-506-review.md) §0 with its own
verifier [verify_506_x10_o4_pcomp_audit.py](verify_506_x10_o4_pcomp_audit.py)
(written from the definitions, no shared code; `13666` exact checks, about
`3` s and `19` MB, under the `1.5` GB limit; whole-statement pins of the note
with occurrence counts and `18` further statement-level mutations, all
caught). The companion verifier reruns at `27979` default, `28140` with
`--mutations`, `83183` with `--long` and `83344` with both, now with the four
totals asserted. Verdicts: item 1 (the `(P-complete)` decoder for the parts
of E22 outside `H_adm`) **PASS with repairs R-O4PC-1-R-O4PC-3** -- the
statement and constants are right, but `ADM2`'s steps 6-7 lost the
orientation of the anchor pair counts (exact `L = 2000` counterexample) and
step 8's pre-check counted the antipodal position twice (exact `L = 2000`
counterexample), and "every `d`" is not recovered beyond `D`; goal 1 is only
partly done: `H_chain(D)` is decoded, the rest of E22 is not; item 2 (the
exact obstructions) **PASS** -- the component shift at `L = 5000`,
`D = 2000` (all `16 D` counts), the `L = 8` and `L = 20` no-singleton pairs
recompute exactly with distinct classes, and the shift words are outside
`H_chain`; item 3 (theorems and lemmas) **PASS with repairs R-O4PC-4,
R-O4PC-6, R-O4PC-8, R-O4PC-9** -- Proposition 9.1 is **false as stated**
(`H_adm` is not contained in `H_chain`: at `L = 2002`, `D = 1000` the word
`C 0, G 1001, A` elsewhere is in `H_adm` and not in `H_chain`), so the
abstract and Result containment is narrowed to incomparability, "all
multiplicities at least `2`" is narrowed to "no multiplicity `1`" (the exact
vectors have zeros), and Section 12's "Theorem 6.3" does not exist;
`L in [400, 2000)` is not claimed; item 4 (exact computations) **PASS** --
the three counts reproduce and my independent census (every word at binary
`L <= 9`, ternary `L <= 6`, DNA `L <= 5`, every `D <= L/2`) finds no
soundness or `H_chain` completeness failure; item 5 (imports) **PASS with
repair R-O4PC-5** -- every imported statement is used at its audited
repaired scope and no removed claim reappears, but tag `23` is an unaudited
registration (R-O4NP-9), not an audited one as the note said; item 6 (failed
approaches) **PASS** (recorded and not used); item 7 (scope) **PASS** (O4 and
E22 OPEN, `(Info-Upper)` a conjecture, milestone 2 not complete, exactly
`eps = 1/20`, no axiom/`sorry`/`admit`); item 8 (the verifier) **PASS with
repair R-O4PC-10** -- every block failure is fatal and the blocks are
non-vacuous, but the totals were only printed (now asserted per mode) and
`4` of `14` applicable single-line statement-level probes are caught by its
token pins, the survivors and the exact statement parsing supplied by my
verifier; item 9
(this entry) **PASS with repair R-O4PC-4**. No leaf is upgraded;
`(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4PC-1-R-O4PC-10 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O4 residual fixed-order packet; unaudited).** The note [x10-o4-resid-506.md](x10-o4-resid-506.md) (exact verifier [verify_506_x10_o4_resid.py](verify_506_x10_o4_resid.py), `208809` exact checks default and `209194` with `--long`) works on the first piece `RES \ H_R1` of E22 at `B = L` and on the `10`-mer route of `NP1-home`. Proved here: the block pair `A^{g_0} C^4 A^{g_1} C^4 A^{g_2} G^4 A^{g_3} G^4` versus `A^{g_0} C^4 A^{g_1} G^4 A^{g_2} C^4 A^{g_3} G^4` is primitive, in distinct classes, and has identical cyclic `j`-window multisets for every `j <= min g_i` (Theorem 2.1); at `L = 2000` with gaps `400, 450, 500, 634` it lies in `RES \ H_R1` (membership computed exact), so no fixed-width `k`-mer spectrum with `k <= 400` separates the piece (Theorem 2.2, Corollary 2.3). The cyclic `Z_12` sets `{0,1,2,4,5,9}` and `{0,1,2,5,9,10}` are 3-homometric and non-congruent; scaled by `200` into `Z_2400` and used as `C`/`G` markers, they give a pair in `RES \ H_R1` at `L = 2400` with equal full order-3 profiles and distinct classes (Theorem 3.4), so the order-3 profile does not separate the piece (Corollary 3.5). The same pair satisfies the audited family theorem [x10-o4-sep2-506.md](x10-o4-sep2-506.md) Theorem 4.1 at `k = 8` (Corollary 4.2), and it is not 4-homometric, so its frontier is exactly `k = 3`. The audited `p >= 30` pair of [x10-o4-ho-506.md](x10-o4-ho-506.md) Theorem 2.4 lies in `NP1-home` (membership checked from the exact parameters) and has equal `9`/`10`-window multisets with distinct classes (Theorem 5.1), so the `10`-mer classification on `NP1-home` is obstructed. This is not a general lower bound and it proves no decoder: the surviving routes are whole-read. `RES \ H_R1`, the other two E22 pieces, `L in [400, 2000)` decoding and the full `(P-sound)` for `B > L` (O5) remain open, and O4 stays **OPEN**.

**Independent audit (2026-12-21, O4 residual fixed-order audit).** The note
[x10-o4-resid-506.md](x10-o4-resid-506.md) is independently audited in
[x10-o4-resid-506-review.md](x10-o4-resid-506-review.md) §0. Verdicts (own
verifier
[verify_506_x10_o4_resid_audit.py](verify_506_x10_o4_resid_audit.py), `6715`
exact checks default and `6721` with `--long`, about `21` s and `16` MB peak,
no shared code; `30` whole-sentence pins and `22` statement-level mutations,
all caught): item 1 (the fixed-order statements) **PASS with repairs
R-O4RS-1, R-O4RS-2, R-O4RS-3, R-O4RS-4, R-O4RS-5, R-O4RS-8** (the primitivity
shift argument, the `H_V` reason, the `NP1-home` mismatch count at `q <= 3`,
the `Delta = 50 + 200 (D' - D)` formula, the non-sharpness of
`t <= min g_i`, and the Remark 3.6 wording); item 2 (the `NP1-home` `10`-mer
obstruction) **PASS**; item 3 (`L in [400, 2000)` not claimed) **PASS**; item
4 (exact computations) **PASS** (the packet verifier reruns `208809`/`209194`,
both totals now asserted; every count reproduced independently); item 5
(imports) **PASS with repair R-O4RS-6** (the `REFL` reading is an
interpretation, not a recorded definition); item 6 (failed approaches)
**PASS**; item 7 (scope) **PASS**; item 8 (the verifier) **PASS with repair
R-O4RS-9** (totals were unpinned and `[H]` is substring-based: `19` of `22`
statement-level mutations survive it; exact parsing is in the audit verifier);
item 9 (this entry) **PASS with repair R-O4RS-7** ("the surviving routes are
whole-read" narrowed: order `k >= 4` is open). No leaf is upgraded;
`(Info-Upper)` stays a **conjecture** and **O4 stays OPEN.**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4RS-1-R-O4RS-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O4 order-4 deck packet; unaudited).** The note [x10-o4-k4-506.md](x10-o4-k4-506.md) (exact verifier [verify_506_x10_o4_k4.py](verify_506_x10_o4_k4.py), `3422` exact checks default and `3433` with `--long`, about `1` min default, well under `1.5` GB) works on the first piece `RES \ H_R1` of E22 at `B = L` and asks for an order-`k` collision with `k >= 4`. It proves the exact reduction: an order-`k` collision in the piece is a non-congruent `k`-homometric word pair (Theorem 2.1); if two words are `k`-homometric then each pair of letter classes is a `k`-homometric set pair (Lemma 2.2), while a `k`-homometric set pair lifts to a `k`-homometric word pair by markers (Lemma 2.3). It proves a new separation theorem: if a word has a letter `c` with `1 <= m_c <= 4` and the position set `A_c` is a unit of `Q[x]/(x^L - 1)` (strictly stronger than aperiodic: `{0,1}` in `Z_8` is aperiodic and not a unit, Lemma 3.1), then every `4`-homometric word is a rotation (Theorem 3.1); conditionally on the open conjecture that the `4`-deck determines a set (D4), every `4`-homometric word pair whose letter classes are all units is congruent (Proposition 3.4). Exhaustive exact deck searches find no non-congruent `4`-homometric pair: sets in `Z_R` for `8 <= R <= 24`, `5 <= m <= 7`; `9 <= R <= 19`, `m = 8`; `(R,m) = (20,10)` (`92378` classes); words at `L = 8` over `4` letters (`65536`), `L = 10, 11` over `3` letters (`59049`, `177147`); and the complete split-shift search for marker words with `|C| = |G| = 4` at `L = 10, 12, 14` (no non-congruent candidate shift). The same code recovers the known order-`2` pair in `Z_8` and the order-`3` pair in `Z_12`. No `k >= 4` collision is constructed and none is refuted; whether a non-congruent `4`-homometric pair exists is **OPEN**. `RES \ H_R1`, the other two E22 pieces, `L in [400, 2000)` decoding and the full `(P-sound)` for `B > L` (O5) remain open, and O4 stays **OPEN**.

**AUDIT-STATUS (2026-12-21, O4 order-4 deck audit).** Independent audit [x10-o4-k4-506-review.md](x10-o4-k4-506-review.md) §0. Verdicts of [x10-o4-k4-506.md](x10-o4-k4-506.md) (audit verifier written from scratch, [verify_506_x10_o4_k4_audit.py](verify_506_x10_o4_k4_audit.py), `49082` exact checks with a pinned total, about `2` min (`128`-`153` s) and `32` MB peak RSS, and `49148` with `--long` in `903` s; the packet verifier reruns green at `3422` checks default and `3433` with `--long`): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4K-1-R-O4K-11 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**. The reduction (Theorem 2.1, Lemmas 2.2, 2.3) and the separation theorem (Lemma 3.1, Theorem 3.1, Proposition 3.4) are re-derived with the unit hypothesis; the full set table of Section 4.1 is recomputed independently (`691134` translation classes over `63` rows, no non-congruent pair) and the `m = 5` extension to `R = 40` is confirmed (`615504` more classes), and the word censuses (`65532`, `59046`, `177144` words in non-singleton order-2 classes) and the split-shift search are reproduced. The repairs are: R-O4K-1 the unit hypothesis, not aperiodicity, in the title, Result bullet, Section 3 heading, Section 5 summary, the split-shift failed-approach bullet and the ledger (the `Lemma 3.2: aperiodic is equivalent to invertible` sentence was a leftover of the pre-repair text); R-O4K-2 Lemma 2.3 needs `P cap (P + sigma) = P' cap (P' + sigma) = empty`; R-O4K-3 Lemma 3.1(ii) proof wording; R-O4K-4 the `m_c = 1` case in Theorem 3.1's proof; R-O4K-5 Remark 3.5's wrong parenthetical explanation, replaced by the primitive witness `C A^6 G` whose `A`-class is aperiodic and not a unit; R-O4K-6 Section 7[C] (`--long` adds only `(13,6)`, `(14,7)`, `(16,8)`, not the full table); R-O4K-7 Section 7[F] (`Z_11`: every nonempty class with `|A| < 10`, not every class); R-O4K-8 Section 7[H] (normalized substring pins, not exact sentence pins); R-O4K-9 Definitions 1.1 (`M_k` determines the lower decks only for `|A| = |B| >= k`); R-O4K-10 verifier deficiencies recorded (the two vacuous `[C]` checks, the substring `[H]` pins, `6/18` further mutations caught); R-O4K-11 Remark 3.2's "no `4`-homometric word pair at all" (the census finds no non-congruent pair). O4 stays **OPEN**, E22 stays **OPEN**, no leaf is upgraded, milestone 2 is not complete, exactly `epsilon = 1/20`, and `(Info-Upper)` stays a **conjecture**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4K-1-R-O4K-11 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O4 whole-read piece certificate packet; unaudited).** The note [x10-o4-whole-506.md](x10-o4-whole-506.md) (exact verifier [verify_506_x10_o4_whole.py](verify_506_x10_o4_whole.py), `157` exact checks default and `163` with `--long`, well under `1.5` GB) takes up the whole-read certificate recommended by the resid packet on the first piece `RES \ H_R1` of E22 at `B = L`. It defines tag `26` `WPS` exactly (payload `g` plus the sparse `9`-mer spectrum; shared envelope and core, then caps, primitivity, exact `g in RES \ H_R1` membership, `Dhat = D_9(g)`, and the whole-read `10`-mer threshold `F subset T_g`) and proves it deterministic `O(nL)` (Theorem 2.2). The classification half is proved exactly (Theorem 2.1): the deterministic conjunct accepts every piece member as a word and rejects every truth outside the piece, in particular every truth in `H_R1` (repair R-O4WH-2), so that one-sided statement is complete. The whole-read `10`-mer threshold conjunct is obstructed on the explicit piece word at `L = 2000`: the exact false-match weight is `FW(S, A^9 T) = 38909342926931/1920000000000 = 20.2652...`, so `A^9 T in F` with probability at least `1 - exp(-n 0.0036369...)` (repair R-O4WH-6) while it is not a `10`-mer of `S`, and the tag rejects that truth with probability `>= 1 - 2^-u` (Theorems 3.3, 3.4). The expected score at every shift is proved shift-independent and, at the slice, anagram-invariant (Theorem 4.1; repair R-O4WH-1), and the inverse channel has exact amplification `(15/14)^k` (Theorem 5.1, a method obstruction for the linear spectrum route). No read-side certificate of the piece is proved; order `k >= 4` separation stays open. O4 stays **OPEN**; E22 stays **OPEN**; no leaf is upgraded; milestone 2 is not complete; `(Info-Upper)` stays a **conjecture**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4WH-1-R-O4WH-8 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O4 `E <= 1` stratum packet; unaudited).** The note [x10-o4-e1-506.md](x10-o4-e1-506.md) (exact verifier [verify_506_x10_o4_e1.py](verify_506_x10_o4_e1.py), `3731766` exact checks default in about `51` s and `3736094` with `--long`, `15` with `--mutations`, all totals asserted, well under `1.5` GB) takes up the `E <= 1` intersection recommended by the order-5 review on the first piece `RES \ H_R1` of E22 at `B = L`. It states it exactly (`E` the `9`-mer excess versus `E(T)` the `10`-mer excess, `E(T) <= E`, and `{E <= 1} cap (RES \ H_R1) = H_T u ({E = 1} cap (RES \ H_R1))`) and proves the `E(T) <= 1` stratum fully decoded at the slice by tag `22` with `C_0 = c_q = 3 x 10^12` and `O(nL)` work (Theorem 3.1): the audited slice `(P-sound)` on `{E(T_S) <= 1}` (R-O4SL-3 in force) plus a new `(P-complete)` whose separation hypothesis is vacuous because at `E(T_S) <= 1` the candidate list is a singleton (audited slice Theorem 3.4), with the exact gate chain `T22(u,L) <= 30000 L(u + ln L) <= 3 x 10^12 N*` for every `u >= 3`, `L >= 400` (`T22(3,400) = 63280000`). It records that the intersection is nonempty at `L = 4^9` (`H_T`, audited de Bruijn propositions 6.1 and N13 of `x10-res`), superseding the slice note's open sentence for the `E = 0` stratum. For `E = 1` it proves the exact structure (`E_8 = E_9 + (M_9 - V_8) >= E_9`, `V_8 >= d^8` so some vertex has at most `2` distinct out-edges at `L = 400` since `2^8 <= 400 < 3^8`, the distance-`1` sharing bound `W(a) >= b_1(a)/60` and its exact sum identity) and records the exact reduction: any `E = 1` piece member needs every unique `9`-mer above `1/20` while at `L = 400` some vertex has at most `2` distinct out-edges, so the distance-`1` bound at that vertex is not controlled by a degree bound alone. Exhaustive exact censuses (binary `E = 1` words `L = 10..15`: the maximum of `min_a W(a)` is below `1/20` at every `L`) and a pinned `L = 400` DNA word with `E = 1` and `min_a W = 13836327992/60^9` (in `A_dag`, so not in the piece) are computed exact evidence only. `{E = 1} cap (RES \ H_R1)` stays **OPEN**, the `E(T) >= 2` part of the piece stays **OPEN**, and the full `(P-sound)` for `B > L` is O5 (E23) **OPEN**; no leaf is upgraded, O4 stays **OPEN**, E22 stays **OPEN**, milestone 2 is not complete and `(Info-Upper)` stays a **conjecture**.

**Independent audit (2026-12-22, O4 `E <= 1` stratum audit).** Independent audit [x10-o4-e1-506-review.md](x10-o4-e1-506-review.md) §0. Verdicts of [x10-o4-e1-506.md](x10-o4-e1-506.md) (audit verifier written from scratch, [verify_506_x10_o4_e1_audit.py](verify_506_x10_o4_e1_audit.py), `1004123` exact checks default in `62` s and `1008412` with `--long` in `70` s, under `20` MB peak RSS, with `12` note-statement mutations and `10` packet-verifier source mutations all caught; the packet verifier reruns green at `3731766` checks default, `3736094` with `--long` and `15` with `--mutations`, every total asserted): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4E1-1-R-O4E1-8 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**. The intersection statement (Lemma 2.1, the split of Lemma 2.2, Theorem 4.1 at `L = 4^9`) and the `E = 1` structure lemmas are re-derived; the exact computations are reproduced independently (`WORD_E1`, the binary `E = 1` maxima `L = 11..15`, the candidate census). The decisive repair is R-O4E1-2: the `(P-complete)` step cited slice Theorem 3.4 at `E(T) <= 1`, but that theorem needs the `9`-mer excess `E <= 1`, and the singleton claim at `E(T) <= 1` is false (at `L = 17` the classes `A^6 C A^5 C A^3 C` and `A^6 C A^3 C A^5 C` share their `10`-mer multiset with `E(T) = 0`, `E = 2`; at `L = 400` a `400`-edge Eulerian multiset with a vertex of out-degree `3` has two Euler circuits in distinct classes with `E(T) = 0`). The home class is narrowed to `E <= 1`, which still covers the whole `E <= 1` intersection. The other repairs: R-O4E1-1 the general `H_10` `(P-sound)` clause reintroduced by Theorem 3.1(1) after R-O4SL-3 is narrowed to `L >= 400`, `E(T_S) <= 1`; R-O4E1-3 the failure probability is `2^-u` (two events); R-O4E1-4 Lemma 2.2's `{E(T) = 0}` equality is false; R-O4E1-5 nonemptiness is at `L = 4^9` only, not for every `L >= 400`; R-O4E1-6 Proposition 5.4(3) needs `m_a = 1` (`L = 11`, `a = A^4 C A^4`, `c_1 = 0 < b_1 = 2`); R-O4E1-7 `A_dag`'s range `400 <= L <= 4^9`; R-O4E1-8 the packet verifier's `[B]` checks the wrong singleton hypothesis, `[A]` a weaker constant inequality, `[C]` a vacuous reachability check below `L = 256`, `[F4]` a tautology, and it does not parse the note. O4 stays **OPEN**, E22 stays **OPEN**, no leaf is upgraded, milestone 2 is not complete, exactly `epsilon = 1/20`, and `(Info-Upper)` stays a **conjecture**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4E1-1-R-O4E1-8 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O4 `L in [400, 2000)` range packet; unaudited).** The note [x10-o4-range-506.md](x10-o4-range-506.md) (exact verifier [verify_506_x10_o4_range.py](verify_506_x10_o4_range.py), `137888` exact checks default in about `13` s, `306610` with `--long` in about `15` s, `24` with `--mutations`, all totals asserted, well under `1.5` GB) works on the range `400 <= L < 2000` of the slice `B = L`. It states exactly what the merged record claims there: every anchor/pair branch (`PAIRWG`/`PAIRWG2` tag `15`, `ADM`/`ADMG` tag `21`, `PAIR300`, `NP1-home`, `WIDE2`, `H_adm(D)`) is gated at `L >= 2000`, so the composition has `k = 5` in the range, and the `ADM` proof's genuinely `L`-dependent steps are the lag cap `D(L) <= L/2` (merged `D = 1000` at `2000 <= L < 4000`) and the audited pair variance `Var(Z_d) <= 1002/L`; its gate proof only uses `L > 1024` as a sufficient route to `ln L > 2`, which already holds at `L = 400` since `e^2 < 400`. Keeping `D = 1000` below `2000` fails the displayed variance bound: at `L = 400` the first failing lag is `d = 304` with `2897/1152 = 2.5147... > 501/200 = 2.505`, the worst is `d = 399` with `39801`, and the bound exceeds the target for exactly `L = 400..1640` (boundary `L = 1640`: `3131/5120 > 501/820`; `L = 1641`: `1001923/1643524 < 334/547`); this obstructs the displayed proof step, not the variance inequality itself. The note then extends the anchor decoder: with `D_ext(L) = min(1000, floor(L/2))` for `400 <= L < 2000` (the merged `D` is kept at `L >= 2000`), the pair variance is re-proved at `L >= 400` (`3/(2L)+1/4 <= 1002/L`, slack minimal at `L = 1999` with `2003/7996`), the gate `10^5 L(v+2) <= 10^13 N*` is re-proved, and the home class is proved to be exactly the words with a letter of multiplicity `1` (since `floor(L/2)` is the largest cyclic distance); `ADM_ext` is `(P-complete)` there at `10^13 N*`, slice `(P-sound)` at `10^13 N*(L,L,2^-v)`, and at most `23977 nL + O(L^2) = O(nL)`. Composed at the free tag `27` the selector has `k = 6`, `s = 4`, `u = ti+4`, the same `C = 2^4149`, slice `(P-sound)` and correctness on `U_aud''' u {singleton-letter words}`. The range is not closed: at `L = 400` the block pair with gaps `(90,92,94,108)` is primitive, in `RES \ H_R1`, in distinct classes, has counts `(384,8,8,0)` (no singleton) and identical `j`-window multisets for every `j <= 90` (first separating width `94`), so `ADM_ext` does not decode it and no fixed-width `k`-mer spectrum with `k <= 90` separates the piece there. The no-singleton part of the range, the other two E22 pieces, the general `H_10` clause and the `B > L` slice half (O5/E23) remain open. O4 stays **OPEN**; E22 stays **OPEN**; no leaf is upgraded and milestone 2 is not complete.

**Independent audit (2026-12-22, O4 `L in [400, 2000)` range audit).** Independent audit [x10-o4-range-506-review.md](x10-o4-range-506-review.md) §0 with its own verifier [verify_506_x10_o4_range_audit.py](verify_506_x10_o4_range_audit.py) (written from the definitions, no shared code; `173395` exact checks with a pinned total, about `1` min `35` s and `17264` KB peak RSS, well under `1.5` GB and `20` min; exact full-line pins of the note with `12` statement mutations, and a `17`-mutation black-box matrix on the packet verifier). The packet verifier reruns green at `137888` checks default, `306610` with `--long` and `24` with `--mutations`. Verdicts: item 1 **PASS with repair R-O4RG-4** (every anchor/pair branch traced to its `L >= 2000` gate; two citations corrected); item 2 **PASS** (the exact values `2897/1152 > 501/200` at `d = 304`, worst `39801` at `d = 399`, and the exact failing set `400..1640` with the `1640`/`1641` boundaries recomputed independently); item 3 **PASS with repair R-O4RG-1** (the range is extended for the anchor decoder, obstructed for the fixed-width route and otherwise open, not overclaimed; the abbreviated `O(nL)` is narrowed to the envelope `n >= L` of Theorem 2.4(3)); item 4 **PASS** (every pinned value of the note reproduced by independent code); item 5 **PASS with repairs R-O4RG-3, R-O4RG-4, R-O4RG-5** (imports at their audited scopes in repaired form; no removed claim reintroduced; the import sentence completed and the tag-`22` scope split); item 6 **PASS**; item 7 **PASS** (`O4` and `E22` **OPEN**, `(Info-Upper)` a **conjecture**, milestone 2 not complete, exactly `eps = 1/20`, no `axiom`/`sorry`/`admit`); item 8 **PASS with repair R-O4RG-6** (counts pinned, failures fatal, non-vacuous, but `[G]` is normalized-substring counting: `8/10` statement-level note mutations are caught and the two survivors are pinned exactly by the audit verifier); item 9 **PASS**. The repaired note is unaudited, no label is upgraded and O4 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4RG-1-R-O4RG-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O4 pair-variance regimes and the `[400, 1640]` display packet; unaudited).** The note [x10-o4-var-506.md](x10-o4-var-506.md) (exact verifier [verify_506_x10_o4_var.py](verify_506_x10_o4_var.py), `169980` exact checks default in about `54` s, `393218` with `--long`, `173412` with `--mutations`, `396650` with both, every total asserted and every block failure fatal, well under `1.5` GB) works on the pair variance and on the range `400 <= L < 2000`. It proves a second variance regime for scanned lags `d >= L/2`: the `L-d` pairs are pairwise disjoint, so given the start the indicators are independent and `Var(Z|x) <= 1/(4(L-d))` (Lemma 1.3), while the conditional mean is an arc average of terms in `[0,1]` (Lemma 1.4); hence `Var(Z_d^{a,c}) <= 1002/L` for every `L >= 400` and every scanned `d <= D(L)`, with or without the lag cap `D <= L/2` (Theorem 1.5). The exact minimum slack over the scanned set is `1/8000` at `(L,d) = (4000,2000)` (the merged tight case), and the new regime's minimum is `501248/1997001` at `(1999,1000)`. The displayed bound `3/(4(L-d)) + (1/4)(d/(L-d))^2` is strictly increasing in `d` (Lemma 2.1), so the literal `D = 1000` display exceeds `1002/L` exactly on `L in [400, 1640]` (`1241` values; Proposition 2.2): at `L = 400` the first failing lag is `d = 304` with `2897/1152 > 501/200` and the worst is `39801` at `d = 399`, and the boundaries are `3131/5120 > 501/820` at `L = 1640` and `1001923/1643524 < 334/547` at `L = 1641`; no `D >= 1000` works there for the display (Corollary 2.3). The note then proves the exact obstruction is not the variance: at `D > L/2` step 4b of `ADM` places a position `a` of the annulus `L-D <= a <= D` twice, once from lag `a` and once from lag `L-a`, since `N_{L-a}(y,x) = N_a(x,y)` (Lemma 1.1), so with the witness `A^{L-1} C` the extended decoder marks every anchor bad and is not `(P-complete)` on `H_adm(D)` (Theorem 3.2), for every `D >= 1000` at `L < 2000` (Corollary 3.3). The only valid route is `D <= L/2`, i.e. the `D_ext = min(1000, floor(L/2))` extension of the range note (imported audited there with R-O4RG-1--R-O4RG-6 in force), which decodes exactly the singleton-letter words; the no-singleton part of the range stays **open**. O4 stays **OPEN**; E22 stays **OPEN**; no leaf is upgraded; milestone 2 is not complete; `(Info-Upper)` stays a **conjecture**.

**AUDIT-STATUS (2026-12-22, O4 pair-variance regimes and `[400, 1640]` display audit).** Independent audit [x10-o4-var-506-review.md](x10-o4-var-506-review.md) §0. Verdicts of [x10-o4-var-506.md](x10-o4-var-506.md) (audit verifier written from the definitions, [verify_506_x10_o4_var_audit.py](verify_506_x10_o4_var_audit.py), `6,439,043` exact checks with a pinned total in about `37` s and `16,252,243` with `--mutations`, under the `1.5` GB cap; `14` packet-verifier source mutations all caught, and of `13` further note-statement mutations `4` are caught by the packet verifier's `[E]` and `9` survive as its pin gap): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4V-1--R-O4V-5 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**. The two-regime variance argument is re-derived (`d >= L/2` pairs disjoint, `Var(Z|x) <= 1/(4m)`, mean range `d/m`), as are the exact values (`2897/1152 > 501/200` at `d = 304`, `39801` at `d = 399`, the exact failing set `[400,1640]` of `1241` values, `3131/5120 > 501/820` at `1640`, `1001923/1643524 < 334/547` at `1641`), the placement double count (`A^{L-1} C`, `D > L/2`, annulus positions twice) and the gate (`e < 49/18`, `e^2 < 400`). The repairs: R-O4V-1 Theorem 1.5's general clause `D <= L-1` is **false** (at `L = 40000`, `d = 20000`, `S = A^{30000} C^{10000}`, `a = A`, `c = C` the exact variance is `5494775220181/162000000000000 > 501/20000`) and is narrowed to `D <= min(L-1, 1000)` plus the merged `D(L)`; R-O4V-2 Corollary 1.6 inherits the narrowing; R-O4V-3 Lemma 2.1's endpoint `u = 1`; R-O4V-4 the annulus summaries need `N_a >= 1` and `a != L/2`; R-O4V-5 the verifier description is narrowed and its float literal `1000.5`, odd-`L` label and `[E]` pin gaps are recorded. No leaf is upgraded; `(Info-Upper)` stays a **conjecture**; milestone 2 is not complete; exactly `epsilon = 1/20` is used.

**Progress, not a closure (2026-12-22, O4 anchor boundary and local-statistic packet; unaudited).** The note [x10-o4-complete-506.md](x10-o4-complete-506.md) (exact verifier [verify_506_x10_o4_complete.py](verify_506_x10_o4_complete.py), `13373` exact checks default in about `10` s, `13593` with `--mutations`, `14819` with `--long`, `15039` with both, `36` MB peak RSS, every total asserted and every block failure fatal) states exactly where the `(P-complete)` decoder of E22 at the slice stops after `H_adm(D)`/`H_chain(D)` and proves no new decoder: `H_chain(D)` (tag `25`, unaudited registration) remains the last registered anchor class. New exact facts: at `D = L/2` (exactly `L = 2000` and `L = 4000` under the merged convention) `H_adm(D) = H_chain(D) = {S in H_10(L) : A(S) != empty}` (Proposition 2.2, proved here, checked exhaustively at small scale), so connectivity is automatic at those two lengths and already bites at `L = 2002` (R-O4PC-4); and for every `R`-local statistic (a function of the multiset of length-`R` cyclic windows, which covers pair counts at lags `<= R-1` and `k`-mer spectra for `k <= R`) the component-shift words `W_q` (`T` at `0`, `C` at `q`, `A` elsewhere) and `W_{q'}` have equal `R`-window multisets whenever `R <= min(q, L-q, q', L-q')` (Lemma 3.2, proved here; exact instance `L = 5000`, `D = 2000`, `q = 2500`, `q' = 2700`: equal at `R = 2300`, differing at `R = 2301`), so no exact-estimate branch for any `R`-local statistic is `(P-complete)` on a class containing both (Theorem 3.4), and for every `R <= (L-3)/2` no `R`-local statistic decodes `H_10` at the slice in that model (Corollary 3.5). This is a method boundary, not a lower bound: the range `R >= L/2` is not decided, the no-singleton part is obstructed at full range only for the all-lag pair pattern (pcomp Theorem 8.3, R-O4PC-9 in force), and the recorded live routes are order-`k` separation, the certified `10`-mer classification on `NP1-home` (`RIG` refuted, R-O4NP in force) and the whole-read likelihood. The residual of E22 is not decoded: the three pieces outside the registered branches, the non-`SING` parts, the general `H_10` clause, `L in [400, 2000)` and the `B > L` slice half (O5/E23) stay open; no leaf is upgraded and **O4 stays OPEN**; `(Info-Upper)` stays a **conjecture** and milestone 2 is not complete.

**Independent audit (2026-12-22, O4 anchor boundary and local-statistic audit).** Independent audit [x10-o4-complete-506-review.md](x10-o4-complete-506-review.md) §0 with its own verifier [verify_506_x10_o4_complete_audit.py](verify_506_x10_o4_complete_audit.py) (written from the definitions, no shared code; `29787` exact checks with a pinned total in about `2` s and `41` MB peak RSS, well under `1.5` GB and `20` min; whole-statement pins of the note and `25` statement-level mutations all rejected). The packet verifier reruns green at `13373` default, `13593` with `--mutations`, `14819` with `--long` and `15039` with both, every total asserted. Verdicts: item 1 **PASS with repairs R-O4CP-1, R-O4CP-2** (the note claims no new decoder and its residual is exact; the connectivity sentence is false at `L = 2002` and the sharpness sentence of Remark 3.6 is wrong at even `L`, both narrowed; the obstruction covers `R`-local exact-estimate branches below the gap and the full pair pattern on the no-singleton part, not E22 in general); item 2 **PASS** (no new cost claim; the imported `48001 nL` is pcomp Proposition 3.2 and `24*2000 + 1` is exact); item 3 **PASS** (the four packet counts reproduce; the antipodal census, the component shift, the real-scale instance and the homometry are recomputed independently); item 4 **PASS with repair R-O4CP-1** (imports at their audited scopes in repaired form; no removed claim reintroduced; `H_adm` and `H_chain` are incomparable); item 5 **PASS** (the failed approaches are recorded and none is used as a premise); item 6 **PASS** (O4 and E22 **OPEN**, `(Info-Upper)` a **conjecture**, milestone 2 not complete, exactly `eps = 1/20`, no `axiom`/`sorry`/`admit`); item 7 **PASS with repair R-O4CP-3** (counts pinned and failures fatal, but `[A]`'s gate comparison is vacuous and the `e` bound is assumed, and `[G]` pins occurrence counts rather than whole statements; the audit verifier supplies exact whole-statement pins); item 8 **PASS with repair R-O4CP-1**. The repaired note is unaudited, no label is upgraded and O4 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4CP-1-R-O4CP-3 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O4 `B > L` slice-half packet; unaudited).** The note [x10-o4-bslice-506.md](x10-o4-bslice-506.md) (exact verifier [verify_506_x10_o4_bslice.py](verify_506_x10_o4_bslice.py), `173` exact checks default and `199` with `--mutations`, every total asserted, every block failure fatal) states exactly what `(P-sound)` requires at `B > L` for a branch: Definition P with one `B`-free constant `C_0`, for every `B >= L` and every truth `|S| <= B` at `n >= C_0 N*(B,L,2^-u)`. It proves (Theorem 2.1) that for a branch whose verified output has `|g| = L` and passes `Psi_long_{u+3}`, the `B > L` clause is **equivalent** to the `B = L` slice clause at the same `C_0` whenever `C_0 >= 25 * 2^200` (or `2^205` for general `delta`): the `h = L` case is the slice at the larger benchmark (monotonicity of `N*` in `B`), the `h > L` case is the audited strong guard SG-ALL (E20). The guard is necessary: the audited witness `S = A^9 C^392` at `L = 400` (`h = 401`) makes the tag-11 anchor branch return `A^9 C^391` with probability `> 7/8` at `u = 3` for every finite `C_0` ([full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)); the same witness refutes tag `8`. Hence E22 item 4 is the audited guard half plus the slice clause (O5 for `X10'`), and the remaining obstruction is O5's `RES'''` far-singleton inequality `Psi_0 > s`, with the exact constants `s(400) = 0.029435250562...`, the covering `P <= 0.588869560347`, `Q > 0.101949041385...`, and the satisfiable box `Psi_0 = -1/20 < s`. `B > L` adds no new mathematical obligation beyond O5 once the guard is present. O4 stays **OPEN**; E22 stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4BS-1-R-O4BS-4 (applied on this audit branch); every packet item passes after the repairs, and O4, E22 and O5 stay **OPEN**.>>

**Closes M2 if proved?** One of the four; it is the one obligation where the
owner's superlinear fallback might eventually be needed (composition3 §7.3),
though no lower bound is proved.

### O5. `X10'` slice `(P-sound)` at `B = L` (E23)

**Statement.** `(P-sound)` at `B = L` for `X10'`: for every `S in C_506` with
`|S| <= L` (hence `h = L`) and `n >= C_0 N*(L,L,2^-u)`, a verified output is a
rotation of `S` with probability `>= 1 - 2^-u`.

**Slice.** `B = L`, i.e. `h = L`; the open range is `L >= 400` (at `L < 400`
the `SHORT` tag 10 supplies both halves, subject to item 12).

**Already ruled out.** The score self-check of Proposition 5.4 fails on four
independent counts (composition3 §6.3 `(F4)`); the shared `STRUCT` tag alone
accepts every spectrum-consistent word, so `VERIFY_u` is not sound by itself
(shared-verify-composition §5); ungated spectrum branches are refuted in full
by (I-REF) (x10-decoder §1.3).

**Progress, not a closure (2026-12-13).** The same note
[x10-decoder-half-506.md](x10-decoder-half-506.md) §5.2 records the
slice `(P-sound)` of the five-branch selector
`{V, ACAG, ANCHOR, out12, out_inv16}` at `B = L` with
`C_slice = 2.5 x 10^19`, so `(P-sound)` is supplied for the part of `X10'`
in `H^(15) = {k* <= 15}`; the audit
[x10-decoder-half-audit-506.md](x10-decoder-half-audit-506.md) §5 passes
the selector value with the displayed-formula repair. The `T_16`,
`NP1-home` and `SUPERLIN` pieces at `k* >= 16` still have no slice
`(P-sound)` on record, so O5 as stated stays **OPEN**.

**Audited progress, not a closure (2026-12-13, `X10'` remainder packet).**
The audit of [x10-remainder-506.md](x10-remainder-506.md) in
[x10-remainder-audit-506.md](x10-remainder-audit-506.md) (PASS with repairs
R-1--R-4) confirms at `B = L`: `P cap E_16` and `U cap E_16` are nonempty
and `T_16 cap E_16 \ E_15` is nonempty at `L = 400`, so the slice
`(P-sound)` supplied by the order-16 branch on `E_16` is not vacuous on the
`T_16` piece, and the pieces still without a slice `(P-sound)` are exactly
`T_16 \ E_16`, `P \ E_16` and `U \ E_16`. The note proves no new
`(P-sound)` itself; O5 stays **OPEN**.

**Audited progress, not a closure (2026-12-13, circuit-likelihood
packet).** The circuit-likelihood note
[x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md) and its
audit [x10-circuit-likelihood-audit-506.md](x10-circuit-likelihood-audit-506.md)
(PASS with repairs R-1--R-7) supply no new slice `(P-sound)`: their
obstruction is a `(P-complete)`-side statement for the method family
`CL` on `T_16`, and no decoder (hence no `(P-sound)`) is proved for
`T_16 \ E_16`, `P \ E_16` or `U \ E_16`. The pieces still without a slice
`(P-sound)` are unchanged and O5 stays **OPEN**.

**Audited progress, not a closure (2026-12-13, `X10'` remainder order-16
blindness).** The audit
[x10-pu-remainder-audit-506.md](x10-pu-remainder-audit-506.md) of
[x10-pu-remainder-506.md](x10-pu-remainder-506.md) (PASS with repairs
R-A1--R-A7) supplies no new slice `(P-sound)`: it shows that
exact-estimate branches of order at most `16` cannot be
`(P-complete)` on `P \ E_16` or `U \ E_16` either (see O4). The pieces
without a slice `(P-sound)` are unchanged and O5 stays **OPEN**.

**Audited progress, not a closure (2026-12-13, anchor-consensus packet).**
The audit [x10-anchor-audit-506.md](x10-anchor-audit-506.md) of
[x10-anchor-506.md](x10-anchor-506.md) (PASS with repairs R-A1--R-A9;
R-A1--R-A7 applied) confirms a slice `(P-sound)` for the `ANCHOR` branch on
`H^(16) = {k* <= 16}` (Theorem A', with repair R-A5: the final step is the
consensus over located reads, since the 16 windows around `c_g` cover only
31 positions). Since `H^(15) = {k* <= 15} subset H^(16)`, this is a second
`(P-sound)` branch on the `k* = 16` slice, but it says nothing about
`C_506 \ H^(16)` (where the note explicitly leaves `(P-sound)` open), and
`U cap H_SING16` is not known to be nonempty. The pieces without a slice
`(P-sound)` - `T_16 \ E_16`, `P \ E_16` and the part of `U \ E_16` outside
`H^(16)` - are unchanged, so O5 stays **OPEN**.

**Repair applied, no status change (2026-12-14, anchor-consensus repair
packet).** The repaired Theorem A of [x10-anchor-506.md](x10-anchor-506.md)
(see O4: `L >= 17`, `N_q = 4L(u+2)`, non-anchor mean `0.059753...`) is a
`(P-complete)` statement. The slice `(P-sound)` on `H^(16)` (Theorem A') is
unchanged, and no `(P-sound)` is supplied for `C_506 \ H^(16)`. The pieces
without a slice `(P-sound)` are unchanged, so O5 stays **OPEN**.

**Audited, no status change (2026-12-14, `X10'` rest packet).** The audit
[x10-rest-audit-506.md](x10-rest-audit-506.md) of [x10-rest-506.md](x10-rest-506.md)
confirms the slice `(P-sound)` on `H_SING16` supplied by Theorem A' on
`H^(16)` at `L = 32`, and confirms `U cap H_SING16` is nonempty at `L = 32`
(see O4). It refutes the note's additional claim that the witness is in
`E_16^c` (`Phi_16(S) = 1`, so `S in E_16`), so no `(P-sound)` is supplied for
`U cap H_SING16 cap E_16^c` or any other part of `C_506 \ H^(16)` beyond what
Theorem A' already gives. The pieces without a slice `(P-sound)` are
unchanged, so O5 stays **OPEN**.

**Repair and targeted `E_16^c` search (2026-12-14, `X10'` rest repair
packet).** The repaired [x10-rest-506.md](x10-rest-506.md) no longer claims
that the `H_SING16` slice certificate certifies a nonempty part of
`U \ E_16` inside `H^(16)`; the certificate on `H_SING16` itself is
unchanged. [x10-rest-fix-506.md](x10-rest-fix-506.md) gives an exact
`E_16^c` member of `U cap H_SING16` at `L = 33` (below the `RES` range,
covered by `SHORT`), and no `L >= 400` member: the scaled family tried at
`L = 435` lies in `A_dag`. The pieces of `X10'` still without a slice
`(P-sound)` at `L >= 400` are unchanged, so O5 stays **OPEN**.

**Explicit `L >= 400` instance, verified finite (2026-12-14, `X10'` big-`E_16` packet; audited PASS in [x10-big-e16-audit-506.md](x10-big-e16-audit-506.md)).**
[x10-big-e16-506.md](x10-big-e16-506.md) exhibits an explicit word at
`L = 435` in `U cap H_SING16 cap E_16^c` (exact verifier
`verify_506_x10_big_e16.py`; see O4 for the properties), so the `k* = 16`
slice has an explicit member outside `E_16` at a length where `A_dag` is
live. This supplies no new `(P-sound)` certificate: the pieces without one
are unchanged and O5 stays **OPEN**. This entry is independently audited
(all finite claims reproduce) in
[`x10-big-e16-audit-506.md`](x10-big-e16-audit-506.md).

**Audited slice certificate for one piece, not a closure (2026-12-14,
break-rate packet).** [x10-pe16-506.md](x10-pe16-506.md) proves slice
`(P-sound)` for the new break-rate branch on every `h = L` truth: at the
decoder's claimed period `p` the check
`|br_p - (29/300 + 392/(225L))| <= 1/(2L)` plus letter counts forces the
truth to be one-defect, hence in `NP1-home`, where the imported folding
decoder is complete. Theorem A has `C_0 = 1.575 x 10^12`, `L >= 2000`,
`O(nL)`; Theorem B gives `(P-complete)` on `NP1-home` at the same constant.
The independent audit [x10-pe16-audit-506.md](x10-pe16-audit-506.md) passes
the break-rate mean and gap (`196/225`), the concentration and acceptance
arithmetic, Lemma 0.1, the `u+2` wrap, the `O(nL)` count and the `L = 4000`
instance `S_0 in P \ E_16` (exact `Phi_16 != 1`), with repairs R-A1--R-A6
(see O4). Hence the `P \ E_16` piece of the `(P-sound)` half is closed at
`B = L`; `T_16 \ E_16`, `U \ E_16` and `B > L` are untouched, so O5 stays
**OPEN**.

**Progress, not a closure (2026-12-15, orient packet; audited PASS with
repairs R-O1--R-O9 in [x10-orient-audit-506.md](x10-orient-audit-506.md),
repairs re-audited PASS with repairs in
[x10-orient-reaudit-506.md](x10-orient-reaudit-506.md)).**
[x10-orient-506.md](x10-orient-506.md) (see O4) proves at `B = L`, `L >= 400`:
the branch-local force-`SING` step rejects every candidate under every
non-`SING` slice truth except with probability at most `2^-(u+2)` at
`n = 200L(u+2)` (`C = 2 x 10^10` via the imported yardstick), and the
ordered-pair step rejects the reversal rival `[rev S]` under the explicit
gap condition `Gamma(S) >= 1` (verified on `S_U`, `W33`, `L = 435`, `L = 441`
and reversals). With the imported `ANCHOR` slice `(P-sound)` on `H^(16)`
truths, the `(P-sound)` gap for this branch at the import's read scale
`C_0 N*` is exactly truths in `SING \ H^(16)` with a wrong candidate outside
Theorem REV's case (plus `B > L`); at the branch's `n = 200L(u+2)` this needs
the undisplayed `C_0 <= 2 x 10^10` (re-audit of R-O3). The
note gives an exact `L = 33` pair in `SING \ H^(16)` showing steps 2--4 alone
cannot close it. Full slice `(P-sound)` stays **OPEN**; O5 stays **OPEN**.

**Progress, not a closure (2026-12-15, triple packet; audited PASS with
repairs R-T1--R-T2 in [x10-triple-audit-506.md](x10-triple-audit-506.md)).**
[x10-triple-506.md](x10-triple-506.md) (see O4) proves that the orient
branch's `(P-sound)` residual — truths in `SING \ H^(16)` with a wrong
non-reversal candidate at the slice `B = L` — cannot be closed by adding any
bounded candidate-derived ordered-`k`-tuple pattern steps (fixed `k`,
fixed offset-set budget `M`, candidate-only deterministic lags,
`tolerance gamma/L`, `n = O(L(u+2))`, `O(nL)`): for each such rule an
exact centre-equal obstructing pair `(S, g*)` exists at some `L >= 400`
with `S in SING \ H^(16)`, on which the pair-plus-pattern steps accept
the wrong candidate with probability `>= 1 - 2^{-(u+1)}`. The remaining
slice `(P-sound)` pieces are therefore exactly: non-`SING` rejection and
reversal rejection under `Gamma(S) >= 1` (orient packet, audited with repairs),
`H^(16)` truths (imported `ANCHOR` Theorem A'), and the residual
`SING \ H^(16)` wrong-non-reversal item, for which any future proof must
not rest solely on bounded candidate-derived pattern rejection (the
branch itself is not proved unsound; off-home `ANCHOR` analysis remains
open). Full slice `(P-sound)`, `B > L`, and composition remain open, so
O5 stays **OPEN**.

**Progress, not a closure (2026-12-15, anchor-off packet; audited PASS with
repairs R-AO1--R-AO5 in
[x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md)).**
[x10-anchor-off-506.md](x10-anchor-off-506.md) (exact verifier
`verify_506_x10_anchor_off.py`, 96 checks; independent audit checker
`verify_506_x10_anchor_off_audit.py`, 282 checks) analyses what `ANCHOR`
outputs off its home class on `SING \ H^(16)` at `B = L`. Proved: chain
rigidity (on the multiplicity and anchor-count events a passing chain check
forces `Ahat` to be exactly the truth's 16 windows around its least
singleton letter - no `H^(16)` needed); every located read agrees with the
truth on the span of its hits (in particular at offset 0); hence accepted
outputs agree with the truth on 31 positions. With `R(S)` the exact
spurious-hit mass, `(P-sound)` with `C_0 <= 6 x 10^8` (displayed) is proved
for every truth with `R(S) <= 1/4`, a class containing `A^16 C` (`L = 17`),
`S*` (`L = 33`), `S40` (`L = 40`) and a displayed `L = 400` word. The audit
re-proved the rigidity and span lemmas, re-derived the `C_0` arithmetic,
found the vote lemma's FKG step unproved (an FKG-free bound recovers the
theorem at `L >= 400`) and the second-word threshold step on `S_U` unproved
(the `L = 600` witness is proved), and rejected the claim `N_A <= 6 x 10^8
N*`. The universal statement on `SING \ H^(16)`, in particular on the
uncovered set `{S in SING \ H^(16) : R(S) > 1/4}`, is **not** closed: `R` is
unbounded (`S_U` 241.5, `L = 600` witness 5.69, and `A^{L-1}C` grows
linearly). No wrong accepted output is known. O5 stays **OPEN** for the
universal clause.

**Progress, not a closure (2026-12-15, anchor-su packet; audited PASS with
repairs R-1--R-4 in [x10-anchor-su-audit-506.md](x10-anchor-su-audit-506.md)).**
[x10-anchor-su-506.md](x10-anchor-su-506.md) (see O4) addresses the three
open items of the anchor-off re-audit. (b) is closed: the `S_U`
second-word threshold step is proved by the position-count Bernstein bound
(`count(C G A^14) >= n/4` except with probability `2^{-(u+2)}` at
`n = 4L(u+2)`), so `S_U` now has the same exact chain clash as the
`L = 600` witness. (a) is not closed: the shift profile `r_d` sums to `R`
and dominates the located shift mass, but no bound on
`sum_{d in bad(r)} r_d` is proved for `R > 0.440443...`, and the set
`{S in SING \ H^(16) : R(S) > 1/4}` still has no universal `(P-sound)`
bound. (c) stays open: the conditional `19/20` inequality is exactly
computed for `A^{L-1}C` at `L = 17..20` (`max_r P[corrupt at r | C] =
2/89, 44/1775, 959/35348, 2963/100427`, all below `1/20`, no
counterexample) but neither proved nor refuted. Full slice `(P-sound)`
stays **OPEN**; O5 stays **OPEN**.

**Progress, not a closure (2026-12-15, cond19 packet; unaudited).**
[x10-cond19-506.md](x10-cond19-506.md) (exact verifier
`verify_506_x10_cond19.py`) states item (c) precisely as
`P[corrupt at r | C] <= 1/20` and proves it on two explicit families in
`SING \ H^(16)`: for `A^{L-1}C` at every `L >= 17` (finite gap-automaton
DP for `L <= 57`, radius-20 window factorisation for `L >= 58`; the
maxima rise from `2/89` at `L = 17` to an overshoot `0.04491...` near
`L = 30` and computed convergence towards `0.04386668252...`, all below
`1/20`), and for the one-defect-plus-one class with circular distance
`>= 49` between the two non-`A` sites (`L >= 98`, `O(L)` membership test;
sigma-offset window checks at windows 41 and 49). On those classes the
vote margin threshold improves from `R < 0.440443340281...` (FKG-free,
all of `SING`) to `R < R* = 0.475718165025...` (for each fixed
`R0 < R*`); the families themselves have `R` growing linearly in `L`, so
(c) alone gives no new slice `(P-sound)` there at `L >= 400`. Item (a)
(bad shift mass) is separate; (c) for general `SING \ H^(16)` beyond the
two families, `(P-complete)` on `U \ E_16`, `B > L` and composition
remain open. Full slice `(P-sound)` stays **OPEN**; O5 stays **OPEN**.

**AUDIT-STATUS (2026-12-15, cond19 audit).** Independent audit
[x10-cond19-review-506.md](x10-cond19-review-506.md) of
[x10-cond19-506.md](x10-cond19-506.md) (verifier written for the audit,
`verify_506_x10_cond19_audit.py`, 1084 exact checks): item (c) is stated
exactly as the anchor-off vote lemma's FKG step needs it (same event,
conditioning and quantifier); Lemma 2.1 is correct and checked for
**every** `D` at `L = 17..20`; the DP values `2/89, 44/1775, 959/35348,
2963/100427` are reproduced by two independent methods and the `L <= 120`
maximum is `0.047959480759...` at `L = 32` (the packet's "near `L = 30`"
is corrected; the decision `max < 1/20` is unaffected); the radius-20/24
factorisation is valid for all `L >= 58` at every boundary type, with two
verifier repairs (the near none case and the `d = 0` NONE corrupt weight,
both holding when computed) and the `W = 49` step shown necessary
(`W = 41` fails at sigma offsets `13..16`); the `S1` reduction to
`(1,1,58)` is correct and `S1 subset SING \ H^(16)` is primitive with
`R >= 45` at `L = 400`; `R*` is exact and gives no new slice
`(P-sound)` on the families at `L >= 400`. Item verdicts: PASS, PASS,
PASS with repairs, PASS, PASS. No leaf is upgraded: O5 stays **OPEN**.

**Progress, not a closure (2026-12-15, O5 vote packet).**
[x10-o5-vote-506.md](x10-o5-vote-506.md) (exact verifier
`verify_506_x10_o5_vote.py`, 53 checks) attacks the universal vote bound of
the plan on `SING \ H^(16)`. It proves the singleton-origin bound
`P[located at d] <= min(r_d, 1/60)` for `d != 0` (every hit at an origin
forces the read letter there to be `c*`), and it refutes the displayed
sufficient condition `sum_{d in bad(r)} r_d <= 1/20` exactly on explicit
truths of the class: at `r = 0` it is `R > 1/20` for every truth with
`R > 1/4`, and for `S = A^{399}C` at `r = 16` it is
`r_16 = 0.12354... > 1/20` (min-corrected form `>= 6.63` at `r = 0` and
`3.73` for `A^{398}CG` at the `G` counter); so that reduction is not a valid
verifier. It proves `(P-sound)` on the explicit class `{P <= 1/3}` (the
located gate abstains; no `L >= 400` witness with `R > 1/4` is exhibited)
and the multiplicity bound `B_r <= (L - mult(S[p+r]))/60` on the bad-vote
mass, which covers the nonzero counters of near-constant words but not the
anchor counter. The universal statement on `{R > 1/4}` stays open; the
remaining object is the located mass `B_r` at bad shifts, i.e. the joint law
of the hit interval and the shift. Not independently audited at packet
time; see the independent audit below.

**Independent audit (2026-12-15, O5 vote audit).**
[x10-o5-vote-review-506.md](x10-o5-vote-review-506.md) (independent exact
verifier `verify_506_x10_o5_vote_audit.py`, 83 checks, written from the
definitions and sharing no code with the packet's verifier) audits the
paragraph above. All finite values reproduce exactly: `A^{399}C` and
`A^{398}CG` are primitive `SING \ H^(16)` words at `L = 400` with
`R = 5833547812900836967421/122880000000000000000 = 47.4735...` and
`24792334186858730067289/6635520000000000000000 = 3.7363...`, so at `r = 0`
the displayed sum is `R > 1/20` for every target truth; `r_16 =
15181127029874798299/122880000000000000000 > 1/20`, and the min-corrected
sums are `6.6361...` at `r = 0` and `3.7363...` at the `G` counter. The
singleton-origin lemma and the multiplicity bound
`B_r <= (L - mult(S[p+r]))/60` are re-proved (the Hamming-distance version
is invalid: `A^{398}CG`, `r = 1`, has `|bad| = 399` but Hamming distance
`3`). The conditional gate theorem is repaired in R-O5V-1: the
`E1 cap E2` failure costs `2^{-(u+1)} + 2^{-(u+3)}`, so the abstention bound
is `1 - 3 x 2^{-(u+2)} >= 1 - 2^-u` at `L >= 400`, `S in SING`; R-O5V-2
corrects the packet's ledger check count `51` to `53`. The hypothesis
`P <= 1/3` is not proved for any class member (the class is confined to
`R >= p_loc - 1/3 = 0.436888...` by the audited `P_0 >= p_loc - R`, and the
Monte Carlo located fraction `0.0025` of `A^{399}C` is evidence only), so
the conditional theorem does not advance O5. The plan §3.1 `equivalently`
gets a dated correction (it is a sufficient route, not an equivalence). The
universal vote bound on `{S in SING \ H^(16) : R(S) > 1/4}` stays **OPEN**;
nothing is upgraded.

**Progress, not a closure (2026-12-15, O5 mass packet; audited below).**
[x10-o5-mass-506.md](x10-o5-mass-506.md) (exact verifier
`verify_506_x10_o5_mass.py`, 45 checks) decides the nonvacuity question
left open by the gate theorem above and bounds the located bad mass on
two named families at slice `B = L`, `L >= 400`. For `A^{L-1}C` and for
the one-defect-plus-one class `S1` it proves `S in SING \ H^(16)` with
`R` growing linearly (exact values `47.4735...` and `45.6528...` at
`L = 400`) and one-read located probability `P <= 0.1439... <= 1/3`, by
counting active windows in disjoint 24-blocks (exact block probability
`0.224413184980029...`); hence `{P <= 1/3} cap {R > 1/4}` is nonempty
at every `L >= 400` and the imported gate gives slice `(P-sound)` on
those families. It also proves the `1/57`-per-mismatch span bound for
`P[located at d with interval J]`, shows its sum is `0.828... > 1/20`
on `A^{399}C` at `d = 16` (insufficient alone), and proves
`B_r <= 1/20` for every counter on the two families (multiplicity bound
off the singleton counters; `P - P_0 <= 0.0331...` at them). The family
`A^{L-2}CG` is not decided. The universal vote bound beyond these
families stays **OPEN**; O5 stays **OPEN**.

**Independent audit (2026-12-15, O5 mass audit).**
[x10-o5-mass-review-506.md](x10-o5-mass-review-506.md) (independent exact
verifier `verify_506_x10_o5_mass_audit.py`, 93 checks, written from the
definitions and sharing no code with the packet's verifier) audits the
paragraph above. All exact values reproduce: the block probability
`p_24 = 5647542716486874330340328240693/25165824000000000000000000000000`
(by a different automaton, and bracketed by truncated enumeration), the
binomial bounds `0.118035692508666...` and `0.143942876035562...`, the
singleton bounds `0.027122044288440...` and `0.033074953650611...`,
`p_loc`, `R(A^{399}C) = 47.4735...`, `R(S1) = 45.6528...`, and the `1/57`
insufficiency sum `0.828118666230...`. The block argument is sound: the
24-blocks are pairwise disjoint in the origin-aligned word `Z`, whose law is
the product measure (given the start `x` it is the same product law for
every `x`), so the block indicators are independent; a success gives a
distinct ring-active `Q`; hence `S <= X` and `{X = 1} <= {S <= 1}`; and
`{0 active}` depends only on `[-15,15]`, so it factorises exactly with
`{S <= 1}` (confirmed exhaustively in a scaled-down `k = 2`, `L = 12` toy).
The `A^{L-2}CG` family stays undecided. Repairs R-O5M-1 (its `R > 1/4` is a
good-shift count, not an import) and R-O5M-2 (upper bounds displayed rounded
up) are applied. No leaf is upgraded and the universal vote bound stays
open.

**Progress, not a closure (2026-12-15, O5 anchor packet; audited below).**
[x10-o5-anchor-506.md](x10-o5-anchor-506.md) decides the
`A^{L-2}CG` family at slice `B = L`, `L >= 400`: it lies in
`SING \ H^(16)` with `R > 1/4`, its hit origins are characterised
exactly, and a tail-pattern automaton over an arc of `L-32` truth-`A`
positions gives `P <= 0.20381 <= 1/3` and `B_r <= 1/20` at every
counter (at the singleton counters `B_r = P - P_0 <= 0.04684`), so the
imported gate gives slice `(P-sound)` there. It also proves slice
`(P-sound)` via the same gate on the explicit tail-run class
`TAIL(292)` (an `A^15` before `c*` and a `292`-arc of `A`), nonempty
at every `L >= 400` via the subfamily with a `350`-run of `A` followed
by `C G^{L-351}`; no `B_r` bound is claimed on that class. The
universal vote bound beyond these named classes stays **OPEN**; O5
stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5M-1--R-O5M-2 (applied on this review branch); every packet item passes after the repairs, and the universal O5 statement stays **OPEN**.>>

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5V-1--R-O5V-3 (applied on this review branch); every packet item passes after the repairs, and the universal O5 statement stays **OPEN**.>>

**Independent audit (2026-12-15, O5 anchor audit).**
[x10-o5-anchor-review-506.md](x10-o5-anchor-review-506.md) (independent exact
verifier `verify_506_x10_o5_anchor_audit.py`, 102 checks, written from the
definitions and sharing no code with the packet's verifier) audits the
anchor paragraph above: all five items PASS and no repair is needed. Every
value reproduces exactly: the tail DP gives `F(291) = 0.333821... > 1/3 >=
F(292) = 0.331769...`, `F(368) = 0.203807... < 0.20381`;
`p_loc = (19/20)^16 (7/4) = 2019089894973348173767/2621440000000000000000`
by two independent routes, `F(368)(1-p_loc) = 0.046830... < 0.04684`,
`368 lambda = 2.841519... > 2.84` and `320 lambda = 2.470886... > 2.47`;
`R(A^{398}CG) = 24792334186858730067289/6635520000000000000000` at
`L = 400`, and the `368` resp. `320` good centres are exact. The hit-origin
characterisation is re-enumerated exhaustively at small `(L,k)` and on
`L = 400` instances, and the singleton-counter independence is re-checked in
`Z`-coordinates on a scaled exhaustive toy. `TAIL(292)` implies
`P <= F(292) <= 1/3`, so the gate gives `(P-sound)` there by abstention,
covering every counter. The universal vote bound stays **OPEN**; nothing is
upgraded.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS**; every packet item passes, and the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-15, O5 generalisation packet; unaudited).**
[x10-o5-gen-506.md](x10-o5-gen-506.md) (exact verifier
`verify_506_x10_o5_gen.py`) partitions the remaining O5 class
`{S in SING \ H^(16) : R(S) > 1/4}` at slice `B = L`, `L >= 400`, into
proved pieces and an exact residual. Proved there: slice `(P-sound)` for
`R <= 3/8` (extending the imported `1/4` budget by the FKG-free margin at
`L >= 400`); the two-sided pattern class ARC (any run letter, adjacent
runs `alpha, beta` giving offset set `J(alpha,beta)`, a run of length at
least `M(alpha,beta)` with `M(15,15) = 169` clean and `M(15,0) = 292`
subsuming `TAIL(292)`); and the split-arc classes SPLITF/SPLITCLEAN
(two disjoint adjacent runs, symmetric sufficient lengths `196` and
`111`, e.g. `A^199 C G^(L-200)`). The residual `RES` (Definition 6.1
there) is exactly the complement of those pieces in the class; it is
nonempty at every `L = 16k >= 400` (the periodic-defect family
`(A^15 C)^k` with one `A` replaced by `G`, no clean anchor window,
`R >= 16(k-1) lambda`), and seeded Monte Carlo (evidence only) puts its
located probability near `0.60 > 1/3`, so the gate route plausibly fails
there and the majority route remains. No wrong accepted output is known
and the universal vote bound on `RES` stays **OPEN**; O5 stays **OPEN**.
Not independently audited at packet time.

**Independent audit (2026-12-15, O5 generalisation audit).**
[x10-o5-gen-review-506.md](x10-o5-gen-review-506.md) (independent exact
verifier `verify_506_x10_o5_gen_audit.py`, 468 checks, written from the
definitions and sharing no code with the packet's verifier) audits the
paragraph above. All 136 entries of the `M(alpha,beta)` table reproduce
exactly, with minimality at every entry, reversal symmetry and monotonicity;
the displayed `alpha = 15` row, `M(15,15) = 169`, `M(10,15) = 197`,
`M(15,0) = 292` and the singleton worst case `303` at `j = 7, 8` are
confirmed, as are `F(291) > 1/3 >= F(292)`, `Fclean(168) > 1/3 >=
Fclean(169)`, the split thresholds `196` and `111` and the split products of
the examples. The `R <= 3/8` margin and union arithmetic is exact
(`p_loc > 77/100`, margin `> 13/200`, `ln 2 < 7/10` by the atanh series, base
case and both steps). The periodic-defect family at `L = 400` has
`r_{16t} = 16 lambda` exactly for every `t = 1..24`, `R >= 384 lambda > 3/8`,
no clean anchor window, and satisfies Definition 6.1; the explicit word
`A^80 C G^80 T^239` is verified in `RES`. The Monte Carlo block is labelled
evidence only and no proof line uses it. Repair R-O5G-1 records that `RES`
(conditions 2-3 use the adjacent-run forms) can contain truths already
covered by the more general Lemmas 3.1-3.2. Nothing is upgraded: the
universal vote bound on `RES` stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O5G-1, applied on this review branch); every packet item passes after the repair, and the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-15, O5 residual packet; unaudited).**
[x10-o5-res-506.md](x10-o5-res-506.md) (exact verifier
`verify_506_x10_o5_res.py`) attacks the residual `RES` of the generalisation
packet on the majority / `B_r` route. Proved: the hit characterisation for
the periodic-defect family (every anchor window is `A` except one `G` at
offset `j` and one `C` at offset `(j+8) mod 16`, so a hit is a cyclic
16-window `G`/`C`/`A`-pattern); the majority certificate `Phi = p_loc -
S_sum - 1/10 > 0` (with `S_sum = sum_{sigma != 0} P[hit at sigma]` and the
Hoeffding union condition) implies slice `(P-sound)` with `C_0 <= 6 x 10^8`,
because `P_0 >= p_loc - Sigma0` and `P - P_0 <= S1` with
`Sigma0 + S1 = S_sum`, so `P - 2 B_r >= p_loc - S_sum` at every counter; and
for the periodic-defect family `S(k) = S(25) + (k-25) T` exactly, giving
`(P-sound)` at every `25 <= k <= 45` (`L = 400..720`). Repair R-O5G-1 is
applied: the residual is tightened to `RES'` (the split conditions quantify
over all disjoint intervals), `RES' subseteq RES`, the family lies in
`RES'`, and the `L = 800` witness of the repair leaves it. The exact located
probability and bad mass of the family are only bounded, the family is not
closed for `k >= 46`, and the universal vote bound on `RES'` stays
**OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5R-1--R-O5R-4 (applied on this review branch); the hit characterisation, the majority certificate and `RES'` pass as proved, the family range `25 <= k <= 45` is correct, and the universal O5 statement stays **OPEN**. Independent audit [x10-o5-res-review-506.md](x10-o5-res-review-506.md), verifier `verify_506_x10_o5_res_audit.py` (912 exact checks): the `k = 46` claim is false with exact logarithms (the exact union condition holds at `46` and fails at `47`; only the conservative `ln L <= 11 ln 2` check fails at `46`), and the `f_e` denominator, the near-value range and the `RES''` boundary were corrected.>>

**Progress, not a closure (2026-12-15, O5 next packet; unaudited).**
[x10-o5-next-506.md](x10-o5-next-506.md) (exact verifier
`verify_506_x10_o5_next.py`) pushes the certified range of the
periodic-defect family past `k = 46`. Theorem 2.2, with rigorous rational
log bounds: the Hoeffding union condition
`2 L (u+2) Phi^2 >= ln L + (u+3) ln 2` holds for every `25 <= k <= 46` and
every `u >= 3`, and at `k = 47` exactly for `u >= 21` (it fails at `u = 20`);
so slice `(P-sound)` holds on `S_k` there with `C_0 <= 6 x 10^8`. At
`k = 48` the condition fails for **every** `u`, because `2 L Phi^2 < ln 2`
(while `Phi(48) > 0`), and `Phi(49) < 0`. A `B_r` bound from the joint law of
the hit interval and the shift is proved in general (`P_d <= f(d) - J(0,d)`;
`P_d <= f(d)(1-p_loc) prod (1-f(u))` over a disjoint chain of origins) but
certifies only `25 <= k <= 42` on the family, because the located-mass lower
bound `p_loc - Sigma0` is the bottleneck. A located-mass obstruction proves
`P = P[N=1] < 1/10` for every `k >= 414`, so the majority route cannot
extend there. The exact cyclic trace that would decide `P` and `B_r` is
reduced to `P_d = trace(M_d^L)/L` over the 208 Aho-Corasick nodes times the
offset classes, and is not evaluated. The universal vote bound on `RES'`
stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5N-1--R-O5N-4 (applied on this review branch); Theorem 2.2, the located-mass obstruction, the trace scheme and the scope pass, the joint-law `B_r` bound is proved but its certified range is repaired from `25..42` to `25..40` (the packet's paired run automaton loses runs across its scan boundary, so `J(0,s)`, `Sigma0`, `P_lower`, `B_max` and the `Psi` values were wrong, and the union condition must be imposed at `Psi`), and the universal O5 statement stays **OPEN**. Independent audit [x10-o5-next-506-review.md](x10-o5-next-506-review.md), verifier `verify_506_x10_o5_next_audit.py` (375 exact checks).>>

The exact cyclic trace is now evaluated for `P_0` on the family
[x10-o5-trace-506.md](x10-o5-trace-506.md) (exact verifier
`verify_506_x10_o5_trace.py`): the packet verifier's joint block is repaired
(cyclic signed-offset near joints, exact reflection symmetry
`J(0,s) = J(0,L-s)`, union condition at `Psi`; corrected constants and range
`25..40` confirmed, 253 checks). The margin identity
`P - 2 B_r = P_0 - B_r + Good_r >= P_0 - B_r` (worst counter `r = 0` on the
family, since `G` is unique) gives the uniform margin
`Psi_lb(k) = P_0(k) - Bmax_ub(k) - 1/10` with `Bmax_ub` the packet joint-law
bound. `P_0(k)` is computed exactly (CRT cyclic Aho-Corasick trace, a priori
bound `208 * 60^L`, 337 primes at `k = 80`) for every `25 <= k <= 80`:
`P_0(25) = 0.548783257...`, `P_0(72) = 0.283044523...`. Hence slice
`(P-sound)` on `S_k` with `C_0 <= 6 x 10^8` for every `25 <= k <= 72` and
every `u >= 3`, at `k = 73` exactly for `u >= 4`, `k = 74` exactly for
`u >= 7`, and `k = 75` exactly for `u >= 25` (exact thresholds with rigorous
log brackets). This bound stops at `k = 76`: `Psi_lb` is still positive
(`Psi_lb(76) = 0.016462528...`) but `2 L Psi_lb^2 < ln 2`, so the union
condition fails for every `u` at `76 <= k <= 79`; `Psi_lb(80) < 0`; for
`k > 80` the bound is unevaluated and the `k >= 414` located-mass obstruction
is unchanged. A general `RES'` margin lemma (`Psi_r >= P0_lb - B_r^ub - 1/10`)
is proved, but a uniform clustered-hit improvement of `P0_lb` on `RES'` was
attempted and failed (no claim); the exact trace is family-specific. The
universal vote bound on `RES'` stays **OPEN**; O5 stays **OPEN**. This packet
is audited below.

**Independent audit (2026-12-16, O5 trace audit).**
[x10-o5-trace-506-review.md](x10-o5-trace-506-review.md) (independent exact
verifier `verify_506_x10_o5_trace_audit.py`, written from the definitions
with no shared code: an Aho-Corasick-state DP for the hit and joint law, an
int64 CRT over a different prime prefix, exhaustive toy enumeration and
independent log brackets) audits the paragraph above: all six items PASS,
with two repairs R-TRA-1 (the block-repetition justification
"`Z[t+16] = Z[t]` for `t >= 1`" is false at `t = L-16` and is narrowed; the
conclusion is unchanged) and R-TRA-2 (the `Psi_lb(25)` table cell was
`+0.380451962`, the exact value is `+0.380451961`). Every displayed constant,
the range `25..40`, the exact `P_0` table, the range `25..72` with the
`73/74/75` thresholds and the stop at `k = 76` reproduce exactly, and
`P_0(25) = 0.548783257...` is confirmed. The universal O5 statement stays
**OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-TRA-1--R-TRA-2 (applied on this review branch); the joint-block repair, the margin identity, the exact `P_0` trace and the certified range pass, and the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-16, O5 far packet; unaudited).**
[x10-o5-far-506.md](x10-o5-far-506.md) (exact verifier
`verify_506_x10_o5_far.py`) identifies the exact blocker of the trace
packet's stop at `k = 76` and pushes the certified range of the
periodic-defect family `S_k` to `k = 132`. At `k = 76` the old uniform
bound `Bmax_ub = 0.151073791...` at the exempt counter `r = 0`
(`|r| < 16`, rigidity) decomposes into near `0.006273414...`, far
class-0 `0.139827049...` (92.6%), far class-8 `0.003735487...` and the
remaining far classes: the far class-0 `P_d` bound terms at the `r = 0`
grouping are the blocker, not the exact `P_0` trace. Grouping `B_r` by
counter letter type (Lemma 3.1 there: `C`-counters exclude class 0;
`A`-counters take one residue class plus the defect origin) gives
`Bworst16(76) = 0.007145644...`; with `P_0(k)` exact to `k = 146`
(CRT, 614 primes) the margin `Psi*(k) = P_0(k) - Bworst16(k) - 1/10`
certifies slice `(P-sound)` on `S_k` with `C_0 <= 6 x 10^8` for every
`25 <= k <= 126` and every `u >= 3`, at `k = 127..132` exactly for
`u >= 5/6/9/14/27/92`, and stops at `133` (`A = 2L Psi*^2 < ln 2` at
`133..140` while `Psi* > 0`; `Psi* < 0` at `141..146` evaluated). The
majority route provably cannot reach `K0 = 414` at any `u` (imported
located-mass obstruction `P < 1/10` for `k >= 414`, value rechecked
exactly); for `133 <= k <= 413` the true margin is unknown and the gate
route is unproved on the family. The universal vote bound on `RES'`
stays **OPEN**; O5 stays **OPEN**.

**Independent audit (2026-12-16, O5 far audit).**
[x10-o5-far-506-review.md](x10-o5-far-506-review.md) (independent exact
verifier `verify_506_x10_o5_far_audit.py`, written from the definitions
with no shared code: my own run DP for the near/joint law, my own
611-prime prefix from `6500000`, direct full-product checks of the period
decomposition, and every displayed decimal and every exact minimal `u`
recomputed) audits the paragraph above: all six items PASS, with four
repairs R-O5F-1 (the far class-0 count/mean and the remaining far class
sum displays), R-O5F-2 (the exact `u` thresholds are `0` through
`k = 120` and `1, 1, 1, 2, 3, 3` at `121..126`, not `0` through `126`),
R-O5F-3 (the gate is unproved on `133..413`, not on the whole family:
`P < 1/10` at `k >= 414` proves its hypothesis) and R-O5F-4 (the
`k >= 414` step is Cor. 4.2). Every displayed constant, the range
`25..126` at every `u >= 3`, the thresholds `5/6/9/14/27/92` at
`127..132`, the stop at `133` and `Psi* < 0` at `141..146` reproduce
exactly; `P_0(76) = 0.267536319910` and `Bworst16(76) = 0.007145643596`
are confirmed. The universal O5 statement stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5F-1--R-O5F-4 (applied on this review branch); the blocker decomposition, the counter-type grouping, the extended certified range with the exact `P_0` trace, the `K0 = 414` obstruction and the scope pass after the repairs, and the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-16, O5 gate packet; unaudited).**
[x10-o5-gate-506.md](x10-o5-gate-506.md) (exact verifier
`verify_506_x10_o5_gate.py`) replaces the majority step on the
periodic-defect family `S_k` (`L = 16k`) for `k >= 133` by the gate
route. It proves a decomposition of the total located mass
`P(k)` into one augmented regular-origin sum (all 16 residue
classes), one summed near-origin block (32 origins), and the no-hit
trace, and evaluates `P(k)` exactly by CRT traces for
`133 <= k <= 206` (865 primes, bound `60^L`): `P(133) = 0.186871...`
falling to `P(206) = 0.080085...`, in particular `P(k) <= 1/3` at
every such `k`. For `k >= 206` the imported located-mass bound gives
`P(k) <= Pup(m(k))` with exact `Pup(102) = 0.329800... <= 1/3` and a
checked monotonicity step, so `P(k) <= 1/3` for all larger `k` (exact
Pup crossing at `k = 206`). The imported gate theorem therefore
gives slice `(P-sound)` on `S_k` for every `k >= 133` at every
`u >= 3` with `C_0 <= 6 x 10^8`, by located-gate abstention inside
`ANCHOR` (`O(nL)`, length-blind, same `n = 4L(u+2)`); combined with
the far packet the family record is `25..126` at every `u >= 3`,
`127..132` at the exact thresholds, and `133..infinity` by the gate
(in particular every `k >= 25` at `u >= 92`). Exact `P(k)` also
measures the true majority margin on `133..206`: the upper bound
`P(k) - 1/10` crosses zero at `k = 188` (exact),
so the majority itself, not only its certificates, fails there by
located-mass decay (float class traces: class 0 carries about 98% of
`P`, the true worst bad mass is about `0.002`, the union requirement
is crossed between `k = 160` and `175` in float evidence; the exact
lower bound with `Bworst16` certifies the union at `u = 3`
contiguously to `159`), while the
gate fails at `k = 25` where `P >= P_0(25) > 1/3` exactly. The
universal vote/gate bound on `RES'` stays **OPEN**; O5 stays **OPEN**.

**Independent audit (2026-12-16, O5 gate audit).**
[x10-o5-gate-506-review.md](x10-o5-gate-506-review.md) (independent exact
verifier `verify_506_x10_o5_gate_audit.py`, written from the definitions
with no shared code: its own Aho-Corasick construction, its own
near/joint run DP, and its own prime list, 875 primes below
`5 x 10^6`) audits the paragraph above: all seven items PASS, with one
repair R-GATE-1 (the "every other class `<= 0.000041`" float display at
`k = 133`; the independent class sums give `0.00004145` at class 4,
narrowed to `0.000042`; no decision changes). The decomposition is
re-validated as an identity at `k = 3` for all 48 origins against direct
per-step traces; `P(k)` is reproduced exactly for every `133 <= k <= 206`
from the different prime set (all residues checked, `3 N_k <= 60^L`
exact at every `k`); `Pup(102) = 0.3298... <= 1/3` and the monotonicity
step hold exactly for every `m >= 102` (so every `k >= 206`, including
beyond `413`), with `Pup(101) > 1/3` so the crossing at `206` is exact;
the (I-GATE) hypotheses are exactly met and the `C_0` corner is exact;
the seam `126..133` has no gap and the `k = 132` threshold is
independently re-derived as `92`; the `P - 1/10` crossing is exactly at
`188`, the `u = 3` union bound exactly to `159`, and
`P_0(25) = 0.548783258 > 1/3` exactly. The packet verifier reruns to
`547 checks, 0 failed`. The universal O5 statement stays **OPEN**.

**Progress, not a closure (2026-12-16, O5 res2 packet; unaudited).**
[x10-o5-res2-506.md](x10-o5-res2-506.md) (exact verifier
`verify_506_x10_o5_res2.py`) classifies general `RES'` at slice `B = L`,
`L >= 400`, by the two routes' statistics. Proved: a dominance lemma
(`S_sum`-dominance inherits the family majority certificate with the same
`(n, u, C_0)`) and the class `RED` (`Phi > 0` plus the union condition at
an explicit `u`), with exact members `R4030` (dominance door,
`S_sum = 0.309881`; also `R`-budget covered), `R4050`/`R6030`
(`Phi = +0.205772`) and `R6050`/`R8030` (`Phi = +0.051204`, union at
`u = 3` checked exactly); on `R6050`/`R8030` the gate provably fails
(`P >= 0.334418/0.334421 > 1/3` exact). Proved: a far/near coupling lemma
(`P0l > 1/3` forces `S_far < 0.5673`). Four exact `RES'` witnesses where
both routes fail as certificates: `X8050`/`X10030` (`Phi = -0.103364`),
`X6080` (`Phi = -0.180649`), `XGEN` (`Phi = -0.335217`), each with
`P0l <= 1/3` and best proved `P`-upper above `1/3` (all exact); they are
isolated as the exactly-defined nonempty `RES'' = RES' \ RED \
{P <= 1/3}`. True margins on `RES''` stay open; no wrong accepted output
is exhibited. The universal vote bound on `RES'` stays **OPEN**; O5 stays
**OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-A1--R-A6 (applied on this audit branch); every packet item passes after the repairs and the universal O5 statement stays **OPEN**.>> Independent audit
[x10-o5-res2-506-review.md](x10-o5-res2-506-review.md), verifier
`verify_506_x10_o5_res2_audit.py` (396 exact checks, no shared code): every
exact value reproduces independently (`p_loc`, `S(25)`, the nine candidates'
`R`/`S_sum`/`Phi`/`Sig0`/`P0l`/`Pupper`, the `F` thresholds and the union
conditions); the two pre-commit bugs are absent from the committed code
(the joint-DP scan is 15 positions wider than needed on one side but exactly
probability-neutral, and the `F_J` end decision is correct and
mutation-sensitive); the imports are at their audited scopes. Repairs:
R-A1 (displays `1.042226 -> 1.042227` and `169.4... -> 169.368...`),
R-A2 (`RES''` nonemptiness is not proved: it needs `P > 1/3` on a witness),
R-A3 (the dichotomy is not established, not refuted), R-A4 (`S_far <
0.5673`, `S_near > 0.1030`), R-A5 (the exact `S_sum` equality is an
observation, not an `A/G`-run swap), R-A6 (the dominance door needs
`R - S_sum > 0.0386`). The packet verifier's 217 checks are non-vacuous for
the read model, `F_J` and the union arithmetic but do not pin the exact
displayed values. No leaf is upgraded: O5 stays **OPEN**.

**Progress, not a closure (2026-12-17, O5 witness packet; unaudited).**
[x10-o5-wit-506.md](x10-o5-wit-506.md) (exact verifier
`verify_506_x10_o5_wit.py`) decides the four `RES'` obstruction witnesses of
the res2 packet by the exact located mass, evaluated by CRT traces of
`P_d = (T_d - W)/60^L` (105 primes below `6 x 10^6`, a priori bound
`60^L`, every residue checked): `P = 0.440339/0.439076/0.410281/0.355799 >
1/3` exactly on `X8050/X10030/X6080/XGEN`, so the gate hypothesis fails on
all four and `RES''` is **nonempty** (repair R-A2 resolved; Theorem 4.1).
The exact bad masses give the true majority margins (minimum
`+0.219197/+0.185195/+0.199429/+0.162959` at pinned counters; `P_0` also
exact and pinned), positive at every counter with the `u = 3` union
condition, so slice `(P-sound)` is proved on all four by (I-VOTE) in the
exact-margin class `RED_exact` (Definition 4.3): the witnesses refute the
gate/majority *certificate* dichotomy (Cor. 4.4) but not its true-margin
form (Remark 4.5), which stays **OPEN** in general; the smallest remaining
class is `RES''' = RES'' \ RED_exact` (Definition 4.6), with no known member.
The universal vote bound on `RES'` stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-W1--R-W2 (applied on this audit branch); every packet item passes after the repairs and the universal O5 statement stays **OPEN**.>> Independent audit
[x10-o5-wit-506-review.md](x10-o5-wit-506-review.md), verifier
`verify_506_x10_o5_wit_audit.py` (3380 exact checks, no shared code, a CRT
prime set disjoint from the packet's): the four exact `P` and `P_0`, the
minima and maxima of the true majority margins at their counters, `Phi <= 0`
and `R > 3/8` all reproduce; `RES''` is nonempty and R-A2 is resolved; the
`u = 3` union condition and the `C_0` conversion hold. Repairs: R-W1 (the
`Bworst16` comparison in Remark 4.5 is false and is narrowed to the
multiplicity bound) and R-W2 (the partial-sum bound `152*p^2` and the
`152^2`-term reduction display). The universal O5 statement stays **OPEN**.

**Progress, not a closure (2026-12-17, O5 res3 packet; unaudited).**
[x10-o5-res3-506.md](x10-o5-res3-506.md) (exact verifier
`verify_506_x10_o5_res3.py`) replaces the refuted certificate dichotomy by
a true-margin statement on `RES''`. Proved: the exact margin decomposition
`M_r = P - 2 B_r - 1/10 = 2 G_r - P - 1/10 = 2 P_0 - P - 1/10 + 2 G'_r`, where
`G_r = sum_{q in Pos(S[p+r])} P_{p+r-q}` is the located mass over the shifts
at which the candidate at counter `r` agrees with the truth, and the
aggregate identity `sum_r G_r = sum_d agree(d) P_d`. Hence the class
`RED_pos = {2 P_0 > P + 1/10}` lies in `RED_exact` (every true margin is
`>= 2 P_0 - P - 1/10 > 0`, and the (I-VOTE) union condition holds at an
explicit `u` whenever `2L (2P_0-P-1/10)^2 > ln 2`), so
`RES''' = RES'' \ RED_exact` satisfies `RES''' subseteq {S in RES' :
P > 1/3, 2 P_0 <= P + 1/10}` (up to the `2L Psi^2 <= ln 2` boundary) and a
fortiori `P_0 <= 0.55`. The four witnesses are in `RED_pos \ RED` with
`2 P_0 - P - 1/10 = +0.145793/+0.145643/+0.117662/+0.070119` exact. A new
exact anchor `Y7095 = A^70 C G^95 T^234 in RES'' cap RED_pos`
(`P = 0.343283019986378`, `P_0 = 0.251557333301542`, min margin
`+0.136998`) is computed by 105-prime CRT. No `RES'''` member exists on the
scanned ranges (grid `A^a C G^g T^t`, the periodic-defect family and random
run-structured words; float, evidence only): every `P > 1/3` word has margin
`>= 0.0690`, and the margin crosses zero only at `P ~ 0.27`. The true-margin
dichotomy (`RES''' = empty`) is neither proved nor refuted; the universal
O5 statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-R3-1--R-R3-4 (applied on this audit branch); the margin decomposition, the aggregate identity, the `RED_pos` certificate with its side condition, the `RES'''` reduction and the exact anchor pass, and the universal O5 statement stays **OPEN**.>> Independent audit
[x10-o5-res3-506-review.md](x10-o5-res3-506-review.md), verifier
`verify_506_x10_o5_res3_audit.py` (no shared code, a CRT prime set disjoint
from the packet's 105 primes below 6,000,000): Lemma 2.1 and Lemma 2.2 are
re-proved and re-enumerated on toys; the `RED_pos` margin bound and the
`u(0)` formula are checked; `RES''' subseteq {P > 1/3, 2P_0 <= P+1/10} union
{P > 1/3, 0 < Psi <= sqrt(ln 2/(2L))}` is re-derived; the four witnesses'
`2P_0 - P - 1/10` and the anchor `Y7095` (`N`, `P`, `P_0`, min/max margins,
`S_sum`, `Phi`) reproduce exactly with my own CRT and my own 31-window DP;
three float scan rows reproduce to 6 decimals. Repairs: R-R3-1 (the
`RED_pos cap RES' subseteq RED_exact` sentence needs `2L Psi_0^2 > ln 2`),
R-R3-2 ((DICH)'s equivalence with `RES''' = empty` needs the sign `Psi > 0`),
R-R3-3 (`P_0 <= 0.55` only on the `2P_0 <= P+1/10` set), R-R3-4 (the packet
verifier's `R` profile used `171^k` instead of `57^k`; fixed, no decision
changes). The universal O5 statement stays **OPEN**.

**Progress, not a closure (2026-12-17, O5 res4 packet; unaudited).**
[x10-o5-res4-506.md](x10-o5-res4-506.md) (exact verifier
`verify_506_x10_o5_res4.py`) attacks `RES'''` after the res3 reduction
(repaired forms R-R3-1--R-R3-3). Proved: the margin decomposition in the
origin convention; the exact swap symmetry `P_d(a,g) = P_{-d}(g,a)` of the
four-run family `A^a C G^g T^t` (so `P`, `P_0` and `P_0/P` are exactly
invariant under `(a,g) -> (g,a)`, and `P_0/P` is exactly symmetric about
`a = 82.5` on the line `a + g = 165`), the matching exact `S_sum` swap
invariance, and the `G'_r` bound `Psi >= Psi_0 + 2 min(A_m, B_m)` on words
whose non-`c*` letters have multiplicity at least `m`, which certifies
`RED_exact` on a `P_0`-poor instance. The flatness along the line is shown to
be non-exact by exact values. An exact search of `RES'''` over six explicit
words (2400 origin masses by 104-prime CRT, prime set disjoint from all
earlier O5 verifiers) finds no member: three words lie in
`RES'' cap RED_exact`, three are below the gate. No `P_0`-poor word with
`P > 1/3` is known, so the `P_0`-poor part of `RES''` has no member and
`RES'''` emptiness stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R4-1--R-O5R4-4 (applied on this audit branch); no leaf is upgraded and the universal O5 statement stays OPEN**>> Independent audit
[x10-o5-res4-506-review.md](x10-o5-res4-506-review.md), verifier
`verify_506_x10_o5_res4_audit.py` (8502 exact checks, no shared code, a CRT
prime set disjoint from the packet's): the margin decomposition is
re-derived and checked exactly on toys; the swap symmetry holds exactly on all
400 masses for the pairs `(80,50)/(50,80)`, `(15,150)/(150,15)`,
`(50,115)/(115,50)` with `P`, `P_0` and `P_0/P` equal, and the margin multiset
is pointwise reflected; `P(15,150) != P(50,115)` exactly; `W_Q` is certified in
`RED_exact` by the `G'` bound and `W_P` fails only the union condition; the
2400 exact origin masses and the classifications reproduce. The packet
verifier's default and `--full` runs both pass (2547 and 3002 checks) and nine
mutations of it are caught. Repairs: R-O5R4-1 (`W_C` has exact `P > 1/3`, so it
is in `RES'' cap RED_exact`: four words, not three, and only `W_P`, `W_Q` are
below the gate), R-O5R4-2 (Lemma 4.1 needs a run-length hypothesis; its
multiplicity form is refuted by an exact `L = 33` counterexample),
R-O5R4-3 (the pinned-value checks are skipped because the optional pins file
is absent, and two checks are vacuous), R-O5R4-4 (the margin-multiset
consequence needs the bad-set reflection). No leaf is upgraded: O5 stays
**OPEN**.

**Progress, not a closure (2026-12-17, O5 res5 packet; unaudited).**
[x10-o5-res5-506.md](x10-o5-res5-506.md) (exact verifier
`verify_506_x10_o5_res5.py`) takes up `RES'''` after the res4 audit repairs.
Proved: the joint-law inequality
`2P_0 - P - 1/10 = Phi + E[(N - 2 1_{O_0})1_{N>=2}] >= Phi`, hence
`RED subseteq RED_pos`, `RED subseteq RED_exact` and the sharpened covering
`RES''' subseteq {P > 1/3, Phi <= 0} u {P > 1/3, 0 < Psi <= sqrt(ln 2/(2L))}`
(so the `P_0`-poor part of `RES''` has `Phi <= 0` and
`S_sum >= 0.670221...`); the sum-form `G'_r` bound `G'_r >= A_j + B_{len-1-j}`
(the two shift sets are disjoint, roughly doubling the repaired res4 run
bound in mid-run), giving `Psi >= Psi_0 + 2T(S)` with
`T(S) = min_{|r|>=16}(A_{j(r)} + B_{len(r)-1-j(r)})`. The exact search of
`RES'''` over the eight-word boundary family `A^a C G^150 T^(249-a)`,
`a = 2..16` even (all `L = 400`, all 400 origin masses by 104-prime CRT with a
prime set disjoint from every earlier O5 verifier) finds no member: all eight
are in `RES'' cap RED_exact` (exact `Psi` between `+0.048235` and
`+0.050052`). No `P_0`-poor member of `RES''` is found; float screens
(evidence only) over several hundred words find no `P > 1/3` word with
`2P_0 <= P + 1/10`, the smallest margin at `P > 1/3` being `+0.0482`.
`RES''' = empty` stays neither proved nor refuted; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5R5-1 (applied on this audit branch); every packet item passes after the repair, the exact eight-word search is independently reproduced on `W_02` and `W_16` (all 400 origin masses each, disjoint prime set), and the universal O5 statement stays **OPEN**.>> Independent audit
[x10-o5-res5-506-review.md](x10-o5-res5-506-review.md), verifier
`verify_506_x10_o5_res5_audit.py` (my own AC construction, step application,
prefix/suffix factorisation and CRT, 105 primes in `[5998481, 5999993]`
disjoint from the packet's `[7298209, 7299961]`): the joint-law identity
`2P_0 - P - 1/10 = Phi + E[(N - 2 1_{O_0})1_{N>=2}] >= Phi` is re-derived and
checked exhaustively on toys; `RED subseteq RED_pos`, `RED subseteq RED_exact`
and the sharpened covering are re-derived; the sum-form containment
`{1..j} u {-1..-(len-1-j)} subseteq good(r)` with
`G'_r >= A_j + B_{len-1-j}` and `Psi >= Psi_0 + 2T(S)` are checked at every
counter of toys; the exact masses, `Psi_0`, `Psi` and the
`RES''`/`RED_exact`/`RES'''` decisions of `W_02` and `W_16` reproduce to every
printed digit. Repair: R-O5R5-1 (Lemma 3.1's proof justified the two shift
families with the wrong letters; statement unchanged). No leaf is upgraded:
O5 stays **OPEN**.

**Progress, not a closure (2026-12-18, O5 res6 packet; unaudited).**
[x10-o5-res6-506.md](x10-o5-res6-506.md) (exact verifier
`verify_506_x10_o5_res6.py`) takes up `RES'''` on the `P_0`-poor part after
the res5 audit repair R-O5R5-1. Proved: the exact good-set minimum
`Psi = Psi_0 + 2 T_exact(S)` with `T_exact = min_{|r|>=16} G'_r` and
`T_run(S) <= T_exact(S)` (the run form is a certified lower bound and the
exact form is the value); the located bounds `P_0 >= p_loc - Sigma0`,
`P_0 >= P - S1`, `P <= p_loc + S1`, `2P_0 - P >= p_loc - S_sum`,
`P_0 <= min(P, p_loc)` with `S1 = S_sum - Sigma0`, hence
`{P > 0.559556...} subseteq RED_pos` and `{P >= 61/100} subseteq RED_exact`
at every `L >= 400`; and an exact tuple satisfying every located bound with
`P > 1/3` and `Psi_0 = 0`, so those bounds alone cannot decide goal 1. The
exact search of `RES'''` extends the res5 eight-word family by
`W_18 = A^77 C G^92 T^230`, `W_20 = A^47 C G^122 T^230` and the control
`W_P = A^95 C G^135 T^169` (all `L = 400`, 105-prime CRT in
`[6498343, 6499991]`, disjoint from every earlier O5 prime set, exactness
bound `n p^2 < 2^53` checked): `W_02`, `W_18`, `W_20` are in
`RES'' cap RED_exact` and `W_P` is below the gate (`P <= 1/3`); no member of
`RES'''` and no `P_0`-poor member of `RES''` is found. `RES''' = empty` stays
neither proved nor refuted; O5 stays **OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R6-1 (applied on this audit branch); every packet item passes after the repair, the eleven-word search is independently reproduced on `W_02`, `W_18`, `W_20` and `W_P` with a disjoint prime set, and the universal O5 statement stays OPEN**>> Independent audit
[x10-o5-res6-506-review.md](x10-o5-res6-506-review.md), verifier
`verify_506_x10_o5_res6_audit.py` (my own AC construction, step application,
prefix/suffix factorisation, CRT, 31-window DP and `F_J` DP, 105 primes in
`[6548299, 6549979]` disjoint from the packet's `[6498343, 6499991]`): all
four table rows reproduce to every printed digit, the located bounds, the
two `P`-threshold consequences and the ceiling tuple are re-derived and
checked exactly, `T_run <= T_exact` and `Psi = Psi_0 + 2 T_exact` hold at
every counter, and the packet verifier's default rerun reports 9419 checks,
0 failed, `OK` (three mutations, including a note-text and a good/bad swap,
are caught). Repair: R-O5R6-1 (Section 7's exactness bullet: the AC state
count is 178 or 152, not 208, and `6.9 x 10^6` does not fail
`n p^2 < 2^53` on any family word). No leaf is upgraded: O5 stays **OPEN**.

**Progress, not a closure (2026-12-18, O5 res7 packet; unaudited).**
[x10-o5-res7-506.md](x10-o5-res7-506.md) (exact verifier
`verify_506_x10_o5_res7.py`) takes up `RES'''` on the `P_0`-poor part after
the res6 audit repair R-O5R6-1. Goal 1 is **not** decided (neither branch).
Proved: a joint-law ceiling - the exact tuple
`(P, P_0, S_sum, Sigma0) = (2/5, 1/4, 7/10, 11/20)` satisfies every located
bound, the joint-law inequality with `Phi < 0`, `S_sum = Sigma0 + S1` and
`S1 <= 1 - p_loc`, with `P > 1/3` and `Psi_0 = 0` - so no chain of them
proves `Psi_0 > 0` on `{P > 1/3}`; the repair of a res6 display
(`Q = P - P_0 <= 1 - p_loc` follows from the disjointness of the `N = 1`
origin events, whereas the displayed `S1 <= 1 - p_loc` is not justified as
written); and the sharpened covering `RES''' subseteq {1/3 < P <= c} u
{1/3 < P, 0 < Psi <= sqrt(ln2/(2L))} subseteq {P <= 0.5891}` at `L >= 400`
(against the res6 `{P < 61/100}`). The exact search over twelve four-run
words at `L = 400` (105-prime CRT in `[6798413, 6799999]`, disjoint from
every earlier O5 prime set, exactness bound `n p^2 < 2^53` checked per word)
finds no `RES'''` member and no `P_0`-poor word with `P > 1/3`: five words
are in `RES'' cap RED_exact` and seven are below the gate. The smallest
above-gate true margin is `+0.046290` (`1.57` times `sqrt(ln2/800)`), and
`Psi_0` stays `>= +0.0460` on the above-gate words, crossing `0` only at
`P <= 0.2635`. `RES''' = empty` stays neither proved nor refuted; O5 stays
**OPEN**.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R7-1-R-O5R7-2 (applied on this audit branch); every packet item passes after the repairs, the twelve-word search and the covering are independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**>> Independent audit
[x10-o5-res7-506-review.md](x10-o5-res7-506-review.md), verifier
`verify_506_x10_o5_res7_audit.py` (my own AC construction, step application,
prefix/suffix factorisation, CRT, 31-window DP and `F_J` DP, 108 primes in
`[7098293, 7099991]` disjoint from the packet's `[6798413, 6799999]`): all
twelve table rows reproduce to every printed digit, the ceiling tuple is
checked against every located bound (including the repaired
`Q = P - P_0 <= 1 - p_loc`), the covering constant `0.5891` is re-certified
exactly, and the packet verifier's default rerun reports 6032 checks,
0 failed, `OK` (six mutations, five caught; the gap-map single-word pin is
noted as a substring test). Repairs: R-O5R7-1 (the dropped-word threshold is
per word: `6.780 x 10^6` for `n = 196`, `6.581 x 10^6` for `n = 208`) and
R-O5R7-2 (the merged res6 Corollary 2.2 display: the needed step is
`Q <= 1 - p_loc`, not `S1 <= 1 - p_loc`; conclusion unchanged). No leaf is
upgraded: O5 stays **OPEN**.

**Progress, not a closure (2026-12-18, O5 res8 packet; unaudited).**
[x10-o5-res8-506.md](x10-o5-res8-506.md) (exact verifier
`verify_506_x10_o5_res8.py`) takes up `RES'''` after the res7 audit. Proved:
the exact characterisation `RES''' = {S in RES' : P > 1/3, Psi <= sqrt(ln 2/(2L))}`
(hence `Psi_0 <= sqrt(ln 2/(2L))` and `P_0 <= 0.3593` on `RES'''`, and an
upper bound on `T_exact` cannot empty the second branch: the remaining
statement is exactly `Psi > sqrt(ln 2/(2L))`); and the far-singleton
reduction (a singleton letter at distance `>= 16` from `p` gives
`T_exact = 0`, `Psi = Psi_0`, so `RES'''` there is exactly
`{P > 1/3, Psi_0 <= sqrt(ln 2/(2L))}`). Computed exact: `S1 <= 1 - p_loc` is
**refuted** on `X6080`, `XGEN` and `V_02_151` (with `X8050` a control below
it), so the res6 display cannot be restored and R-O5R7-2 is necessary; and
the exact CRT run on the two default words of a fourteen-word search family
(`ACA_b60` in `RED cap RED_exact`, `X6080` in `RES'' cap RED_exact`) finds
no `RES'''` member and no `P_0`-poor word with `P > 1/3`. O5 stays **OPEN**.

**Independent audit (2026-12-18, O5 res8 audit).**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R8-1-R-O5R8-7 (applied on this audit branch); every packet item passes after the repairs, the delivered exact values are independently reproduced with a disjoint prime set, the family-definition defects are narrowed, and the universal O5 statement stays OPEN**>>
Independent audit [x10-o5-res8-506-review.md](x10-o5-res8-506-review.md),
verifier `verify_506_x10_o5_res8_audit.py` (my own AC construction, toy traces,
run DP for `f`/`J`, int64 modular trace validated against a direct dense
trace, CRT with 105 primes in `[6298421, 6299987]` disjoint from the packet's
`[6698383, 6699977]`): the `S1` refutation reproduces exactly on `X6080`,
`XGEN`, `V_02_151` (control `X8050` below `1 - p_loc`), and the delivered rows
of the packet's tables reproduce with my own code (the packet verifier's
default rerun: 4077 checks, 0 failed, `OK`; nine mutations, seven caught, the
`u*` cell and the O5-entry label pin noted as weak). Repairs: R-O5R8-1 (the
Section 0(b) `RED_exact` display used `Psi_0` for `Psi`), R-O5R8-2 (the merged
res6 review's `S1 <= 1 - p_loc` step; `Q = P - P_0 <= 1 - p_loc` is the true
step and the conclusion is unchanged), R-O5R8-3 (the `CGAT` words are length
401), R-O5R8-4 (`ACA_b20` has `R < 3/8` and is not in `RES'`), R-O5R8-5 (only
the `ACA` words have a far singleton), R-O5R8-6 (the prime set is
`[6698383, 6699977]`), R-O5R8-7 (`sqrt(ln 2/800) = 0.029434...`, not
`0.029431...`). No leaf is upgraded: O5 stays **OPEN**.

**Progress, not a closure (2026-12-18, O5 res9 packet; unaudited).**
[x10-o5-res9-506.md](x10-o5-res9-506.md) (exact verifier
`verify_506_x10_o5_res9.py`) takes up `RES'''` beyond the far-singleton class.
Route analysis (proved): the first branch of the res7 case split in its
side-condition form is already empty on `RES'''` (the audited res8 characterisation); an upper
bound on `T_exact` cannot contradict `2L Psi^2 > ln 2` on the second branch,
where `2L Psi^2 <= ln 2` already holds; and the joint law supplies only the
floor `P_0 >= p_loc - Sigma0`, which exact `Sigma0` shows `<= 0` on seven of
the nine family words (so it is no `P_0` upper bound). A new two-sided run
bound `G'_r >= min(A_m, B_m)` with `m = floor((len-1)/2)` gives the necessary
condition `min(A_m, B_m) <= (s - Psi_0)/2` for every `RES'''` member. The
exact search over nine words at `L = 400` (108 primes in
`[4198333, 4199989]`, a prime set disjoint from every O5 set on record) finds
no `RES'''` member and no above-gate word with `Psi <= s`; the margin boundary
is crossed only below the gate: `N_02_160` is the closest approach, with
`P = 0.314101 < 1/3` but `Psi = 0.029780 > s`. The universal O5 statement
stays **OPEN**; O5 stays **OPEN**.

**Independent audit (2026-12-18, O5 res9 audit).**
AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R9-1-R-O5R9-9 (applied on this audit branch); every item passes after the repairs, three family words are independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**>>
Independent audit [x10-o5-res9-506-review.md](x10-o5-res9-506-review.md),
verifier `verify_506_x10_o5_res9_audit.py` (my own automaton, dense integer
toys checked against brute force, sliding-window modular trace, 107 primes in
`[4598203, 4599989]` disjoint from the packet's `[4198333, 4199989]`, my own
hit/joint DPs): the three default words `N_02_160`, `N5_02_150_12` and
`N_02_168` reproduce every table cell (`P`, `P_0`, `Psi_0`, `Psi` and its
argmin, `T_run`, `T_exact`, `u*`, `S_sum`, `Phi`, `Sigma0`, `S1`,
`p_loc - Sigma0`, and the `RED`/`RES''`/`RED_exact`/`RES'''` decisions); the
packet verifier's default rerun reports 6009 checks, 0 failed, `OK` (seven
mutations tried: five caught, the unpinned Section 0 prose and one weakened
floor check not). Repairs: R-O5R9-1 (`s = 0.029435...`, not `0.029434...`;
`N_02_160` exceeds `s` by `0.000345`, and `1.64` times `s` stays right),
R-O5R9-2 (the "in particular `sum P_d <= s - Psi_0`" step is invalid),
R-O5R9-3 (Lemma 3.1's remaining case is empty for every `len`), R-O5R9-4
(Remark 3.2a: `Tau < T_run` on the exact family and the condition fails when
`Psi_0 > s`), R-O5R9-5 (`X6080` is in `RES''`, not `RED`), R-O5R9-6
(`0.851343`), R-O5R9-7 (the O5 prime sets descend below `5998481`), R-O5R9-8
(`2L Psi^2 = 0.70947`). No leaf is upgraded: O5 stays **OPEN**.

**Progress, not a closure (2026-12-19, O5 res10 packet; unaudited).**
[x10-o5-res10-506.md](x10-o5-res10-506.md) (exact verifier
`verify_506_x10_o5_res10.py`) sharpens the covering of `RES'''` to the exact
floor value. Proved: `Psi >= Psi_0 >= P - c` with
`c = 2 - 2 p_loc + 1/10 = 0.559556660...` gives `Psi > s` on `{P > c + s}`,
hence `RES''' subseteq {1/3 < P <= c + s}` with
`c + s <= 0.588991910282...`, sharper than the res7 `{P <= 0.5891}` (it is
exactly what the res9 necessary condition forces), and slice
`(P-sound)` on `P > c + s`. The four floors `max{P-c, Phi,
2(p_loc-Sigma0)-P-1/10, P-2S1-1/10}` are stated exactly. The Route-B bound
`P_0 <= (P + 1/10)/2` is false at `F_02_151` (`P = 0.334451`,
`P_0 = 0.240266 > 0.217226`, `Psi_0 = +0.046080`). The three-word exact search
at `L = 400` (108-prime CRT in `[4198333, 4199989]`, the same 108 primes as
res9's, hence disjoint from every other O5 set on record) finds no `RES'''` member and no above-gate word with
`Psi <= s`: `F_02_151` is above the gate with `Psi = +0.046290 > s`,
`F_02_160` (`P = 0.314101`) has `Psi = +0.029780 > s` and `F_02_161`
(`P = 0.311912`) has `Psi = +0.028052 < s`, so `Psi = s` is crossed below the
gate. The universal O5 statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5res10fixaudit-20261219` (2026-12-19), [x10-o5-res10-506-review.md](x10-o5-res10-506-review.md), verifier `verify_506_x10_o5_res10_audit.py` (my own code, 106 primes in `[5348263, 5349997]` disjoint from every other O5 set, default 1354 checks, `--full` 3783 checks, 0 failed, `OK`): items 1-6 **PASS**; item 7 **PASS with notes** (the packet's 6051 checks rerun green; the located floor check and the Section 0 prose are not pinned); item 8 **PASS with** R-O5R10-3. All three family rows reproduce exactly with the disjoint prime set; the covering `RES''' <= {1/3 < P <= c+s}`, the four floors and the Route-B refutation are re-derived. Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5R10-1--R-O5R10-3 (applied on this audit branch); every packet item passes after the repairs, and the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-19, O5 res11 packet; unaudited).**
[x10-o5-res11-506.md](x10-o5-res11-506.md) (exact verifier
`verify_506_x10_o5_res11.py`) attacks the band `{1/3 < P <= c+s}`. Proved: the
no-hit step `Q = 1 - p_loc - P[N=0] - P[N>=2, O_0^c] <= 1 - p_loc - P[N=0]`,
hence `RES''' cap {P[N=0] >= z} subseteq {1/3 < P <= c - 2z + s}` (with
`c - 2(0.06) + s <= 0.468991910282...`, against the res10 `c+s <=
0.588991910282...`), and the spaced far-hit independence for `31`-separated
origins: `P_0 <= p_loc prod (1-f(e))`, `P <= p_loc prod + 1 - p_loc`, and the
necessary condition `prod >= (P-1+p_loc)/p_loc` on `RES'''`. The three-word
exact search at `L = 400` (`F_08_151`, `F_14_150`, `F_02_152`; 108 primes in
`[3898417, 3899989]`, a prime set disjoint from every other O5 set on record)
finds no `RES'''` member and no above-gate word with `Psi <= s`: the
above-gate margins are `+0.046365` and `+0.048345`, and `F_02_152` is below
the gate with `+0.044368`. The exact no-hit band on the three words is
`P <= 0.465000 / 0.463939 / 0.466120`; the spaced ceiling is weak there
(`prod (1-f) = 0.969443`, covering `0.588829`). The universal O5 statement
stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5res11audit-20261219` (2026-12-19), [x10-o5-res11-506-review.md](x10-o5-res11-506-review.md), verifier `verify_506_x10_o5_res11_audit.py` (my own code, 109 primes in `[3498487, 3499999]` disjoint from every other O5 set, 2611 checks, 0 failed, `OK` on all three family words): items 1-6 **PASS**; item 7 **PASS with notes** (the packet's 6093 checks rerun green; the statement-level Section 0 prose is not pinned); item 8 **PASS**. All three family rows and both bounds-table columns reproduce exactly with the disjoint prime set; the no-hit step and the spaced independence are re-derived and toy-checked. Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5R11-1--R-O5R11-2 (applied on this audit branch); every packet item passes after the repairs, and the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-19, O5 res12 packet; unaudited).**
[x10-o5-res12-506.md](x10-o5-res12-506.md) (exact verifier
`verify_506_x10_o5_res12.py`) attacks the no-hit mass. Proved: a hit needs an
observed `c*`, hence the universal floor `P[N=0] >= z_0(L) =
(1/20)(59/60)^(L-1) > 0` and the unconditional covering `RES''' <=
{1/3 < P <= c - 2 z_0 + s}` with `c - 2 z_0 + s <= 0.588870` at `L = 400`
against the res11 `c+s <= 0.588992` (a strict improvement of `0.000122` at
`L = 400`); and the ceiling of the route: on `RES'''`, `P[N=0] < z_need =
(c+s-1/3)/2 = 0.127829`, so no floor can empty the band this way. The
three-word exact search at `L = 400` (`F_08_150`, `F5_2_148_20`,
`F5_8_148_16`; 110 primes in `[3298103, 3299969]`, a prime set disjoint from
every other O5 set on record) finds no `RES'''` member and no above-gate word
with `Psi <= s`: the above-gate margins are `+0.048312` and `+0.048846`, and
`F5_2_148_20` is below the gate with `+0.042100`. The exact no-hit masses are
`0.062548 / 0.060680 / 0.062656` and the no-hit band there is
`P <= 0.463896 / 0.467632 / 0.463679`. The universal O5 statement stays
**OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5res12audit-20261219` (2026-12-19), [x10-o5-res12-506-review.md](x10-o5-res12-506-review.md), verifier `verify_506_x10_o5_res12_audit.py` (my own code, 110 primes in `[3198421, 3199997]` disjoint from every other O5 set, 1349 checks, 0 failed, `OK` on `F_08_150`): items 1-6 **PASS** (item 1 with repair R-O5R12-1); item 7 **PASS with notes** (the packet's 6137 checks rerun cold and green; tables and some tokens are pinned, statement-level prose and theorem directions are not - three statement mutations survive); item 8 **PASS**. The floor, the covering end `0.588869560347`, the ceiling `z_need = 0.127829288...` and the `F_08_150` row are independently reproduced with the disjoint prime set; the other two family rows are reproduced by the packet verifier's cold rerun. Overall for merge into `optimal-noisy`: **PASS with repairs R-O5R12-1--R-O5R12-2 (applied on this audit branch); every packet item passes after the repairs, the `F_08_150` row is independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**>>

**Progress, not a closure (2026-12-19, O5 res13 packet; unaudited).**
[x10-o5-res13-506.md](x10-o5-res13-506.md) (exact verifier
`verify_506_x10_o5_res13.py`) attacks the band with a tree-improved joint-law
floor. Proved: Hunter's tree inequality over the hit events
`A_s = O_0 cap H_s` gives `P_0 >= p_loc - Sigma0 + Tree`, where `Tree` is the
maximum spanning tree of the exactly known `31`-spaced pair weights
(`p_loc f(a) f(b)` for two far origins, `J(0,a) f(b)` for a near and a far
one); this strictly improves the audited floor `p_loc - Sigma0`, and on
`RES'''` it forces `Sigma0 - Tree >= 0.411008...`. The improvement is small:
exact `Tree = 0.006009 / 0.006055 / 0.006241` on the three-word family, so the
floor stays negative while `(P + 1/10 + s)/2 = 0.233183...` at `F_03_150`,
and no universal sub-band is added. The three-word exact search at `L = 400`
(`F_03_150`, `F_05_151`, `F5_03_149_20`; 110 primes in
`[3098243, 3099997]`, a prime set disjoint from every other O5 set on record)
finds no `RES'''` member and no above-gate word with `Psi <= s`: the
above-gate margins are `+0.048283` and `+0.046349`, and `F5_03_149_20` is
below the gate with `+0.040269`. The universal O5 statement stays **OPEN**;
O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5res13audit-20261219` (2026-12-19), [x10-o5-res13-506-review.md](x10-o5-res13-506-review.md), verifier `verify_506_x10_o5_res13_audit.py` (my own code, 110 primes in `[2998313, 2999999]` disjoint from every other O5 set, `6298 checks, 0 failed, OK` on all three family words): items 1-4, 6 and 8 **PASS**; item 5 **PASS with repairs** (R-O5R13-1--R-O5R13-4 applied on this audit branch); item 7 **PASS with notes** (the packet verifier reruns green at 8523 checks and 316 MB; statement-level mutations survive its numeric pins). All three family rows, the tree floor `0.006008949 / 0.006054896 / 0.006241445`, the `0.411008...` necessary condition and the exact search are independently reproduced with the disjoint prime set; the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-19, O5 res14 packet; unaudited).**
[x10-o5-res14-506.md](x10-o5-res14-506.md) (exact verifier
`verify_506_x10_o5_res14.py`) collects the `RES'''` constraint box and proves
it satisfiable: every `RES'''` member has
`1/3 < P <= c - 2 z_0 + s <= 0.588869560347`, `Psi_0 <= s`,
`Q = P - P_0 > (7/30 - s)/2 > 0.1019`, `P_0 <= 0.359214`,
`z_0 <= P[N = 0] < z_need <= 0.127829289` and the res9 two-sided run condition, while
the exact tuple `(7/20, 1/5, 73/100, 29/50, 3/20, 7/100)` satisfies every
recorded inequality with `Psi_0 = -1/20 < s`, so no combination of the
recorded inputs proves `RES'''` empty. The three-word exact search at
`L = 400` (111 primes in `[2898503, 2899997]`, a prime set disjoint from
every other O5 set on record) finds no `RES'''` member and no word with
`Psi <= s`: the margins are `+0.042988` (below the gate), `+0.046337` and
`+0.120455`, and the largest exact `Q` is `0.097659`. The universal O5
statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5res14audit-20261219` (2026-12-20), [x10-o5-res14-506-review.md](x10-o5-res14-506-review.md), verifier `verify_506_x10_o5_res14_audit.py` (my own code, 111 primes in `[2798611, 2799991]` disjoint from every other O5 set, `3744 checks, 0 failed, OK` on all three family words): items 1-5 and 7 **PASS** (item 1 with repair R-O5R14-1 applied on this audit branch); item 6 **PASS with notes** (the packet verifier reruns green at 8562 checks and 277 MB; a statement-level mutation survives its numeric pins). The box, the exact tuple, the margins `+0.042988 / +0.046337 / +0.120455` and the largest exact `Q = 0.097659` are independently reproduced with the disjoint prime set; the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-20, O5 far-singleton packet; unaudited).**
[x10-o5-fs-506.md](x10-o5-fs-506.md) (exact verifier
`verify_506_x10_o5_fs.py`) attacks the far-singleton subclass of `RES'''`,
where the audited res8 Theorem 3.2 gives `RES''' = {P > 1/3, Psi_0 <= s}`, so
the task is the single inequality `Psi_0 > s`. Proved: the `Q` form
`Psi_0 = P - 2Q - 1/10` and the saturation of res9's Corollary 3.2 condition at
the far counter (it is exactly `Psi_0 <= s`, so no run-structure argument can
prove the target). A three-word exact search (111-prime CRT in
`[2796223, 2797961]`, disjoint from every O5 prime set on record; the two new
words certified in `RES'`) finds no `RES'''` member and no above-gate word
with `Psi <= s`: `X6080` reproduces its audited display, `W_hi` has
`P = 0.382081604771662` with `Psi_0 = +0.088536`, and `W_lo` refutes the
ungated inequality with `Psi_0 = +0.022751` at `P = 0.303814505127024 <= 1/3`.
The exact words bracket the margin line with `W_hi` above the gate and `W_lo`
below it; the screen places the crossing below the gate (evidence only, repair
R-O5F-5). The universal
far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5fsaudit-20261220` (2026-12-20), [x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) §0. Verdicts (audit verifier `verify_506_x10_o5_fs_audit.py`, my own code, 111 primes below 2.6e6 disjoint from every O5 prime set on record, 3835 checks, 0 failed, `OK`): overall **PASS with repairs** R-O5F-1--R-O5F-8 (applied on this audit branch); the Q form, the saturation lemma, the far-singleton reduction at its `RES'` scope, the failed-approach records, the long-`T` shape, the satisfiable box and the scope all stand, and the three family rows are independently reproduced with a disjoint prime set; the universal O5 statement stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O5 far-singleton gate packet; unaudited).**
[x10-o5-far2-506.md](x10-o5-far2-506.md) (exact verifier
`verify_506_x10_o5_far2.py`) attacks rank 6. Proved: the `Q` form
`Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10`; the no-hit threshold identity
`1 - p_loc - z_need = (7/30 - s)/2`, so the no-hit bound proves the target only
where `P[N = 0] >= z_need`, disjoint from `RES'''` (`P[N = 0] < z_need`); the
`Q` window `(7/30 - s)/2 < Q <= (P - 1/10 - s)/2` of width `(P - 1/3)/2`,
collapsing at the gate; and the exact obstruction - the res14 tuple, with
`T_exact = 0` and the far-singleton run saturation, satisfies every recorded
inequality and has `Psi_0 = -1/20 < s`. A three-word exact search at `L = 400`
(112-prime CRT in `[2398391, 2399993]`, disjoint from every O5 prime set on
record) finds no `RES'''` member: `Psi_0 = +0.049917 / +0.047897 / +0.045901`,
the gate is bracketed between `P = 0.335228692430462` (`F1_140`) and
`P = 0.332823659837399` (`F1_141`), and the tightest above-gate `Psi_0` exceeds
`s` by more than `0.018`. The universal far-singleton statement stays
**OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5far2audit-20261221` (2026-12-21), [x10-o5-far2-506-review.md](x10-o5-far2-506-review.md) §1, verifier `verify_506_x10_o5_far2_audit.py` (my own code, 112 primes in `[2598367, 2599999]` disjoint from every other O5 set on record, `2676` checks default, `2703` with `--mutations`, 0 failed, `OK`, `305.3 MB` peak): overall **PASS with repairs** R-O5F2-1--R-O5F2-3 (applied on this audit branch); the `Q` form, the no-hit threshold identity, the `Q` window and the obstruction tuple are re-derived exactly, the three family rows are independently reproduced with a disjoint prime set, the recorded failed approaches are not used as proof lines, and the universal far-singleton statement stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O5 Q-bound packet; unaudited).** The note [x10-o5-qbound-506.md](x10-o5-qbound-506.md) (exact verifier `verify_506_x10_o5_qbound.py`) records the gate reduction and corrects one direction: on the far-singleton class of `RES'` the target `Psi_0 > s` is exactly `Q < (P - 1/10 - s)/2`, while the box gives `Q > (7/30 - s)/2` and, from `Psi_0 <= s`, `Q >= (P - 1/10 - s)/2`; the second inequality of the far2 `Q` window display is therefore the target, not a consequence of the box, and at `P = 1/3` the two ends coincide, so a member there has `Q` strictly above them (`Psi_0 < s`) and the `Q` route has no room. It also proves that `Q <= (7/30 - s)/2` at `P > 1/3` is sufficient for `Psi_0 > s` (`Q <= 1/10` suffices). The exact frontier is extended from `L = 400` to `L = 500`: two far-singleton `RES'` words are computed by CRT over a fresh 142-prime set in `[1997939, 1999993]`, `B_139` above the gate with `P = 0.333930`, `P_0 = 0.240494`, `Q = 0.093437` and `Psi_0 = +0.047057 > s`, and `B_151` below the gate and below the margin line (`P = 0.306210`, `Psi_0 = +0.024757 < s`); no `RES'''` member. A float screen (evidence only) at `L = 600, 800` keeps `Q` near `0.093` at the gate and the margin growing with `L`. The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5qboundaudit-20261221` (2026-12-21), [x10-o5-qbound-506-review.md](x10-o5-qbound-506-review.md) §1, verifier `verify_506_x10_o5_qbound_audit.py` (my own code, 143 primes in `[1798133, 1799999]` disjoint from every other O5 set on record, `2681` checks, 0 failed, `OK`, about `264` MB peak per worker): overall **PASS with repairs** R-O5QB-1--R-O5QB-5 (applied on this audit branch); the `Q` form, the corrected `Q`-window direction, the gate collapse and the sufficient bound are re-derived exactly, the two `L = 500` family rows are independently reproduced with a disjoint prime set, the imports are restored to their repaired forms, and the universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O5 Q-at-the-gate search packet; unaudited).** The note [x10-o5-qsearch-506.md](x10-o5-qsearch-506.md) (exact verifier `verify_506_x10_o5_qsearch.py`) targets the `Q` coordinate of the far-singleton gate: on `RES'''` a member has `P > 1/3` and `Q > (7/30 - s)/2`, and conversely `Q <= (7/30 - s)/2` at `P > 1/3` implies `Psi_0 > s` (imported), so `Q` above the gate constant is the sharpest necessary condition and the search is aimed at where it fails, not where `P` is near `1/3`. The exact search over three far-singleton `RES'` words at `L = 400` (`Y105 = A^2 C A^105 G T^291`, `Y110 = A^2 C A^110 G T^286`, `Y120 = A^2 C A^120 G T^276`; 113-prime CRT in `[2098351, 2099963]`) finds no `RES'''` member and no word with `Q` above `(7/30 - s)/2`: the exact `Q` values are 0.097855853182032, 0.097692041635000 and 0.096772828541589, the maximum at `Y105` is below the gate constant by more than 0.004, and every word has `Psi_0 > s`. `Y120` reproduces the audited `W_hi` display exactly. The float screen over the surrounding families agrees (evidence only). The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5qsearchaudit-20261221` (2026-12-21), [x10-o5-qsearch-506-review.md](x10-o5-qsearch-506-review.md) §1, verifier `verify_506_x10_o5_qsearch_audit.py` (my own code, 111 primes in `[2698303, 2699999]` disjoint from every O5 set on record, `2695` checks cold and `2701` warm, 0 failed, `OK`, about `345` MB peak): overall **PASS with repairs** R-O5QS-1--R-O5QS-2 (applied on this audit branch); the targeting reduction, the `Q`-at-the-gate aim, the finite-range statement and the scope pass, the three family rows are independently reproduced with a disjoint prime set, and the universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.>>

**Progress, not a closure (2026-12-21, O5 joint-law ceiling packet; unaudited).** The note [x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) (exact verifier `verify_506_x10_o5_jointlaw.py`) proves the clustering identity `K = Sigma0 - alpha = E[(N-2)_+ 1_{O_0}]` with `Psi_0 = 2p_loc - P - 1/10 - 2Sigma0 + 2K`, the target in the form `K > Sigma0 + (P + 1/10 + s - 2p_loc)/2`, and the order-2 ceiling: every bound on `alpha = P[N>=2, O_0]` that depends only on the two-point probabilities `J(0,d)`, or on them plus upper bounds on intersections of any order, is at best the union bound `Sigma0`, so a genuinely new joint-law input must be a lower bound on a multi-origin probability. The exact ledger at eight audited far-singleton `RES'` words gives at `F1_140` `Sigma0 = 0.790838286`, `alpha = 0.528658710`, `K = 0.262179576` and `K_req = 0.252948587` (96.5% of `K`), at `B_139` (`L = 500`) 96.7% of `K`; the exactly computable disjoint-window pair sums are `0.239956468`, so a three-term Bonferroni certificate would need more than `0.01925` from the near-near pairs, and no rigorous upper bound on the triple sum is available. The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5jointlawaudit-20261221` (2026-12-22), [x10-o5-jointlaw-506-review.md](x10-o5-jointlaw-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_jointlaw_audit.py` (my own code, standard library only, no shared code, `537` checks, 0 failed, `OK`, about `6.5` minutes, peak memory well under `1.5 GB`): overall **PASS with repairs** R-O5JL-1--R-O5JL-8 (applied on this audit branch); the clustering identity, the `K`-form target, the order-2 ceiling (with its `sum m_d > 1` case completed) and the eight-word ledger are independently reproduced, the `L = 500` fraction is `96.7%` only at the `L = 400` bracket `S_HI` (`96.1%` at `s(500)`), and the universal O5 statement stays **OPEN**; O5 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O5 order-3 joint-law packet; unaudited).** The note [x10-o5-order3-506.md](x10-o5-order3-506.md) (exact verifier `verify_506_x10_o5_order3.py`) takes up the order-3 input left by the joint-law ceiling. Proved: the near-near factorial form `sum_{a<b near} P[O_0 O_a O_b] = E[C(N_near,2) 1_{O_0}]`; Hunter's tree certificate with three-origin edge weights `P[O_0 O_a O_b]`, and the cap `w(T) <= K` for every tree (a tree can never certify more than the clustering excess, and at `F1_140` it would need 96.5% of `K`); and the three-term requirement `Sum_pairs - Sum_triples > K_req`. Computed exact: the near-near three-origin sum at `R = 30` is `0.004772078` at `F1_140` and at `B_139` (`0.036409243` at the `X6080` control), i.e. 24.8% of the 0.019253682 the three-term certificate would need from it, so the near-near input is exhausted at the tightest shape; the star tree at origin 16 has exact weight 0.005069709 (2.0% of `K_req`; `K = 0.262179576`, `K_req = 0.252948587`). What remains is the alternating tail: no rigorous upper bound on `Sum_triples` exists, and `Sum_pairs > 0.259210150` would be needed against the 0.244728546 supplied by the computed parts. The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5order3audit` (2026-12-22), [x10-o5-order3-506-review.md](x10-o5-order3-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_order3_audit.py` (my own code, standard library only, no shared code, no repository module imported): overall **PASS with repairs** R-O5O3-1--R-O5O3-6 (applied on this audit branch); the near-near factorial form, the Hunter tree and its cap, and the three-term requirement are independently re-derived, the near-near sums are independently reproduced (`0.004772078`/`0.036409243`) by a pending-mask DP validated against a direct 1770-pair exact sum, the star weight is corrected from `0.005072015` to `0.005069709` (16 far edges at `b = 31..46` are not disjoint products), and the universal O5 statement stays **OPEN**; O5 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O5 alternating-order ledger packet; unaudited).** The note [x10-o5-order3b-506.md](x10-o5-order3b-506.md) (exact verifier [verify_506_x10_o5_order3b.py](verify_506_x10_o5_order3b.py)) settles the alternating structure of the order expansion and the certified tree certificate. Proved: `K = A_m + (-1)^{m+1} E'[C(N_A-1,m)]` with `A_m = sum_{k=2}^m (-1)^k S_k`, so odd orders are lower certificates and even orders upper ones; the order-4 term is an upper term only (`A_4 - A_3 = S_4 >= Quad_far > 0`); and every later lower certificate needs an upper bound on an odd intersection sum, which the record does not supply. Computed exact at `F1_140`: the far sums through order five (`Quad_far = 0.000119026881`, `Quint_far = 0.000001061094151`); the maximum spanning tree over the certified edge set is `W_tree = 0.006366676148` (recorded star `0.005069709`, cap `K = 0.262179576`), i.e. `2.52%` of `K_req = 0.252948587`, gap `0.246581911`; and `S_2 >= 0.261980464819 > K_req`, which leaves the three-term certificate the window `[0.006261562, S_2 - K_req)`, its end at least `0.009031877`, and no upper bound on `S_3`. The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5order3baudit` (2026-12-22), [x10-o5-order3b-506-review.md](x10-o5-order3b-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_order3b_audit.py` (my own code, standard library only, no shared code, no repository module imported): overall **PASS with repairs** R-O5O3B-1--R-O5O3B-6 (applied on this audit branch); the alternating expansion, the order-4 upper-term statement and the far sums are independently re-derived and reproduced, the tree certificate is repaired because the near-far loop treated the near residues `L-30..L-1` as far origins (30 selected edges overestimated their exact three-origin probability by `4.622406 x 10^-6` in total), so the certified value is `W_tree = 0.006366676148`, not `0.006371297532`, and the universal O5 statement stays **OPEN**; O5 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O5 order-3 completion packet; unaudited).** The note [x10-o5-order3c-506.md](x10-o5-order3c-506.md) §0 (exact verifier [verify_506_x10_o5_order3c.py](verify_506_x10_o5_order3c.py)) completes the order-3 input. Proved: class 5 of the pair partition (both far and close) is `p_loc P[O_a O_b]`, a product of `p_loc` with a two-origin joint, and the five classes cover all `79401 = C(399,2)` pairs. Computed exact at `F1_140`: the repaired baseline tree is reproduced (`W_tree = 0.006366676148`), the exact maximum spanning tree over the complete edge set is `W_full = 0.006366766338` (up `0.000000090`), the complete pair sum is `S_2 = 0.321530984` (the evaluated upper certificate `K <= S_2`), and the exact remaining gap is `K_req - W_full = 0.246581821` (`0.247529500` on the `Q` scale against `(7/30 - s)/2 = 0.101949041...`). The tree cap `K = 0.262179576` exceeds `K_req` by `0.009230988`, so the cap does not exclude the route, but the exact maximum `W_full` shows the tree family cannot reach `K_req` at this word. Order 4 stays an upper term only (`S_4 >= Quad_far`) and order 5 needs an upper bound on `S_5`; with `S_2` exact the three-term window is `[0.006261563, 0.068582397)` and no upper bound on `S_3` exists. The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5order3caudit` (2026-12-22), [x10-o5-order3c-506-review.md](x10-o5-order3c-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_order3c_audit.py` (my own code, standard library only, no shared code, no repository module imported, `628` exact checks, `0` failed, `OK`, about `58` s, `51` MB peak): overall **PASS with repairs** R-O5O3C-1--R-O5O3C-4 (applied on this audit branch); the complete pair set (`79401` pairs, five classes), the exact maximum spanning tree over it (`W_full = 0.006366766337923`), the repaired baseline tree (`W_tree = 0.006366676148367`), the complete pair sum (`S_2 = 0.321530983717791`) and the class sums are independently reproduced, and a second maximum-spanning-tree algorithm (Prim) confirms the maximum; the repairs are the `(I-RES8)` citation (Lemma 3.1, not Theorem 3.2, gives the far-singleton reduction), safe truncated displays for `Triple_far`/`Quad_far`/`Quint_far`, exact `K_req`-based gap displays (`S_2 - K_req` was written as the insufficient `0.068582396718` instead of `0.068582396570...`), and a half-ulp nearest-cell pin in the packet verifier; the universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O5 order-4 `Q`-bound packet; unaudited).** The note [x10-o5-order4-506.md](x10-o5-order4-506.md) (exact verifier [verify_506_x10_o5_order4.py](verify_506_x10_o5_order4.py), `2581` exact checks, `0` failed, `OK`, under one second, about `31` MB peak) adds the order-4 term to the `Q` lower bound. Proved: the `Q` identity `Q = P - P_0 = P - p_loc + Sigma0 - K`; the margin identity `Psi_0 - s = 2(K - K_req)`; the order-4 certificate `Q = Q_lb4 + E'[C(N_A - 1, 4)]` with `Q_lb4 = Q_ub3 - S_4` and `Q_ub3 = P - p_loc + Sigma0 - A_3`, hence `Q_lb4 <= Q <= Q_ub3`; and the exact obstruction `A_4 - A_3 = S_4 >= Quad_far > 0`, so order 4 strictly lowers the `Q` lower end and gives no `Q` upper bound (every even order has the same sign; every odd order `m >= 5` needs an upper bound on an odd sum `S_{2t+1}`, absent from the record). Computed exact at `F1_140`: the far sums `Pair_far = 0.126308236114382`, `Triple_far = 0.006261562929628`, `Quad_far = 0.000119026880715`, `Quint_far = 0.000001061094150` (the first two reproduce the audited displays). The best evaluated `Q` upper bound stays `0.349478541742891` with exact gap `0.247529500357667` to the gate `(7/30 - s)/2 <= 0.101949042`; the order-4 lower bound is not evaluable from the record (it needs `S_3` and `S_4` upper bounds), its exact ceiling is `Q_lb4 <= Q <= 0.349478541742891`, still `0.247529500357667` above the gate, and at `F1_140` it is at most `0.093666`, below the gate. The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5order4audit-20261222` (2026-12-22), [x10-o5-order4-506-review.md](x10-o5-order4-506-review.md) §0. Verdicts, verifier `verify_506_x10_o5_order4_audit.py` (my own code, standard library only, no shared code, `134` exact checks, `0` failed, `OK`, about `3` s, `19` MB peak): overall **PASS with repairs** R-O5O4-1--R-O5O4-5 (applied on this audit branch); the `Q` identity, the margin identity and the order-4 certificate are independently re-derived, the far sums are independently reproduced by an own run-length hit DP (`Pair_far = 0.126308236114382`, `Triple_far = 0.006261562929628`, `Quad_far = 0.000119026880715`, `Quint_far = 0.000001061094150`), the claimed order-4 ceiling `0.349359515572` is not proved (`A_3 >= W_full` is missing from the record; the proved ceiling is `Q_lb4 <= Q <= 0.349478541742891`), the packet verifier is repaired (count `2581` -> `2585`: its cell comparison was vacuous at tolerance `1/2`, its 9-decimal rounding radius ten times too small, and its `Q_ub3` check bounded the tree value), and the universal O5 statement stays **OPEN**; O5 stays **OPEN**.>>

**Progress, not a closure (2026-12-22, O5 general order-`k` certificate packet; unaudited).** The note [x10-o5-orderk-506.md](x10-o5-orderk-506.md) (exact verifier [verify_506_x10_o5_orderk.py](verify_506_x10_o5_orderk.py), `2647` exact checks, `0` failed, `OK`, under one second, about `31` MB peak) states and proves the general order-`k` certificate for `Q`: with `S_k = E[C(N_A,k) 1_{O_0}]`, `A_k = sum_{j=2}^k (-1)^j S_j` and `B_k = P - p_loc + Sigma0 - A_k`, `K = A_k + (-1)^{k+1} E'[C(N_A-1,k)]`, hence `K >= A_k` at odd `k` and `K <= A_k` at even `k`, and for `Q` exactly `Q <= B_k` at odd `k`, `Q >= B_k` at even `k`, with `B_k - Q_box = K_req - A_k`. The pattern from orders 2, 3, 4: order 2 gives only `Q >= B_2` (`K <= S_2 = 0.321530983717791`, far above `K_req`, and no function of the two-point data beats the union bound); order 3 gives the best certified `Q` upper bound `Q <= 0.349478541742891`; order 4 gives only `Q >= B_4 = B_3 - S_4` (`S_4 >= Quad_far = 0.000119026880715...`, wrong direction). Exact gap at `k = 3` to the gate `(7/30 - s)/2 <= 0.101949042` is `0.247529500357667`; neither the gate nor `1/10` is reached. The pattern is obstructed at every odd `k >= 5` (each pair `S_{k-1} - S_k` needs an upper bound on the odd sum `S_k`; the record has only lower bounds `S_3 >= Triple_far = 0.006261562929...`, `S_5 >= Quint_far = 0.000001061094150...`) and at every even `k` (wrong sign, a `Q` lower bound). The three-term window is `S_3 in [0.006261562929..., 0.068582396570...)` with no upper bound on `S_3`. The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.

AUDIT-STATUS: <<Independent audit `o5orderkaudit2-20261223` (2026-12-23), [x10-o5-orderk-506-review.md](x10-o5-orderk-506-review.md). Verdicts: items 1-6,8 PASS (algebra, sign/direction, constants, gap arithmetic, obstruction, OPEN status, gap-map entry accurate); item 7 PASS with repairs R-O5O5-1 (target verifier header claimed "Standard library only" but imports `verify_506_x10_o5_fs.py` which imports numpy at module level; verifier logic is stdlib but the import fails in a numpy-less environment — header narrowed; note Section 8 had no such claim; verifier header narrowed). Independent verifier `verify_506_x10_o5_orderk_audit.py` (my own code, no shared code, stdlib only, 5883 checks, 0 failed, OK) re-derived the per-j identity / alternating expansion / Q conversion / B_k-Q_box identity on rational atom models, rechecked p_loc/ln2/s/gate/K_req gaps by rigorous brackets, brute-force validated the hit-marginal DP on a toy, and independently reproduced the F1_140 far sums (Pair/Triple/Quad/Quint match the audited displays; direct pair loop matches the DP). A small presentation ambiguity (headline paired the rounded gate upper display 0.101949042 with the tighter true-gap floor 0.247529500357667; section 4 already distinguished them) is recorded as R-O5O5-2 (no math change). The universal far-singleton statement stays **OPEN**; O5 stays **OPEN**.>>

AUDIT: [x10-o5-joints-506-review.md](x10-o5-joints-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Independent audit `o5jointsaudit-20261223` (2026-12-23), [x10-o5-joints-506-review.md](x10-o5-joints-506-review.md) §0. Verdicts: item 1 **PASS** (the corrected T4 decomposition is correct and the W formula is exact); item 2 **PASS** (the S_3 bound 0.077643756942676 is honestly reported against the window 0.068582396570...: not closed); item 3 **PASS** (audited imports, no numpy, no axiom/sorry/admit); item 4 **PASS** (O5/E23 stay OPEN, exactly eps = 1/20); item 5 **PASS with repairs** R-O5JT-1 (the ledger's 483 checks are 514) and R-O5JT-2 (the averaging step of Theorems 4.1/4.2 is spelled out). Independent verifier `verify_506_x10_o5_joints_audit.py` (my own code, no shared code, no repository module imported, stdlib only, exact fractions, 118 checks, 0 failed, OK, 182 s, 231 MB peak) validates the engines exhaustively on short words and independently reproduces every F1_140 value of the note (T4 exact, Xbar, W, M_req < 1/60, the T2/T3/S_3 bounds). O5 stays **OPEN**; no milestone or lower bound is claimed.>>

AUDIT: [x10-o5-joint3-506-review.md](x10-o5-joint3-506-review.md) §0. Verdicts
AUDIT-STATUS: <<Independent audit `o5joint3audit-20261223` (2026-12-23), [x10-o5-joint3-506-review.md](x10-o5-joint3-506-review.md) §0. Verdicts: item 1 **PASS with repairs** R-O5J3-1 (the §0 summary wrote the five-term display sum as the exact `S_2`; it is `0.321530983537779`, agreeing with `S_2 = 0.321530983717791` to `1.8 x 10^-10`) and R-O5J3-2 (`C(399,4)` is `1040232501`, not `1047465000`); item 2 **PASS with repairs** R-O5J3-3 (Lemma 3.1's window disjointness needs the cyclic hypothesis `b + 2w - a <= L`; without it the displayed equality fails, e.g. `L = 5`, `w = 2`, `Z = C A^4`, `a = 1`, `b = 3`, though the tested lower-bound direction still holds; `F1_140` satisfies it) and R-O5J3-4 (the `(19/20)^15` factor is per close origin, not the pair constant against `1/60`); the order-3 target `> 0.019253682` is correctly assessed as non-binding; item 3 **PASS** (no O5 closure, no numpy, no axiom/sorry/admit); item 4 **PASS** (O5/E23 stay OPEN, exactly `eps = 1/20`); item 5 **PASS with repair** R-O5J3-5 (the packet verifier printed its check count but did not pin it, contrary to the note; now pinned at `71`). Independent verifier `verify_506_x10_o5_joint3_audit.py` (my own code, stdlib only, no shared code, 72 checks, 0 failed): the ledger arithmetic, the window target, the `F1_140` runs and 105 pairs with cyclic disjointness, the literal read law on small words (including the overlapping-window instance), and the document hygiene are reproduced exactly. O5 stays **OPEN**; no milestone or lower bound is claimed.>>

**Closes M2 if proved?** It is needed for `X10'`; alone it does not close M2.

### O6. `(H_conn)` for the order-15 Euler branch (E24) — CLOSED

**Closed.** Connectivity of the labelled swap graph used by Theorem U/E
is proved in [x10-euler-conn2-506.md](x10-euler-conn2-506.md) Theorem C
(contraction induction; Lift Lemma including the short-side Steps A–B)
and independently audited **PASS** with minor textual repair in
[x10-euler-conn2-audit-506.md](x10-euler-conn2-audit-506.md). The `E_15`
branch of x10-euler-506.md is therefore unconditional modulo its recorded
imports and the `REFL` reading.

**Slice.** The `E_15` part of O4.

**Closes M2 if proved?** No, it only feeds O4.

### O7. Shared `(P-sound)` certificate self-check (E27)

**Statement.** One fixed `O(nL)` certificate self-check with a proved
`B`-scaled separation lemma (for example spectrum-count goodness-of-fit at the
candidate length, or a two-sided comparison against a computable reference
law), which would make the `(P-sound)` half of every scheduled branch true at
once, and would dispose of `(O3)` and `|g| <= B`.

**Slice.** All regimes, all `B >= L`.

**Already ruled out.** The score self-check fails (composition3 §5.2,
§6.3 `(F4)`); no soundness is assumed of `VERIFY_u` and the `STRUCT` tag
accepts every spectrum-consistent word (shared-verify-composition §5); a
pairwise-separation bound alone does not give `X5(5)` (composition3 §5.3).

**Partial result, audited (2026-12-13).** The leaf is not closed. The note
[psound-selfcheck-506.md](psound-selfcheck-506.md), independently audited in
[psound-selfcheck-audit-506.md](psound-selfcheck-audit-506.md) (no FAIL), proves
a restricted shared check: sound for every truth `|S| <= B` at
`C_0 = 2^203` / `2^206` (general `delta`), complete only on the rigid
`B = L` R1 slice. The audit's repairs R-1..R-4 are applied in the note's
§10 (wording R-1..R-3, verifier coverage R-4). Let `Psi^sharp_u` be the
header gate `|g| = L` followed by `V_{u+2}` (the spectrum-rigidity check of
[alignment-promise-check-506.md](alignment-promise-check-506.md)) and
`Psi_long_{u+2}` (the whole-read guard of
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)). Then
`Psi^sharp_u` is deterministic, length-blind, `O(nL)` worst-case and
`(O3)`-free, and for every `L >= 2`, `B >= L`, `S in C_506` with
`|S| <= B`, integer `u >= 3`, `n >= 2^203 N*(B,L,2^-u)` and every candidate
`g` (read-dependent included) that is not a rotation of `S`, the probability
that `Psi^sharp_u` accepts `g` is at most `2^-u`; for `0 < delta <= 1/8` the
same holds with `delta` at `n >= 2^206 N*(B,L,delta)` (run at
`ti = ceil(max(3,t))`). It is complete only on the rigid `B = L` R1 slice
`{h = L, S R1 at width min(9,L)}`. Consequently wrapping any branch with it gives
`(P-sound)` at `C_0 = 2^203`, but keeps `(P-complete)` only there: `X7'`-`X9'`
correct outputs have length `> L` and are rejected, so their obligations are
unchanged, and `X10'` still needs `(P-complete)` on all of `H_10` (O4).
`(O3)` is bypassed, not resolved; `|g| <= B` is automatic for this check
(`|g| = L <= B`) and open for general candidates; cross-length `(US)` and the
Chernoff conversion remain open; `X5(5)` is unused. At `B = L` the `V` half is
the audited alignment `(P-sound)` at `C_0 = 2 x 10^12`, stronger than
`2^203`; O5/E23 is therefore not changed for the unwrapped `X10'` branch.
The audited note's own verifier had 86 exact checks; after the R-4 repairs it
has 82 (the tautological checks are replaced by real ones, note §10). The
audit's independent verifier is `verify_506_psound_selfcheck_audit.py`
(47 exact checks, no shared code).

**Further partial result, audited (2026-12-13, not merged).** The note
[psound-crosslength-506.md](psound-crosslength-506.md) (verifier
`verify_506_psound_crosslength.py`) attacks O7 cross-length: the exact gap
lemma `|D_w(S)/h - D_w(g)/m| in {0} u [1/lcm(h,m),1]`; the refutation of
"the gap alone separates" and of read-only recovery of `h` (equal
normalised pair spectra, and `q_S = q_g`, for `S = AACC` vs
`g = AAACCCAC` at `L = 2`); a candidate-conditioned check on the spread
slice `p_max <= 1/L` (its Theorem D); the KEY-L analogue
`Delta Var_a = (2/(hm)) sum_t (L-t) n_t` with `Delta Var_a in (2/(hm))Z`;
a primitive zero instance at `|g| > L`; and the two-run variance
obstruction. Independent audit:
[psound-crosslength-audit-506.md](psound-crosslength-audit-506.md) with
`verify_506_psound_crosslength_audit.py` (46 exact checks, no shared code).
The audit accepts Lemma A, the two refutations, the Theorem F
identity/integrality and the zero instance, and **does not accept Theorem
D**: its Lemma C assumes the raw noisy `k`-mer frequency is unbiased for
the clean spectrum, while `E[P_hat] = K^{tensor k}(D(S)/h)`; at
`S = g = AACC`, `L = 2` the check rejects the truth (`E[P_hat(AA)] =
841/3600 != 1/4`), so the completeness bullet fails in the theorem's whole
`n` range. The audit's repair is to deconvolve the counts
(`(K^{-1})^{tensor k}`, as the `V` front end does), which costs a variance
factor `(31/28)^{2k} < 7` and suggests `G' = 2^23`, and to add the omitted
branch hypothesis `U >= L` (and the `ti` conversion for general
`delta`). It also corrects Proposition E's constants (the claimed
`Var(P_hat) >= L/(100n)` is impossible; the exact per-read `sigma^2` lower
bound is `c2 = (3248/3600)^2/16`), Proposition H's boundary (`L >= 2172`,
not `L > 2150`) and a missing `1/L` in §5.1. O7 remains **OPEN**; E27 keeps
its label.

**Repair applied (2026-12-13, not merged).** [psound-crosslength-506.md](psound-crosslength-506.md)
was repaired in commit `3a21e718` on `research/506-s50-psound2fix-20261213`,
with `verify_506_psound_crosslength.py` updated: Theorem D is re-proved for
the deconvolved statistic `P_dec = (K^{-1})^{tensor k} P_hat` (variance
`<= 7/n`, so no spread hypothesis), under `U >= L` and with the
general-`delta` conversion at `C_0 = 2^63`; constants `G' = 2^23` and
`C_0 = 2^60` (the exact recomputation needs only `G' = 2^20`).
Proposition E's exact constants are `c2 = (3248/3600)^2/16` and
`V_0 = L c2`; Proposition H's boundary is `L >= 2172`; the §5.1 chain
carries the `1/L`; Theorem F's KEY-L consistency needs `Dmax`/`PER-S` and
has factor `1/h`. O7 remains **OPEN**; E27 keeps its label.

**Independent re-audit (2026-12-13, not merged).** The note above was
re-audited in [psound-crosslength-reaudit-506.md](psound-crosslength-reaudit-506.md)
with independent exact verifier
`verify_506_psound_crosslength_reaudit.py` (52 checks).
**Theorem D as repaired in `3a21e718` (no spread hypothesis) is
refuted**: its Bernstein exponent inserts the mean variance `7/n` as
the per-read variance, double-counting `n`; the correct exponent
scales like `G'u/L`, hiding a factor `L`, and the explicit family
`S = A^{2L}C^{2L+1}`, `w = A^9`, `L >= 402653184`, `u = 3`, `g = S`,
`n >= max(C_0 N*, G'L^3*3)` satisfies every other hypothesis while
`Pr[accept] <= 55/64 < 7/8` (Paley-Zygmund; the two-run truth is off
the spread slice). The repair R-8 (applied on the re-audit branch)
restores the spread hypothesis `max_w Q_S(w) <= 1/L`: Theorem D then
passes with the correct one-case exponent `>= G'u/960`, `G' = 2^23`
(`2^20` also suffices), `C_0 = 2^60` (`2^63 >= 5*2^60` for general
`delta`), `U >= L`, worst-case `O(nL)` including the deconvolution
and the `U < L` dispatch. Lemma C's statement stands (proof chain
repaired by Minkowski); Lemma A, B2, B3, Theorem F (R-4), Proposition E
(R-5: `Delta = 3248/3600`, `c2 = Delta^2/16`, `V_0 = L c2`), Proposition G,
Proposition H (R-6: boundary `L >= 2172`) and Section 5.1 (R-7: the
`1/L`) all PASS independently. What remains open after R-8:
completeness in the `U < L` branch beyond the rigid `R1` slice
(Remark D3, at the merged `Psi^sharp` constants `2^203`/`2^206`);
candidates with an identical consecutive `k`-gram spectrum (not
separated; existence of primitive cross-length pairs at `L >= 9` for
all `k <= 9` open); any variance-efficient check without spread at the
`C N*` scale (the two-run obstruction is exact for the raw and
deconvolved `k`-mer statistics analysed here, not a benchmark lower
bound); KEY-L positivity at `|g| > L`; and the general Chernoff
conversion. O7 remains **OPEN**; E27 keeps its label.

**Independent audit, pass with repairs (2026-12-13).** The note
[psound-nonspread-506.md](psound-nonspread-506.md) (verifier
`verify_506_psound_nonspread.py`) was audited in
[psound-nonspread-audit-506.md](psound-nonspread-audit-506.md) with
independent exact verifier `verify_506_psound_nonspread_audit.py`
(43 exact checks, no shared code): **PASS with repairs R-Z1..R-Z3,
R-N1..R-N2, R-S1..R-S2** (applied in the note). What is now proved:
(i) the studentised deconvolved check `Psi_Z` is complete for every
truth (spread or not) whenever `h <= U` — in particular at
`n >= C_0 N*` with `U >= L` via (U-disp) — with no `L`-dependent
constant (Theorem Z(a), repaired; the shipped "every `n`" form fails
at `U = 9 < h = 12` by the length header); sound under the explicit
noncentrality condition (Theorem Z(b)); and the spread hypothesis
implies that condition at `C N*` with `U >= L`, `m <= U` (Corollary Z2,
repaired: each term at most half of `sqrt(G'u/(nL))`, `G' = 2^23`,
`C_0 = 2^60`); (ii) at `L = 9`, `S = CCAACCCCCCCC` (`h = 12`, in
`C_506(L)` for `L = 9,10,11,12`, confirmed by brute-force Parikh
enumeration) and primitive `g = CCAACCCCCCCCAACCCCCCCCCC` (`m = 24`)
have `D(g) = 2D(S)` and **identical read laws `q_S = q_g`** (recomputed
exactly over all `4^9` read words), so no read-based statistic separates
them and, when `m <= U`, `Psi_cross`/`Psi_Z` accept `g` exactly when
they accept `S` (Theorem N, repaired). The audit confirms `g` is not in
`C_506(9)` (its width-9 fibre contains `[S^2]`), `N*(B,9,delta)` is
finite, and no merged statement is broken (nstar8 Prop. 4.1/(US),
nstar6, X5, Theorem D, `Psi^sharp`/`Psi_long`, B3 all range over class
pairs or `|g| = L` candidates; O5 and O8 are unaffected). What remains
open is exactly: separation of identical-9-spectrum cross-length
candidates (must be candidate-side; R1/fibre gates are incomplete on
named truths), `U < L` completeness, KEY-L positivity at `|g| > L`,
the general Chernoff conversion, and general soundness of `Psi_Z`
beyond the spread slice. O7 remains **OPEN**; E27 keeps its label.

**Noncentrality refuted; identical-read-law pairs characterised, audited
(2026-12-13).** The note [psound-noncentral-506.md](psound-noncentral-506.md)
(verifier `verify_506_psound_noncentral.py`) was audited in
[psound-noncentral-audit-506.md](psound-noncentral-audit-506.md) with
independent exact verifier `verify_506_psound_noncentral_audit.py`
(108 exact checks, no shared code): **PASS with repairs R-1..R-4**
(applied in the note; census corrected to `147` at `L = 2`, quantifier
order `forall C exists B` made explicit, `N*`-finiteness argument
completed). What is now proved: (i) at `L = 10`, `S = A^15 C` (`h = 16`,
non-spread, in `C_506(10)`) and primitive `g = A^22 C A^8 C` (`m = 32`,
also in `C_506(10)`, both memberships by Parikh and Euler enumeration)
have identical normalised 9-spectra but different read laws
(`6/16 != 13/32` at `A^10`), so for every fixed `C > 0` (choosing `B`
large via `X5(2)`) `Psi_Z` accepts `g` under `S` with probability
`>= 7/8` at `n >= C N*(B,10,1/8)`: Theorem Z(b)'s noncentrality condition
fails identically (gap `0` at every width-9 coordinate) for a non-spread
truth (**REFUTED for `Psi_Z`**; Theorem Z(b) itself and Corollary Z2 are
unaffected); (ii) for every `L`, distinct-length words with identical read
laws satisfy: the longer word is never in `C_506(L)`, and if the shorter
is then `m = b h` and `D(g) = b D(S) = D(S^b)` (Theorem R); such pairs
exist for every `L >= 2` (Theorem E, two-run scaled blocks); no
in-class pair exists, `N*` is finite, and no merged statement is broken
(nstar8 Prop. 4.1/(US), nstar6, X5 items 1--4, Theorem D,
`Psi^sharp`, B3 all range over class pairs or `|g| = L`); the exact census
(binary, `h <= 12`) has longer-in/both-in counts `0` throughout;
(iii) consequently `Psi_Z` with the width-`L` fibre gate `Phi_L` is
complete but unsound on the pair in (i), and every factored check
(candidate-only complete predicate and width-9 event through `m <= U` and
`P_g^{(9)}`) is **OBSTRUCTED** by the same pair. What remains open is
exactly: a beyond-width-9 check with uniform `C·N*` noncentrality
against width-9-identical class candidates (or an exact width-`L`
obstruction), an `O(nL)` decision for `Phi_L`, `U < L` completeness
beyond the rigid slice, KEY-L positivity at `|g| > L`, and the general
Chernoff conversion. O7 remains **OPEN**; E27 keeps its label.

**Width-L studentised support checks: complete, but obstructed at
`C·N*`; a polynomial `N*` upper bound; audited (2026-12-13).** The note
[psound-wide-506.md](psound-wide-506.md) (verifier
`verify_506_psound_wide.py`) was audited in
[psound-wide-audit-506.md](psound-wide-audit-506.md) with independent
exact verifier `verify_506_psound_wide_audit.py` (6841 exact checks, no
shared code): **PASS with repairs R-W1..R-W8** (applied in the note and,
for the affected constants, its verifier: the inverse-kernel diagonal is
`59/56`, not `15/14`; `N*` is an infimum so `X5(2)` gives
`N*(32,10,1/8) >= 131072/21875`, not `>= 6`; Proposition 3.1's proof
needs the `m <= U` header case; `u = 3` is now named; the same-length
`p_S != p_T` step no longer cites cross-length (N8-4.1); the `L = 5`
census witness is aligned; the lag-marginal remark is labelled
heuristic). What is now proved: (i) `N*(B,L,2^-u) <= 4 B^4 (B+u)` for all
`B >= L >= 2`, `u >= 3` (Lemma Upoly; TV `>= 14/(15B^2)` from the audited
nstar8 support/collapse lemmas plus an ML union bound over `~4^B`
classes; strictly weaker than the open `X5(5)`); (ii) the studentised
width-`L` support-restricted checks `Psi_W` (deconvolved) and `Psi_N`
(noisy) are **complete for every truth with `h <= U`** (Theorems W(a),
N(a), no spread hypothesis) and sound under their explicit
noncentrality conditions (W(b), N(b)); (iii) the audited `L = 10` pair is
rejected eventually by both checks (`n >= 13,484,419` resp.
`3,888,421`; header case repaired); (iv) **uniform noncentrality at
`C·N*` is REFUTED for `Psi_W`, `Psi_N` and `Psi_W and Phi_L`**: on
`S_L = A^(L+5) C` vs primitive `g_L = A^(L+12) C A^(L-2) C` (both in
`C_506(L)` for every `L >= 10`, `S_L` non-spread, identical normalised
9-spectra, width-`L` gap exactly `1/m` at `A^L`), for every fixed `C > 0`
there are `L`, `B = 2L+12` and `n >= C N*(B,L,1/8)` at which both checks
accept `g_L` with probability `>= 7/8` (Theorem Obstruction; quantifiers
`forall C exists L,B,n`, the exact negation of the target's uniform
constant); (v) `Phi_L`'s Lemma-A local branching conditions are
necessary on the `h <= 12` binary census but **not sufficient**
(`AACACC` at `L = 2,3`, `AAACAACC` at `L = 4`, `AAACAACAC`/`AAACACAAC` at
`L = 5`); (vi) at the target scale `U < L` reduces (mod `X1'(3)`) to
`B = L = h`, where both checks' length headers reject the truth itself.
This is an obstruction of the two named width-`L` checks, **not** a
benchmark lower bound: lag-aggregated marginals are not ruled out (the
both-`C` lag-`(L-1)` pair marginal has exact noisy gap `Theta(1/L)` at
variance `O(1/L)`, a heuristic separation). What remains open is exactly:
a beyond-width-9 check with uniform `C·N*` noncentrality (aggregated lag
marginals, or a likelihood-ratio test against a best competitor of
another length) with an `O(nL)` implementation, an `O(mL)` decision for
`Phi_L`, `U < L`/`B = L` slice completeness, KEY-L positivity at
`|g| > L`, the general Chernoff conversion, and `X5(5)`/uniform `(US)`.
O7 remains **OPEN**; E27 keeps its label.

**Lag-aggregated marginals: exact blindness below span `L`, top-lag
separation, order-3 obstruction; audited (2026-12-13, not merged).** The
note [psound-lag-506.md](psound-lag-506.md) (verifier
`verify_506_psound_lag.py`, 27174 exact checks) was independently audited
in [psound-lag-audit-506.md](psound-lag-audit-506.md) with independent
exact verifier `verify_506_psound_lag_audit.py` (19082 exact checks, no
shared code): **PASS with repairs R-L1..R-L4** (Corollary Blind restated
in terms of span, not coordinate count; the `s^2` lower bound added to
Lemma Lag1; the §5.2 proof sentence replaced by the acceptance-event
argument; verdict item 3 relabelled as a sub-requirement). What is now
proved: (i) `Psi_lag` (all 16 pair cells at each lag of a finite set `K`,
studentised, header `L <= m <= U`) is complete for every truth with
`h <= U` (Theorem Lag-a), sound under an explicit noncentrality condition
(Theorem Lag-b), and worst-case `O(nL)` for `|K| = O(1)`; (ii)
`D_k(g_L) = 2 D_k(S_L)` for every `1 <= k <= L-1` and
`|g_L| = 2|S_L|`, so every read marginal of span `<= L-1` is identical
under `S_L` and `g_L` at any `n`, and the minimal span is exactly `L`
(Lemma Blind; the minimal coordinate count is `2`, so "order" must be
read as span); (iii) the top lag `k = L-1`, cell `CC`, has exact
`q_S = (L+118)/(3600(L+6))`, `q_g = (L+1686)/(3600(L+6))`, gap
`98/(225(L+6))`, and the family is rejected at `n >= 2^43 N*`, and at
`2^60 N*` together with completeness for `S_L` (Theorem TopLag); the
audited `L = 10` pair is rejected for every `n >= 1` (Theorem
AuditedPair); (iv) uniform `(P-sound)` of any lag-pair check is
**OBSTRUCTED**, both over all wrong candidates (cross-length `AACACC` vs
`AACAACCACACC` at `L = 4`) and over class candidates only (same-length
both-in-class `AACACC` vs `AACCAC` at `L = 4,5`), by pairs with identical
lag-pair marginals at every lag and first differing marginal at order 3.
This **corrects** the earlier heuristic remark in this leaf and in
psound-wide §4.3 that the lag-`(L-1)` marginal has per-read variance
`O(1/L)`: the per-read variable is a single indicator, so its variance is
`Theta(1)` (exact `q(1-q) -> 3599/12960000`), and separation comes from
the header `m <= U`, not from within-read averaging. This is not a
benchmark lower bound and does not rule out triple or higher marginals.
What remains open: uniform `C·N*` noncentrality of a complete `O(nL)`
beyond-width-9 check (triple marginals are the first untested order), the
general `delta` conversion, `O(mL)` for `Phi_L`, `U < L`/`B = L`
completeness, KEY-L positivity at `|g| > L`, and `X5(5)`/uniform `(US)`.
O7 remains **OPEN**; E27 keeps its label.

**Triple marginals: exact top-triple separation, an explicit sound class,
and an order-4 obstruction; audited (2026-12-14, not merged).** The note
[psound-triple-506.md](psound-triple-506.md) (verifier
`verify_506_psound_triple.py`, 2873 exact checks; 2877 with
`--extended`) was independently audited in
[psound-triple-audit-506.md](psound-triple-audit-506.md) with independent
exact verifier `verify_506_psound_triple_audit.py` (13531 exact checks;
13535 with `--extended`; no shared code): **PASS with repairs R1-R7**
(applied in the note and, for the affected block, its verifier: `q_g`
must be the *noisy* candidate marginal `K^{tensor 3} p_g` (R5), otherwise
Theorem Tri-a is false; the `mx L` step in TriClass is off by `L` (R2);
the `B = L` half of TriClass is not proved by `X5(3)` but is true because
`U < L` makes the header reject and `U >= L` forces
`n >= G' L^3 u >= n_0` (R3); `|T| = 1` and `J in T` are needed (R4);
`L >= 3`, `|S| <= B` and the `q_S`-difference numerator `6328` are minor
repairs (R1, R6, R7)). What is now proved: (i) `Psi_tri` (all 64 cells per
lag triple, studentised noisy within-read counts, header `L <= m <= U`) is
complete for every truth with `h <= U` (Theorem Tri-a), sound under an
explicit noncentrality condition (Tri-b), and worst-case `O(nL)` for
`O(1)` triples; (ii) on the two-run family at the top triple
`J = (0,1,L-1)`, cell `(C,A,C)`, the exact noisy values are
`q_S = (57L+6670)/(216000(L+6))`,
`q_g = (57L+96046)/(216000(L+6))`, gap `931/(2250(L+6))` (re-derived
independently for `L = 10..300`), and the family is rejected at
`n >= 2^15 N*`, with completeness at `2^60 N*` (Theorem TriLag);
(iii) at one separating cell with `q_S <= 1/400`, gap `>= 931/(4500L)`
and `|T| = 1`, `(P-sound)` holds at `2^23 N*` for `B > L` and at
`2^35 N*` for `B = L` (the latter in fact at every `n`; Theorem Tri-c,
Corollary TriClass); the class contains the family for every `L >= 10`;
(iv) the four order-3 pairs of psound-lag §5.1 are rejected at `2^17 N*`
(Theorem TriPairs; all 64 cells rechecked); (v) **OBSTRUCTED**: the
both-in-class pair `S = AAACAACCCACC`, `g = AAACCACCCAAC` (`L = 6,7`, in
fact in class with identical triple profiles for every `L = 6..12`) has
identical marginals at every lag triple and differs at order 4
(`1/12` vs `1/6` at `(0,1,2,4)`, pattern `CCAC`), so no triple-marginal
check can be both complete for the truth and uniformly `(P-sound)`
(Theorem TriObs; the theorem does not rule out order-4 or growing-order
checks or every `O(nL)` method). What remains open is exactly: order-4
marginals and beyond, uniform `C·N*` `(P-sound)` beyond the explicit class,
cross-length pair-marginal separation (census only; the audit's extra
`L = 9, h <= 12` census has no cross-length collision), `O(mL)` for
`Phi_L`, `U < L`/`B = L` completeness, KEY-L positivity, and
`X5(5)`/uniform `(US)`. The audit also records that merged psound-lag §2.1
has the same `q_g` definition defect; it recommends repairing it in a
future packet. O7 remains **OPEN**; E27 keeps its label.

**Further partial result, audited in [b-gt-l-audit-506.md](b-gt-l-audit-506.md)
(2026-12-15, `B > L` packet).** The note
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0. Result attacks this leaf on
the `B > L` slice with a length-`h` accepting certificate (a check that
accepts candidates `g` of any length `L <= |g| <= U`, not only `|g| = L`).
Proved there, not independently audited: the normalized order-`k` spectrum,
`k = min(9,L)`, is recovered to within `1/(4U^2)` uniformly in the truth
length `h in [L,U]` (Lemma A; variance upper bound
`(1/n)((2k-1)alpha^{2k}/(L-k+1)+D_w/h)`, not an equality,
and the promise supplies exactly `G U^4 ti <= nL` and `U >= h`), hence the
exact rationals `D_w/h`, their support and `h_min = lcm` of denominators are
exact (Corollary B); and the width-`k` certificate `Psi_k` that rejects `g`
when some window `w` of `g` has `|p_hat_w - D_w(g)/m| > 1/(4U^2)` is
deterministic, length-blind, worst-case `O(nL)`, accepts candidates of every
length `L <= m <= U`, and at `C_0 N*(B,L,2^-u)`, `C_0 = (4/3)G/c_B`, with
`B > L` decides exactly whether `p_k(g) = p_k(S)` (Theorem C, in its
stated range `u <= 64`, `L <= 1.6 x 10^6`). It does not
conclude `g in [S]`: the audited pair `S_L = A^(L+5)C`,
`g_L = A^(L+12)C A^(L-2)C` of psound-wide §4.2 is both in `C_506(L)` with
`p_k(g_L) = p_k(S_L)` for every `k <= L-1` (psound-lag §0 Lemma Blind), so
width `<= L-1` is blind on it and the first separating span is exactly `L`.
The remaining statement (Lemma W there) is exactly a span-`L` check whose
variance at `C N*` is below `lcm(h,m)^{-2}`. O7 remains **OPEN**; E27 keeps
its label.

**Span-`L` piece attacked; exact second moment pinned, pair separated,
restricted families obstructed; audited in
[b-gt-l-lemmaw-audit-506.md](b-gt-l-lemmaw-audit-506.md) (2026-12-15, `B > L`
packet).**
The note [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) (verifier
`verify_506_b_gt_l_lemmaw.py`, 19,870 exact checks) attacks Lemma W's
span-`L` decision directly. Proved there: (i) for the deconvolved width-`L`
statistic `T_w`, `E[T_w^2] = (1/h) sum_r V^{match(r,w)} U0^{L-match(r,w)}`
with `V = 3307/3136`, `U0 = 59/3136`; the pair's width-`L` spectra differ at
exactly four coordinates (`A^L: 6/13`, end single-`C`: `1/1` each,
`CA^(L-2)C: 0/1`), each gap exactly `1/m = 1/lcm`, and every separating
coordinate has `Var(T_w) = Theta(V^L)` under either truth (`c_w =
(U0/V), (U0/V)^2, (U0/V)^3`): the width9 §5 `2`-sigma threshold improves
from last holding `695` to last holding `670` (`696 -> 671` as first failing
`L`) at `C = 2 x 10^15`; (ii) the pair **is** separated at `C N*` by
noisy span-`L` order-2 (pair `(0,L-1)`, cell `CC`, gap `98/(225(L+6))`,
variance `Theta(1)`) and order-3 (triple `(0,1,L-1)`, cell `CAC`, gap
`931/(2250(L+6))`) marginals: simple-vs-simple midpoint separation at
`2^20 N*` by explicit Bernstein constants proved there, and the audited
studentised `Psi_lag`/`Psi_tri` forms at `2^43`/`2^15` (rejection) and
`2^60` (completeness); LLR separates statistically (`KL = Theta(L^{-2})`
per read via the pair event) but has no proved `O(nL)` implementation
(naive `O(nmL)`); (iii) **exact restricted obstruction in general**: no
span-`<L` check (blind on the pair at every `n`), no order-`<=2` check
(blind on both-in-class `AACACC`/`AACCAC` at `L = 4,5`, verified finite
with exhaustive fibres), no order-`<=3` check incl. all triple aggregates
(blind on both-in-class `AAACAACCCACC`/`AAACCACCCAAC` at `L = 6,7`, first
difference at order 4, verified finite), and no studentised width-`L`
coordinatewise check (`Psi_W`/`Psi_N`, audited obstruction) can be Lemma W.
Lemma W remains **OPEN** in general (adaptive order `>= 4`, a global
`O(nL)` LLR-type algorithm, or a variance-efficient span-`L` functional are
the named remaining routes; a fixed-order-`r` conjecture for all `r` is
labelled unproved). O7 remains **OPEN**; E27 keeps its label.

**Reflection identity and order-4 census; audited in
[b-gt-l-lemmaw2-audit-506.md](b-gt-l-lemmaw2-audit-506.md) (2026-12-15,
`B > L` packet).** The note [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md)
(verifier `verify_506_b_gt_l_lemmaw2.py`, 544,211 exact checks) continues
the span-`L` attack on this leaf. Proved there (elementary): Theorem R, the
reflection identity `E_w[J,u] = E_{rev w}[J',rev u]` and
`counts_J(rev w)[p] = counts_{J'}(w)[rev p]`, hence Corollary R1: every
check whose shape family is closed under reflection and whose statistic is
invariant under pattern reversal is blind on `(w, rev w)` at every order at
once, and for every `r` there is a pair matching all order-`<=r` moments at
reflected shapes (the invariance is needed: without it a full-window
profile check separates chiral `w` from `rev w`). The reflection identity
is half of the reason the accepted order-2/order-3 obstruction pairs exist:
both are reversal pairs (verified finite, with first differences at
`J = (0,1,3)` and `(0,1,2,4)`), their full marginal agreement being an
extra self-symmetry. Whether that recurs at higher orders is a heuristic,
so they neither support nor refute the order-must-grow conjecture. Verified finite: for `h = 4..14`, `L = 4..min(h,8)`, over all
primitive binary necklaces with pairwise distinct `(L-1)`-windows, the full
order-`<=4` moment vector is injective (largest instance `h = 14, L = 8`,
877 words, all distinct), so no order-4-blind pair -- reversal or not --
exists there; the vector is already non-injective without the distinct-
window restriction (`h = 8, L = 4`), and the census does not cover words
with repeated windows. NumPy runs at larger `h` (up to 24) and a quaternary
necessary screen at `h = 12, 13` found no collision (evidence, not
shipped). No order-4 obstruction is found, so the fixed-order-`r = 4`
failure is neither proved nor refuted; the `r = 4` conjecture of the
previous packet remains labelled unproved. O7 remains **OPEN**; E27 keeps
its label.

**Order-4 census gap closed on the repeated-window regime; conditional
same-length separation, cross-length and runtime obstructions; audited in
[lemmaw4-audit-506.md](lemmaw4-audit-506.md) (2026-12-15, `B > L` packet).**
The note [lemmaw4-506.md](lemmaw4-506.md)
(verifiers `verify_506_lemmaw4.py`, 68,993 exact checks in ~1 min, and the
separate long search `search_506_lemmaw4.py`) closes the census gap left
above. Proved there: (i) Theorem L4: at `L <= 4` no both-in-class pair
(same or cross length, any `h`) has equal normalised order-`<=4` moment
vectors — Walsh inversion recovers the normalised `D_L` law, and the
cross-length case is discharged by the audited Theorem R of
psound-noncentral (identical read laws force the longer word out of class);
(ii) verified finite: over all primitive binary necklaces (repeated
`(L-1)`-windows allowed) with `h <= 18` (`L = 5..12`, shipped verifier) and
`h <= 20` (long search, `L = 5..12`), no normalised order-4 moment class
contains two `C_506(L)` members — so unlike orders 2 and 3, no explicit
both-in-class pair obstructs order-`<=4` marginal checks on this range
(binary alphabet; quaternary injectivity remains open beyond the earlier
screen). Quantitative step (2), proved there conditional on injectivity at
the instance: on the binary same-length class (`B > L`) the order-4 check
separates at `C N*` with `C = 3 x 10^6` (parity gap `2/h`, channel
eigenvalue `14/15`, Bernstein; theorem S). Named obstructions, also proved
there: the full-family check is not `O(nL)` (`Theta(L^3)` shapes — an
`O(nL)` version needs `O(1)` candidate-chosen shapes, Lemma W route (a),
still open), and cross-length uniformity loses exactly a factor `L`
(integrality gap `1/lcm(h,m)` against the `B^4/L` scale of `N*`; estimator-
blind `lcm`; the bound is attained in scale by the two-run family at gap
`4/lcm`, `L = 6..11` verified). Lemma W remains **OPEN**; O7 remains
**OPEN**; E27 keeps its label.

**`O(1)` candidate-chosen shapes obstructed at every fixed budget;
audited with repairs (2026-12-15, `lemmawa` packet; audit paragraph
below).** The note
[lemmaw-shapes-506.md](lemmaw-shapes-506.md) (verifier
`verify_506_lemmaw_shapes.py`, 350 exact checks) answers Lemma W route
(a) negatively for candidate-only shape selection. Proved there
(Theorem OBS, same-length counting over simple binary necklaces, which
lie in `C_506(L)` by the de Bruijn-cycle argument): for every fixed
`q >= 1` and all `L >= L_0(q)` (exact integer thresholds verified for
`q = 1..6`: `L = 53, 104, 154, 205, 255, 306` at `m = L^2`) there is a
length-`m` class candidate `g` such that every set `F` of at most `q`
order-`<=4` shapes admits a distinct length-`m` class truth `S` with
identical pattern profiles at every shape in `F` — noisy gap exactly
`0` per shape and identical acceptance event for factored checks, so
every complete factored `q`-shape check accepts `g` under `S` with
probability `>= 1 - 2^-u`, violating rejection. This defeats every
deterministic candidate-only (including most-extreme-profile/moment and
structure-certified) selection of at most `q` shapes; it does not
defeat read-dependent shape selection, shape counts growing with `L`,
order `>= 5`, span-`L` statistics, or `L < L_0(q)` (at `L <= 4` the
full family has `<= 15` shapes; Theorem L4 above). Cross-length is
unchanged: the audited factor-`L` `lcm` obstruction (estimator-blind
`lcm` despite `h_min | h`) still applies, but the same-length
obstruction already refutes route (a). Verified finite named-rule
defeats at `L = 8`, `m = 16` (extreme-profile, extreme-moment, fixed
`(0,1,2,3)`, lag `(0,7)`) with exact noisy-marginal equality are in the
verifier. Lemma W route (a) candidate-only is closed negatively (for
this check class; no general lower bound); Lemma W remains **OPEN**
via data-adaptive/growing-order/span-`L` routes; O7 remains **OPEN**;
E27 keeps its label.

**Independent audit (2026-12-15, `lemmawaaudit` packet).**
[lemmaw-shapes-review-506.md](lemmaw-shapes-review-506.md) (verifier
`verify_506_lemmaw_shapes_audit.py`, 11,433 exact checks, no shared
code): items 1, 2 and 4 **PASS with repairs**; item 3 **FAIL as written,
repaired** (the identical-joint-law sentence is false — exact
counterexample at `L = 5`, per-read joint TV `5488/16875` with equal
per-shape marginals; the acceptance conclusion is restored for factored
checks by the function-identity argument, and the independent-
randomized claim is restricted to deterministic rules as in Lemma W).
Repairs R-A1–R-A5 are applied in the note and its verifier; thresholds
`L = 53, 104, 154, 205, 255, 306` recompute exactly under the repaired
condition (i) `L^8 <= 2^{L-3}`, with persistence to all larger `L`.
Lemma W route (a) candidate-only factored checks remain closed
negatively; Lemma W and O7 remain **OPEN**; E27 keeps its label.

**Independent re-audit (2026-12-15, `lemmawareaudit` packet).**
[lemmaw-shapes-reaudit-review-506.md](lemmaw-shapes-reaudit-review-506.md)
§0. Verdicts (verifier `verify_506_lemmaw_shapes_reaudit.py`, 8,564 exact
checks, no shared code) re-audited the R-A1-R-A5 repairs of the entry
above. AUDIT-STATUS: <<items 1 and 3 **PASS**; item 2 **FAIL as written**
(equal per-shape profiles do not give equal acceptance - exact factored
check at L = 5; repaired by the joint-profile count, thresholds
53/104/257/1155 for q = 1..4); item 4 **PASS with repair** (AUDIT-STATUS
added; Lemma W and O7 stay OPEN)>>. The `L = 5` joint-law counterexample
recomputes exactly (per-read joint TV `5488/16875`); the persistence
repair and condition (i) `L^8 <= 2^{L-3}` are correct and the thresholds
`53, 104, 154, 205, 255, 306` are exact (condition (iii) is the binding
one); the marginal-to-acceptance step needed a common shape set and is
false in general, so the factored-check consequence is stated at the
joint-profile thresholds `L_0^joint(q) = 53, 104, 257, 1155` for
`q = 1..4` (note §3 correction R-B1). Nothing is upgraded: Lemma W and O7
remain **OPEN**; E27 keeps its label.

**Independent second re-audit (2026-12-15, `lemmawareaudit2`
packet).**
[lemmaw-shapes-reaudit2-review-506.md](lemmaw-shapes-reaudit2-review-506.md)
§0. Verdicts (verifier
`verify_506_lemmaw_shapes_reaudit2.py`, 6,031 exact checks, no
shared code) re-audited the R-B1 joint-profile repair.
AUDIT-STATUS: <<items 1 **PASS**; item 2 **PASS with repairs**
(joint-profile form correct for the factored deterministic class as
defined in note §0 - equal joint profiles on the union give equal
acceptance; joint persistence condition (iii_J) made explicit,
R-C2); item 3 **PASS with repairs** (thresholds 53/104/257/1155
recompute, failure at L0-1, persistence via (iii_J); middle-factor
wording corrected, R-C1; no explicit q>=5 value); item 4 **PASS
with repairs** (superseded markers and O7 AUDIT-STATUS added; Lemma
W and O7 stay OPEN)>>. This supersedes the factored-check sentence
of the `lemmawa` paragraph above for the general factored class
(joint thresholds; finiteness only for `q >= 5`). Nothing is
upgraded: Lemma W and O7 remain **OPEN**; E27 keeps its label.

**Read-dependent shape selection attacked; counting obstruction does not
extend statistically, `L <= 4` DNA separation proved (2026-12-15,
`o7adapt` packet).** The note
[lemmaw-adaptive-506.md](lemmaw-adaptive-506.md) (verifier
`verify_506_lemmaw_adaptive.py`, 968,981 exact checks) formalises the
two-batch adaptive `q`-shape class (batch 1 chooses shapes
deterministically from `(g, R1)`, batch 2 is a factored test; `O(nL)`
total, length-blind) and proves: (i) Theorem A — the all-moments
adaptive selector (`q = 1`) identifies a coordinate with true noisy gap
`>= gamma/2` whenever the full order-`<=4` family separates at scale
`gamma` satisfying `3 n1 gamma^2/160 >= (ti+1) ln 2 + ln(2 N_tot)`
(Bernstein, audited form), so the Theorem OBS union bound does not
extend statistically to read-dependent rules (the pools `P_F` for
different `F` need not share a partner, and a decode-style selector
steers `F` using batch-1 information correlated with the truth); the
selector costs `Theta(n1 L^3)` time and `Theta(L^3)` aggregate words
(audited materialisation bound), so an `O(nL)` selector at general `L`
remains open (no general lower bound; sketching not ruled out);
(ii) Theorem B — at fixed `L in {2,3,4}`, for all DNA both-in-class
pairs (same and cross length), uniformly in `B > L` and
`0 < delta <= 1/8`, the two-batch adaptive check (`q = 1`, batch 1
selects the largest-deviation full-window pattern among `4^L <= 256`,
batch 2 tests it) is complete and sound at `n >= 10^30 N*` in
worst-case `O(nL)`, via the DNA Theorem L4D (no both-in-class pair at
`L <= 4` shares a normalised `D_L` law; from audited Theorem R), the
integrality gap `>= 1/lcm(h,m) >= 1/(BU)`, the channel contraction
`(14/15)^L/2^L`, and the imported `N* >= c_B B^4 t/L` (`c_B > 1/60000`);
the cross-length factor `L <= 4` is absorbed into the fixed-length
constant, while the general-`L` factor-`L` obstruction (audited
lemmaw4 §4.4) is unchanged. Excluded, honestly: the `B = L` slice,
candidates outside `C_506(L)` (profile-equal out-of-class candidates
exist by Theorem E, verified finite at `L = 2`; they need a
candidate-side gate), injectivity at general `L`, and any uniform-in-`L`
constant. Lemma W remains **OPEN**; O7 remains **OPEN**; E27 keeps its
label.

**Independent audit (2026-12-15, `o7adaptaudit` packet).**
[lemmaw-adaptive-506-review.md](lemmaw-adaptive-506-review.md) §0.
Verdicts (verifier written for the audit,
[verify_506_lemmaw_adaptive_audit.py](verify_506_lemmaw_adaptive_audit.py),
999,923 exact checks, no shared code): AUDIT-STATUS: <<items 1 **PASS**; item 2 **PASS with repairs** (R-A1: the (B2) batch-2 exponent was `(ti+1) ln 2` with `ti/(ti+1) >= 3/4`; the correct sufficient condition is `(ti+2) ln 2` with `ti/(ti+2) >= 3/5`, weaker than (B1), so the theorem is unaffected); item 3 **PASS**; item 4 **PASS** (968,981 exact checks reproduce; gap-map verifier OK; block [G] checks endpoints only, full linear forms rechecked in the audit verifier, 999,923 exact checks)>>.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Order-4-blind in-class pairs exist at large `L`; Theorem-A-kind
selectors impossible at any runtime, coordinate-query identification
costs `omega(nL)` (2026-12-15, `o7select` packet).** The note
[lemmaw-select-506.md](lemmaw-select-506.md) (verifier
`verify_506_lemmaw_select.py`, 2,917 exact checks) resolves the
injectivity residue left open above: (i) Theorem Blind — for every
`L >= 32` there are same-length DNA words `S, g` of a prime length
`h in (2^{L-2}, 2^{L-1})`, both in `C_506(L)` (distinct `(L-1)`-windows;
union bound over the `4^{-(L-1)}` window-collision probability at prime
length plus Bertrand), in distinct rotation classes, with identical
normalised order-`<=4` profiles (`gamma = 0`): the order-`<=4` profile
map is not injective at general `L` (true for `L <= 4` by Theorem L4D,
open for `5 <= L <= 31` at general `h`; the audited binary census
`h <= 20` is unaffected, the new pairs have `h = Theta(2^L)`).
(ii) Theorem Imp-F — no check in the precisely defined class `F_A(q)`
(arbitrary deterministic batch-1 selection of `<= q` coordinates,
length header, conjunctive batch-2 per-coordinate threshold test with
the Theorems A/B per-coordinate completeness bound `2^{-ti-1}/q`)
satisfies same-length Lemma W soundness at general `L`, at any
selection runtime: on the blind pair (with `B = h > L` and `U >= B` at
large `n`) every selected coordinate has identical Bernoulli law under
both truths, so acceptance is `>= 1 - 2^{-ti-1} > 2^{-ti}`. A fortiori
no sketching/group-testing selector inside `F_A` proves Lemma W
same-length, and the `Theta(n1 L^3)` Theorem A selector fails on the
blind pair (`gamma = 0`); threshold-varying selection-encoding tests
outside `F_A` are explicitly not covered. (iii) Theorem QL — in the
stated deterministic oracle coordinate-query model (binary simple
pairs of length `L^2`, exact coordinate answers, cost `n1` per query),
identifying a separating shape needs `> L*floor(log2 L)` queries for
`L >= 4096` (OBS-style pool counting over coordinate sets plus a
zero-answer adversary), i.e. `omega(n1 L)` work; aggregate queries,
randomised trees and general word-RAM are outside the model. Lemma W
outside `F_A`/oracle-query access (span-`L`/width-`L`/growing-order or
likelihood statistics with uniform `C N*` bounds at `B` close to `L`,
including separating the blind pair via `D_L`), the `5 <= L <= 31`
injectivity range, randomised oracle lower bounds, and the
out-of-class candidate gate remain open. Lemma W remains **OPEN**;
O7 remains **OPEN**; E27 keeps its label.

**Independent audit (2026-12-15, `o7selectaudit` packet).**
[lemmaw-select-506-review.md](lemmaw-select-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_lemmaw_select_audit.py](verify_506_lemmaw_select_audit.py),
28,020 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS**; item 2 **PASS with repairs** (R2: `F_A` contains Theorem B exactly, but Theorem A's truth-dependent threshold `< gamma/4` is only a fixed threshold of clause (iii) when it is a function of `(g,x,n2,ti)` satisfying the per-coordinate bound, e.g. `tau_2` when `tau_2 < gamma/4`; the theorem is unaffected); item 3 **PASS with repairs** (R1: the correctness clause must exclude `S = [g]`, since no shape separates a truth from its own class; R3: the step from "the zero path has `> Q(L)` queries" to a realised input is now explicit); item 4 **PASS with repairs** (R4: the imported width-`L` variance base is `V = 3307/3136`, not `alpha^2 = (59/56)^2`, and the obstruction is the audited Theorem P3 item 4 for `Psi_W`/`Psi_N`); item 5 **PASS** (2,917 exact checks reproduce; independent verifier 28,020 exact checks, no shared code)>>.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Span-`L` outside `F_A`: same-length separation at exponential `B`
(including the Blind pair), studentised width-`L` obstruction near
`B ~ L` (2026-12-16, `o7span` packet).** The note
[lemmaw-span-506.md](lemmaw-span-506.md) (verifier
`verify_506_lemmaw_span.py`, 2,552 exact checks) proves: (i) Theorem
SpanPos — same-length Lemma W with read-dependent candidates for
`L >= 32`, `B > 2^{L-2}`, by a subsampled deconvolved width-`L`
coordinate check with fixed threshold `1/(4U)`, worst-case `O(nL)` for
all `n >= 1`; the Theorem Blind pair is separated exactly (population
gap `>= 1/h` at a support coordinate). (ii) Theorem SpanObs — the
studentised width-`L` coordinatewise classes SD/PD_c/SN/PN_c (containing
`Psi_W`/`Psi_N`; PD_c via the exact variance base `V = 3307/3136`) are
defeated at `B = 2L+12` near `B ~ L` at `n >= C N*` for every fixed
`C, c`, same-length and cross-length, by a typicality argument
(`Pdec(w) ≈ 0` at `n = poly(L)`). Cross-length Lemma W at general `L`
is not proved (same-length only in (i); the audited `lcm` obstruction
is unchanged). Lemma W in general and O7 remain **OPEN**; E27 keeps
its label.

**Independent audit (2026-12-16, `o7spanaudit` packet).**
[lemmaw-span-506-review.md](lemmaw-span-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_lemmaw_span_audit.py](verify_506_lemmaw_span_audit.py),
10,482 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (R-SPAN-2 dispatch arithmetic, R-SPAN-3 arbitrary-delta extension via (J8), R-SPAN-5 word-RAM runtime accounting; theorem SpanPos and the Theorem Blind gap `>= 1/h` are correct); item 2 **PASS with repairs** (R-SPAN-4 precise class definitions and Psi_W/Psi_N membership, R-SPAN-6 g'_L membership; obstruction at `B = 2L+12` for every fixed `C,c`, same- and cross-length, correct and not a general lower bound); item 3 **PASS with repairs** (R-SPAN-1: Lemma F2's `Var >= V^L/|x| - 1` holds only for `w in supp(p_x)`; false outside support with exact `L=100` counterexample; imports (J1)-(J8) at audited scopes); item 4 **PASS** (Lemma W general and O7 stay **OPEN**, cross-length Lemma W at general `L` not claimed, E27 label unchanged, no other leaf upgraded); item 5 **PASS** (packet verifier reruns `OK (2552 exact checks)` in about 7.6 s and tests stated claims; minor inert tautology in `find_L`; independent audit verifier 10,482 exact checks, no shared code)>>.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Progress, not a closure (2026-12-16, `o7near` packet; unaudited).** The
note [lemmaw-near-506.md](lemmaw-near-506.md) §0. Result (exact verifier
[verify_506_lemmaw_near.py](verify_506_lemmaw_near.py), 3295 exact checks)
attacks Lemma W near `B ~ L` outside `F_A` in the two width-`L`
coordinatewise classes with candidate-only subsets and
**read-independent** thresholds (class NF noisy, class DF
deconvolved). Theorem NearNF (proved there modulo audited imports):
**every** NF check fails Lemma W at `B = 2L+12` for every fixed `C` —
completeness forces `tau_w >= q_g(w)` on `T(g)`, and typically
`qhat(w) = 0` under any truth, so the check accepts the wrong
same-length candidate `A^(L+5)G` (and the cross-length two-run
candidate) under `A^(L+5)C` with probability `>= 7/8` at
`n >= C N*`; this extends Theorem SpanObs's SN/PN_c from studentised
floors to all threshold rules and refutes `p_g`-adaptive noisy
thresholds. Theorem NearDF: DF checks with any tested
`tau_w < p_g(w) - e^{-L/10}` fail completeness (hence every
`p_g`-scaled rule, e.g. `kappa p_g(w)`, `kappa < 1`, and Poisson-scale
studentisation, is refuted for completeness near `B ~ L`), and DF
checks with all `tau_w >= p_g(w) + e^{-L/10}` fail soundness (hence
SD/PD_c re-obstructed); inside-window DF separation is reduced to an
open far-conditional-mean (`mu`) condition, stated precisely there.
Positive part: the single-offset all-lags pair check `Psi_{lag1}`
(`O(nL)` for all lags, unlike the within-read averaged `Psi_lag`)
proves same-length Lemma W at `C1 = 8 x 10^13` (`5 C1` arbitrary
`delta`, `0 < delta <= 1/8`) on the order-2-separated class `H2^{sl}`
(pairs whose clean order-2 profiles differ; noisy gap
`>= 49/(225h)`), and cross-length on the explicit class
`lcm(h,m) <= Lambda` (sharp gap `1/lcm`, replacing psound-lag
Section 6's lossy `1/(hm)`), with the `h_min` sufficient condition
`h_min >= sqrt(60000 K_* L z0/(C1 u))` under width-9 agreement; the
`lcm > Lambda` cross-length residual and the DF window stay open.
Lemma W in general and O7 remain **OPEN**; E27 keeps its label.

**Independent audit (2026-12-16, `o7nearaudit` packet).**
[lemmaw-near-506-review.md](lemmaw-near-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_lemmaw_near_audit.py](verify_506_lemmaw_near_audit.py),
154303 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (R-NEAR-1: the SpanObs subsumption is narrowed to candidate-only subsets - SpanObs also allows read-dependent subsets, which are outside NF; Theorem NearNF itself, its completeness forcing and the 7/8 soundness failure, is correct); item 2 **PASS with repairs** (Lemma DF-small and DF-large correct; R-NEAR-2: the trichotomy misses mixed thresholds - a threshold above the window is inert on the far event and does not by itself fail soundness, so the necessary form is tau_w >= p_g(w)-e^{-L/10} for all tested w with at least one in-window threshold; R-NEAR-3: the mu-condition is sufficient by Hoeffding and necessary only up to constants, and §0's 4 disagreed with §3.3's 2 sqrt(32); the exact constant is open); item 3 **PASS with repairs** (R-NEAR-4: H2^{sl} must require a differing profile at a tested lag k in [1,L-1]; R-NEAR-5: h_min >= 1 simplifies (HMIN) only at moderate L (L z0/u <~ 5 x 10^5), not in the huge-L obstruction range; runtime O(nL), the C1 = 8 x 10^13 / 5 C1 delta-uniform bounds, the 1/lcm gap and the h_min threshold are correct); item 4 **PASS** (imports (J1),(J3)-(J6),(J8),(J10),(J11) at their audited scopes; width-9 recovery labelled unaudited and not relied on); item 5 **PASS** (Lemma W in general and O7 stay OPEN, E27 unchanged, no general lower bound, no other leaf upgraded); item 6 **PASS with repairs** (packet verifier reruns OK (3295 exact checks); two checks were tautologies (`or True`) and are replaced by substantive ones with the count unchanged; independent audit verifier 154303 exact checks, no shared code)>>.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Far-conditional means exponentially below the window; the `mu`-condition
fails at `C N*` (2026-12-16, `o7mu` packet; audited PASS with repairs
R-MU-1--R-MU-9 in
[lemmaw-mu-506-review.md](lemmaw-mu-506-review.md)).** The note
[lemmaw-mu-506.md](lemmaw-mu-506.md) §0 (exact verifier
[verify_506_lemmaw_mu.py](verify_506_lemmaw_mu.py), 10,426 exact checks;
independent audit verifier
[verify_506_lemmaw_mu_audit.py](verify_506_lemmaw_mu_audit.py), 10,676
exact checks)
attacks the `mu`-window left open by Theorem NearDF. Proved there: the
far-conditional mean of [lemmaw-near-506.md](lemmaw-near-506.md) §3.3 is
exactly `mu_x(w) = e^{aL} sum_v p_x(v) G_v / Pr[k > L/25]` (a weighted
alternating width-`L` window spectrum; with the mean identity
`E_x[T_w] = p_x(w)`), and uniformly
`|mu_x(w)| <= e^{-gamma L}/(1 - e^{-L/1250})` with
`gamma = ln 56 - (24/25) ln 59 = 0.110915... >= 11/100`: `mu` is below the
window width `e^{-L/10}` by the factor `e^{-(gamma-1/10)L}`. Hence for every
fixed `C` (verified for `C <= 10^13`), `B <= 4L`, `L >= 5000`, `n >= C N*`
and `u` in the verified (E-obs) range (e.g. `u <= 10^24` at `C = 1`), the
sufficient `mu`-separation condition
`mu_g - mu_S > 2 e^{-L/10} sqrt(32/n)` fails for every pair
(`|S|, |g| >= L`) and window, so
the `mu`-route to same-length Lemma W is impossible on the polynomial-`B`
slice. Also, distinct same-length in-class pairs have different width-`L`
spectra, so the Blind pairs (prime `h`) differ by `>= 1/h` at some window.
This is not an obstruction to DF checks themselves: `mu` is sufficient,
not necessary, and near-event separation stays **open** with an exact
criterion stated. Lemma W in general and O7 remain **OPEN**; E27 keeps its
label.

**Bernstein-scale far-average analysis; in-window DF checks reduced to a
precise `phi`-gap criterion, uniform closure still open (2026-12-16,
`o7chern` packet, unaudited).** The note
[lemmaw-chern-506.md](lemmaw-chern-506.md) §0 (exact verifier
[verify_506_lemmaw_chern.py](verify_506_lemmaw_chern.py))
re-derives the DF window of [lemmaw-near-506.md](lemmaw-near-506.md) §3.3
at the Bernstein fluctuation scale `eta_L/sqrt(n)` (`eta_L =
(59/56)^L 59^{-(floor(L/25)+1)}`, the far-per-read envelope) instead of
the Hoeffding scale `e^{-L/10}/sqrt(n)`: thresholds above the window are
inert on the far event (so rejection of a wrong truth must come from
in-window coordinates), below-window thresholds fail completeness (in
particular `tau_w = kappa p_g(w)` for fixed `kappa < 1` at large `L`),
all-above thresholds fail soundness (in particular the SD/PD_c floors).
A complete in-window check must satisfy `ell_w <= phi_g(w) + s_H` at every
tested coordinate (explicit `s_H`, tail `1/32`), and is unsound unless its
thresholds thread a `phi`-gap of explicit size `s_H + s_B` at some tested
coordinate (union tail `1/(32|T|)`); by the imported MU-obs bound no such
gap can be exploited at Hoeffding scale, and at Bernstein scale its
existence is pair-dependent and uncomputed in general. The uniform
in-window DF decision is therefore still open, with the exact criterion
stated in [lemmaw-chern-506.md](lemmaw-chern-506.md) §6.
Lemma W in general and O7 remain **OPEN**; E27 keeps its label.

**Independent audit (2026-12-16, `o7chernaudit` packet).**
[lemmaw-chern-506-review.md](lemmaw-chern-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_lemmaw_chern_audit.py](verify_506_lemmaw_chern_audit.py),
72,583 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (DF0 = DF exactly: candidate-only T(g) subset supp(p_g), read-independent tau_w, header L <= |g| <= U, u = 3, B_L = 2L+12, n_L >= C0 N*(B_L,L,1/8); R-CH-7: m' = |g| is undefined and p_g >= 1/m', |T(g)| <= m' <= 2L+12 hold for the fixed in-class two-run witness candidates, which is how the obstruction instantiates g; the threaded-gap subclass is exactly the complement of the obstructed cases and is delimited, not closed); item 2 **PASS with repairs** (Lemma 2.1 correct: |F| <= eta_L, E F^2 <= eta_L^2, eta_L/e^{-gamma L} = 59^{frac(L/25)-1} in [1/59,1], eta_L <= eps_L/2 at L >= 100; J10 Lemma Typ, J5 Lemma Upoly, JNEAR NearDF setup, JMU Theorem MU/gamma >= 11/100/e^{11/4} <= 16/window decomposition correct at their audited scopes, and the unnormalised e^{-gamma L} form is the R-MU-4-compliant one; R-CH-4: MU-obs rules out the sufficient mu-condition with constant 2 sqrt(32), not every phi-gap); item 3 **PASS with repairs** (all proof lines rechecked; R-CH-1: centred range of F is exactly (60/59)eta_L, so Bernstein gives 2 exp(-n t^2/(2 eta_L^2 + (40/59) eta_L t)), and both s_H (tail 1/32) and s_B (tail 1/(32|T|) under 49n >= 24+4 bitlen) still follow; R-CH-2: U_w - eta_L >= 2/m' - 2/(2L+12) >= 0 only; R-CH-3: near spikes have sign (-1)^k; R-CH-5: threading is necessary, not sufficient; R-CH-6: (iii) only needs tau_w >= p_g - eps_L, and Lemma 4.1's rejection sentence holds on Z_w; the conclusions of CHERN-1--3 and Lemma 4.1 stand); item 4 **PASS** (O7 stays OPEN, E27 unchanged, Section 6 labelled open, no general lower bound, no other leaf upgraded, scope lock respected; R-CH-8 withdraws "no near-spike route is left open"); item 5 **PASS with repairs** (packet verifier reruns OK (233 exact checks) in about 0.6 s, not vacuous overall after R-CH-9; independent audit verifier 72,583 exact checks, no shared code)>>
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Exact `phi`-margin at Bernstein scale; two-run threading fails in the
Section 1.2 regime, Blind at own `B` open (2026-12-16, `o7phi` packet,
unaudited).** The note
[lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md) (exact verifier
[verify_506_lemmaw_phi_margin.py](verify_506_lemmaw_phi_margin.py),
789 exact checks) computes `phi_g(w) - phi_S(w)` exactly for the
two-run family (four-word spectrum difference; tested margins
`u_L max(V,-V,W)` in general, closed forms `+-u_L max(V0,V1)` over all
windows for `L <= 24`) and for the order-2-equal pair at `L = 4,5`
(tested maxima `0.252402 eta_L`, `0.104212 eta_L`), proves the
universal bound `|phi_g(w) - phi_S(w)| <= 200 eta_L e^{-L/4000}` for
`L >= 5000` and every pair, and concludes that in the Section 1.2
regime at `B_L = 2L+12` every tested margin is `< s_H(n_L) <= s_H+s_B`
at every fixed `C0`: the single-coordinate threaded-gap criterion of
[lemmaw-chern-506.md](lemmaw-chern-506.md) cannot be met there by any
in-class pair, finite small-`L` margins meeting the threshold
arithmetically being outside the `(T-D)` regime. Blind prime-`h`
pairs do not occur at `B ~ L` (`h > 2^{L-2}`) and their margin at own
`B = h` stays open (far-average regime vacuous there). Multi-coordinate
amplification remains open. Lemma W in general and O7 remain
**OPEN**; E27 keeps its label.

**Independent audit (2026-12-16, `o7phiaudit` packet).**
[lemmaw-phi-margin-506-review.md](lemmaw-phi-margin-506-review.md) §0.
Verdicts (verifier written for the audit,
[verify_506_lemmaw_phi_margin_audit.py](verify_506_lemmaw_phi_margin_audit.py),
34,256 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (definitions phi_g, phi_S, Delta, u_L = 1/|g_L| and the tested windows correct; the four-word spectrum difference (+u_L on A^L and CA^{L-2}C, -u_L on CA^{L-1} and A^{L-1}C), the distance quadruples (0,2,1,1), (2,0,1,1), (1,1,0,2), (1,1,2,0), (1,3,2,2), the tested max/min formula and the K_L = 0 closed forms V = V0, W = -V1 reproduce exactly for L = 2..24 (all-window by triple enumeration and word-type brute force; general-L spots 25..60); R-P1: (J6) gives class membership for L >= 10, not only there); item 2 **PASS with repairs** (ratio bound, Chernoff and the mgf case split at d = L/28 rechecked step by step; the constants 100, 200 and 1/4000 are correct, and the case-2 exponent coefficient is exactly -9/1400; a full exact scan at L = 5000 over every d gives max |a_d| <= 1/100 (numerically ~1.3e-4), far below the bound 100 e^{-5/4} >= 200/7, so no pair or window breaks it; R-P2: |a_d| <= 1 follows from the pointwise |F| <= eta_L, not from |phi| <= e^{-gamma L} and eta_L >= e^{-gamma L}/59, which give only 59); item 3 **PASS with repairs** (the comparison uses the R-CH-1 quantiles s_H = 3 eta_L sqrt(ln 64/n), s_B = 3 eta_L sqrt(ln(64|T|)/n), the Section 1.2 parameters B_L = 2L+12, n_L <= 5121 max(C0,1) L^5 and (T-D) at L >= L_D(C0); 200 e^{-L/4000} < s_H is correct; R-P3: C_* = 182080000/33 = 40000*5121*8/297, the displayed 40000*5121*8/33 is 9 C_* > 10^7; R-P4: the ln L step holds at L0 and needs monotonicity of L/2000 - 5 ln L; R-P5/R-P6: Delta < s_H rules out (THREAD) and the 2 s_H form, but not an ell_w optimised between the two one-sided tails (~0.77 s_H), and the s_H/s_B roles in the "no other choice" sentence were interchanged; R-P7: joint completeness is >= 27/32 in general and 29/32 at one coordinate, not 7/8); item 4 **PASS** (O7 stays OPEN, E27 keeps its label, Blind is labelled open at its own B, multi-coordinate amplification and anti-concentration stay open, no general lower bound, no milestone claim, no leaf upgraded or downgraded); item 5 **PASS with repairs** (packet verifier reruns OK (789 exact checks) and is substantive overall; R-P10: one block-[D] check was tautological, the L = 5 minimum check only tested a sign, the L0 check was evaluated at an upper bound of L0, and the Blind check tested the non-decisive inequality direction - all repaired in place, count unchanged at 789; independent audit verifier 34,255 exact checks, no shared code)>>
Lemma W and O7 stay **OPEN**; E27 keeps its label.
**Multi-coordinate far averages at Bernstein scale; linear amplification
bounded, `(H-cov)` and the nonlinear case open (2026-12-16, `o7multi`
packet, unaudited).** The note [lemmaw-multi-506.md](lemmaw-multi-506.md) §0
(exact verifier [verify_506_lemmaw_multi.py](verify_506_lemmaw_multi.py),
1050 exact checks) decides the multi-coordinate question left open by
[lemmaw-chern-506.md](lemmaw-chern-506.md) §6 items 1--2 and
[lemmaw-phi-margin-506.md](lemmaw-phi-margin-506.md) §5 for linear
far-average statistics: a sharpened universal far-mean bound
`|phi_g(w) - phi_S(w)| <= 4 eta_L e^{-L/1000}` (proved by an exact ratio
induction on the first binomial tail term), a far-average
anti-concentration bound `Var_g(F_w) >= (1/(16L)) e^{-L/550} eta_L^2` for
`L >= 10^5` (the variance lower bound of chern §6 item 2), the exact-scale
single-coordinate obstruction `Delta^2/Var <= 256 L e^{-L/5500}` with
`SNR^2 < 1` beyond `L = 600000` (the `C0 = 1` slice; the standardised
mean-gap comparison, not a no-separation proof), and, under the explicit
normalised covariance hypothesis `(H-cov) lambda_min(M_g/eta_L^2) >=
1/(24L)`, the linear multi-coordinate obstruction
`SNR^2 <= 3.93*10^6 L^7 e^{-L/500} < 1` for
`L >= 10^5`. Exact covariances for the two-run family `L = 4..10` show the
oracle gain over the best single window is `<= 1.36` (peaking at `L = 6`;
participation ratio in `[1.57, 1.65]`), the uniform far average being
`13.5x` worse at `L = 10`; the order-2 pair `AACACC`/`AACCAC` gains
`2.399`, `4.981` at `L = 4,5`. The Blind prime-`h` family has no small-`L`
instance and is inapplicable at `B ~ L`. `(H-cov)` is verified finite and
open in general; the nonlinear conjunction case reduces to the explicit
criterion (6.1) and stays open. Lemma W in general and O7 remain **OPEN**;
E27 keeps its label. (Numbers corrected by audit R-AUD5/R-AUD6, 2026-12-16.)

**Independent audit (2026-12-16, `o7multiaudit` packet).**
[lemmaw-multi-506-review.md](lemmaw-multi-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_lemmaw_multi_audit.py](verify_506_lemmaw_multi_audit.py),
5959 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (the ratio bound Lemma 2.1, the alternating bound Lemma 2.2 and the 25-step upper ratio certificate Lemma 2.3 rechecked step by step and re-implemented independently; the M1 bound holds with large margins on exact small-L scans; R-AUD1: the sentence `P_d(K+1) <= P_0(K+1)` from stochastic dominance is false as stated - exact counterexample `P_1(3) = 0.263 > 0.220 = P_0(3)` at `L = 50, d = 1` - and is replaced by a likelihood-ratio-order argument valid for `L >= 106, d <= L/50` with the exact boundary check, the `L <= 693` paragraph covering the rest; unimodality now via log-concavity of `P_d`; the mean constant is `103/1500`, not `0.0687`; `|a_d| <= 1` is direct, not via Theorem MU); item 2 **PASS with repairs** (Lemmas 3.1-3.2 and the M2 variance chain rechecked; the conclusion holds with large margins; R-AUD2: the lower-bound exponential conversion via `600/1631` is invalid since `e = 2.71828... < 1631/600 = 2.71833...`, so `e^{-1/22} <= (600/1631)^{1/22}` is false; replaced by the `e >= 65/24` chain with `(500/483)^{22} <= 65/24` and the `(24/65)` base at `L = 10000..10024`, all exact); item 3 **PASS with repairs** (the inequality `Delta^2/Var_g <= 256 L e^{-L/5500}` and `SNR^2 < 1` at `L = 600000, n <= 5121 L^5` recomputed exactly with huge margins; R-AUD3: the sentence `So no single-coordinate far test separates there, even at the exact optimal threshold` is narrowed - an exact two-atom counterexample with equal means, equal variances and a 29/32-vs-0 interval separation proves `n Delta^2/Var < 1` alone never rules out a threshold test, so the mean-shift route is obstructed at the exact scale but separation is not disproved without shape (LLT) input; and the sample range is labelled as the `C0 = 1` slice of (JNEAR)); item 4 **PASS with repairs** (the conditional inequality recomputed; R-AUD4: (H-cov) is the normalised `lambda_min(M_g/eta_L^2) >= 1/(24L)`, without which the stated form is dimensionally inconsistent; the `no linear test separates` gloss is narrowed as in R-AUD3; the bound is stated for the two-run witness family with `K <= L+2`; (H-cov) verified finite at `L = 4..12` exact, open in general, not refuted); item 5 **PASS with repairs** (every display recomputed from the corrected joint law; R-AUD5/R-AUD6: the packet's mixed-case joint weights summed to `31/30`, the correct `(1,1)` weight is `1/30`; corrected gains `1.341, 1.352, 1.353, 1.348, 1.339, 1.328, 1.316`, peaking at `L = 6`, all `<= 1.36`; participation in `[1.57, 1.65]`; `L = 10` oracle `0.019442` vs far average `0.001436`, `13.5x`; corrected prefix growth and order-2 gains `2.399, 4.981`; diagonals and `Delta` unchanged; the no-amplification thesis stands); item 6 **PASS** (Blind inapplicable at `B ~ L` and open at own `B = h`; (6.1) left open; O7 OPEN, E27 unchanged; no general lower bound; no milestone claim; imports at audited scopes; (JPHI) context-only); item 7 **PASS with repairs** (packet verifier reruns `OK (1050 exact checks)`; all checks substantive, no tautologies found, but the joint-law bug and uncovered display values required R-AUD6 (verifier fixed in place, count unchanged) and R-AUD7 (note Status/`§7` pointer); independent audit verifier `OK (5959 exact checks)`, no shared code)>>
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Nonlinear criterion (6.1): box normal form and the Hellinger criterion,
unsettled (2026-12-16, `o7llt` packet, unaudited).** The note
[lemmaw-llt-506.md](lemmaw-llt-506.md) §0 (exact verifier
[verify_506_lemmaw_llt.py](verify_506_lemmaw_llt.py), 955 exact checks,
no shared code) proves: (i) the box normal form (Theorem LLT-1) -- at
`n = n_L`, `B_L = 2L+12` and `L >= L_D(C0)`, a box (6.1) exists iff, up
to an explicit `1/8` far-event slack, a conjunction of one-sided lower
bounds on `A` exists, since every complete box has its upper side above
`max A = eta_L`; (ii) the Hellinger criterion (Theorem LLT-2) --
`n H^2 < 9/16` implies (6.1) is false, with the exact per-read law
(Theorem LLT-3) and the second-difference collapse of the two-run
profile; (iii) (H-cov) verified finite with exact `LDL^T` pivots at
`L = 4..10` and the middle-block `d - c >= 1/(24L)` at `L = 4..16`,
open in general (Theorem LLT-4). It does not settle (6.1): the exact
finite brackets give only `H^2 <= (6/5)/L^2` at `L = 4..24` (too weak at
`n = 5121 L^5`), and float evidence to `L = 10^4` suggests faster decay
without proving it. Lemma W in general and O7 remain **OPEN**; E27 keeps
its label.

**Independent audit (2026-12-16, `o7lltaudit` packet).**
[lemmaw-llt-506-review.md](lemmaw-llt-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_lemmaw_llt_audit.py](verify_506_lemmaw_llt_audit.py),
5621 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (both directions of LLT-1 are correct and the `1/8` slack is spent exactly in the two far-event terms; R-LLT-1: `L_D(C0)` is not defined in lemmaw-near, part (ii) has a confused sentence, and `max A = eta_L` is only `A <= eta_L`); item 2 **PASS with repairs** (the criterion is correct: box gives TV >= 3/4, TV <= H_n, H_n^2 <= n H^2, and 9/16 = (3/4)^2; R-LLT-2: Lemma 4.2's `H^2 <= TV` is false - exact two-atom witness H^2 = 2-sqrt2 > TV = 1/2 - the correct left half is H^2 <= 2TV, and only TV <= H is used); item 3 **PASS with repairs** (the profile formula, mean identity, alternating sum and (SD) are correct, (SD) verified exactly for L = 2..40 and symbolically for all L; R-LLT-3: the atom formula is `F_w/eta_L = (-1)^k 59^(K+1-k)`, not `(-1)^k 59^-k`, the displayed `law_x(F_w) = sum p_x(d) P_d` is the law of k, the `wait` aside and the self-contradictory `d`-profile sentence are cleaned); item 4 **PASS with repairs** (LDL^T pivots >= 1/40 at L = 4..10 and `d-c >= 1/(24L)` at L = 4..16 reproduce independently; R-LLT-4: the distance-profile sentence is false (vectors differ), the constancy of d and c is verified finite only (all pairs L = 4..10, sampled L = 11..16) since the `(d1,d2)` argument is insufficient, `d-c >= thr` is necessary but not sufficient for (H-cov), and the values 0.0324/0.0257 are not this verifier's units); item 5 **PASS with repairs** (all displayed brackets reproduce to 7 digits, `L^2 hi <= 6/5`, and the too-weak arithmetic is correct; R-LLT-5: the table is the conditional far law, not the law of F_w, and 6145 L^3 should be 6145.2 L^3 = 30726/5 L^3 with n = 5121 max(C0,1) L^5); item 6 **PASS with repairs** (labelled evidence only and used in no proof; R-LLT-6: the L = 100 value 1.4e-7 is contradicted by the exact bracket [1.864029e-07, 7.462771e-07], the L = 1000 value 2.2e-11 is consistent with [2.241029e-11, 8.964234e-11], and L = 10^4 could not be reproduced in the audit's memory limit); item 7 **PASS** (DF0, u = 3, n_L, B_L, m' <= 2L+12 (R-CH-7) and R-AUD3/R-AUD4 are used at their audited scopes); item 8 **PASS** (O7 stays OPEN, E27 unchanged, no general lower bound, no milestone claim); item 9 **PASS with repairs** (955 checks rerun OK; R-LLT-7: the [B] profile check is a regrouping tautology, the [E] loop is a guarded tautology and the [F] `p_g >= 1/m'` instance is `1/h >= 1/h`; independent audit verifier 5621 exact checks, no shared code)>>.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Coefficient saddle: per-read rate `Theta(L^-4)` and the Hellinger
certificate closed (2026-12-17, `o7saddle` packet, unaudited).** The note
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) §0 (exact verifier
[verify_506_lemmaw_saddle.py](verify_506_lemmaw_saddle.py), 1752 exact
checks, no shared code) evaluates the coefficient saddle left open by the
LLT note §7 item 1 for the two-run pair at `w = A^L`: with the exact
`R = P_0 - 2P_1 + P_2` and `Q = P_S`,
`S(L) = sum_k R(k)^2/Q(k) = C_L E[Q2(K)^2/(L+1120K+342)]` over
`K ~ Bin(L,1/20)`, and `E[Q2(K)^2] = 722 L(L-1)` exactly, giving
`K1 (L+6)/(L(L-1)(1121L+342)) <= S(L) <= K1 (L+6)/(L(L-1)(L+342))` with
`K1 = 57*722*(3136/3249)^2`, i.e. `S(L) = Theta(L^-2)`, not exponential.
Hence the per-read chi-square and Hellinger distance are `Theta(L^-4)`
with explicit constants (`0.427/L^4 <= H_k^2 <= 19171/L^4` for `L >= 20000`
and `0.214/L^4 <= h^2 <= 19171/L^4` for `L >= 10^5`, `h^2` for the actual
law of `F_w`), so `n_L h^2 >= 27 L -> infinity`: the Hellinger criterion
`n_L H^2 < 9/16` of LLT-2 can never be met for this family, for the single
coordinate or for the full vector. This is a proved obstruction to the
Hellinger certificate family, not a resolution of (6.1); the remaining
inequality is
`sup_ell (Pr_g[A >= ell] - Pr_S[A >= ell]) >= 1/2` (necessary for (6.1))
or `>= 3/4` (sufficient), and the evidence points weakly against (6.1)
for this pair (mean shift below the spread, M3/M5; finite oracle gain
`<= 1.36`) without a proof either way.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Independent audit (2026-12-17, `o7saddleaudit` packet).**
[lemmaw-saddle-506-review.md](lemmaw-saddle-506-review.md) §0. Verdicts
(verifier written for the audit,
[verify_506_lemmaw_saddle_audit.py](verify_506_lemmaw_saddle_audit.py),
2278 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS** (Lemma 1 and Theorem S1 re-derived by hand and recomputed exactly from the genome profile, L = 2..30); item 2 **PASS** (binomial central moments interpolated exactly and checked beyond the interpolation range, E[Q2^2] = 722L(L-1) as an exact polynomial identity); item 3 **PASS** (both two-sided bounds and the derived Theta(L^-2) estimates checked exactly, L = 2..50); item 4 **PASS with repairs** (R-SAD-1: `0.214/L^4` is not implied by `K1/179520 = 0.213575...`, the decimal must round down; R-SAD-2: the displayed chain gives only `2K1/L^4`, the stated `K1/(2L^4)` follows from the sharp upper bound; R-SAD-3: the `2e^{-80}` step only holds for `L <= 2.8*10^8`, monotonicity covers all `L >= 10^5`; R-SAD-4: the interior minimum `Q2 >= -19L-81` is needed and the rational factor is `9930.666...`, not `9930.55...`); item 5 **PASS** (`n_L = ceil(4 C0 B_L^4 (B_L+3))` from the audited (JNEAR) with `B_L = 2L+12`, `C0 >= 1` gives `n_L >= 128 C0 L^5` and `n_L h^2 >= 27 L`; the closure covers exactly the Hellinger and KL certificates for this pair, single coordinate and vector); item 6 **PASS with repairs** (the necessary direction `(6.1) => sup Gap >= 1/2` is correct; R-SAD-6: `sup Gap >= 3/4` does NOT imply (6.1) - LLT-1(ii) needs a `(7/8,1/8)` witness; R-SAD-7: the Gaussian comparison is false for product laws, `H_n -> 1` forces `TV_n -> 1` via `min(x,1) <= sqrt(x)`, and the float `L^2 S = 9826` is `673.0` at `L = 10^5`); item 7 **PASS** (O7 stays OPEN, E27 unchanged, no earlier audited theorem contradicted, imports at audited scopes; R-SAD-8: M5 is verified finite, not proved); item 8 **PASS with repairs** (1752 checks rerun OK, block counts [A] 630, [B] 27, [C] 236, [D] 12, [E] 507, [F] 18, [G] 322; 14 mutations tried, 10 killed; the exact `K1` is pinned by no check, the [E] `h2 <= Hk2` check is only the necessary direction, and the [E] pushforward check is repaired from `hiF >= lo-(a+b)` to the rigorous `loF >= hi-(a+b)`, count unchanged). Independent audit verifier 2278 exact checks, no shared code.>>.
Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Box (product) comparison obstructed at the two-run pair; exact support and product distances (2026-12-17, `o7joint` packet, unaudited).** The note [x10-o7-joint-506.md](x10-o7-joint-506.md) §0 (exact verifier [verify_506_x10_o7_joint.py](verify_506_x10_o7_joint.py), 10939 exact checks) attacks `(6.1*)` of [lemmaw-saddle-506.md](lemmaw-saddle-506.md) §5 as repaired R-SAD-6. Proved: the per-read count vector `(k_w)_{w in T(g)}` has exactly `3^L` support points with an injective ternary parametrisation (Theorem J1); at `L >= 10^5` the per-read joint law of `(F_w)` is at Hellinger distance `>= 7/5` and TV `>= 91/100` from the product of its marginals (Theorem J2(b), via the two-coordinate band `|k_{C A^{L-2} C} - k_{A^L}| <= 2` and a collision bound), so the `n`-fold comparison error is `>= 1-(3/10)^n`; and the Hellinger product identity is `H_n^2 = 2-2(1-H^2/2)^n`, not `1-(1-H^2)^n` (Lemma J5; LLT-2's criterion is unaffected). Verified finite, `L = 4..8`: `TV >= 19/20`, product mass on the joint support `<= 1/20`, `H^2 >= 8/5`, mixed pairwise correlations `>= 4/5` and `<= -2/3`; at `L = 4, n = 1` the product-law box sup is `3635989777/33750000000 = 0.107733...` against the joint box sup `931/12500 = 0.07448`. `(6.1*)` is not decided; `(H-cov)` in general was not reached (ordered stop at the first obstruction). Lemma W and O7 remain **OPEN**; E27 keeps its label.

**Independent audit (2026-12-17, `o7jointaudit` packet).** [x10-o7-joint-506-review.md](x10-o7-joint-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_joint_audit.py](verify_506_x10_o7_joint_audit.py), 18557 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS** (the `3^L` support and the injective ternary parametrisation are re-derived by hand and checked for every `t` at `L = 2..7`); item 2 **PASS** (every constant and the `L` threshold of Theorem J2(b) and Corollary J3 are rechecked; the collision bound is checked exactly at `L = 13..60` for both truths); item 3 **PASS with repairs** (all finite values are reproduced with my own exact code, including rigorous `H^2` lower brackets at `L = 4..8` and the exact box sups; R-J1: the packet's `H^2` bracket had the wrong direction - `sqrt_lower` gives an upper bracket of `H^2` - and block [E] covered only `L = 4..6`; the verifier is repaired, 10939 checks); item 4 **PASS with repairs** (Lemma J5 is correct; R-J3: the wrong form also occurs at lemmaw-llt-506.md lines 89 and 324, in its review line 85 and in lemmaw-saddle-506.md line 377, not only at Lemma 4.1 line 310; the LLT note is repaired on this branch and LLT-2's criterion is unaffected); item 5 **PASS with repairs** (R-J2: "not close to any product law" is narrowed to the product of the marginals; `(H-cov)` in general is correctly reported as not reached; the FKG/negative-association and Hellinger/TV failed approaches are correctly stated); item 6 **PASS** (O7 stays OPEN, E27 keeps its label, `(6.1*)` is undecided, no claim removed by the saddle audit is reintroduced); item 7 **PASS with repairs** (the repaired verifier reruns `OK (10939 exact checks)`, block counts recorded, 11 of 12 mutations killed, the survivor a slack-bound mutation; block [G] alone is 9806 of the checks)>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Lower-orthant bounds at the two-run pair: exact boxes for `L = 4..80`,
marginal certificate obstructed at `L >= 600000` (2026-12-17, `o7anti`
packet; unaudited).** The note [x10-o7-anti-506.md](x10-o7-anti-506.md)
(exact verifier [verify_506_x10_o7_anti.py](verify_506_x10_o7_anti.py),
3422 exact checks) answers question 1 of the follow-up to the joint note.
Proved there: the exact profile structure at `A^L`
(`p_S = (6, L)/(L+6)` and `p_g = (13, 2L-2, 1)/(2L+12)` by start distance,
hence `p_g(A^L) - p_S(A^L) = 1/(2L+12)` and the exact margin
`Delta(A^L) = (1/(2L+12))(1 - (3136/3249)(1121/1120)^L)` for `L <= 24`);
the band reduction (every orthant whose thresholds spread more than
`2 eta_L` equals its clipped form at `max_w ell_w - 2 eta_L`); and the
obstruction at the top: for `L >= 600000`, `C0 >= 1` and
`n <= 5121 C0 L^5`, the single-coordinate Bernstein exponent is at most
`163872 C0 L^6 e^{-L/5500} < 21/10 < ln 8` (from the audited M3), so the
mean-shift certificate cannot produce a `(7/8,1/8)` witness there.
Verified finite, exact: explicit `(7/8,1/8)` boxes at the pair for
`L = 4..80` (single-coordinate thresholds at the exact midpoint;
`n_box(L) <= 4 B_L^4(B_L+3) <= n_L`, with `n_box(4) = 3025` and
`n_box(10) = 20659`), so `(6.1)` holds for the pair on that range; and the
exact `n = 1` box table at `L = 4` (box sup `931/12500`, attained by one
coordinate, product sup `3635989777/33750000000`, projection-plus-union
bound `11137741/3600000`, i.e. `11137741/268128 = 41.53...` times the true
value; corrected by the audit R-A4). What remains
is the band statement of the note, **open**: `sup {Gap(ell) : spread <=
2 eta_L} >= 1/2` or `< 1/2` outside the certified range. `(H-cov)` and
`(6.1)` in general are not reached by this packet. Lemma W and O7 stay
**OPEN**; E27 keeps its label.

**Independent audit (2026-12-17, `o7antiaudit` packet).** [x10-o7-anti-506-review.md](x10-o7-anti-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_anti_audit.py](verify_506_x10_o7_anti_audit.py), 688 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (the closed form is re-derived and reproduces for L = 2..24, every constant and the K_L = 0 range are correct; R-A1: the hypothetical L = 40 value is -0.00030, not -0.00033); item 2 **PASS with repairs** (the exact best-coordinate Delta, the Bernstein certificate and n_box <= 4 B^4 (B+3) reproduce for every L = 4..80, with n_box(4) = 3025 and n_box(10) = 20659; the box sides tau >= 0 and p_g + tau >= eta_L are checked exactly; R-A2: the displayed w_L = C A^(L-2) C is not a maximiser at L = 25 and fails the upper side at L = 18..24, and LLT-1(ii) is cited outside its audited scope L >= L_D(C0)); item 3 **PASS** (the band proof is correct, an exhaustive L = 4 check confirms the reduction, and the band-restricted box supremum equals the full one); item 4 **PASS with repairs** (the constants, the threshold 600000 and the M3 scope are correct; R-A3: the chain `< 21/10 < ln 8` is false since ln 8 < 21/10, and the true bound is < 2 < ln 8); item 5 **PASS with repairs** (the box supremum 931/12500, the single-coordinate supremum 931/12500 and the product supremum 3635989777/33750000000 reproduce; R-A4: the projection-plus-union supremum is 11137741/3600000, ratio 11137741/268128 = 41.53..., not 6 and 80.55...); item 6 **PASS** (O7 stays OPEN, E27 keeps its label, no leaf upgraded, (6.1*) outside [4,80], (H-cov) and (6.1) in general are not claimed; the failed approaches are correctly scoped after R-A5); item 7 **PASS with repairs** (the 3422 checks rerun OK and six real mutations are killed, but R-V1--R-V4: block [G]'s mutation tests are constant-level tautologies, one check was literally vacuous, projection_sup implemented the wrong formula, and [F] checks 50 corners, not every corner; the independent audit verifier has 688 exact checks, no shared code)>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Range extension and joint band analysis; the joint route is capped
(2026-12-17, `o7anti2` packet; unaudited).** The note
[x10-o7-anti2-506.md](x10-o7-anti2-506.md) §0 (exact verifier
[verify_506_x10_o7_anti2.py](verify_506_x10_o7_anti2.py), 5010 exact
checks) continues the anti packet. Verified finite, exact: the
single-coordinate Bernstein box of Theorem A2 (both box sides checked
directly, no LLT-1(ii)) gives a `(7/8,1/8)` witness at `n = n_L`,
`B = B_L` for every `L = 4..419` - hence `(6.1)` at the two-run pair on
that range, extending the audited `[4,80]` - and for `L = 4..464` with the
exact per-coordinate variance `Var_x(F_w)` in place of the envelope
`eta_L^2`. The envelope certificate fails exactly at `L = 420` (and on
`[420,421]`, `[464,466]`, `[508,511]`, `[552,555]` up to `L = 600`); the
variance certificate fails at `L = 465` and holds again at `466`. Proved:
the exact per-coordinate second moment `m_d` in `O(K_L)` form (Theorem
D3); and the joint band analysis (Theorem D2): every coordinate of a
`(7/8,1/8)` orthant must reach its own `7/8` quantile under `g`
(`Pr_g[O] <= Pr_g[A(w) >= ell_w]`), the band orthant is sandwiched
between two single-coordinate events `2 eta_L` apart, and the joint
Chernoff exponent is at most `(n/2) t^T M_S^{-1} t/(1-c_*/3)` with
`t_w <= Delta_w`, i.e. at most `24L(L+2)(1+c_*/3)` times the
single-coordinate exponent under `(H-cov)`. The finite oracle gain is
`<= 1.36` (M5, `L = 4..10`) and at `n = 1, L = 4` the joint box sup equals
the single-coordinate sup (`931/12500`) exactly. So no joint
lower-orthant Chernoff bound of this class was found to extend the
range qualitatively; `(6.1*)` outside `[4,419]`, `(H-cov)` in general and
`(6.1)` in general remain **OPEN**. Lemma W and O7 stay **OPEN**; E27
keeps its label.

**Independent audit (2026-12-17, `o7anti2audit` packet).** [x10-o7-anti2-506-review.md](x10-o7-anti2-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_anti2_audit.py](verify_506_x10_o7_anti2_audit.py), 236860 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (the generating function, full_d, the m_d formula and the a_d formula are correct and independently reproduce the direct sums; R-O7A2-1: the displayed e_L recurrence misses the factor 59^{-(K_L+1)} in both cases - the packet verifier implements the correct one; R-O7A2-2: 59 e_L is not 59^{K+1} e_L and no T is defined in Section 0; R-O7A2-9: O(K_L) holds for d = O(1), as used; the L=4 values Var_g/eta_L^2 and Var_S/eta_L^2 are correct, recomputed exactly and matched against the brute-force variance); item 2 **PASS** (the exact sweep L=4..600 is independently reproduced: envelope range [4,419], first failure 420, failure intervals [420,421],[464,466],[508,511],[552,555] and no others, both box sides at every L, variance range [4,464], failure only at 465, recovery at 466; the extension of the audited [4,80] is strict; x_25 matches the audited pin but is not tested by the packet verifier); item 3 **PASS with repairs** (the per-coordinate inequality, the band sandwich with 2/x_L and the per-lambda Bernstein step are correct; R-O7A2-3: t_w <= Delta_w is not proved for an arbitrary witness - it is exact for the D1 box; R-O7A2-4: the displayed lambda_* and best exponent are not optimal, the correct bound is (n/2) t^T M_S^{-1} t; R-O7A2-5: (H-cov) is stated for M_g only, the M_S analogue is a separate hypothesis (verified finite L=4..10 here), |Delta|^2 needs max_w |Delta_w|, and the factor against n x_L^2/8 is 96 L(L+2), not 24 L(L+2)(1+c_*/3); R-O7A2-7: the exact oracle gain is 1.3762 at L=4, not <= 1.36, because verify_506_lemmaw_multi.py's joint second moment omits the sign (-1)^{k+k'}; the n=1 joint box sup 931/12500 is exact); item 4 **PASS with repairs** (the note states it as a report of attempts; R-O7A2-6 narrows the gap map's can extend); item 5 **PASS** (O7 stays OPEN, E27 keeps its label, (6.1*) outside the range, (H-cov) and (6.1) in general remain open, no leaf upgraded, no removed claim reintroduced, no merged theorem contradicted; the note names research/506-s50-o7anti2-20261217 and 20261717 occurs nowhere in the repository); item 6 **PASS with repairs** (the verifier reruns OK (5010 exact checks) in 2m14s at 34 MB and kills 9 of 10 real mutations, the survivor a slack n-bound; R-O7A2-8: [A]'s normalisation and [G]'s m_d check are constant-level, x_25 is not pinned, the variance recovery at 466 and the separate box sides are not checked, [H] is missing from the Section 7 list)>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Exact Chernoff squeeze and band ledger (2026-12-17, `o7anti3` packet;
unaudited).** The note [x10-o7-anti3-506.md](x10-o7-anti3-506.md) §0 (exact
verifier [verify_506_x10_o7_anti3.py](verify_506_x10_o7_anti3.py), 140 exact
checks) continues the anti2 packet on the non-Chernoff joint question. Proved:
the exact per-read Chernoff reduction with the exact MGF (E1); the squeeze
`Bernstein <= exact Chernoff <= Gauss + O(t^3 m_3/v^3)` for one coordinate
(E2), so the non-Bernstein tilt cannot extend the range qualitatively (the
optimal tilt is `t/v_x -> 0`, `t = x_L/2`); the exact band sandwich
`Gap <= sup_t [Pr_g[A(w*) >= t] - Pr_S[A(w*) >= t + 2 eta_L]]`, whose right
side is `>= 7/8` at the `g`-quantile, so it cannot refute `(6.1)` (E3); and
translation invariance of the middle block, `M(w_a, w_{a'}) = c_{a'-a}` (E5).
Verified finite exact: the audited sweep `L = 4..600` is independently
reproduced (envelope failure intervals `[420,421]`, `[464,466]`,
`[508,511]`, `[552,555]`; variance range `[4,464]` with the single failure at
`465`, recovery at `466`), the split certificate has the same range, and the
exact Chernoff certificate holds at `L = 4,10,25,100,466,600` and provably
fails at `465` for every tilt (the Bernstein exponent is an upper bound);
`(H-cov)` is re-verified for `M_g` at `L = 4..8` and `M_S` at `L = 4..6` with
positive exact `LDL^T` pivots, and the middle block `d - c >= 1/(24L)` at
`L = 4..8`. The three genuinely non-Chernoff routes are documented as
**open** with their precise missing statements: a uniform Edgeworth
expansion with explicit error at `n_L`; a computable comparison law (the
product law is obstructed by J2, the Gaussian route needs the LLT, the
per-coordinate sandwich is off by `2/x_L >= 26.6` at `L = 4`); and a
polynomial exact recursion (the per-read support is `3^L`, J1, with no
factorisation). `(6.1*)` outside `[4,464]`, `(H-cov)` in general and `(6.1)`
in general remain **OPEN**. Lemma W and O7 stay **OPEN**; E27 keeps its
label.

**Independent audit (2026-12-18, `o7anti3audit` packet).** [x10-o7-anti3-506-review.md](x10-o7-anti3-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_anti3_audit.py](verify_506_x10_o7_anti3_audit.py), 11049 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (R-O7A3-1: `E_g` and `E_S` as displayed are not the Chernoff exponents of the tails the witness needs - the note has `M_g(+u) e^{-u phi_g}` (upper-tail `g`, wrong phi sign) and `M_S(-u) e^{+u phi_S}` (lower-tail `S`, wrong phi sign); the correct forms are `E_g = sup[u t - log(M_g(-u) e^{u phi_g})]` and `E_S = sup[u t - log(M_S(u) e^{-u phi_S})]`; the corrected forms are exact at `L = 4,10,25,100` and (with `--long`) at `466,600`, and the `[C]` decisions are unchanged); item 2 **PASS with repairs** (the Bernstein half is correct with the audited centred range `(60/59) eta`; the Taylor half is numerically correct at `L = 4` for both truths, but the third-derivative bound `m3 e^{u b}` is asserted without proof and the `O(.)` constant is not explicit; R-O7A3-2: the squeeze gives `Ber <= E <= Gauss + O(.)`, so "the exact Chernoff exponent is bounded above by the Bernstein exponent" is the wrong direction, and the `L = 465` failure is true but proved by a tangent argument in the audit verifier, not by the Bernstein squeeze; the exact-variance Bernstein certificate holds again on `[466,600]`, so "fails beyond the range" is inaccurate); item 3 **PASS with repairs** (the sandwich is correct and cannot refute `(6.1)`; R-O7A3-3: the first inequality needs `w* = argmax ell` - the proof uses it - and the "second term is 0 at the `7/8` quantile" needs `t + 2 eta` above the `S`-support, not just `A <= eta`; checked exactly at `L = 4`); item 4 **PASS** (Lemma E5 is correct: the middle-block entry depends only on the cyclic separation; verified by brute force at `L = 4, 5` and by the independent DP at `L = 4..8`; R-O7A3-4 corrects Section 4's "constancy of `c_s` is verified finite, not proved", which contradicted E5); item 5 **PASS** (the sweep `L = 4..600` is independently reproduced: envelope failures exactly `(420,421),(464,466),(508,511),(552,555)`, variance range `[4,464]` with `465` the only failure and recovery at `466`, the split certificate the same range; `(H-cov)` for `M_g` at `L = 4..8` and `M_S` at `L = 4..6` reproduced by an independent 2-D DP with all `LDL^T` pivots positive, the middle block `d - c >= 1/(24L)` at `L = 4..8`, the diagonal consistency at `L = 4..8`; the `n = 1` joint box sup `931/12500` reproduced, also restricted to the band); item 6 **PASS with repairs** (the four failure reports are real as stated after R-O7A3-5: Corollary S4 and M3 are quoted with their `L >= 10^5` scope; the polynomial-recursion route is reported as open, not as an impossibility); item 7 **PASS** (O7 stays OPEN, E27 keeps its label, `(6.1*)` outside the range, `(H-cov)` in general and `(6.1)` in general stay open, no leaf upgraded, no claim removed by an earlier audit reintroduced); item 8 **PASS with repairs** (the packet verifier reruns `OK (140 exact checks)` in 2m04s (`OK (156 exact checks)` in 6m19s with `--long`); it is not vacuous - real mutations of `K_L`, the profile count and the sign of `f` are killed - but the `465` check only tests the Bernstein failure and does not test the exact Chernoff failure, the envelope interval list is pinned only in its first four entries, `[E]` checks the single-coordinate sup but not the joint box sup, and `[B]` is insensitive to the `(40/59)` constant because that term is negligible there)>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Exact two-coordinate reduction at `L = 465`; no non-Chernoff certificate (2026-12-18, `o7anti4` packet; unaudited).** The note [x10-o7-anti4-506.md](x10-o7-anti4-506.md) §0 (exact verifier [verify_506_x10_o7_anti4.py](verify_506_x10_o7_anti4.py), 81 exact checks) attacks the `L = 465` dip of the anti3 packet. Proved: at `L = 465` the box criterion `(6.1)` is exactly a `(7/8,1/8)` lower-orthant witness (the upper box side is inert: `min p_g = 1/942 > eta_L`), and exactly a two-coordinate witness on `A^L` and `C A^{L-2} C` (Lemmas 2.1--2.2); the two-coordinate Bernstein exponent is at most `1.3148... < 21/10` on the `g` side for every split (Theorem 3). Verified finite exact: `Delta > 0` only at those two windows (`x = 3.94e-9 eta`), the two endpoints at `-x` and every middle window at `-y` with `y/x = 226.88...`; exact variances and covariances at the two positive windows. The Gaussian comparison (`inf P_S ~ 0.409` subject to `P_g >= 7/8`) is evidence only that `(6.1)` is false at `L = 465`. The exact range stays `[4,464]`, first gap `465`; `(6.1*)` outside it, `(H-cov)` in general and `(6.1)` in general remain **OPEN**. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Two-dimensional Berry-Esseen bound with explicit constants; the two-coordinate witness at `L = 465` excluded for `(7/8,1/8)` (2026-12-18, `o7anti5` packet; unaudited).** The note [x10-o7-anti5-506.md](x10-o7-anti5-506.md) §0 (exact verifier [verify_506_x10_o7_anti5.py](verify_506_x10_o7_anti5.py), 76 exact checks, no shared code) re-checks the anti4 ledger (correct; Lemma 2.2's forward direction is not proved - the correct inequality is `Pr_S[two] >= Pr_S[all]`) and proves Theorem 1, a two-dimensional Berry-Esseen bound for quadrants with explicit constants (Stein interpolation, uniform smoothing, 1-D Berry-Esseen: `3 eps (2/5)/sigma_1 + 2 C_1 rho_1/sqrt(n) + (1/6) rho/sqrt(n) + (5/12) tr(Sigma) rho^{1/3}/sqrt(n) + (13/75) E|X|^4/n`), and Theorem 2: at `L = 465`, `Pr_g[A(w_1) >= a, A(w_2) >= b] >= 7/8` implies `Pr_S[...] >= 0.2287 > 1/8`, so the two-coordinate sufficient route to `(6.1)` is excluded for the `(7/8,1/8)` pair (certified `E <= 71/10000`); `(15/16,1/16)` is likewise excluded, while the chain does not exclude `u <= 2`. `(6.1)` at `L = 465` remains **OPEN** (conjectured false; the remaining gap is a multi-coordinate orthant lower bound). The exact range stays `[4,464]`, first gap `465`; `(6.1*)` outside it, `(H-cov)` in general and `(6.1)` in general remain **OPEN**. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Independent audit (2026-12-18, `o7anti5audit` packet).** [x10-o7-anti5-506-review.md](x10-o7-anti5-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_anti5_audit.py](verify_506_x10_o7_anti5_audit.py), 690 exact checks, no shared code): AUDIT-STATUS: <<item 1 **PASS with repairs** (the anti4 window ledger, moment tables, exact variances/covariances, `x`, `y`, `d_1`, `d_2`, correlation brackets and two-coordinate caps reproduce independently; R-O7A5-1: Theorem 2 and Lemma 2.2 overclaim - containment proves only `Pr_g[two] >= 7/8`, and `Pr_S[two] >= Pr_S[all]` gives no upper bound, so `Pr_S[two] <= 1/8` does not follow; with anti5 Theorem 2 the claimed equivalence would refute `(6.1)` at `L = 465`, which neither note claims; a two-coordinate witness is sufficient, not necessary; R-O7A5-4: the verifier does not test this direction); item 2 **PASS with repairs** (anti5's re-check of anti4, Theorem 2 and the status sections are correct; R-O7A5-2: Theorem 1 has `(5/6) tr(Sigma)` and `E|X|^4/(15n)` in §0 but `(5/12)` and `13/75` in §3/§4/§8 (verifier `13/150`), so §0 must match the proved bound; R-O7A5-3: Lemma 3.1's final `d/dt` display is not the integral of its Taylor terms - recomputing gives `(1/6) rho`, `(1/3) tr(Sigma) rho^{1/3}` and `(1/24) E|X|^4`, all tighter, so `E <= 71/10000` is unaffected; R-O7A5-6: `0.0913` and `0.0081` are the chain at the upper `q` bracket, the certified lower bounds are `0.0891` and `0.0076`, and the non-exclusions still hold); item 3 **PASS with repairs** (R-O7A5-1; the converse two-coordinate to full witness is complete); item 4 **PASS with repairs** (Lemma 3.1's Stein, exchangeability and Taylor steps are correct up to R-O7A5-3; Lemma 3.2 is correct; Lemma 3.3's constants hold, with suprema `0.39894`, `0.24197`, `0.39894`, `0.55059`, `1.19683`, and the `nabla^3` display mis-attributes `(3/5)(2/5)` where the term is `(2/5)(2/5)`, R-O7A5-5); item 5 **PASS with repairs** (the chain reproduces: `Phi(111/100) < 7/8 - 71/10000 <= Phi(113/100)`, the `d_1`, `d_2` fine brackets, `|rho_S|/5`, final `> 0.2287 > 22/100` for `u = 3` and `> 1/16` for `u = 4`; the exact `rho_S` bracket is essential, `2/1000` gives only `0.228632`; R-O7A5-6 for the displayed `u = 2, 1` values); item 6 **PASS** (`(6.1)` at `L = 465` stays OPEN and conjectured false; `(6.1*)`, `(H-cov)` and `(6.1)` in general stay open; `[4,464]` unchanged; `u <= 2` not excluded; no merged statement depends on `465`); item 7 **PASS** (the remaining gap is exactly a multi-coordinate orthant lower bound under `Pr_g >= 7/8`, or an explicit witness; the Toeplitz/DFT route rests on the audited Lemma E5; anti4's two-dimensional Berry-Esseen recommendation is delivered by anti5); item 8 **PASS** (exactly `epsilon = 1/20`, circular singleton own-length fibre, `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, worst-case `O(nL)`; O7 OPEN, E27 keeps its label, no Lean); item 9 **PASS with repairs** (both packet verifiers rerun `OK (81)` and `OK (76)` and their mutations are real and killed; R-O7A5-4: the anti4 verifier does not test the Lemma 2.2 direction and the anti5 verifier does not pin the §0 constants; the independent audit verifier `OK (690 exact checks)` in about 20 s at 18 MB, no shared code)>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**`(6.1)` REFUTED at `L = 465` by a four-coordinate orthant bound; `sup Gap >= 1/2` (2026-12-18, `o7anti6` packet; unaudited).** The note [x10-o7-anti6-506.md](x10-o7-anti6-506.md) §0 (exact verifier [verify_506_x10_o7_anti6.py](verify_506_x10_o7_anti6.py), 138 exact checks, no shared code) decides `(6.1)` at the two-run pair at `L = 465` **negatively**. Proved: for every threshold vector `ell` on the `L+2 = 467` tested windows, `Pr_g[A >= ell] >= 7/8` forces `Pr_S[A >= ell] >= 0.2028 > 1/8`, so no `(7/8,1/8)` witness exists and `(6.1)` is FALSE at the pair (the anti4 Gaussian evidence is now a theorem at this `L`). The proof is a union bound `Pr_S[all] >= Pr_S[w_1,w_2] + Pr_S[w_3,w_4] - 1` with two 2-D Berry-Esseen chains (anti5 Theorem 1, repaired constants: `E_12 <= 0.0055`, `E_34 <= 0.0062`): at `(A^L, C A^{L-2} C)` (`Delta = +x`) the certified bound is `0.2345`, at the two endpoint windows `(C A^{L-1}, A^{L-1} C)` (`Delta = -x`) it is `0.9684`. Also certified: `sup_ell Gap(ell) >= 0.5075 > 1/2` at an explicit `ell`, so `(6.1*)` at `465` is settled on the `>= 1/2` side and the necessary condition of lemmaw-saddle §5 holds while the sufficient witness fails; the weaker pairs `u = 2, 1` are not excluded (`0.0222 < 1/4`, `< 0 < 1/2`). The exact range `[4,464]` stays valid and `465` is an isolated failure (`466` certified again by the audited sweep). No replacement pair with a uniform proof for all `L >= 465` was found; `(H-cov)` in general is not reached. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Independent audit (2026-12-18, `o7anti6audit` packet).** [x10-o7-anti6-506-review.md](x10-o7-anti6-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_anti6_audit.py](verify_506_x10_o7_anti6_audit.py), 159 exact checks, no shared code, under 7 minutes at 192 MB): AUDIT-STATUS: <<item 1 **PASS with repairs** (Theorem A and Lemmas 4.1-4.2 re-derived line by line: the marginal bound, the reverse Berry-Esseen direction, Slepian for rho_S >= 0 and the union bound are correct; R-O7A6-1: the smoothing boundary term is 0.0055228... at w_1 and 0.006210... at w_3, not <= 0.00523 - display corrected, totals unaffected; R-O7A6-2: det Sigma > 0 is not checked by the packet verifier although §2 says it is - true exactly for all four pairs, checked in the audit); item 2 **PASS with repairs** (Theorem B reproduced independently by exact rational arithmetic: sup Gap >= 0.507530767121 > 1/2 at z = (-43/125, 181/500) with the other coordinates at -eta_L, which resolves (6.1*) as stated on the >= 1/2 side - the question is a disjunction and the certificate proves its first alternative, not a weaker form; the u = 2 bound 0.02216 < 1/4 and the u = 1 bound < 0 are correctly reported as non-exclusions); item 3 **PASS with repairs** (my own exact sweep over L = 4..600 reproduces [4,464], the single failure at 465 and [466,600], so the range claims are right; R-O7A6-3: the sentence "every merged note states it open outside [4,464]" is inaccurate for (6.1) at [466,600], where the sweep certifies it - only L > 600 is open; no merged theorem is contradicted: LLT-1 and saddle §5 use (6.1) only conditionally, and the positive ranges asserted are [4,80], [4,419], [4,464] and [466,600], none at 465); item 4 **PASS** (the L = 4 brute force over all 4^4 reads and all start windows reproduces the profiles and the joint second moment of the production function); item 5 **PASS with repairs** (the failed approaches are real, with R-O7A6-6 narrowing the Hellinger scope to L >= 10^5; the recommendation is sound: a uniform-in-L four-coordinate bound needs uniform brackets for d_i, s_i and E_i, a replacement pair family needs a uniform (7/8,1/8) witness or orthant bound, and the full 467-coordinate route needs the Toeplitz DFT and (H-cov)); item 6 **PASS** (O7 stays OPEN, E27 keeps its label, Lemma W untouched, no leaf upgraded, no claim removed by an earlier audit reintroduced); item 7 **PASS with repairs** (the packet verifier reruns OK (138 exact checks) in 177 s at 21 MB and is substantive, but R-O7A6-4: five of its ten "mutations" are already false unmutated, and R-O7A6-5: its L = 4 brute force validates a parallel joint_moment_at, not the production joint_moment, and it pins only the lower bracket end of d_i); independent audit verifier OK (159 exact checks), no shared code, under 7 minutes, 192 MB.>>. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**The four-coordinate certificate is not uniform in `L`; the Berry-Esseen error diverges (2026-12-18, `o7anti7` packet; unaudited).** The note [x10-o7-anti7-506.md](x10-o7-anti7-506.md) §0 (exact verifier [verify_506_x10_o7_anti7.py](verify_506_x10_o7_anti7.py), 377 exact checks, no shared code, about 90 s at 23 MB) attacks the uniform-in-`L` question left by anti6. Proved for `L >= 5000` with `T_L = Bin(L,1/20)(K_L+1)`: the exact profiles `(12,2L)/m`, `(13,2L-2,1)/m`, `(4,12,2L-4)/m`, `(1,2,13,2L-4)/m`, `(2,12,2L-2)/m`, `(1,14,2L-3)/m` at the four tested windows (`m = 2L+12`); `T_L <= exp(1-L/888)`; `P_d(K_L+1) = T_L G_d` with `G_0 = 1`, `3/4 <= G_1 <= 9/10`, `2/5 <= G_d <= 9/10` (`d = 2,3`); `a_d = P_d(K_L+1)(1 +- 1/42)` and `m_d = P_d(K_L+1)(1 +- 1/2500)`; `T_L/8 <= Var_x(F_{w_i})/eta_L^2 <= (11/10)T_L` and `|s_i-1| <= 2/(5L)`; `|d_i| <= sqrt(n_L T_L)/(2 sqrt2 B_L)`; and the third-moment ratio `rho_1 >= 1/(25 sqrt T_L)`. Hence the explicit Berry-Esseen error of anti5 Theorem 1 (repaired constants) is at least `(1/27)/sqrt(T_L n_L)`, which is `>= 1/8` for every `L >= 80000`: no choice of the smoothing parameter makes the four-coordinate bound uniform, and there is no `L_2` for which it certifies `(6.1)` false on all `L >= L_2` (with error `>= 1/8` the chain's best possible conclusion is `< 1/8`, not `> 1/8`). The bound can be non-vacuous only on a bounded window: exact computation gives `|d_i| <= 1/100` at `L = 30000`, while the exact error lower bound is `0.096` at `L = 50000` and `17.8` at `L = 60000`. The error bound is uniform in the candidate `g` at `w = A^L` (it uses only the truth `S_L`), so no pair family repairs the Gaussian comparison. In the sparse regime `n_L T_L -> 0` (exact `n_L T_L = 0.157` at `L = 50000`) the comparison law is compound Poisson/max-type; the exact intensity ratios are `|p_g(j)/p_S(j)-1| <= 1/100` at `L = 60000`, so `(6.1)` is expected to be false for all large `L` - **conjectured**, not proved. The O7 slice line should therefore be read with this obstruction: an `A`-based `B`-scaled separation lemma cannot be uniform at `B ~ L` for large `L`. Lemma W and O7 stay **OPEN**; E27 keeps its label.
**Independent audit (2026-12-18, `o7anti7audit` packet).** [x10-o7-anti7-506-review.md](x10-o7-anti7-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_anti7_audit.py](verify_506_x10_o7_anti7_audit.py), 560 exact checks, no shared code, about 200 s at 105 MB): AUDIT-STATUS: <<overall all eight items **PASS with repairs** (R-O7A7-1--R-O7A7-14; O7 remains OPEN)>>. Independently reproduced: the window profiles at `L = 2..12` for both truths, `T_L G_d` with the `(SD)` identity, the `G_d` brackets, `T/8 <= Var <= 11T/10`, `|s_i-1| <= 2/(5L)`, `rho_1 >= 1/(25 sqrt T_L)`, the Berry-Esseen error lower bound `>= (1/27)/sqrt(T_L n_L) >= 1/8` for every `L >= 80000` (exact `E_lb = 727` at `80000`), and the Section 4 table after the repairs. The note's line `|t_0-2t_1+t_2| <= T/100` is false (exact closed form, `<= T/25` for `L >= 5000`), so Lemmas 3.5 and 3.6 are repaired with their conclusions unchanged; three table entries, the `x_L` column label, the non-vacuous window (roughly `[2.5e4, 5.1e4]`, not `[2.8e4, 4.6e4]`) and Theorem 3's scope are repaired; the packet verifier prints 377 checks (the note said 372) in about 110 s. No merged claim relied on the chain being uniform in `L`: the only such places are the anti6 Section 8(i) recommendation and its repetition in the anti6 review, both hypothetical and superseded. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Sparse regime: the far mass saturates and the width-`L` spectrum is exponentially weak; the max-type comparison stays open (2026-12-18, `o7sparse` packet; unaudited).** The note [x10-o7-sparse-506.md](x10-o7-sparse-506.md) §0 (exact verifier [verify_506_x10_o7_sparse.py](verify_506_x10_o7_sparse.py), 319 exact checks, no shared code, about 3 s) attacks the sparse-regime comparison recommended by anti7 §5 and the width-`L` spectrum statistic. Proved there: the near event is a lower binomial tail, `Pr_x[k <= K_L] <= exp(-L D(K_L/L || 1/20))`, so the far-event mass tends to `1` (exact `0.938884...` at `L = 1000`) and the sparse parameter is the entrance pmf `n T_L` (certified `<= 1` at `L = 67603`, `<= 1/5` at `70000`), not `n` times the far mass; the weighted atom sum `sum_j 59^{-j} N_j` has mean `<= 1.023 n_L T_L`; the quantile form of `(6.1)`; and `TV < 3/4` would refute `(6.1)`, while the concentration route to it is not excluded and the Hellinger route is closed (saddle Corollary S4). The remaining weighted-truncation route needs the pointwise intensity bound (W) `|p_g(j)/p_S(j)-1| <= c/L` uniformly in `j`; the exact maxima of `L|p_g(j)/p_S(j)-1|` are `8.596, 8.752, 8.814, 8.832, 8.845` at `L = 10, 25, 60, 100, 200` (**evidence only**; no proof; corrected by the audit R-O7SP-7). Hence `(6.1)` at the pair for large `L` stays **OPEN** (anti7's conjecture is neither proved nor refuted) and no merged statement is narrowed. For the width-`L` spectrum: at `A^L` the noisy coordinate has exact masses `(19/20)^L 2(L+342)/(57m)` and `(19/20)^L(114L+42124)/(3249m)` with gap `(56/57)^2(19/20)^L/m`, and standardised signal `< 1` for every `L >= 594` at `n <= 5121 L^5` (deconvolved: `L >= 162`, in particular `484`, after the audit; the earlier crude threshold was `484` on a false variance step, R-O7SP-5), so no width-`L` window coordinate can give an O7 certificate; the aggregated top-lag and top-triple cells do separate the pair (Theorem TopLag, Theorem TriLag) but remain obstructed in general at order 2 and order 3. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Independent audit (2026-12-18, `o7sparseaudit` packet).** [x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_sparse_audit.py](verify_506_x10_o7_sparse_audit.py), 1034 exact checks, no shared code, about 283 s at 63 MB): AUDIT-STATUS: <<overall **PASS with repairs** R-O7SP-1--R-O7SP-10 (O7 remains OPEN, E27 keeps its label); the lower-tail theorem, the quantile form, the TV criterion and the width-`L` noisy certificate are correct; the repairs concern the proof of the binomial domination, the exact far-mass truth, the `L >= 5000` scope of the atom-sum bound, the direction of the zero-mass inequality, the second-moment base (and the 484 deconvolution certificate), the (W) evidence maxima, and two scope/convention details of the quantile lemma>>. Independently reproduced: the read law by full four-letter enumeration; the profiles and their second difference; the mean identity; Lemma 2.1's domination by exact CDFs; the exact far masses `0.938884...` (`S`) and `0.938882...` (`g`) at `L = 1000`; the `T_L` point-mass Chernoff and the `n_L T_L` thresholds (exact boundary plus monotonicity; `n_L T_L = 0.157293...` at `50000`); the `103/100` atom-sum constant for `L >= 5000` (it fails at `L = 10, 25`); the quantile criterion on toy laws; the width-`L` masses, gap, top-lag cell and brute-force second moment; the noisy threshold `594`. The note's `Pr[A = 0] <= (1-t_x)^n` is false (the containment gives `>=`): the concentration route is not excluded; `Var_S >= V''^L - 1` is false from `L = 8` (the correct `c_L V''^L - 1` keeps the `484` deconvolution certificate via the exact `Delta^2`); the (W) maxima were off by one; the atom-sum bound needs `L >= 5000`; the `15.2` display needs the `2L/(57m)` bound. The packet verifier reruns `OK (319 exact checks)` and six further mutations are killed, but it does not pin the far-mass digits and does not check the (W) evidence. `(6.1)` for `L > 600` stays **OPEN**; O7 and E27 are unchanged.

**Pointwise intensity ratio proved; the two-run pair decided for `L >= 73000`
(2026-12-18, `o7w` packet; unaudited).** [x10-o7-w-506.md](x10-o7-w-506.md) §0
(verifier [verify_506_x10_o7_w.py](verify_506_x10_o7_w.py), `OK (156592
exact checks)`, about 5 s, no shared code) proves the missing lemma (W) of
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) §4 at the two-run pair, for
every `L >= 2` and every `0 <= j <= L`,
`|p_g(j)/p_S(j) - 1| <= 120/L`, from the exact identity
`p_g(j)/p_S(j) - 1 = (3136/57) H_j/(2(L+342)(L-1)G_j)` with
`H_j = ((L-20j)^2-L-360j)/(L-j)`, `G_j = 1 + 19(59L+18)j/((L+342)(L-j))`,
and the bound `|H_j|/G_j <= L+721`. It also proves the quantile-continuity
comparison (transport coupling plus smoothing; the window-mass form) and
Theorem P: for every `L >= 73000`, `n <= n_L`, every box
`I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]` with `Pr_g[I] >= 7/8` has
`Pr_S[I] >= 1/2`, so `(6.1)` is **FALSE** at the two-run pair for every
`L >= 73000`; this settles the anti7 conjecture at the pair (the proof is
Markov at the entrance scale, `n_L T_L <= 1e-11` from the Chernoff point
mass, (JNEAR) and monotonicity, no anti-concentration). The exact positive
range `[4,464] u [466,600]` and the failure at `465` are untouched; the pair
window `[601, 72999]` stays **OPEN**. Theorem T proves the
circulant-Toeplitz structure of `M_g` and reduces `(H-cov)` to the symbol
bound `min_k Lambda_k >= eta_L^2/(24L)`, which stays **OPEN** (the zero mode
is uncontrolled). No leaf is upgraded: O7 remains **OPEN**; E27 keeps its
label.

**Independent audit (2026-12-18, `o7waudit` packet).** [x10-o7-w-506-review.md](x10-o7-w-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_w_audit.py](verify_506_x10_o7_w_audit.py), 269886 exact checks, no shared code, about 20 s at 15 MB): AUDIT-STATUS: <<overall **FAIL as written, repaired by narrowing** (R-O7W-1--R-O7W-7; O7 remains OPEN, E27 keeps its label): items 1-3 **PASS with repairs** ((W), Lemma 2.2.1 and Lemma QC stand; R-O7W-1 endpoint certificate, R-O7W-3 evidence attribution, R-O7W-5 integer specialisation); item 4 **FAIL as written** (R-O7W-2: the containment step `s >= |c| - t => [-t,t] subset [c-s,c+s]` is false, exact instance c=10, s=19/2, t=1, so the negative decision at `L >= 73000` is withdrawn and Theorem P is narrowed to `s_w >= b_w + t`); item 5 **FAIL as written** (R-O7W-6: `M_g` is PSD but not circulant-Toeplitz, exact `L = 4` counterexample; the symbol reduction is withdrawn and `(H-cov)` stays the separate open hypothesis); item 6 **PASS with repairs** (O7 OPEN, E27 label, no leaf upgraded, no milestone claim, exactly epsilon = 1/20; the pair window is `L >= 601` after R-O7W-2); item 7 **PASS** (packet verifier reruns OK (156592 exact checks) in 1.8 s at 14 MB, substantive; 12 of 14 mutations killed, `721 -> 720` and `L0 73000 -> 72999` survive; no finite check of Theorem P/T); item 8 **PASS with repairs** (the pointer is labelled unaudited and upgrades no label; its Theorem P and anti-concentration sentences are corrected by the audit paragraph)>>
The Theorem P sentences of the paragraph above are corrected: the containment step does not follow from the Markov bound, so `(6.1)` at the pair is **not** decided at `L >= 73000`; the pair window is `L >= 601` again. The `L = 73000` threshold is valid but not sharp (the displayed inequality already holds at `L = 72999`). (W) with `c = 120`, the transport and smoothing lemmas and the exact `n_L T_L` brackets reproduce; the integer smoothing specialization needs R-O7W-5. Theorem T's Toeplitz claim fails at `L = 4` (exact covariance values), and only positive semidefiniteness remains. Lemma W and O7 stay **OPEN**; E27 keeps its label.

**Audit repairs applied; Theorem P stays conditional and Theorem T is withdrawn (2026-12-18, `o7wfix` packet; unaudited).** [x10-o7-w-506.md](x10-o7-w-506.md) §0 and §8 (verifier [verify_506_x10_o7_w.py](verify_506_x10_o7_w.py), `OK (156869 exact checks)`, about 5 s, no shared code) applies R-O7W-1--R-O7W-7 against the audit at `bd287e17`. Repaired: the Lemma 2.2.1 endpoint certificate `760L^2+684400L > 0` (the earlier displayed estimate is false at `L = 73000`); the Section 2.3 evidence attribution (the five values are the `j = L` endpoint); the integer specialization of Lemma QC (`(E|Z-Z'|+1) sup_z`); the (JATOM) window scope (`d <= 3` profiles); and the Lemma 4.1 monotonicity, including the `K_L` sawtooth (`n_L T_L` is not monotone step by step; the exact two-scale bound gives `n_L T_L <= n_{73000}T_{73000} <= 1e-11`, with exact brackets `[1e-12,1e-11)` at `73000` and `[1e-24,1e-23)` at `100000`). Decided: Theorem P is kept only in its conditional form under `s_w >= b_w + t`; the missing quantile/anti-concentration input for `Z` is not proved, so `(6.1)` at the pair is **not** decided for `L >= 601`. Theorem T's Toeplitz/circulant claim is withdrawn; `M_g` is PSD, the `L = 4` instance has varying means and `Cov(F_{w_1},F_{w_0}) != Cov(F_{w_0},F_{w_19})`, and `(H-cov)` stays the separate open hypothesis. No leaf is upgraded: O7 remains **OPEN**; E27 keeps its label.

**Independent re-audit (2026-12-18, `o7wfixaudit` packet).** [x10-o7-wfix-506-review.md](x10-o7-wfix-506-review.md) §0. Verdicts (verifier [verify_506_x10_o7_wfix_audit.py](verify_506_x10_o7_wfix_audit.py), 233604 exact checks, no shared code, about 40 s at 44 MB): AUDIT-STATUS: <<overall **PASS with repairs** (R-O7WF-1--R-O7WF-3; O7 remains OPEN, E27 keeps its label): item 1 **PASS with repairs** (the endpoint certificate `(L+721)(1121L+342)-(361L+721)(L+342) = 760L^2+684400L` is exact and the false estimate is gone; R-O7WF-2: the intermediate constant chain of the (2.1) derivation was arithmetically wrong and is corrected, (2.1) itself unchanged); item 2 **PASS with repairs** (R-O7WF-3: the five evidence values are the `j = L` endpoint rounded to three decimals, not exactly equal to it; the sparse review's `j` attribution is inconsistent, confirmed); item 3 **PASS** (the integer smoothing specialization `(E|Z-Z'|+1) sup_z` is derived correctly and is not applied to the lattice pair); item 4 **PASS** (`d <= 3` is the audited (JATOM) scope and covers every window of the pair's truths); item 5 **PASS with repairs** (R-O7WF-1: the exact `K_L` ratio is `nT(73000)/nT(72999) = 1.24965...`; the two-scale argument is complete, but the displayed block-start bound was not an upper bound - the exact ratio `0.9737245...` exceeds the displayed `0.9722920...` - and is replaced by the rigorous decreasing bound `U(q_0) = 0.9745584... < 1`; `n_L T_L <= 1e-11` and `(2L+12)^2 (105/100) nT_L <= 1/4` for every `L >= 73000` stand); item 6 **PASS** (Theorem P is conditional only, no negative decision for (6.1) is claimed, the added hypothesis is not assumed to hold at the pair, and the exact brackets `[1e-12,1e-11)` at `73000` and `[1e-24,1e-23)` at `100000` are verified); item 7 **PASS** (no symbol or zero-mode claim remains as a claim; `M_g` is PSD by a principal-submatrix argument; the `L = 4` covariance counterexample is reproduced exactly; `(H-cov)` stays the separate open hypothesis); item 8 **PASS** (scope); item 9 **PASS with caveats** (packet verifier reruns `OK (156869 exact checks)` at 15.5 MB; `L0 73000 -> 72999` is now killed and `721 -> 720` is killed at the certificate `[B2]`, but mutating only the loose `[B]` bound check still survives; 18 mutations in total, including statement-level ones, are all killed under `--mutate`; comparisons are exact, no substring matching, every check is fatal; `[E2]`'s block-start check does not compare its formula with the exact ratio, which is why it did not catch R-O7WF-1); item 10 **PASS** (the O7 pointer is accurate as of its packet, labelled unaudited, and upgrades no label; the earlier refuted Theorem P/Toeplitz sentences survive only as historical text corrected by the following paragraphs)>>

**`(H-cov)` refuted for `L >= 20000`; the anti-concentration input isolated (2026-12-19, `o7quant` packet; unaudited).** [x10-o7-quant-506.md](x10-o7-quant-506.md) §0 (exact verifier [verify_506_x10_o7_quant.py](verify_506_x10_o7_quant.py), 67 exact checks, no shared code). For the two-run witness family, `(H-cov)` as used in Theorem M4 is **FALSE** for every `L >= 20000`: `lambda_min(M_g/eta_L^2) <= trace/K <= (103/100) T_L <= (103/100) exp(-L/1000) < 1/(24L)`, using the audited `(JATOM)` and Lemma 2.3; it remains verified at `L = 4..10` (imported audited; `L = 4` independently checked) and is undecided on `11..19999`. For `Z = sum_j (-1)^j 59^{-j} N_j`, `E|Z| <= A` implies `Psi_Z(4A) >= 1/2`, so no anti-concentration bound below `1/2` holds at that scale; and `E[Psi_Z(|Z-Z'|)] < 3/8` would refute `(6.1)` at the pair. Lemma QC gives `E|Z-Z'| <= 120 A/L` but does not bound this window expectation; the exact missing statement is the quantile separation `u_g(7/8) < v_S(1/8)`, for which `E[Psi_Z(|Z-Z'|)] < 3/8` is a sufficient analytic certificate. No decision for `(6.1)` beyond `[4,464] u [466,600]` and the failure at `465`; Theorem P stays conditional. O7 remains **OPEN**; E27 keeps its label.
AUDIT-STATUS: <<Independent audit `o7quantaudit-20261218` (2026-12-19),
[x10-o7-quant-506-review.md](x10-o7-quant-506-review.md) §Verdicts Verdicts
(verifier [verify_506_x10_o7_quant_audit.py](verify_506_x10_o7_quant_audit.py),
84 exact checks, no shared code): overall **PASS with repairs** (R-O7Q-1,
R-O7Q-2, R-O7Q-6, R-O7Q-7; O7 remains OPEN, E27 keeps its label): item 1
**PASS with repairs** (the `(103/100) T_L < 1/(24L)` inequality at `L >= 20000`
recomputed exactly at L = 20000/50000/100000; `(JATOM)` scope narrowed from
"every window" to "L >= 5000, d <= 3 profiles" per R-O7SP-3/R-O7W-7; the
`d > 3` trace step is unproven by any audited import but empirically
supported; Theorem HC's conclusion unaffected); item 2 **PASS** (L = 4 exact
covariance check correct and correctly scoped; L = 4..10 verified finite;
11..19999 undecided, not overclaimed); item 3 **PASS** (E|Z| <= A implies
Psi_Z(4A) >= 1/2 derived exactly; missing statement (M0) and certificate
(M1) correctly isolated as open); item 4 **PASS** ((6.1) OPEN for L >= 601;
range [4,464] u [466,600] and failure at 465 untouched; no stronger claim);
item 5 **PASS** (O7 OPEN, E27 label kept, no leaf upgraded, milestone 2 not
complete, exactly epsilon = 1/20, no new axiom/sorry/admit); item 6 **PASS**
(packet verifier OK (67 exact checks), checks test stated claims at stated
strength, exact parsing not substring, mutation-tested); item 7 **PASS**
(O7 entry text accurate, unaudited, upgrades no label; this AUDIT-STATUS
added). Every packet item passes after the repairs.>>

**`(M1)` proved on `L in [40000,46000]`: `(6.1)` is false at the pair there (2026-12-19, `o7m0` packet; unaudited).** [x10-o7-m0-506.md](x10-o7-m0-506.md) §0 (exact verifier [verify_506_x10_o7_m0.py](verify_506_x10_o7_m0.py), `OK (30 exact checks)`, about 13 s, no shared code). New Lemma M0-1 (unit-coordinate window bound): for `Z = sum_j (-1)^j 59^{-j} N_j`, conditioning on all counts but `N_0` (coefficient exactly `1`) gives `Psi_Z(delta) <= (floor(delta)+1) E[pmax(Bin(N,q))]`, which replaces the useless span-`h` lattice count of `(M3)`. At the pair (`d <= 2`, `n = n_L`): `q <= 1/2` (from anti7 Lemma 3.1 at `k = K` and log-concavity of `P_d`), `N_rem` concentrates (`>= n/4` w.h.p.), `lambda_0(w) >= n_L T_L Gmin`, `E|Z-Z'| <= (120/L)(103/100) n_L T_L` (Lemma QC, `(JATOM)`). For every `L in [40000,46000]` the exact certificate `333 s^2 n_L T_L Gmin >= 212` and `(1+(120/L)(103/100) n_L T_L)(s+1/100) < 3/8` holds for some `s` (`1/1000` grid, exact at every `L`; the two grid misses `40003, 40026` by the exact optimal-`s` inequality), so `(M1) E[Psi_Z(|Z-Z'|)] < 3/8`, hence by Theorem Q no `(6.1)`-box exists and `(M0) u_g(7/8) < v_S(1/8)` holds there. The certificate provably fails at `39000` and `47000`; `(M0)` outside the interval (in particular `L >= 73000`) stays **OPEN**. Theorem P is subsumed on the interval (its box hypothesis is empty) and stays conditional elsewhere. O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7m0audit-20261219` (2026-12-19), [x10-o7-m0-506-review.md](x10-o7-m0-506-review.md) §Summary of verdicts (verifier [verify_506_x10_o7_m0_audit.py](verify_506_x10_o7_m0_audit.py), 73 exact checks, no shared code): overall **PASS with repairs** (R-O7M0-1--R-O7M0-7; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (Lemma M0-1 re-derived: the coefficient of `N_0` is exactly 1, a window meets `c+{0..N}` in at most `floor(delta)+1` integers, for integer and non-integer `delta`); item 2 **PASS with repairs** R-O7M0-1 (`q <= 1/2` follows from anti7 Lemma 3.1 at `k = K` and log-concavity, but only for profiles with `d <= 2` and `L >= 5000`; `w_2` has `d = 3`); item 3 **PASS with repairs** R-O7M0-3 (the mean is `L/20+14d/15`, and `2000/L <= 1/2` is false at `L = 1067`; the repaired Cantelli chain keeps the statement); item 4 **PASS with repairs** R-O7M0-1 (`Gmin` formula checked exactly at `L = 100,1000,40000,46000`; the bound is at `w = A^L` only); item 5 **PASS with repairs** R-O7M0-1 (Lemma QC and `(JATOM)` at their audited scopes; `(W)` is proved at `w = A^L`, so the claim is at that coordinate); item 6 **PASS with repairs** R-O7M0-4 (the pmax factor is `(101/100)sqrt(100/99) < 102/100`, not `101/100`; with `(102/100)s+1/1000` the exact certificate holds at every `L in [40000,46000]` (grid run `[39253,46023]`) and fails at `39000`, `47000` with the optimal real `s`; no `40003/40026` fallback is needed); item 7 **PASS with repairs** (the chain `(M1) => (M0) => not (6.1)` is checked; the decided range is exactly `[40000,46000]`, not more; the inert upper box side is proved, R-O7M0-6; the displayed proof of Theorem Q has an upstream marginal step that deserves a separate spot re-audit, not charged to this target); item 8 **PASS with repairs** R-O7M0-5 (Theorem P is out of scope below `L = 73000`; its box hypothesis is not empty - a large box has `Pr_g = 1`; only its negative-decision role on the interval is superseded); item 9 **PASS** (O7 OPEN, E27 label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/sorry/admit, no removed claim reintroduced); item 10 **PASS with repairs** R-O7M0-7 (the packet verifier reruns `OK (30 exact checks)`; 13 of 19 further statement-level mutations survive, including `212 -> 211`, `333 -> 334`, the `n_L` formula and the `d` range; non-vacuous but not a complete pin; the audit verifier `OK (73 exact checks)` is); item 11 **PASS with repairs** (the entry is accurate after this AUDIT-STATUS; it was labelled unaudited, no label upgraded).>>

The `d <= 2` phrase of the paragraph above applies only at `w = A^L`; the two `1/1000`-grid misses are an artifact of the pre-repair constant; and the Theorem P sentence is corrected: it is out of scope on the interval and its hypothesis is not empty.

**Spot re-audit of Theorem Q: the marginal step is false; the `[40000,46000]` negative decision is not established (2026-12-19, `o7tq` packet; unaudited).** [x10-o7-tq-506.md](x10-o7-tq-506.md) §0 (exact verifier [verify_506_x10_o7_tq.py](verify_506_x10_o7_tq.py), `OK (94 exact checks)`, about 6 s, no shared code). The requested spot re-audit of Theorem Q of [x10-o7-quant-506.md](x10-o7-quant-506.md) §3.1 decides the marginal step `mu_S(J) <= 1/8` **negatively**: from `Pr_S[I] <= 1/8` nothing follows for the marginal `J = I_w` (a marginal dominates the joint). An exact centred counterexample with `K = 20` coordinates has a `(7/8,1/8)` box, `mu_S(J) = 7/8 > 1/8` and `E[Psi_Z(|Z-Z'|)] = 1/8 < 3/8`, so Theorem Q is false as a general statement and no threshold above `1/8` can be repaired without extra structure. At the two-run pair Theorem Q is **OPEN**: at `L = 4`, `n = 1` every coupling has `E[Psi] >= 768569/1440000 > 3/8`, the monotone values at `n = 2,3` are `0.4336...`, `0.3793...`, and no box witness exists at `n = 1,2` (exhaustive counts `9`, `389`). Consequently Corollary M0-7 of [x10-o7-m0-506.md](x10-o7-m0-506.md) (the `(M0)`/`(6.1)` decision on `[40000,46000]`) is **not established**; Theorem M0-6's computation stands, but `(M1) => (M0)` is not proved. `(6.1)` on `[40000,46000]` is open, not refuted. O7 stays **OPEN**; E27 keeps its label; milestone 2 is not complete.

AUDIT-STATUS: <<Independent audit `o7tqaudit-20261219` (2026-12-19), [x10-o7-tq-506-review.md](x10-o7-tq-506-review.md) (audit verifier [verify_506_x10_o7_tq_audit.py](verify_506_x10_o7_tq_audit.py), 124 exact checks, no shared code): overall **PASS with repairs** (audit repairs R-O7TQ-4--R-O7TQ-8, applied to the note; the packet's own R-O7TQ-1--3 are in its §6; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (the marginal step is false; `Pr_S[I] <= 1/8` gives only `mu_S(J) >= Pr_S[I]`; LLT-1 does not supply an upper bound on a marginal); item 2 **PASS with repairs** R-O7TQ-7 (the `K = 20` toy is exact - box masses `7/8`, `0`, `mu_S(J) = 7/8`, `E[Psi] = 1/8 < 3/8`, every threshold above `1/8` refuted - but it is not a pair, so it refutes the general implication, not Theorem Q at the pair, which stays OPEN); item 3 **PASS with repairs** R-O7TQ-4/R-O7TQ-5 (all `L = 4` values reproduced exactly: `Psi(0) = 768569/1440000`, monotone `E[Psi] = 1944124937837/3456000000000`, `E|Z-Z'| = 6932161271/92420550000` optimal for `|.|`, CDF gap `931/12500`, `n = 2, 3` pins `0.4336...`, `0.3793...`, `3` distinct interval events with `mu_g >= 7/8` and minimum `mu_S = 2252471/2400000`; the box counts were `9`, `389` only because the verifier's coordinate list contained the whole genome as a duplicate of `A^L` and its intervals were centred at `phi_g` instead of `p_g`; the actual `(6.1)` family has `2`, `5` boxes with minima `4390259/5400000`, `12697791279209/14580000000000`, so no witness either way); item 4 **PASS** (Corollary M0-7 of the m0 note is correctly labelled not established, Theorem M0-6's exact computation stands, `(M1) => (M0)` is not proved; the m0 audit's caveat is now resolved; the `o7m0` paragraph above still displays the decided claim and is withdrawn only here and in the target note, a follow-up repair is recommended); item 5 **PASS with repairs** R-O7TQ-8 (Proposition 3.1 is correct; Proposition 3.2 was ambiguous - on the literal reading false in the toy - and now excludes only the same box with some coordinate `mu_S <= 1/8`); item 6 **PASS** (O7 OPEN, E27 label kept, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no axiom/sorry/admit, the refuted merged statement is named); item 7 **PASS with repairs** R-O7TQ-4 (packet verifier reruns `OK (94 exact checks)` after the repair, under `ulimit -v 1500000`, about 3 s; exact parsing, no substring tests; 19 further mutations tried: 12 killed including every mutation of the checked code, 7 survive only as weakened pins with slack, e.g. `pmax > 3/8 -> > 1/2`, `E == 1/8 -> <= 1/4`, `N1 == 81 -> >= 81`); item 8 **PASS with repairs** (the entry is accurate after this AUDIT-STATUS; it was labelled unaudited and upgrades no label).>>


**m0 note repaired; the pair form of Theorem Q: mean-shift barrier, still OPEN (2026-12-19, `o7qpair` packet; unaudited).** [x10-o7-qpair-506.md](x10-o7-qpair-506.md) §0 (exact verifier [verify_506_x10_o7_qpair.py](verify_506_x10_o7_qpair.py), `OK (74 exact checks)`, about 27 s at 13.5 MB, no shared code). The m0 note's Corollary M0-7 is withdrawn in R-O7M0-8; only Theorem M0-6's exact computation `(M1)` on `[40000,46000]` stands, and `(M0)`/`(6.1)` there are open. Proved: the pair structure (`m = 2h`; the exact start profiles at `A^L`; `p_g-p_S = +1/m` at `A^L`, `0` at the middle windows, `-1/m` at the two end windows; `T(S) subset T(g)` plus `C A^{L-2} C`) and the maximal-witness reduction: the pair form is exactly `Pr_S[A >= u_g(7/8)] <= 1/8 => min_w Pr_S[A(w) >= u_g(w,7/8)] <= 1/8`, i.e. excluding strong negative dependence under `S` at the `g`-quantile thresholds. Computed exact at `n = n_L`: the mean-shift Chebyshev bound `E[Psi] >= max(0,1-16(v+V')/D^2) max(0,1-16v/D^2)` is `>= 3/8` for every `L in [4,600]` except `398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576`, so `(M1)` fails at the other 583 values; thirteen exceptions lie in the positive range `[4,464] u [466,600]` (`465` is the failure). No refutation of the pair form is available on the known range. The pair form stays **OPEN**; O7 remains **OPEN**; E27 keeps its label.
AUDIT-STATUS: <<Independent audit `o7pairaudit-20261219` (2026-12-19), [x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md) (audit verifier [verify_506_x10_o7_qpair_audit.py](verify_506_x10_o7_qpair_audit.py), 973960 exact checks, no shared code): overall **PASS with repairs** R-O7PQ-1--R-O7PQ-5 (O7 remains OPEN, E27 keeps its label, no label upgraded): item 1 **PASS** (R-O7M0-8 is in force in the m0 note's status, §0, Corollary M0-7, its former proof, §4, the import sentence and the ledger; only Theorem M0-6's exact `(M1)` computation on `[40000,46000]` stands and `(M0)`/`(6.1)` there are open; the `o7m0` paragraph above is superseded by this AUDIT-STATUS chain); item 2 **PASS** (the pair structure is recomputed exactly for `L = 2..40`: `m = 2h`, `T(S) subset T(g)` plus exactly `C A^{L-2} C`, the window counts, the start profiles `(6,L)/(L+6)` and `(13,2L-2,1)/(2L+12)` at `A^L`, and `p_g-p_S = +1/m, 0, -1/m`); item 3 **PASS with repairs** R-O7PQ-1--R-O7PQ-3 (Lemma 3.1's joint `Pr_g[A >= ell*] >= 7/8` is not established - exact two-coordinate counterexample - and is narrowed to the marginal statement; (MW) is sufficient for the pair form, not proved equivalent, and a box witness with `(M1)` implies (MW) failure while (MW) failure alone does not refute; the `K = 20` toy does **not** violate (MW) at `ell*` (joint `S`-tail `7/8`), it shows negative dependence at the box's own lower side); item 4 **PASS** (the exception tuple and the `14`/`583` counts are independently recomputed exactly by a full read-law coefficient route; `L = 4` barrier `0.99986...`, `L = 398` exactly `0`, the blocks `[420,421]`, `L = 465`, `L = 600` pinned; the Gaussian comparison at the thirteen is labelled computed float, evidence only, and used in no proof); item 5 **PASS with repairs** R-O7PQ-4 (the mean shift is `595.7...` standard deviations, `D^2/(n Var_g)` exactly pinned, and the exact `L = 4` barrier contradicts the spurious `0.044` bound; the full `Z`'s lattice span is `59^{-(L-K_L-1)}`, not `59^{-(K+1)}`; the failed approach is recorded and not used); item 6 **PASS** (O7 OPEN, E27 label kept, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 7 **PASS with repairs** R-O7PQ-5 (the packet verifier reruns `OK (74 exact checks)` in 27 s at 14.5 MB; exact arithmetic, no substring tests; 17 further mutations tried: 9 killed, 8 survive only as weakened pins or removed checks, e.g. `[E] 3/8 -> 1/2`, the `[D]` ratio threshold, the `[F]` tuple equality, the `[B] q_S` pin; its docstring's "ten" is corrected to "fourteen"); item 8 **PASS with repairs** (the entry is labelled unaudited and upgrades no label; its "exactly (MW)" is narrowed by R-O7PQ-2).>>


**Maximal-witness lemma: shift structure, exact mean identities, and the coordinate comparison that stays uncertified (2026-12-19, `o7mw` packet; unaudited).** [x10-o7-mw-506.md](x10-o7-mw-506.md) §0 (exact verifier [verify_506_x10_o7_mw.py](verify_506_x10_o7_mw.py), `OK (15 exact checks)`, about 8 min at `C0 = 1`, no shared code). It attacks `(MW)` of [x10-o7-qpair-506.md](x10-o7-qpair-506.md) under R-O7PQ-1--5 and does **not** prove or refute it. Proved: the shift identities `k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C]`, `k(Y,B) = k(Y,A^L) + delta_0 + delta_{L-1}` and `sum_j k(Y,w_j) = L(L-#A) + #A - #C`; the signed spectral identity `q_g - q_S = (1/m)[K(.|A^L) + K(.|B) - K(.|w_0) - K(.|w_{L-1})]` (hence `TV <= 2/m` and the exact mean identity for every statistic); the exact three-value mean structure `Delta(A^L) = Delta(B) = D_A = (1/m)(G_0-2G_1+G_2)`, `Delta(w_0) = Delta(w_{L-1}) = -D_A`, `Delta(w_j) = (1/m)(G_1-2G_2+G_3)` for middle `j`; and closed-form per-read moments (`G_d`, `G2_d`) costing `O(K_L)` per window. Computed exact at `n = n_L`: some window has `shift = sqrt(n)(phi_g-phi_S)/sqrt(Var_S) >= 5` for every `L in [4,290]`, and at all fourteen mean-shift-barrier exceptions the middle window `w_1` maximises `shift^2` with `|shift| >= 60` (the shift itself is negative at seven of them; R-O7MW-1), with the sign of `D_A` tabulated (it flips with `L`). `(MW)` remains **OPEN**: the missing exact comparison at `w_1` needs a rigorous lower bound on the `g`-tail at `u_g(w_1,7/8)` (Berry-Esseen with an explicit constant) and an exact Chernoff upper bound on the `S`-tail. The pair form stays OPEN; `(6.1)` stays OPEN for `L >= 601`; O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7mwaudit-20261219` (2026-12-19), [x10-o7-mw-506-review.md](x10-o7-mw-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_mw_audit.py](verify_506_x10_o7_mw_audit.py), 91 exact checks, no shared code): overall **PASS with repairs** (R-O7MW-1--R-O7MW-6; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (shift identities and the window family exhaustive); item 2 **PASS** (signed spectral identity exact on every read, exact TV <= 2/m, mean identity); item 3 **PASS with repairs** (three-value mean structure from the read law and from G_d; R-O7MW-6 qualifies "three values" to L >= 3); item 4 **PASS with repairs** (closed forms against the full pmf, O(d)-term cost; R-O7MW-4 restores the 1/|x| normalisation in Var, R-O7MW-5 corrects the P_d memory estimate from 150 MB to 1.6 MB); item 5 **PASS with repairs** ([4,290] and the fourteen exceptions reproduced; R-O7MW-1: the shift at w_1 is NEGATIVE at seven of the fourteen, only |shift| >= 5 holds (in fact >= 60), and at L = 465 the best positive shift over the family is 1.284); item 6 **PASS** ((MW) neither proved nor refuted, E[Psi_Z] not exactly computable, Gaussian numbers labelled evidence only; R-O7MW-2/R-O7MW-3 correct sign errors inside that heuristic); item 7 **PASS** (scope, labels, exactly epsilon = 1/20, no axiom/sorry/admit); item 8 **PASS with repairs** (packet verifier reruns OK (15 exact checks) in 9m45s under a 1.4 GB virtual-memory limit; 18 mutations tried, 14 killed, 4 surviving weakened pins; [F] checks only shift^2, [G] only n <= 6); item 9 **PASS** (failed approaches recorded and not used; the joint state counts reproduced); item 10 **PASS** (the O7 pointer is accurate after the R-O7MW-1 wording repair, labelled unaudited, and upgrades no label)>>

**Rigorous Berry-Esseen lower tail and exact mgf Chernoff at the pair: `(MW)` proved for every `L in [4,600]` except `465` (2026-12-19, `o7be` packet; unaudited).** [x10-o7-be-506.md](x10-o7-be-506.md) §0 (exact verifier [verify_506_x10_o7_be.py](verify_506_x10_o7_be.py), `OK (3403 exact checks)`, about 6 s, no shared code). It supplies the two inputs left open by the mw note §5 (R-O7MW-1--6) for `(MW)` of [x10-o7-qpair-506.md](x10-o7-qpair-506.md) (R-O7PQ-1--5). Proved: the Berry-Esseen lower-tail bound `Pr_x[A(w) >= mu_x - z sigma_x/sqrt n] >= Phi(z) - rho_x/(sigma_x^3 sqrt n)` for every rational `z` (Esseen with `C_E = 1`, imported standard; `rho/(sigma^3 sqrt n) <= 2f/(sigma sqrt n)`), with the honest remark that `Phi(1.15) = 0.874928... < 7/8`, so `z = 1.15` gives `7/8 - O(10^{-4})`, not `>= 7/8`; the quantile transfer `Phi(z) - eps >= 7/8 => u_g(w,7/8) >= mu_g - z sigma_g/sqrt n`; the rational bound `Phi(z) >= 1/2 + (100/251)(z-z^3/6+z^5/40-z^7/336)` for `0 <= z <= 2`; and the exact mgf Chernoff bound `Pr[(1/n) sum F_i >= t] <= exp(-n(x(t-mu)-x^2 e_2/(2(1-y))))` for `y = xf < 1`, whose exponent at `x = d/(e_2+df)` is the exact rational `E = n d^2(1-y)/(2e_2)`, so `E >= 21/10` gives the tail `<= 1/8`. Computed exact at `n = n_L`: for every `L in [4,600]` except `465`, one of the four window types has `d > 0` and `E >= 21/10`, hence `min_w Pr_S[A(w) >= u_g(w,7/8)] <= 1/8`, i.e. `(MW)` holds there; at `L = 465` no window type reaches `E >= 21/10` (the best positive shift is at `B`, in `[1.2841,1.2842]`, with `E` in `[0.0034,0.0035]`), so `(MW)` stays open there. Consequently `(MW)` is proved at every `L in [4,600]` except `465` (it was previously open everywhere), and the pair form holds at those `L` (at the thirteen exceptions other than `465` by `(MW)` plus the inert upper side, `eta_L < 1/B_L` exact on `[4,10] u [25,600]` and failing exactly on `[11,24]`; elsewhere because `(M1)` is false), while `465` and `L >= 601` stay **OPEN** (the same certificate is verified at `L in [601,640]` and at `L = 5000` under `--long`, so `(MW)` is not confined to the audited range; the dense regime `[40000,46000]` is unreached). No new `L` is decided for `(6.1)`, which stays open for `L >= 601` (including `[40000,46000]`, where `(M1)` holds and `(6.1)` is open after R-O7TQ-1--8). O7 stays **OPEN**; E27 keeps its label.


**Independent audit (2026-12-19, `o7beaudit` packet).** [x10-o7-be-506-review.md](x10-o7-be-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o7_be_audit.py](verify_506_x10_o7_be_audit.py), `OK (2869 exact checks)`, no shared code, about 38 s at 19 MB): AUDIT-STATUS: <<overall **PASS with repairs** (R-O7BE-1--R-O7BE-4; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (Esseen with C_E = 1, rho/(sigma^3 sqrt n) <= 2f/(sigma sqrt n) with the factor 2, and the direction Phi(-z) = 1-Phi(z); finite third moment met; the per-window law is finitely supported, hence lattice, but no non-lattice hypothesis is invoked); item 2 **PASS** (u_g(7/8) is a lower quantile and the transfer is exact); item 3 **PASS with repairs** (R-O7BE-3: Phi_lower(6/5) = 9706129/10981250 = 0.883882..., not 0.884038...; both rational bounds are correctly directed); item 4 **PASS** (the mgf bound, the saddle x = d/(e2+df) and E = n d^2(1-y)/(2 e2) are exact; e^{21/10} > 8); item 5 **PASS with repairs** (R-O7BE-1: the 1.15 correction is right - Phi(1.15) < 7/8 gives 7/8 - O(10^-4), not 7/8 - O(10^-7) - and every certificate statement uses z = 6/5, but Theorem CERT and Corollary SWEEP omitted the Phi/eps hypothesis needed by Theorem QT); item 6 **PASS** (the sweep [4,600] gives exactly 465 uncertified and 596 certified, [601,640] and 5000 certify; independently recomputed with no shared code, with direct full-k cross-checks at L = 4, 600, 601, 640 and Table 1 reproduced); item 7 **PASS** (L = 465: every window fails, B is the only positive shift, in [1.2841,1.2842], with E in [0.0034,0.0035]); item 8 **PASS with repairs** (R-O7BE-2: (M0) is (6.1) FALSE at an inert-upper pair, so at the thirteen exceptions (MW) decides (M1) negatively and the pair form is newly proved there, and at 465 (M0) holds so the pair form holds; the note's "pair form stays OPEN at 465" and "not advanced at any new L" are wrong); item 9 **PASS** (O7 OPEN, E27 label kept, no leaf upgraded, milestone 2 not complete, exactly epsilon = 1/20, no axiom/sorry/admit); item 10 **PASS with repairs** (the verifier reruns OK (3404) and --long OK (3489); exact arithmetic, no substring test; 17 mutations tried, 12 killed, the survivors being the factor-2 step in eps, two sqrt-direction changes and two weakened pins; Table 1's row identities are not pinned by it; R-O7BE-4 corrects the [D] description); item 11 **PASS with repairs** (the entry is labelled unaudited and upgrades no label, but its count 3403 is stale - the verifier prints 3404 - and its pair-form clause about 465 is corrected by the AUDIT-STATUS)>>

**Dense regime reached: the certificate is runnable there and fails at seven checked `L` (2026-12-19, `o7dense` packet; unaudited).** [x10-o7-dense-506.md](x10-o7-dense-506.md) §0 (exact verifier [verify_506_x10_o7_dense.py](verify_506_x10_o7_dense.py), `OK (1260 exact checks)` in about 1m53s and `OK (1941 exact checks)` with `--long`, 39.6 MB peak RSS, no shared code). The exact moment computation that memory pressure killed in the `o7be` packet is replaced by the three-term recurrence of the differential identity `P'(z)(19+z)(1+59z) = P(z) ((L-d)(1+59z)+59d(19+z))` for `c_k = [z^k] (19+z)^{L-d}(1+59z)^d`, accumulating the two weighted truncated sums on the fly: `O(L)` bits, and no truncation error (the `k > K_L` tail is the exact closed form). All certificate decisions use unreduced integers. At `n = n_L`, `z = 6/5`, at each of `L = 40000, 41000, 42000, 43000, 44000, 45000, 46000` **every** window type `w_1, B, w_0, A^L` has `d <= 0` (in both the bracket and the exact-sqrt form) and `eps = 2 eta_L/(sqrt_lower(Var_g) isqrt(n_L)) > Phi_lower(6/5)-7/8 = 0.008882...`, so the be certificate fails at all of them: the shift is at most `44/10^6` in magnitude at `40000` and `2/10^6` at `46000`, and `eps` is at least `3.7` times the margin at `40000` and `80` times at `46000` (exact floors tabulated in the note). This supersedes the "dense regime unreached" clause of the `o7be` paragraph above for the moment computation only; the certificate still fails there, so no dense `(MW)` instance is certified. `(M1)` holds on `[40000,46000]` (m0 Theorem M0-6, repaired scope; the m0 certificate is recomputed at the seven `L`), so the pair form question there is exactly `(M1) => (M0)`, which stays open; `(6.1)` on the interval stays **OPEN**. The other `5994` values of the interval are not computed. O7 stays **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7denseaudit-20261219` (2026-12-19), [x10-o7-dense-506-review.md](x10-o7-dense-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_dense_audit.py](verify_506_x10_o7_dense_audit.py), 1931 exact checks, no shared code, 174 MB peak, under 1.5 GB): overall **PASS with repairs** (R-O7D-1--R-O7D-5; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (the recurrence re-derived and checked against a direct binomial route for L = 2..40, d <= 3, every k <= K_L, exact divisibility; the no-truncation identity checked against the full k > K_L tail of the complete pmf for L = 2..60, the tail nonzero); item 2 **PASS with repairs** (the 64-digit isqrt brackets are rigorous and no floating point enters any decision; R-O7D-1: both d forms and the eps' form use sqn = isqrt(n), and the eps bracket form uses sqrt_lower(Var_g), so the displayed forms are one-sided and do not by themselves prove d <= 0 or eps > margin - the audit verifier checks the opposite brackets (isqrt(n)+1, sqrt_lower for d, sqrt_upper for eps) and the exact n-based forms, and all seven dense L have d <= 0 and eps > margin at every window type); item 3 **PASS** (all seven dense L recomputed independently, every window fails, the 28 Table 1 pins reproduced as exact floors with both brackets agreeing; no dense L certified); item 4 **PASS with repairs** (R-O7D-4: the [G] z mutation is 3/2, not 1; reverting the f9978f28 forms as mutations, the d_pos_exact revert is killed but the dropped z_den in d_pos_sqrt and the mixed eps form SURVIVE the final verifier, as does a reversed sqrt bracket - recorded, a verifier-strength limitation); item 5 **PASS** ([4,600] with exactly 465 uncertified, the be Table 1, [601,640], and L = 5000 with shift >= 47261/50, E >= 445558, eps <= 109/10^10, all reproduced); item 6 **PASS** (no dense L certified, (MW)/the pair form/(M0)/(6.1) for L >= 601/O7 stay OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly epsilon = 1/20, no axiom/sorry/admit); item 7 **PASS with repairs** (the target verifier reruns OK (1260 exact checks) at 40.8 MB and OK (1941) with --long at 40.4 MB under ulimit -v 1500000; 15 mutations tried, 12 killed, 3 survived as above; R-O7D-2: DENSE is self-generated, not parsed from the note, and Table 1's floors are bracket floors shown two-sided; R-O7D-3: [C-long] is not a second route); item 8 **PASS with repairs** (this paragraph is accurate about what was computed, labelled unaudited, and upgrades no label; it carries the note's one-sided phrasing repaired in R-O7D-1, and this AUDIT-STATUS is added)>>

**Pair form at `[40000,46000]` not decided; dense certificate and chain both obstructed (2026-12-19, `o7m1` packet; unaudited).** [x10-o7-m1-506.md](x10-o7-m1-506.md) §0 (exact verifier [verify_506_x10_o7_m1.py](verify_506_x10_o7_m1.py), `OK (17974 exact checks)`, no shared code). It attacks the pair form `(M1) => (M0)` on `[40000,46000]`, where `(M1)` is proved (m0 Theorem M0-6, repaired scope). Proved: only the rescaled coefficient recurrence `(k+1) w_{k+1} = (L-d+1121d-1122k) w_k + 1121(L-k+1) w_{k-1}` for `w_k = c_k/19^{L-d-k}` (Lemma M1-1), verified against the direct binomial formula at small `L`. Not decided: `(MW)` at these `L` - the be certificate fails at every window type at the seven checked dense `L` (dense note, R-O7D-1--5), and the four-coordinate chain of anti5 was not completed in the dense regime (its third-moment term is already at the `1/50` boundary at `L = 40000` with the available moment bounds `rho_1 <= 2 f/sigma_1`, and the exact big-integer runs were killed by memory pressure). No box witness is known (which together with `(M1)` would refute the pair form) and no proof is known. `(M1)` stands, `(M0)`/`(6.1)` at `[40000,46000]` stay **OPEN**, the exact range `[4,464] u [466,600]` and the failure at `465` are untouched. O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7m1audit-20261219` (2026-12-19), [x10-o7-m1-506-review.md](x10-o7-m1-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_m1_audit.py](verify_506_x10_o7_m1_audit.py), 27118 exact checks default (54765 with --long), no shared code, about 61 s at 31 MB peak, under 1.5 GB): overall **PASS with repairs** (R-O7M1-1--R-O7M1-7; O7 remains OPEN, E27 keeps its label): item 1 **PASS with repairs** (the status is accurate - the pair form is neither proved nor refuted on [40000,46000], no new L is decided, Lemma W and O7 stay OPEN, no milestone completion - but the packet verifier's docstring claimed the opposite, "Decides (6.1) ... NEGATIVELY ... (Theorem M1-4)", repaired R-O7M1-3); item 2 **PASS with repairs** (the third-moment obstruction is real and recorded as an obstruction, not a proof: at L = 40000 the target verifier's expression holds with squared ratio 0.9807, while the available be-note moment bound 2 f/sigma_1 gives 1.58 times it, i.e. the term already exceeds 1/50; at L = 46000 even the target expression is 21 times the bound; the note's display `rho_1 <= 2 f sigma^{-2}` and its growth sentence were wrong - R-O7M1-1/R-O7M1-2); item 3 **PASS with repairs** (the seven dense L, the [4,600]\\{465}, [601,640] and 5000 sweep and the fourteen mean-shift exceptions are correctly attributed; the barrier is a [4,600] computation - R-O7M1-6); item 4 **PASS** (stationarity is only a recommendation; no proof of (MW) is attempted and nothing unproved is stated as proved); item 5 **PASS with repairs** (every exact computation in the note is reproduced, except the L = 40000 term as stated, which is R-O7M1-1; every open item is labelled open); item 6 **PASS** (O7 OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not complete, no merged statement contradicted, exactly epsilon = 1/20, no axiom/sorry/admit); item 7 **PASS with repairs** (the target verifier reruns OK (17974) at 24 MB; 22 mutations tried, 9 killed, 13 survived, including C1 -> 1/2, five chain constants, V <= 2 -> V <= 200 and four check deletions; exact field parsing exists but the note has no pin table, so the [E]/[F] pin machinery is dead code - R-O7M1-3/R-O7M1-4); item 8 **PASS with repairs** (the paragraph is accurate except the recurrence's last term L+d-k+1, which is L-k+1 - R-O7M1-5 - it is labelled unaudited and upgrades no label)>>

**Independent audit (2026-12-20, `o7btagaudit` packet).** [x10-o7-btag-506-review.md](x10-o7-btag-506-review.md) §0 (independent audit verifier [verify_506_x10_o7_btag_audit.py](verify_506_x10_o7_btag_audit.py), `OK (19 exact checks)` default, `--long` adds the closed-form shift scan `L = 4..290` plus the fourteen exceptions, peak memory < 100 MB, no code shared with any other 506 verifier). Independently recomputed from scratch: the shift identities (item 1), the signed spectral identity with exact `TV <= 2/m` (item 2), the exact three-value mean structure with `D_A` signs tabulated (item 3), the closed-form per-read moments with `O(K_L)` cost and one exact value (item 4), the shift scan at `n = n_L` -- `shift >= 5` somewhere for every `L in [4,290]`, `w_1` maximising `shift^2` with `|shift| >= 60` at all fourteen exceptions (item 5). Confirmed the note does not claim `E[Psi_Z]` at `n_L` is exactly computable (item 6). Confirmed Lemma W is proved at the pair but not in general, and no "Lemma SEP" is claimed in the O7 leaf notes (item 7). Confirmed the MW claim holds at every `L in [4,600]` except `465`; `465` and `L >= 601` stay OPEN (item 8). Scope: O7 stays OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit` (item 9). The btag verifier reruns OK; 12 further mutations tried, all killed or recorded as weakened pins (item 10). The O7 entry text is accurate, labelled unaudited, upgrades no label (item 11).
AUDIT-STATUS: <<Independent audit `o7btagaudit-20261220`, [x10-o7-btag-506-review.md](x10-o7-btag-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_btag_audit.py](verify_506_x10_o7_btag_audit.py), `OK (19 exact checks)`, no shared code): overall **PASS with repairs** (R-O7BT-1--R-O7BT-8; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (shift identities and the window family, exhaustive over every read for `L = 2..6`); item 2 **PASS** (signed spectral identity exact on every read for `L = 2..4`, exact `TV <= 2/m`, mean identity for every statistic); item 3 **PASS** (exact three-value mean structure `Delta(A^L)=Delta(B)=D_A`, `Delta(w_0)=Delta(w_{L-1})=-D_A`, `Delta(w_j)=D_M` for `1 <= j <= L-2`, recomputed exactly at `L = 2..10`); item 4 **PASS** (closed-form per-read moments, `O(K_L)` cost per window confirmed, exact `G_0(L=4,d=0)` value checked against direct evaluation); item 5 **PASS** (closed-form shift scan at `n = n_L`: some window has `shift >= 5` for every `L in [4,290]`; at all fourteen exceptions `398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576` the middle window `w_1` maximises `shift^2` with `|shift| >= 60`; `D_A` signs recomputed exactly and they flip with `L` as tabulated); item 6 **PASS** (the note states plainly that `E[Psi_Z]` at `n_L` is not exactly computable; no overclaim); item 7 **PASS** (Lemma W restricted to the support projection is stated exactly and is not proved; no "Lemma SEP" is claimed anywhere in the leaf notes at this scope); item 8 **PASS** (the claim "`(MW)` is proved at `n_L` for every `L in [4,600]`" is confirmed only as "`L != 465`": the audited o7m1/o7be notes prove `(MW)` at every `L in [4,600]` except `465`; `465` and `L >= 601` stay OPEN; any wording saying "465 included" is narrowed accordingly); item 9 **PASS** (scope: O7 stays OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`, no merged claim reintroduced); item 10 **PASS** (the mw packet verifier reruns `OK (15 exact checks)`; independent audit verifier prints `OK`; 12 further mutations tried on the btag verifier, all killed or recorded as weakened pins); item 11 **PASS** (the O7 gap-map entry text is accurate, labelled unaudited, upgrades no label; this AUDIT-STATUS added to the entry). Every packet item passes after the repairs.>>

**General fixed-order blindness: order-`floor(L/8)` in-class profile collisions and span-blind checks (2026-12-20, `o7blind` packet; unaudited).** [x10-o7-blind-506.md](x10-o7-blind-506.md) §0 (exact verifier [verify_506_x10_o7_blind.py](verify_506_x10_o7_blind.py), `OK (5060 exact checks)` in about 25 s, under 1.5 GB, no shared code). It serves rank 1 of [m2-route-review2-506.md](m2-route-review2-506.md) §3.2 and extends Theorem Blind of [lemmaw-select-506.md](lemmaw-select-506.md) §2 from `R = 4` to every `R`: for `L >= 32` and every `R <= L` with `2^{L-1} >= L+(L-1)N_tot(R,L)`, there is a prime `h in (2^{L-2},2^{L-1})` and a same-length in-class pair `S,g` with identical order-`<=R` profiles and different read laws. At `R = floor(L/8)` the hypothesis is proved for every `L >= 128`, so for every fixed `r` blindness holds at every `L >= max(128,8r)`: the order must grow at least linearly in `L` (the exact order edge is computed near `0.169L`). Theorem Span-R: on the pair, every adaptive check whose queried shapes have union of at most `R` offsets has the same transcript law under `S` and `g`, so no such check is both complete at one and sound against the other; this contains every single-shape statistic and every function of `q` coordinates with `q(r-1)+1 <= R`, and it retires span-`R` shared checks for the dense branch `X6'` (both pair words are in `H_6` for all sufficiently large `L`). Theorem Marginal-q is the per-coordinate companion (the `F_A(q)` threshold form with `R = 4` replaced by general `r`). Not covered: the aggregated `r`-mer spectrum, width-`L` statistics and joint classes over more than `R` offsets. Not a lower bound; no new `L` decided; O7 remains **OPEN**; E27 keeps its label.
AUDIT-STATUS: <<Independent audit `o7blindaudit-20261220` (2026-12-20), [x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_blind_audit.py](verify_506_x10_o7_blind_audit.py), `OK (21242 exact checks)`, no shared code): overall **PASS with repairs** (R-O7BL-1--R-O7BL-3; O7 remains **OPEN**, E27 keeps its label): item 1 **PASS** (Theorem FO-R, its counting and the Bertrand interval; the pair is nonconstructive); item 2 **PASS** (Theorem Span-R, Lemma Joint, the adaptive induction and the span consequences); item 3 **PASS with repairs** (R-O7BL-2: `Pr_g[accept] <= 2^{-u-1}` is the wrong direction); item 4 **PASS** (method class, not a lower bound); item 5 **PASS** (uncovered list and `5 <= L <= 31` open); item 6 **PASS** (independent exact reproduction); item 7 **PASS with repairs** (R-O7BL-3: the class-count comparison is wrong; the chirality limit is confirmed); item 8 **PASS** (O7 OPEN, E27 label, no upgrade, milestone 2 not complete, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 9 **PASS** (rerun `OK (5060 exact checks)`, 20 s, 14 MB; 10 of 13 mutations killed, 3 weakened pins survived); item 10 **PASS** (the O7 text is accurate and labelled unaudited; `K4` is not polynomial, R-O7BL-1, but that sentence is in the note only).>>

**Fixed-order blindness route clarification (2026-12-23, `o7foblind` packet; no new theorem).** [x10-o7-foblind-506.md](x10-o7-foblind-506.md) §0 records the route-level consequence of the audited FO-R/Span-R/Marginal-q results: for every fixed finite order `R` and all sufficiently large `L` (`L >= max(128,8R)`), every fixed-order-`R` shared-self-check candidate in the Span-R/union-`<=R` class is blind on the FO-R pair and therefore cannot supply the shared `(P-sound)` clause uniformly. It does not rule out order-growing-with-`L` / non-fixed-order checks. O7 remains **OPEN**; E27 keeps its label.
AUDIT-STATUS: <<Independent audit `o7foblindaudit-20261223` (2026-12-23), [x10-o7-foblind-506-review.md](x10-o7-foblind-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_foblind_audit.py](verify_506_x10_o7_foblind_audit.py), `OK (3418 exact checks)`, no shared code): overall **PASS with repairs** (R-O7FOB-1; O7 remains **OPEN**, E27 keeps its label): item 1 **PASS with repairs** (R-O7FOB-1 narrowed the candidate-class wording: the original "equivalently/more generally ... function of the empirical/noisy order-`<=R` profile" over-broadened beyond the Span-R union-`<=R` condition; the repaired class is exactly the Span-R/union-`<=R` class); item 2 **PASS** (FO-R/FO-L/8/Span-R/Marginal-q citations match the audited source statements, hypotheses and parameters, including R-O7BL-2); item 3 **PASS** (the blindness consequence is logically valid under the repaired union-`<=R` condition; quantifiers `every fixed R`, `every L >= max(128,8R)` correct); item 4 **PASS** (scope boundary explicit: does not refute order-growing-with-`L` / full-window / width-`L` / full-spectrum / likelihood-ratio checks; does not close O7 or claim lower bound/milestone completion); item 5 **PASS** (labels honest: proved by citation to audited results; O7 OPEN; no new theorem/computation); item 6 **PASS** (O7/E27 unchanged, no label upgraded, no merged theorem contradicted, no withdrawn claim reintroduced, exactly `epsilon=1/20`); item 7 **PASS** (no computation claim in the note; independent verifier checks cited-parameter claims and the blindness/boundary mechanism on a small explicit pair).>>
**Lemma SEP refuted for every constant; the projection-equality implication delimited (2026-12-20, `o7sep` packet; unaudited).** [x10-o7-sep-506.md](x10-o7-sep-506.md) §0 (exact verifier [verify_506_x10_o7_sep.py](verify_506_x10_o7_sep.py), `OK (137569 exact checks)`, about one minute at a few MB, no shared code). Proved there: Theorem ZC - Lemma SEP is **FALSE** for every `C_0 >= 1`: for every such `C_0` there is an `L` (and `L = 19362` suffices for every `C_0 <= 10^12`, exact) at which the two-run pair with `B = 2L+12`, `n = C_0 4 B^4 (B+3) >= C_0 N*(B,L,1/8)`, `u = 3` passes the envelope and the gate but (GAP) fails at every coordinate and at the total coordinate, because the all-zero read event is accepted while `Pr_S >= 3/4` (Lemma SND: (GAP) would force `<= 2^-u`). The exact implication "gate + projection equality => identical read law": **REFUTED without the gate** (the Theorem E family instance has `p_S = p_g` with `g` a non-rotation) and **verified finite with the gate** at `L = 2, m <= 4` (the only non-negative probability spectrum with `Kp = Kp_g` on `T(g)` is `p_g`); it stays **OPEN** in general. `(O3)` is not resolved by this packet. O7 remains **OPEN**; E27 keeps its label. The btag paragraph's "Lemma SEP is OPEN" is superseded in the negative direction.
AUDIT-STATUS: <<Independent audit `o7sepaudit-20261220` (2026-12-20), [x10-o7-sep-506-review.md](x10-o7-sep-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_sep_audit.py](verify_506_x10_o7_sep_audit.py), `OK (145232 exact checks)` default, no shared code): overall **PASS with repairs** (R-O7SEP-1--R-O7SEP-3; O7 remains **OPEN**, E27 keeps its label, no leaf is upgraded, milestone 2 is not claimed complete): item 1 **PASS with repairs** (Theorem ZC, the envelope passage and the threshold `L = 19362` recomputed independently; R-O7SEP-1: the monotonicity pin of Remark ZC-1 used `(m+4)` while the needed inequality has `(m+5)`); item 2 **PASS** (the refutation is airtight: the band predicate, the all-zero event, `Pr_S[E] >= 3/4`, the Bernstein bound and the failure of (GAP) at every coordinate and at the total all rechecked; the first (GAP) side also fails directly at the scale); item 3 **PASS with repairs** (`L = 19362` suffices for every `C_0 <= 10^12`, exact; R-O7SEP-2: `--C0` searches only `L >= 19362`, so it is not the global least for large `C_0`); item 4 **PASS** (the Theorem E instance is exact; the finite census at `L = 2, m <= 4` is independently confirmed by a cone/ray argument and extended to `m <= 8`; the open scope is correct); item 5 **PASS with repairs** (O3-CONV exact on 24,320 instances; R-O7SEP-3: the `O(n m log m)` count does not charge the `O(L)`-bit powers, and `m >= L` makes `m log m = O(L)` non-generic; the `O(L)`-per-read interface stays open); item 6 **PASS** (every proved lemma and import is used at its audited scope and every finite item is labelled verified finite; the unaudited DEN(1) citation is inlined in Lemma ROT); item 7 **PASS** (O7 stays OPEN, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 8 **PASS with repairs** (the packet verifier reruns `OK (137565 exact checks)` in 41 s under a 1.5 GB limit; `137569` is the `--mutate` count; 15 further mutations tried, 9 killed and 6 recorded as weakened pins); item 9 **PASS with repairs** (the O7 entry text is accurate apart from the check count, labelled unaudited, and upgrades no label; this AUDIT-STATUS added)>>

**Aggregated spectrum: blind at `r = 1` under order-`L` equality, separating at `r = L`, moments matched to order `R/r`, the FO-R aggregate OPEN for `1 <= r <= L-1`; explicit span-4 pair (2026-12-20, `o7spec` packet; unaudited; repaired R-O7SA-1/R-O7SA-2).** The note [x10-o7-spec-506.md](x10-o7-spec-506.md) §0 (exact verifier [verify_506_x10_o7_spec.py](verify_506_x10_o7_spec.py), `OK (2795 exact checks)`, about 6 s under a 1.5 GB virtual-memory limit, no shared code) attacks the aggregated-spectrum question left open by the `o7blind` packet §6 (ii). Proved there: the aggregated 1-mer spectrum `M_1` (read composition) is blind on pairs with equal cyclic `L`-window multisets (Theorem Spec-1; R-O7SA-1: the order-1 hypothesis is insufficient and the `r = 1` case at the FO-R pair is open, R-O7SA-2; `O(nL)` estimation cost); the aggregated `L`-mer spectrum is the read itself, so it separates the FO-R pair since `q_S != q_g` (Theorem Spec-2, read-law difference imported audited, `O(nL)`, exact but not quantitative); and at the FO-R pair every mixed moment of the aggregated `r`-mer spectrum of order `k` agrees whenever `k r <= R` (Theorem Spec-3), in particular the mean for `r <= R` and the covariance for `2r <= R`. Verified finite exact: at `L = 4` the audited in-class order-2 pair `AACACC`/`AACCAC` has equal order-2 profiles at every shape but `M_2` laws with exact `TV = 43904/151875` (`M_1` blind; the dimer mean agrees and the second moment does not), so profile equality does not imply aggregated blindness (Proposition Spec-4). An explicit span-4 blind in-class pair at `h = 19`, `L = 8` is built from a common de Bruijn 4-mer multiset (`S = AAAAAAACAACAAAAACCC`, `g = AAAAAAACCCAAAAACAAC`; both have 19 distinct cyclic 7-windows, hence are in `C_506(8)` by Lemma Simple, and they are in distinct classes): it is blind for `M_1` and separated by every `M_r`, `r >= 2`, with exact total variations `69922648817/779118750000`, `35549703007/259706250000`, `170128/961875`, `137310119807/779118750000`, `732496051/4155300000`, `61242489133/346275000000` at `r = 2..7` and read-law `TV = 170128/961875`; the same construction at order 5 gives `S5 = AAAAAAAACAAAAAACCACC`/`g5 = AAAAAAAACCACCAAAAAAC` at `h = 20`, `L = 9`, with equal cyclic 5-mer multisets, 20 distinct 8-windows each and distinct classes (span-5 blind; no aggregate distance computed there). The aggregated spectrum at the FO-R pair for `1 <= r <= L-1` stays **OPEN** (R-O7SA-2; neither blindness nor separation is proved; the pair is nonconstructive); the `5 <= L <= 31` injectivity range is untouched. O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7specaudit-20261220` (2026-12-20), [x10-o7-spec-506-review.md](x10-o7-spec-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_spec_audit.py](verify_506_x10_o7_spec_audit.py), `OK (2884 exact checks)`, no shared code): overall **PASS with repairs** (R-O7SA-1--R-O7SA-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **FAIL as written, repaired** (Theorem Spec-1 was false: `GAAC`/`GACA` at `h = 4`, `L = 2`, both in `C_506(2)`, equal order-1 profiles, `M_1` TV `98/225`; R-O7SA-1 narrows it to order-`L` equality; Theorem Spec-3 PASS); item 2 **PASS** (`M_L = Y`; `q_S != q_g` imported audited at the FO-R scope); item 3 **PASS** (the `L = 4` order-2 pair counterexample and the conclusion); item 4 **PASS** (the Section 4 consequences); item 5 **PASS with repairs** (the FO-R aggregate is OPEN for `1 <= r <= L-1`, not only `2 <= r <= L-1`, R-O7SA-2); item 6 **PASS** (Lemma Joint, Lemma Simple and the order-2 pair at their audited scopes); item 7 **PASS with repairs** (the failed approaches are recorded and not used; the census wording is narrowed, R-O7SA-4); item 8 **PASS** (scope); item 9 **PASS with repairs** (the target verifier reruns `OK (2795 exact checks)` in about 12 s at 128 MB; the note's `[G]`, `L = 2..4` and `h = 19`-in-`[B]` descriptions are corrected, R-O7SA-3; statement-level mutations survive); item 10 **PASS with repairs** (the entry text is repaired and this audit status is added; no label upgraded).>>

**Aggregated spectrum at the FO-R pair: quantitative `r = L` separation, profile-determined aggregates, span boundary, order-4 census (2026-12-20, `o7prof` packet; unaudited).** [x10-o7-prof-506.md](x10-o7-prof-506.md) §0 (exact verifier [verify_506_x10_o7_prof.py](verify_506_x10_o7_prof.py), `OK (8804 exact checks)` by default and `OK (8806 exact checks)` with `--long`, no shared code). It continues the repaired `o7spec`/`o7blind` notes. Proved there: Theorem Prof-1, a quantitative Theorem Spec-2 -- the exact clean-window TV formula, the noisy bounds `TV(q_S,q_g) >= 1/(h b_L)` (same length) and `>= 1/(lcm(h,m) b_L)` with `b_L = (31/28)^L`, the Hellinger product chain `TV_n >= 1 - (1 - 1/(2 h^2 b_L^2))^n` (same length with `D(S) != D(g)`, R-O7PR-1), and at the FO-R pair `TV_n >= 1 - 10^{-9}` at `n >= C N*` (using the audited `N*` lower bound); Theorem Prof-2 -- every aggregate whose law is determined by order-`<= R` profiles is blind on the FO-R pair, the aggregated dimer spectrum is already not `2`-determined, and the full profile determines `M_r` (R-O7PR-2: `M_2` is already not `2`-determined), which separates at `r = L`; Theorem Prof-3 -- an equal `R`-mer multiset determines exactly the shapes of span `<= R-1`, the boundary is attained by the in-class de Bruijn pair at `h = 16`, `L = 5` (noisy `TV = 20923/50625`), so the Eulerian construction cannot give full order-`R` equality at `L > R`. Computed exact: no full order-4 profile collision among binary necklaces at `h <= 22`, and the family `A^{h-4}CACC`/`A^{h-4}CCAC` is order-2 twin for `6 <= h <= 200`. The aggregated spectrum at the FO-R pair for `1 <= r <= L-1` remains **OPEN**; no full order-4 explicit pair is exhibited; the `5 <= L <= 31` injectivity range is unchanged. O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7profaudit-20261220` (2026-12-20), [x10-o7-prof-506-review.md](x10-o7-prof-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_prof_audit.py](verify_506_x10_o7_prof_audit.py), `OK (9092 exact checks)` by default and `OK (9096 exact checks)` with `--long`, no shared code): overall **PASS with repairs** (R-O7PR-1--R-O7PR-10; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repairs** (every Result and ledger claim checked; R-O7PR-1: Prof-1(iii) lacked `D(S) != D(g)`; R-O7PR-2: Prof-2(d)'s "only aggregate determined by a single profile"; R-O7PR-3: "size `R`" and the §4.1 multiset wording; R-O7PR-4: the census range; R-O7PR-5: the lemmaw4 comparison; R-O7PR-6: "4-decks"; R-O7PR-8: the family extent; R-O7PR-9: the `(1/2)/b_5` attribution; R-O7PR-10: the epistemic class of Prof-2(c)); item 2 **PASS with repairs** (Prof-1(i),(ii),(iv) and the Hellinger chain proved under R-O7PR-1; only `r = L` is decided at the FO-R pair; `1 <= r <= L-1` stays OPEN; Prof-2(a),(b),(c) correct; Prof-3(a),(b),(c) correct); item 3 **PASS** (the disjoint-window objection is accurate and the approach is not used); item 4 **PASS with repairs** (span `R-1` is exact: equal `D_4` but `P^{0,4}` differs at `h = 10`); item 5 **PASS with repairs** (the family is twin at every size-`<=2` shape, primitive and `h`-spectrum-distinct for `6 <= h <= 200`; the shipped verifier omits the size-1 shape, R-O7PR-7); item 6 **PASS** (the census is binary and finite, labelled evidence only, and is not used as a negative proof; the `h <= 22` range is independently confirmed by the audit); item 7 **PASS with repairs** (target verifier reruns `OK (8804 exact checks)` in 48 s at 34 MB and `OK (8806 exact checks)` with `--long` in 237 s at 87 MB; counts asserted, every block failure fatal; R-O7PR-7: `[F]` covers a subset of lengths over Lyndon roots, `[E]` omits the size-1 shape, `[G]` is regex-based with one tautological check and no integer pin, `[H]` does not mutate `[C]`/`[G]`); item 8 **PASS** (O7 OPEN, E27 label kept, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit, no removed claim reintroduced); item 9 **PASS with repairs** (the O7 paragraph is accurate after R-O7PR-1--R-O7PR-9, labelled unaudited, and upgrades no label; this AUDIT-STATUS is added).>>

**Window decomposition, exact `r = 1` criterion, pair-dependence at the FO-R parameters (2026-12-21, `o7agg2` packet; unaudited).** [x10-o7-agg2-506.md](x10-o7-agg2-506.md) §0 (exact verifier [verify_506_x10_o7_agg2.py](verify_506_x10_o7_agg2.py), `OK (182913 exact checks)` by default and `OK (182921 exact checks)` with `--long`, no shared code) continues the aggregated-spectrum line of `o7spec`/`o7prof` (repaired forms R-O7SA-1--R-O7SA-4, R-O7PR-1--R-O7PR-10 in force) and attacks R-O7SA-2 (rank 1 as repaired by R-M2R3-7). Proved there: the exact window-mixture decomposition `law_x(M_r) = (1/h) sum_i F_r(u_i)` (`F_r(u)` the aggregate law of one clean window `u`), so `law_x(M_r)` is a function of the cyclic `L`-window multiset, and blindness at `r` forces equal cyclic `r`-mer multisets (mean inversion, `E[M_r] = ((L-r+1)/h) K^{tensor r} c_r(x)`); and the exact `r = 1` criterion `law_x(M_1) = law_y(M_1)` iff the multisets of letter compositions of the cyclic `L`-windows agree at one length (in general the normalised multisets, R-O7AG-1; characteristic functions at `sum z = 0`), which sharpens the repaired Theorem Spec-1 to an equivalence and to its weakest hypothesis. Computed exact at the FO-R parameters `L = 8`, `R = 1`: among in-class pairs in distinct classes with equal order-1 profiles, `AAAAACACC`/`AAAAACCAC` (`h = 9`) has `M_1` blind (`TV = 0`) while `AAAAAAAACC`/`AAAAAAACAC` (`h = 10`) has `M_1` separating (`TV = 245219034557/1640250000000`); so at the FO-R parameters the aggregated 1-mer spectrum is neither uniformly blind nor uniformly separating, and the `r = 1` answer is not a function of the FO-R property alone (for the nonconstructive FO-R pair it stays open). Finite data for the middle range: the single-window atoms `F_r` are distinct for `r >= 2` at `L = 2..5` (every `r`; `L = 6`, `r = 2` with `--long`), but the atom matrix at `L = 4` has rank `216/256` at `r = 2`, so atom injectivity does not decide the mixture, and no blind window-law pair was found at `L = 4`, `r = 2`, `h <= 6`. `r = L` separates exactly and quantitatively (imported Theorem Prof-1). The range `1 <= r <= L-1` at the FO-R pair stays **OPEN** (`r = 1` only through `phi`, R-O7AG-2), with the exact obstruction the kernel condition `sum_w z_w F_r(w) = 0`, `z = (D_S - D_g)/h`, at the nonconstructive pair. Not a lower bound; O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7agg2audit-20261221` (2026-12-21), [x10-o7-agg2-506-review.md](x10-o7-agg2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_agg2_audit.py](verify_506_x10_o7_agg2_audit.py), `OK (122013 exact checks)` by default and `OK (122021 exact checks)` with `--long`, no shared code): overall **PASS with repairs** (R-O7AG-1--R-O7AG-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repairs** (only `r = L` is decided at the pair, exactly and quantitatively by the imported Theorem Prof-1; `r = 1` is reduced to the exact criterion but not decided at the nonconstructive pair; `2 <= r <= L-1` stays open; R-O7AG-1: the `r = 1` criterion is exact only for equal lengths, in general it is on the normalised composition multisets; R-O7AG-2: the open range at the pair is `1 <= r <= L-1` per R-O7SA-2, not only `2 <= r <= L-1`); item 2 **PASS with repairs** (Theorem AGG-1, Corollaries AGG-1a/AGG-1b and Theorem AGG-3 correct; Theorem AGG-2 correct after R-O7AG-1; R-O7AG-4: the Section 4(c) distance display has a spurious factor `1/h`); item 3 **PASS** (packet verifier reruns `OK (182913 exact checks)` and `OK (182921)` with `--long`; the independent verifier reproduces the composition criterion, all six `L = 8` total variations, the ranks `35/216/250/256`, the `F_r` injectivity range and the 10 blind groups); item 4 **PASS** (imports at audited scopes: FO-R, Lemma Joint, Span-R, Lemma Simple, Spec-1 as R-O7SA-1, Spec-2/Prof-1 as R-O7PR-1 with its `D(S) != D(g)` hypothesis, Spec-4; no withdrawn claim reintroduced - the `r = 1` blindness claim stays withdrawn); item 5 **PASS** (atom injectivity, order-`R` profile equality forcing `M_1` blindness, the original order-1 hypothesis, and direct evaluation of the nonconstructive pair are all recorded and used in no proof); item 6 **PASS** (mixture injectivity on window laws for `r >= 2` or an exact kernel pair follows from Section 4; the `5 <= L <= 31` range is kept separate); item 7 **PASS** (scope, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 8 **PASS** (per-block counts, fatal failures, exact pins, substantive overall; 16 further mutations tried, 10 killed and 6 survivors that are all coverage weakenings, recorded in the review); item 9 **PASS with repairs** (the O7 paragraph is accurate after R-O7AG-1--R-O7AG-3, labelled unaudited, and upgrades no label; this AUDIT-STATUS is added).>>

**The be certificate is a box witness: `(M0)` is false on `[601,2000]` and at `5000, 10000, 15000`; the pair window starts at `2001` (2026-12-21, `o7m0pair` packet; unaudited).** [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) §0 (exact verifier [verify_506_x10_o7_m0pair.py](verify_506_x10_o7_m0pair.py), `OK (8343 exact checks)` by default and `OK (303093 exact checks)` with `--long`, own code, no shared code). It serves rank 5 of [m2-route-review3-506.md](m2-route-review3-506.md) §3 (R-M2R3-1--13 in force). Proved there (Theorem A, the one-coordinate extension): at the pair, if some `w` and `t` have `Pr_g[A(w) >= t] >= 7/8` and `Pr_S[A(w) >= t] <= 1/8` and `eta_L < p_g(w)`, then `(6.1)` holds with the explicit box `tau_w = p_g(w) - t` at `w` and `tau_w = p_g(w) + eta_L` elsewhere - the other coordinates are at the pointwise floor `-eta_L` (JC), so the joint mass equals the marginal (the vector of coordinatewise maxima is not used, R-O7PQ-1). The audited be certificate ([x10-o7-be-506.md](x10-o7-be-506.md), R-O7BE-1--4) supplies such a `t` at every `L in [601,640]` and at `L = 5000`; the verifier supplies it at every `L in [641,2000]` and at `10000, 15000` (exact sweep; pins `L = 601 w_0` with `floor(E) = 805`, `ceil(10^12 eps) = 107062`, and `L = 640 w_1` with `94831`, `102093`). Hence, at `n = n_L`, `(6.1)` holds for every `L in [4,2000] \ {465}` and at `5000, 10000, 15000`, so `(M0)` is false at every such `L >= 25` (inert upper side, `eta_L(2L+12) < 1` for `L >= 25`, proved there as Lemma 1; `465` has `(6.1)` refuted, so `(M0)` holds there; `[11,24]` only get `(6.1)`). This supersedes the "OPEN for `L >= 601`" range of the route review: the pair window is now `L >= 2001` outside the pinned lengths. At `L = 20000` no window type certifies (`d_lo <= 0` at `w_1, B, A^L`, `E < 1/100` at `w_0`), so `(M0)` stays **OPEN** for `L >= 2001` outside the pins; the remaining routes are a multi-coordinate orthant lower bound for `(M0)` and a joint anti-concentration input for `(6.1)`, both open, `(H-cov)` being refuted for `L >= 20000`. O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7m0pairaudit-20261221` (2026-12-21), [x10-o7-m0pair-506-review.md](x10-o7-m0pair-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_m0pair_audit.py](verify_506_x10_o7_m0pair_audit.py), `OK (19964 exact checks)` by default and `OK (20030 exact checks)` with `--long --mutations`, no shared code): overall **PASS with repairs** (R-O7MP-1--R-O7MP-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repair** R-O7MP-1 (`L in [11,24]` is undecided for `(M0)` and was missing from the "exactly" list and the ledger; the recorded `L >= 601` window is the one narrowed to `L >= 2001`); item 2 **PASS with repairs** R-O7MP-4, R-O7MP-7 (Theorem A and Lemma 1 re-derived line by line, Theorems B-D and Corollary C not overclaimed; the joint `u_g` convention is recorded and the block indexing of Lemma 1 is unified); item 3 **PASS** (the packet verifier reruns both counts; an independent from-scratch exact sweep reproduces every pin exactly - `601 w_0 805/107062`, `640 w_1 94831/102093` - exactly `L = 465` failing on `[4,600]`, all of `[601,2000]` and `5000, 10000, 15000` certified, and `L = 20000` obstructed with `d_lo <= 0` at `w_1, B, A^L` and `E = 0.0017...` at `w_0`); item 4 **PASS with repair** R-O7MP-5 ((JC) is Lemma 2.1 of lemmaw-chern, not Theorems D1-D2 of anti2; every other import at its audited scope, no withdrawn claim reintroduced - Theorem Q and Corollary M0-7 stay withdrawn); item 5 **PASS with repairs** R-O7MP-2, R-O7MP-3 (the five failed approaches are recorded and used in no proof; the Hellinger/TV and product-comparison scopes `L >= 10^5` are added); item 6 **PASS** (the next packet follows: the orthant lower bound and the joint anti-concentration input are the two open directions, TopLag/TriLag are audited separating cells, and a uniform-in-`L` proof is what O7 needs); item 7 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit); item 8 **PASS with caveat** (counts pinned, every block failure fatal, no text parsing at all so no substring tests, non-vacuous; 15 further mutations tried, 5 killed, the 10 survivors all statement-level weakenings recorded in the review); item 9 **PASS with repair** (the O7 paragraph is accurate once "pair window" is read as the recorded `L >= 601` window, is labelled unaudited and upgrades no label; R-O7MP-1; this AUDIT-STATUS is added).>>

**Multi-coordinate orthant routes obstructed at `L = 20000` (2026-12-21, `o7orthant` packet; unaudited).** [x10-o7-orthant-506.md](x10-o7-orthant-506.md) §0 (exact verifier [verify_506_x10_o7_orthant.py](verify_506_x10_o7_orthant.py), `OK (4432 exact checks)` in about 2.3 minutes after the audit repairs R-O7OR-4/R-O7OR-6, own code, no shared code). It attacks the multi-coordinate lower-orthant route for `(M0)` at `L = 20000`, where the single-coordinate certificate is obstructed (m0pair Theorem D; R-O7MP-1--7 in force). Proved there: the pointwise-domination reduction - every per-read `psi` with `|psi| <= eta_L` and `psi <= min_w F_w` dominates all window coordinates at once, so `Pr_S[A >= ell] >= Pr_S[A_psi >= max_w ell_w]` - and the exact obstruction of the Berry-Esseen lower bound for every such statistic: `E[psi] <= mu_S(A^L)` and `z = sqrt(n)(c-E[psi])/sqrt(Var psi) > 10^4` at `n = n_L`, `c` the certified upper quantile bound (so `Phi(-z)` is useless; an upper bound on the tail for every `psi` is not proved, R-O7OR-1). Computed exact: `eta_L in [6.71786e-966, 6.71787e-966]`, `E[phi]/eta_L in [-1.258910e-11, -1.258900e-11]`, `sd(phi)/eta_L in [3.547670e-6, 3.547680e-6]`, `c/eta_L in [-1.508600e-12, -1.508590e-12]`, `z^2 in [4.00198e12, 4.00199e12]`; the union bound is obstructed as well (`z_S(w_1) in [-2223/1000, -2222/1000]` at a threshold `t <= ell*_{w_1}`, so the `L-2` exchangeable middle windows alone carry certified `S`-failure mass `> 7/8`; the entry's earlier `[-2173/1000, -2172/1000]` was a stale value and `[-2123/1000, -2122/1000]` belongs to the note's superseded upper-bound threshold), and the second-moment route is closed by Theorem HC (`(H-cov)` false for `L >= 20000`). The remaining exact statement is the joint orthant bound `Pr_S[A >= ell*] >= 1/8` (or an explicit box for the other direction); `(M0)` and `(6.1)` at `L = 20000` stay **OPEN**. Not a lower bound; O7 remains **OPEN**; E27 keeps its label.
AUDIT-STATUS: <<Independent audit `o7orthantaudit-20261221` (2026-12-21), [x10-o7-orthant-506-review.md](x10-o7-orthant-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_orthant_audit.py](verify_506_x10_o7_orthant_audit.py), `OK (5223 exact checks)`, no shared code): overall **PASS with repairs** (R-O7OR-1--R-O7OR-6; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repairs** (Theorem 1 is exact and needs no independence; the lower-orthant bound is not bracketed and no uniform-in-`L` result is claimed; Theorem 2's exact inequality is correct but "no pointwise statistic can certify" is narrowed, R-O7OR-1); item 2 **PASS** (every exact value at `L = 20000` reproduces independently: `eta_L`, the eight window moments, `E[phi]`, `Var[phi]`, `c`, `z^2 ~ 4.001982e12`); item 3 **PASS with repairs** (the packet verifier reruns and is non-vacuous; R-O7OR-4/R-O7OR-5); item 4 **PASS with repairs** (every import at its audited repaired scope; Theorem QT was used in the wrong direction, R-O7OR-2); item 5 **PASS** (the five failed approaches are recorded and used in no proof); item 6 **PASS** (the recommendation follows: the 2-D Berry-Esseen pair bound of anti5 is audited and the 2-D moments are exactly computable; the min-over-`L` middle-window comparison is exactly the term that makes the union bound fail); item 7 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit); item 8 **PASS with repairs** (counts pinned, every block failure fatal, exact arithmetic, no substring parsing, non-vacuous; 17 further mutations tried, 10 killed, 7 survivors all explained, R-O7OR-1/R-O7OR-3/R-O7OR-6); item 9 **PASS with repair** (the entry is labelled unaudited and upgrades no label; its `z_S` value is corrected, R-O7OR-2, and this AUDIT-STATUS is added)>>

**Two-coordinate Berry-Esseen bound at the binding pair (2026-12-22,
`o7berry` packet; unaudited; O7 stays OPEN).** The note
[x10-o7-berry-506.md](x10-o7-berry-506.md) §0 (verifier
[verify_506_x10_o7_berry.py](verify_506_x10_o7_berry.py), `OK (233 exact
checks)`, no shared code) delivers recommendation (a) of the orthant note at
`L = 465` and `L = 20000`, not uniformly in `L`. Proved there: exact 2-D
monomial moments `M(a,b) = E[F_B^a F_{A^L}^b]`, `a+b <= 4`, for the binding
pair `(B, A^L)` under both truths (full read enumeration at `L = 2,3,4` and
the anti4/anti5 and orthant moment pins); the repaired anti5 Theorem 1
evaluated with them gives `E_2D <= 2.08e-7` (`465`) and `2.39e-6` (`20000`);
hence every pair threshold with `Pr_g >= 7/8` has `Pr_S >= 0.270` (`465`) or
`>= 0.977` (`20000`), killing the two-coordinate sufficient route at both
lengths. The joint orthant mass at the orthant route's `ell*` is bracketed in
`[0.2300,0.2746]` and `[0.9717,0.9932]` — it does **not** drop below `1/8`,
so that specific vector cannot certify `(M0)` at `20000`. This is evidence at
one instance, not a decision: `(M0)` and `(6.1)` at `L = 20000` stay **OPEN**,
the full `(L+2)`-coordinate orthant at band thresholds and the
min-over-`L` comparison for the `L-2` exchangeable middle windows
(recommendation (b)) remain open, and no uniform-in-`L` result is claimed.
O7 remains **OPEN**; E27 keeps its label; no other leaf is upgraded.
AUDIT-STATUS: <<Independent audit `o7berryaudit-20261221` (2026-12-22), [x10-o7-berry-506-review.md](x10-o7-berry-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_berry_audit.py](verify_506_x10_o7_berry_audit.py), `OK (265 exact checks)`, no shared code): overall **PASS with repairs** (R-O7BE2-1--R-O7BE2-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repairs** (Theorems 1--4 reproduce: exact 2-D moments, `E_2D <= 2.08e-7` at `465` and `2.39e-6` at `20000`, exclusion `>= 0.270`/`0.977`; R-O7BE2-1: Theorem 1 displays `J = K_L - b`/`K_L + delta` instead of the exact `J = max(K_L - e_1 if b > 0, K_L - e_2 if a > 0)`, and §2's `delta = #{Y = C} - e_1` is not `e_2 - e_1`; R-O7BE2-2: Theorem 4's mass interval is rounded to nearest, not outward); item 2 **PASS** (all 12 table entries at each length reproduce to their displayed precision, the repaired anti5 constants `(5/12)` and `13/75` are the ones evaluated, the `rho_3` and `rho_1` bounds are valid); item 3 **PASS with repairs** (the packet verifier reruns `OK (233 exact checks)` in 320 s at 41.2 MB after the repairs (401 s at 42.5 MB before); the audit verifier is independent and from scratch; R-O7BE2-3/R-O7BE2-4 verifier bracket fixes); item 4 **PASS** (every import at its audited repaired scope: anti5 Theorem 1/2 at R-O7A5-1--6, mw R-O7MW-1--6, be Theorem QT in the correct direction, orthant R-O7OR-1--6, quant Theorem HC, m0pair Lemma 1 and Theorem D); item 5 **PASS** (the six failed approaches are recorded and used in no proof); item 6 **PASS** (the recommendation and the scope limit follow: the min-over-`L` middle-window comparison is exactly what remains, no uniform-in-`L` claim); item 7 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit); item 8 **PASS with repairs** (counts pinned, every block failure fatal, exact arithmetic, no substring parsing, non-vacuous; the 6 built-in mutations are real and killed but below the 10-mutation bar; the audit verifier adds 11, 5 statement-level, all killed; R-O7BE2-3/R-O7BE2-4); item 9 **PASS with repair** (the O7 paragraph is accurate after R-O7BE2-2, upgrades no label, and this AUDIT-STATUS is added)>>

**The min-over-`L` middle-window comparison is refuted at `L = 465` and
`L = 20000` (2026-12-22, `o7windows` packet; unaudited).** The note
[x10-o7-windows-506.md](x10-o7-windows-506.md) §0 (exact verifier
[verify_506_x10_o7_windows.py](verify_506_x10_o7_windows.py), `OK (101 exact
checks)` in about 72 s at under 200 MB peak RSS, own code, no shared code)
delivers the exact obstruction for recommendation (b) of the orthant note.
Proved there: the exact per-read reduction
`m(Y) = min_j F_{w_j}(Y) = min_{d in D(Y)} f(k(Y,A^L)+d)` with
`D(Y) = {+1 if some interior Y_j = A, -1 if some interior Y_j = C,
0 if some interior Y_j in {G,T}}`, hence `M = min_j A(w_j) >= (1/n) sum m(Y_i)`;
the `L-2` middle windows are exchangeable, so `u_g(w_j,7/8) = ell*_mid` is
common. Computed exact (certified rational intervals, rigorous Chernoff
truncation, engine validated by exhaustive read enumeration at `L = 4..7` for
both truths and pinned against the audited single-window orthant table):
`E_S[m]/eta_L in [-1.486836e-1, -1.486834e-1]`, `E_S[m^2]/eta_L^2` around
`1.4864e-1` at `465`; `E_S[m]/eta_L in [-7.296379e-12, -7.296377e-12]`,
`E_S[m^2]/eta_L^2` around `7.2939e-12` at `20000` (the `g` rows differ in the
second-to-last pinned digit; R-O7WD-1). With `t = phi_g(w_1) - (6/5) sd_g(w_1)/isqrt(n_L)` (so
`t <= ell*_mid` by Theorem QT, R-O7BE-1--4, its hypothesis checked with
rational `Phi` bounds) Bernstein gives
`Pr_S[M >= ell*_mid] <= exp(-E_L)` with `E_465 >= 8.2e13` and
`E_20000 >= 5.5e11`; since `{A >= ell*} subset {M >= ell*_mid}`,
`Pr_S[A >= ell*] <= exp(-E_L) < 1/8`. So the min-over-`L` comparison and the
full `(L+2)`-coordinate orthant lower bound `Pr_S[A >= ell*] >= 1/8` are
**refuted** at both lengths (the middle-window joint failure is essentially
certain, not merely beyond the union bound). This is not a decision of
`(M0)`/`(6.1)` at `L = 20000` (a joint upper bound below `1/8` is compatible
with both), not uniform in `L` (two computed lengths), and no general lower
bound. `(M0)` and `(6.1)` at `L = 20000` stay **OPEN**; O7 remains **OPEN**;
E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7windowsaudit-20261222` (2026-12-22), [x10-o7-windows-506-review.md](x10-o7-windows-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_windows_audit.py](verify_506_x10_o7_windows_audit.py), `OK (301 exact checks)` (`OK (264 exact checks)` with `--quick`), no shared code): overall **FAIL as written** (R-O7WD-1--R-O7WD-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **FAIL** (R-O7WD-1: Theorem W3's middle containment is reversed - `(1/n) sum_i m(Y_i) <= M = min_j A(w_j)` pointwise, so Bernstein bounds the average of the minima from above and yields `Pr_S[M >= t] >= Pr_S[(1/n) sum_i m(Y_i) >= t]`, not an upper bound; exact instance at `L = 4` with reads `AACA`, `AAGC`: average of minima `-1/6962`, minimum of averages `29/3481`; the refutation is withdrawn and `(MinL)` stays OPEN); item 2 **FAIL** (R-O7WD-1: Corollary W4 and the refutation of `(Orth)` rest on W3; withdrawn, `(Orth)` stays OPEN); item 3 **PASS** (no uniform-in-`L` version is claimed and the note says so); item 4 **PASS with repairs** (every displayed exact value independently recomputed by a different method: the four min-moment rows, the four single-window rows, the exponent lower bounds `8.206253...e13` and `5.519212...e11`, the gaps `1.107607...e-1` / `5.416858...e-12` and the ratios `1.69875...e7` / `1.28466...e6` all reproduce; R-O7WD-4: `[D]` truncates without a certified tail, so the `sd_g(w_1)` entering `t` is not a rigorous bracket in the packet, though the audit's exact value confirms the QT margin); item 5 **PASS with repairs** (R-O7WD-2: Lemma E1's proof is invalid - rotating the truth does not act on the read coordinates, exact `q_g(AAAC) != q_g(AACA)` at `L = 4` - but the conclusion is reproved here from the invariance of the truth's window multiset under middle permutations, and verified finite for `L = 3..15`; every other import is at its audited repaired scope and no withdrawn claim is reintroduced); item 6 **PASS with repair** (R-O7WD-6: the two-coordinate bullet's final clause is narrowed); item 7 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit); item 8 **PASS with repairs** (counts pinned, every block failure fatal, no text parsing, non-vacuous; 18 further mutations, 11 killed and 7 survivors, every survivor explained, two of them killed at the full scope; R-O7WD-5: the `1/sqrt(2 pi)` bracket took its lower bound from the wrong side of the `pi` bracket and is repaired; R-O7WD-3: `[B]` does not test the per-read min identity it advertises); item 9 **FAIL with repair** (the O7 pointer's central "refuted" claim is wrong, R-O7WD-1; it is labelled unaudited and upgrades no label, and this AUDIT-STATUS is added)>>

**The min-over-`L` comparison is proved at `L = 465` and obstructed at `L = 20000`; no uniform-in-`L` statement (2026-12-22, `o7uniformorth` packet; unaudited).** [x10-o7-uniformorth-506.md](x10-o7-uniformorth-506.md) §0 (exact verifier [verify_506_x10_o7_uniformorth.py](verify_506_x10_o7_uniformorth.py), `OK (105 exact checks)`, a few seconds at a few MB, own code, no shared code). It serves the two statements left open by the windows packet after R-O7WD-1--7: `(MinL) Pr_S[min_j A(w_j) >= ell*_mid] >= 1/8` over the `L-2` exchangeable middle windows and the full `(L+2)`-coordinate `(Orth)`. Proved there: the union bound `Pr_S[M >= t] >= Pr_S[A(w_1) >= t] - (L-3) Pr_S[A(w_2) < t]` (Theorem 1) and, at `L = 465`, `n = n_L`, with `t = phi_g(w_1) - (6/5) sd_g(w_1)/isqrt(n_L) <= ell*_mid` (Theorem QT, R-O7BE-1--4), the exact middle-window moments give `s = sqrt(n_L)(phi_S(w_1)-t)/sd_S(w_1) in (253,254)` (with `phi_S(w_1)/eta_L in [-3.79219e-2,-3.79218e-2]`, `phi_g(w_1)/eta_L in [-3.79228e-2,-3.79227e-2]`, `sd_x(F_{w_1})/eta_L` about `0.19322`), so Cantelli and the union bound give `Pr_S[M >= ell*_mid] > 99/100 > 1/8` (Theorem 2): **`(MinL)` holds at `L = 465`**. At `L = 20000` the same route is obstructed by the audited `z_S` bracket `[-2223/1000,-2222/1000]` (R-O7OR-2): `s <= 2.223` against the required `151.2`, and the union bound is vacuous there (Theorem 3, the value imported audited). The criterion is `s_L >= sqrt((8/7)(L-1)-1)`; no uniform lower bound on `s_L` is proved, since the mean difference `Delta(w_j)` changes sign with `L` (R-O7MW-1). `(MinL)` in general, `(Orth)`, `(M0)`/`(6.1)` at `L = 20000`, Lemma W and O7 remain **OPEN**; E27 keeps its label; no leaf is upgraded; milestone 2 is not claimed; exactly `epsilon = 1/20`; no `axiom`/`sorry`/`admit`.


AUDIT-STATUS: <<Independent audit `o7uniformorthaudit-20261222` (2026-12-22), [x10-o7-uniformorth-506-review.md](x10-o7-uniformorth-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_uniformorth_audit.py](verify_506_x10_o7_uniformorth_audit.py), `OK (2240 exact checks)`, no shared code): overall **PASS with repairs** (R-O7UO-1--R-O7UO-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS** (the union bound is exact: `{A(w_1) >= t} \ {M >= t}` is contained in the union of the `L-3` events `{A(w_j) < t}`, `2 <= j <= L-2`, each of probability `Pr_S[A(w_2) < t]` by the audited middle-window exchangeability; no monotonicity of `A` in the window is used, only monotonicity in the threshold `t`); item 2 **PASS with repairs** (independent exact moments reproduce `phi_S(w_1)/eta_L = -0.0379218541`, `phi_g(w_1)/eta_L = -0.0379227479`, `sd_S/eta_L = 0.1932213587`, `sd_g/eta_L = 0.1932234930`, `phi_S - phi_g = 8.938061e-7 eta_L > 8.9e-7 eta_L`, `s in (253.568949, 253.568954) subset (253,254)`, `1/(1+s^2) < 1/60000` and `1-(L-1)/(1+s^2) > 99/100`; R-O7UO-1: the displayed equivalent of the last inequality was garbled; R-O7UO-5: the packet verifier's second `s` check tested `s_lo` twice, now a genuine upper bracket); item 3 **PASS** (`(MinL)` `Pr_S[M >= ell*_mid] >= 1/8` is the exact statement proved, in the stronger form `> 99/100`, from `t <= ell*_mid`; the Theorem QT hypothesis at `z = 6/5` holds with margin about `0.0099` and is checked by the audit verifier, R-O7UO-6); item 4 **PASS with repairs** (the `z_S` bracket `[-2223/1000,-2222/1000]` is the audited orthant value (R-O7OR-2) at the same `t`; `s = -z_S <= 2.223`, the criterion needs `s^2 >= 22855` and `151.2^2 > 22855`, so it fails; the union bound is vacuous since `(L-3)/(1+2.223^2) > 1/8`; R-O7UO-3: `151.2` is a sufficient rounded threshold; R-O7UO-4: the packet verifier's `need20` was mis-scaled to `4.78`); item 5 **PASS** (no uniform-in-`L` statement is claimed or proved: `465` and `20000` are two pinned lengths, and the note keeps `(MinL)` in general, `(Orth)`, `(M0)`/`(6.1)` at `20000`, Lemma W and O7 **OPEN**); item 6 **PASS with repairs** (the packet verifier reruns `OK (105 exact checks)`; the independent verifier recomputes the moments by a different route - start-window Hamming distances and direct binomial convolution - validated against exhaustive read enumeration at `L = 3, 4`, and brackets `s` from both sides; R-O7UO-4, R-O7UO-5); item 7 **PASS with repair** (every import is at its audited scope: windows Lemma E1 (R-O7WD-2), be Theorem QT (R-O7BE-1--4), orthant Theorem 3 (R-O7OR-2), m0pair ranges (R-O7MP-1--7), mw (R-O7MW-1); no withdrawn claim is reintroduced; the QT hypothesis is not checked by the packet verifier, R-O7UO-6); item 8 **PASS** (the five failed approaches are recorded and used in no proof; the lower-bound union bound is not the withdrawn upper-bound union bound); item 9 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 10 **PASS with repairs** (counts pinned, every failure fatal, no text parsing, non-vacuous; 20 further mutations, 15 killed and 5 survivors, all explained as weakened or one-sided pins; after the repairs the mis-scaled `need20` and the inverted `s` check are killed; R-O7UO-4, R-O7UO-5); item 11 **PASS with repair** (the O7 paragraph is accurate, labelled unaudited and upgrades no label; R-O7UO-7: the note's §6 block attributions are corrected; this AUDIT-STATUS is added)>>

**The min-over-`L` comparison beyond `L = 465`: exact block law on `[450,2024]`, obstruction at `L = 475`, no uniform-in-`L` statement (2026-12-22, `o7minl2` packet; unaudited).** [x10-o7-minl2-506.md](x10-o7-minl2-506.md) §0 (exact verifier [verify_506_x10_o7_minl2.py](verify_506_x10_o7_minl2.py), `OK (515 exact checks)` by default and `OK (539 exact checks)` with `--long`, no shared code) continues the `o7uniformorth` route (R-O7UO-1--7 in force) on `(MinL)` for the `L-2` exchangeable middle windows. It sweeps `L = 4..2024` with two-sided certified rational brackets (no undecided length): the Cantelli/union-bound certificate holds at exactly 1012 lengths and fails at 1009, the failing set being `[41,69] [95,121] [145,169] [193,217] [239,264] [285,310] [331,355] [376,401] [425,449]` and every odd-`K_L` block `[25q,25q+24]`, `q` odd, `19 <= q <= 79`; in particular on `[450,2024]` the certificate holds exactly iff `K_L = floor(L/25)` is even, so `(MinL)` is now proved at 1012 lengths (previously only `465`). The first failing length after `465` is `475` (`K_L` odd): the mean difference `phi_S(w_1)-phi_g(w_1)` is negative there (in `[-3.6858417e-7,-3.6858416e-7] eta_L`), so `t > phi_S` and the Cantelli lower branch is unavailable (`s <= 0` against the required `s^2 >= 3785/7`); the sign of the mean difference is `(-1)^{K_L}` on `[377,2024]` (verified finite). At larger `L` the certificate still holds at `5000` (`s in (796,797)`) and `10000` (`s in (119,120)`) but fails at `15000` (`s in (13.0573,13.0574)`) and `20000` (`s in (2.222608,2.222609)`, reproducing the audited `z_S` bracket `[-2223/1000,-2222/1000]`), so no even-`K_L` uniformity is proved (it holds at `10000` and fails at `15000`) and no uniform-in-`L` lower bound on `s_L` exists in the data. `(MinL)` at the failing lengths, the exact crossing, uniform in `L`, `(Orth)`, `(M0)`/`(6.1)` at `20000` and Lemma W stay **OPEN**; O7 remains **OPEN**; E27 keeps its label.

AUDIT-STATUS: <<Independent audit `o7minl2audit-20261222` (2026-12-22), [x10-o7-minl2-506-review.md](x10-o7-minl2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_minl2_audit.py](verify_506_x10_o7_minl2_audit.py), `OK (619 exact checks)`, no shared code): overall **PASS with repairs** (R-O7ML-1--R-O7ML-2; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS** (Theorem 1 re-derived: the containment gives the `L-3` union bound, Cantelli gives both terms, the exact criterion is `s^2 >= (8/7)(L-2)-1` and the verifier's `(8/7)(L-1)-1` is stronger; the moment list is exactly what the certificate uses); item 2 **PASS with repair** (R-O7ML-1: the two `phi` displays at `L = 475` are 10 times too large, exact `0.0437450784...` and `0.0437454470...`; the `Delta` bracket, `t_hi >= phi_S`, `s <= 0` and the required `s^2 >= 3785/7` are correct); item 3 **PASS** (the packet verifier reruns `OK (515)` and `--long OK (539)`; my independent engine reproduces the whole sweep: the displayed failing union, 1012/1009, the `[450,2024]` block law, 220 sign-law failures in `[25,376]`, Theorem QT at every swept `L`, and the pins `500, 1000, 5000, 10000, 15000, 20000`; both the packet's stronger criterion and the exact weaker one are decided at every `L` and agree); item 4 **PASS** (exchangeability R-O7WD-2, Theorem QT R-O7BE-1--4, the `z_S` bracket R-O7OR-2, the mw profile R-O7MW-1--6 and the union bound R-O7UO-1--7 are used at their repaired scopes; the withdrawn Bernstein-to-`M` step, Corollary W4, the `(Orth)` refutation, Theorem Q and Corollary M0-7 are not reintroduced); item 5 **PASS** (six failed approaches recorded and used in no proof); item 6 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit); item 7 **PASS** (counts pinned, every failure fatal, no text parsing, non-vacuous; 16 further mutations, 7 killed, 9 recorded survivors are statement-level weakenings or a vacuity); item 8 **PASS with repairs** (the pointer is labelled unaudited and upgrades no label; its counts `513/537` are stale - the branch tip prints `515/539` - and R-O7ML-2 narrows the even-`K_L` range sentence; this AUDIT-STATUS is added)>>

**Endpoint aggregate and reversal boundary; audited (2026-12-23, `o7agg` packet).** The note [x10-o7-agg-506.md](x10-o7-agg-506.md) §0 proves the exact endpoint-supported structure of the ZC pair (Theorem 1), a 10-cell large-mass unordered endpoint aggregate that is not a `W_r(g)`-projection and separates the ZC pair at `C_0 N*` with both errors at most `2^-95` at the pinned instance `L = 19362` (Theorem 2; pair-level, not uniform), and a reversal boundary (Theorem 3, Corollary 4): every per-read aggregate of a reversal-invariant feature - the endpoint aggregate, the letter composition `M_1`, the canonical `r`-mer aggregates - is blind on the in-class non-rotation family `ACAG A^{L-4}` vs `GAC A^{L-3}`, so none can be a shared `(P-complete)+(P-sound)` check. The boundary is the per-read form of the audited reflection identity of [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0. Independent audit: [x10-o7-agg-506-review.md](x10-o7-agg-506-review.md) §0, overall **PASS with repairs** (R-O7AG-1--5: Theorem 2's soundness display is not uniform in `L`, Lemma 1's unordered upper bound is false, Lemma 2 needs a complement condition, `[D]` now uses the noisy endpoint law, Theorem 3 cites the reflection identity). O7 remains **OPEN**; E27 keeps its label.

**Closes M2 if proved?** It would discharge the `(P-sound)` halves of O1-O5
at once, but each branch still needs its `(P-complete)` half; it does not by
itself close M2.

### O8. `X5(5)` uniform `B > L` upper bound (E08)

**Statement.** `N*(B,L,delta) <= C B^4 t/L` uniformly in `B > L`.

**Slice.** The yardstick, `B > L`.

**Already ruled out.** Cross-length `(US)` alone does not give it: a union
bound over the `4^B` truths costs `2B` in the exponent, giving
`(t+2B) B^4/L` (composition3 §5.3, composition3-audit §4.2).

**Closes M2 if proved?** No. Theorem 3.1'' does not use `X5(5)`
(composition3 §5.3).

### Summary of what would close M2

M2 closes if O1, O2, O3, O4 and O5 are all proved (each on its full home
class, with the certificate interface), or if O7 supplies the `(P-sound)`
halves while O1-O4 supply `(P-complete)`. O6 is closed and only helps
O4's `E_15` piece.
O8 is not on the critical path. No single leaf closes M2.
NOTE (2026-12-19): the route review [m2-route-review-506.md](m2-route-review-506.md) reassesses both combinations and every open leaf; it changes no label.
NOTE (2026-12-20): the second route review [m2-route-review2-506.md](m2-route-review2-506.md) updates the ranking after the first review's ranks 1-8 were served; it changes no label.
NOTE (2026-12-23): the independent audit [tournament-composition-506-review.md](tournament-composition-506-review.md) passes the tournament composition with repairs R-TC-1--R-TC-8: Theorem TC's first-half read count is `9 c_q N*` (the note's `3` uses the `N*` monotonicity in the wrong direction), so `C < 3 x 10^14`; the `O(nL)` length-blind version still needs `X5(5)` and a fast `C_506` membership test, and no label changes.
NOTE (2026-12-23): [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (independently audited, PASS with repairs R-TS-1--R-TS-7, [tournament-bl-sep-506-review.md](tournament-bl-sep-506-review.md)) makes the tournament's contests cheap at `B = L`: a per-read rotation-minimum vote decides every pair at rotation distance `>= d_1(L) = O(sqrt(L ln L))` or with one `tau_0(L)`-separated word, from `O(t + ln k)` reads; with the repaired survivor rule `SEPTOUR_L`, a small-`n` guard and an added `2.6 x 10^10 N*` term (`C < 3 x 10^14` unchanged), the `B = L` tournament is correct for every truth and, with probability `>= 1 - delta` at `n >= C N*`, `O(nL)` for `tau_0`-separated truths; contests between two near-periodic close words stay open, and no label changes.
NOTE (2026-12-24): [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) (independently audited, PASS with repairs R-LS-1--R-LS-8, [tournament-bl-logsep-506-review.md](tournament-bl-logsep-506-review.md)) strengthens this: every pair's vote error is at most the computable `beta(g, g') = sum_theta f^{mm(rot_theta g', g)}`, and `beta > 0.40` forces both words to agree with a non-trivial rotation of themselves except at fewer than `tau_*(L) = Theta(ln L)` positions and to be within `O(ln L)` of each other; so the `B = L` tournament `SEPTOUR*_L` is, with probability `>= 1 - delta` at `n >= C N*`, `O(nL)` for every `tau_*`-separated truth (was `tau_0 = Theta(sqrt(L ln L))`); contests between two log-near-periodic, log-close words stay open, and no label changes.
NOTE (2026-12-24): [tournament-bgl-506.md](tournament-bgl-506.md) (independently audited, PASS with repairs R-BG-1--R-BG-10, [tournament-bgl-506-review.md](tournament-bgl-506-review.md)) answers both speed questions of the tournament for `B > L` in part: membership in `C_506(L)` is decided deterministically in `O(h^4)` by a CRT computation of the BEST count (with Guard M, `O(k B^4) <= nL` under the promise), and `TOUR2_B` (a cheap phase on `1/B` of the second-half reads with rounded log-likelihoods, then exact contests only among candidates nobody strongly beats) is correct for every truth and, with probability `>= 1 - delta` at `n >= C N*`, `O(nL)` for every truth without a near-twin (`D_B(q_S, q_g) < kappa L/B^3`, `kappa < 1.1 x 10^-8` at `C = 3 x 10^14`); the merged constant `C < 3 x 10^14` stands if `K_M <= 10^9` (`K_M` unquantified); the `X5(2)` one-`C` pair is a near-twin for `B >= 4.8 x 10^11`, so contests against cross-length near-twins stay open, and no label changes.
NOTE (2026-12-24): [near-twin-narrow-506.md](near-twin-narrow-506.md) (independently audited, PASS with repairs R-NT-1--R-NT-9, [near-twin-narrow-506-review.md](near-twin-narrow-506-review.md)) narrows the near-twin case of `TOUR2_B`: any two non-rotation members of `C_506(L)` have distinct window laws and `D_B >= (98/225)/lcm(h, h')^2`, so same-length competitors are never near-twins and near-twins need `B L > 1.377 x 10^8` (at `C = 3 x 10^14`); a time-capped `TOUR2_B` is worst-case `O(nL)` and correct w.p. `>= 1 - delta` for every truth without a near-twin; and under Guard T (`4^L (B+1) <= n`, automatic for `L <= min(3000, 1.5 log2 B + 11)`) the table-based `TOUR3_B` is correct for every truth and worst-case `O(nL)`. Open: a truth with a near-twin when Guard T fails (cross-length, long reads); no label changes.
NOTE (2026-12-24): [x10-fastlr-506.md](x10-fastlr-506.md) (independently audited, PASS with repairs R-FLR-1..R-FLR-10, [x10-fastlr-506-review.md](x10-fastlr-506-review.md), audit checker [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py)) gives the exact `B=L` profile formula `P_g(Y)=(1/L)(1/60)^L*sum_theta 57^{M_theta(Y,g)}` and an `O(nL log L)` profile stage via cyclic convolution, but repairs the convolution orientation and the periodic-defect/cost accounting (background `O(L+min(q^2,|Sigma| q log q))`, defect `O(dL)`, big-integer `S`/product comparison separate); the imported SEP majority-vote test is not the §4.4(a) constant-factor Bayes form (explicit `L=9` SEP counterexample) and the remaining open case is non-SEP* close log-near-periodic pairs (`beta>0.40`); worst-case `O(nL)` fast pairwise likelihood stays OPEN, milestone 2 not claimed, no label changes.

## 4. Inconsistencies found (proposed corrections only; no note edited)

1. **`X6'` is stale in composition3.** composition3 §6.4 still says
   `(P-sound) **OPEN**` for `X6'` (and §5.2 says "(P-sound) is open for every
   branch"), while dense-long-read-sound-506.md §0 proves both halves of
   `X6'` at every `L >= 2`, and dense-long-read-sound-audit-506.md §0 records
   PASS for `(P-sound)` and `(P-complete)`. shared-verify-composition-506.md
   §0 then composes `G*` on `R4` with `C = 2 x 10^15`. *Proposed correction:*
   change the `X6'` row to PROVED-AUDITED (conditional on the audited
   `#550`/`#551`/`#553` imports).
2. **nstar8 and the `B = L` dispatch are labelled UNAUDITED in composition3
   §6.2** while the same note's status line says "both are now audited", and
   composition3-audit §5.1 and §5.2 confirm the audits. *Proposed
   correction:* replace UNAUDITED by AUDITED with the audits' qualifications
   (nstar8: no FAIL, repairs R1-R5, uniform cross-length `(US)` still OPEN;
   dispatch: PASS with repairs, does not discharge `X10'`).
3. **The same-length `(US)` row overstates its constant.** composition3 §6.2
   says `KL >= 8 lambda^4 L/B^4` for every `k*`; nstar6 only gives
   `8 lambda^4/h^2` for `k* >= 2`, and `k* = 1` gives `2 lambda^2/h^2`, as
   composition3's own status line and composition3-audit §5.3 record.
   *Proposed correction:* split the row at `k* = 1`.
4. **The dense repair count.** dense-long-read-sound-506.md §Status says "All
   six repairs are applied", but dense-long-read-sound-audit-506.md §9 lists
   seven, and shared-verify-composition-audit §0 item 1 repeats the
   discrepancy. *Proposed correction:* say seven.
5. **A status line contradicts itself.** alignment-promise-check-506.md's
   status line says "**research note, unaudited**" and then immediately
   records "Independently audited in `alignment-promise-check-audit-506.md`:
   ... PASS". *Proposed correction:* replace `unaudited` by the audit's
   actual scope and verdict.
6. **An audit bullet is stale in shared-verify-composition.** Its §5 says
   "**Audit:** this note and its verifier have not been independently
   audited", while its status line records the independent audit
   shared-verify-composition-audit-506.md at `ccfa6fa`. *Proposed
   correction:* delete or update the bullet.
7. **`r2-mass-fp` claims a comparison its audit rejects.** r2-mass-fp-506.md
   presents the read-count comparison with `N*` as open (needing `X5(5)`),
   and r2-mass-fp-audit §3.2 marks the `N*` comparison FAIL (the dense-split
   `4^L` term dominates). *Proposed correction:* record the FAIL and do not
   use the comparison; it would need `X5(5)`.
8. **Missing audit.** filtered-spectrum-506.md is an "unreviewed analytical
   proof candidate", yet composition3 §6.4 counts `(C)` among the X9'/X10'
   positive subclasses. *Proposed correction:* keep it out of every positive
   count until an independent audit exists (composition3 already marks it
   unaudited in places).
9. **`R1`/`R2` are overloaded.** `R1` is the near-full regime in `X9'`
   (composition3 §X4) and also the word class `H_R1` of the full-read decoder
   (x10-decoder §6.2); `R2` is the middle-band regime and also the repair
   label of middle-band-certified-audit (composition3 §6.1 footnote
   "REFUTED mod. R2"). *Proposed correction:* always qualify (`R1` regime,
   `H_R1`, repair `R2`).
10. **A refuted branch had an audited PASS.** full-read-dispatch-audit §0 row
    20 says "Branch E is promise-certified | **PASS with a stated repair**",
    and full-read-dispatch §1.3 makes the same claim; x10-decoder §1.3 shows
    the argument is valid only on the slice `|S| = L` and that the ungated
    Euler branch is refuted in full at `h > L`. *Proposed correction:* scope
    the dispatch audit's Branch E verdict to the slice.
11. **x10-decoder §7 item 4 is stale.** It still requires `(P-sound)` for new
    slice branches "conditionally on (I-SG) passing audit" with `Psi_U`,
    while its own status update (and full-read-bl-guard-long-506.md §0) says
    the guard half is supplied for all `|S| > L` by `Psi_long`. *Proposed
    correction:* replace `Psi_U` by `Psi_long` in item 4 and drop `(I-SG)`.
12. **The `L < 400` bullet is stale.** shared-verify-composition §5 says the
    short-read branch is not `O(nL)`-uniform and that `R0`-`R3` at `L < 400`
    are covered only conditionally; short-read-shared-verify-506.md §0
    proves the `SHORT` tag 10 is `O(nL)` with an absolute constant (because
    `L < 400` caps `D = 4^L`), audited, and x10-decoder §7 imports `(I-SHORT)`
    as closing the `L < 400` slice. *Proposed correction:* reconcile the two
    statements (the bullet predates tag 10).
13. **`m2-stat-core`'s "statistical target not known with unbounded
    running time" headline is superseded by `m2-plugin`'s Theorem P.**
    m2-stat-core-506.md §1 says "Result: NO. The merged notes do **not**
    prove the statistical target with unbounded running time" and §4 says
    "The statistical target with unbounded running time is NOT KNOWN to be
    achievable"; §3 also classes `O3` and `O5` as STATISTICAL, which
    m2-plugin-506.md §4 reads as "would remain even with unbounded running
    time". m2-plugin-506.md §3 proves Theorem P: a length-blind, computable,
    randomized estimator `A` with `N_A <= 3 N*(B,L,delta)` uniformly in
    `B >= L`, `L >= 2`, `0 < delta <= 1/8` (independent audit PASS with
    repairs R-M2PL-1..6; no flaw found in the theorem). The `O(nL)` clause is
    not touched: `A` is astronomically slow, no leaf is closed, and M2 is not
    claimed. *Proposed correction:* once m2-plugin-506.md is merged, replace
    the headline by "the target is achievable with an unrestricted estimator
    (Theorem P); what is open is the `O(nL)` clause", and do not change the
    `O3`/`O5` labels: their own `(P-sound)`/`(P-complete)` obligations are
    unchanged, and the class change is a judgement about the meaning of the
    classes, not a theorem. `O8` (`X5(5)`) stays OPEN; Proposition R makes it
    relevant to that route only.

## 5. Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope lock,
what is still open for milestone 2 in the promise composition `X1'-X10' => T`,
which note and section settles each node's status, and which merged notes
disagree?

**Result.** The top statement is `T`: one length-blind randomized estimator
`A` with `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`, in
worst-case `O(nL)` word-RAM. Theorem 3.1'' reduces it to `X1'`-`X10'`.
`X1'`-`X4` and `X5(1-4)` are proved and audited; `X5(5)` is open but not
needed. `X6'` is now proved on its full home class (both halves) by
dense-long-read-sound-506.md, audited, and composed in
shared-verify-composition-506.md. The remaining branch obligations are
`X7'`, `X8'`, `X9'`, `X10'`, with `X7'` promise-certified on `H7^Q` for
every fixed `Q` (E31/E32) but with the exact residual `Res400` still
open, `X8'` only on `W_band u H_gamma3`, `X9'` only `(P-complete)` on
`W_R1`, and `X10'` only on the `H_R1` slice plus the `|S| > L` guard half.
Every `(P-sound)` clause outside those slices is still open, and the shared
self-check would be the highest-leverage single lemma. Thirteen status-level
inconsistencies are listed in Section 4; none changes Theorem 3.1''.

**Epistemic class.** Reconciliation of audited analytical notes. No new
mathematics, no estimator, no lower bound, no Lean. The labels PROVED-AUDITED
and PROVED-UNAUDITED record the audit state of the cited proof, not my own
verification of it; finite computations cited by the notes remain evidence
for their finite instances only.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start reads; `t >= 3`;
`N*` with a comparator that knows `B` but not `h`; Definition P with
Definition V as the interface; the `k <= 16` design cap with every scheduled
call counted.

**Evidence.** The notes and audits cited in §2.1 and §§3-4, read at
`origin/optimal-noisy` `59dd9363`; `verify_506_m2_gap_map.py` (mechanical
citation and label checks only).

**Failed approaches.** Treating composition3's `X6'` row as current (it
predates the audited dense `(P-sound)`). Treating `H_R1` closure as a decoder
for all of `R0`. Treating the `Psi_U` guard route as available after the
Lemma CV refutation. Treating `h`-correctness as `(P-complete)` without a
certificate. Treating a failed route (score test, fixed point, mass
interface, length stages) as a lower bound. Using `X5(5)` or cross-length
`(US)` in the composition when Theorem 3.1'' uses neither.

**Recommended next packet.** Attack the shared `(P-sound)` self-check (O7)
first, with a `B`-scaled separation lemma and the `(O3)`/`|g| <= B` items;
in parallel, the `X10'` remainder pieces have the most audited infrastructure
(`H_R1` slice, `Psi_long` guard, `x10-np1` obstruction), so the next concrete
decoder target is `RES \ H_R1` or the `NP1-home \ VC` certificate. `X7'` at
`Q >= 3`, `X8'` on `R2_open` and `X9'` on `R1 \ W_R1` each still need a
correct general branch before a certificate.

**Branch and commit.** `research/506-s50-gapmap-20261213`, based on
`origin/optimal-noisy` at `59dd9363`; this note and
`verify_506_m2_gap_map.py` are committed on it.
