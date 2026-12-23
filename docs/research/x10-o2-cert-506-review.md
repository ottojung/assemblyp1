# Independent audit of O2 full-read boundary/cert note (after r2-full) (#506 milestone 2, E13, exactly epsilon = 1/20)

Status: **independent audit note.** Session 51, 2026-12-23, branch
`research/506-s50-o2certaudit-20261223`, based on
`origin/research/506-s50-o2cert-20261223` at `bac4bd1` with
`origin/optimal-noisy` merged in (`6286bfd`). Exactly `epsilon = 1/20`
symmetric substitution throughout. No Lean, no manuscript change, no
milestone completion. **`O2` stays OPEN; no leaf is upgraded; milestone 2 is
not claimed complete.**

This audit is independent in the sense that the concrete arithmetic
obstruction claims were recomputed by a separate checker
([verify_506_x10_o2_cert_audit.py](verify_506_x10_o2_cert_audit.py), written
for this audit, no shared code with
[verify_506_x10_o2_cert.py](verify_506_x10_o2_cert.py) or the r2-full
verifiers) and the analytical claims were checked against the repaired/audited
source notes read from git history (`r2-open-506.md` / `r2-open` audit repairs
at `bcc508d2`, `r2-full-506.md` at `11da69e9`, `r2-full` audit `5485d5f9`,
`r2-mass-506.md` at `1dfac76e`; these files are not present in the audited
branch tree / `origin/optimal-noisy` tip). Agreement does not promote a claim
to a stronger epistemic class.

Notes read (as requested): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(scope lock), O2/E13 gap-map entry in [m2-gap-map-506.md](m2-gap-map-506.md),
target [x10-o2-cert-506.md](x10-o2-cert-506.md) and
[verify_506_x10_o2_cert.py](verify_506_x10_o2_cert.py),
[r2-open-506.md](r2-open-506.md) (history), r2-open audit repairs (history),
[r2-full-506.md](r2-full-506.md) (history), r2-full audit (history, R1-R10),
[r2-mass-506.md](r2-mass-506.md) (history),
[x10-o2-next-506-review.md](x10-o2-next-506-review.md). No
`x10-o2-nextauditfix` review file is present.

## 0. Verdicts

| # | Item | Verdict | Repairs |
|---|---|---|---|
| 1 | Target identification: boundary/obstruction note for full-read O2 certificate on `R2_open`; no O2 closure claimed; no scope drift; no P-sound/P-complete/certificate/O(nL) package claimed | **PASS with repairs** | R-O2CT-1 |
| 2 | Class-scoped obstruction for hard-hit exact-window kind: scoped to precisely defined class; correctly imported from repaired/audited r2-full forms (`n D_B(q_S,q_g) >= Lambda_u`; KL ~7.3e-12 at L=400) | **PASS** | -- |
| 3 | C1/C2 consequences: valid logical applications of imported audited theorems (r2-full Thm 4.1 / r2-open Thm 3.2) with no strengthened hypothesis | **PASS with repairs** | R-O2CT-1 |
| 4 | LLR decomposition: algebra correct; `O(hL)` vs `O(nL)` cost accounting honest (naive full likelihood ruled out as `O(nL)` route) | **PASS** | -- |
| 5 | Recommended next packet (soft-score evaluator construction OR O(nL)-realizability obstruction) is honest and does not upgrade O2 | **PASS** | -- |
| 6 | Scope/hygiene: exactly `epsilon=1/20`; no label/milestone/Lean/manuscript upgrade; O2/E13 stays OPEN; no new axiom/sorry/admit | **PASS** | -- |
| 7 | Verifier: existing verifier passes; pinned/non-vacuous checks and semantic mutations; independent audit verifier checks concrete finite arithmetic/obstruction claims | **PASS** | -- |

No item FAILs.

## 1. Item-by-item

### 1. Target identification
The note is explicitly a boundary/obstruction note ("No full-read certificate
is constructed; `(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2`
and milestone 2 remain open"). Option (a) is marked NOT DELIVERED. No
P-sound/P-complete/certificate/O(nL) package is claimed. Scope lock is
restated (exactly `epsilon=1/20`, unknown `h,B`, `N_A <= C N*` uniformly,
worst-case word-RAM `O(nL)`). No scope drift.

Repair R-O2CT-1: the note cited `r2-open-506.md`, `r2-full-506.md`,
`r2-mass-506.md` and audit-note filenames as local files, but those files are
not present in this branch tree / `origin/optimal-noisy` tip (they exist in
historical commits on other branches). The note now discloses this; the audit
used the repaired/audited historical forms.

### 2. Class-scoped obstruction
Definition 1.1 is precisely the hard-hit exact-window kind (depends only on
`h_g` and exact-hit count vector `N_w` for `w in A_g`), matching r2-full
Definition 4.1. The obstruction is scoped to this class and to the stated
instances.

Numbers independently recomputed by `verify_506_x10_o2_cert_audit.py`:
- L=400 pair structure: 3 S-only / 3 T-only windows, middle `v`, endpoints
  as stated, `R` matrix has exactly the six nonzero entries `±196/225`,
  `||R||_1 = 392/75`, `TV = 49/22500`, `Delta_inf in (9.882e-13, 9.885e-13)`.
- Exact-window KL recomputed directly from the actual L=400 pair by
  cyclic-symmetry window-sum evaluation and certified rational ln brackets:
  `7.30e-12 < KL < 7.31e-12`.
- `Lambda_3 = (1/2)ln(16/7)` bracket gives `n >= 2*Lambda_3/KL > 1.1e11`.
- `880000 * TV^2/2 > 3 ln 2` (sufficient bound) holds.
- Suboptimality ratio `> 1.28e5`.
- L=1000: from quoted KL bracket `1.2586e-25 < KL < 1.2588e-25` and
  `N*_ub = 4*3000^4*3003`, `max(c_q,C_0) >= 2*Lambda_3/(KL*N*_ub) >= 6.7e6`.
- L=400 is not refuted against `(Upoly)` (forced constant < 1/1000).

These match r2-full Theorem 4.1 / Corollary 3.3 as cited.

### 3. C1/C2 consequences
C1: repaired R-O2CT-1. The original wording ("extent `L` on some reads of some
accepted executions") was an imprecise paraphrase. The repaired r2-open
Definition 3.1 / Theorem 3.2 states: a branch whose whole interface (producer
and verifier together) is sub-read (all positions ever queried on any one read
lie in one interval of length `L-1`) is not promise-certified on a home class
containing `S` or `T`. The note now states this consequence faithfully and
keeps the narrower single-interval exclusion. No strengthened hypothesis.

C2: valid. Any statistic depending only on exact-hit indicators is a function
of the exact-window count-vector/law induced by Definition 1.1; data
processing gives no larger per-read information than that induced law. The
L=400/L=1000 numbers are the imported r2-full Thm 4.1 values (checked in item
2). No stronger claim is made.

### 4. LLR decomposition
Algebraically correct: `q_S-q_T = (1/h) R tensor P_v` is r2-full Theorem 2.1
(audited/repaired form) and gives
`LLR(y)=log(1 + R(y_0,y_{L-1}) P_v(y_1..y_{L-2}) / (h q_T(y)))` wherever
`q_T(y)>0`. The note's existing verifier checks the identity exhaustively on
the small L=6 instance. The cost accounting is honest: naive evaluation of the
full likelihood is `O(h_g L)` per read / `O(n h_g L)` total, which is not
`O(nL)` when `h_g` grows; this is stated as a naive-cost/bottleneck
observation, not as a universal lower bound.

### 5. Recommended next packet
Both options are concrete and decisive for a named class: (1) construct an
explicit `O(L)`-amortized soft-score evaluator and prove
`(P-complete)`/`(P-sound)` on a named `R2_open` subclass at `C N*`, or (2)
prove an `O(nL)`-realizability obstruction for a precisely defined soft-score
class. The note explicitly forbids upgrading O2 without the full package. No
upgrade.

### 6. Scope/hygiene
Exactly `epsilon=1/20` throughout. No label/milestone/Lean/manuscript
upgrade. O2/E13 stays OPEN. No new axiom/sorry/admit. No other noise rates.

### 7. Verifier
`python3 docs/research/verify_506_x10_o2_cert.py` passes (`ALL CHECKS PASSED`).
It uses exact `Fraction`/integer arithmetic, no randomness, checks the small
structural identities, LLR ratio identity, obstruction arithmetic brackets,
and semantic mutations (TV/KL/extent/Upoly).

Independent audit verifier
`python3 docs/research/verify_506_x10_o2_cert_audit.py` passes (`ALL CHECKS PASSED`).
It independently reconstructs the L=400 pair and recomputes the
structural/TV/Delta_inf/KL claims from scratch (including direct KL
evaluation), checks Lambda/Upoly arithmetic, and includes 6 semantic mutation
catches.

## 2. Repairs

- **R-O2CT-1 (applied).** Narrowed C1 in `x10-o2-cert-506.md` to the repaired
  r2-open whole-interface sub-read definition (producer+verifier, one interval
  of length `L-1` on every read). Added a dated repair note disclosing that the
  cited r2-open/r2-full/r2-mass local files and r2-open/r2-full audit-note
  filenames are historical artifacts not present in this worktree tree.

## 3. Non-blocking observations

- The note's evidence list includes `r2-mass-506.md`; r2-mass is conditional in
  parts, but the note does not rely on r2-mass conditional claims (only on the
  pair/membership facts carried by r2-full/r2-open). No claim needs upgrading.
- The gap-map O2 section still contains older broken local links to r2-* files
  in historical progress entries; this audit does not rewrite those historical
  entries.

## Ledger

**Question.** Independent audit of `x10-o2-cert-506.md` / `verify_506_x10_o2_cert.py` (O2 full-read boundary after r2-full, exactly `epsilon=1/20`).

**Result.** PASS with repairs R-O2CT-1. The note is a boundary/obstruction note (no O2 closure). The hard-hit exact-window class obstruction is correctly scoped and the concrete L=400/L=1000 arithmetic is correct (L=400 KL independently recomputed). C1 was narrowed to the repaired r2-open whole-interface sub-read wording. LLR decomposition and O(hL) vs O(nL) accounting are honest. O2/E13 remains OPEN.

**Epistemic class.** Independent audit of a boundary/obstruction research note. Imported analytical claims remain at the epistemic class of their cited repaired/audited sources.

**Assumptions.** Scope lock of `joint-input-linear-goal-506.md`; exactly `epsilon=1/20`; repaired/audited historical r2-open/r2-full/r2-mass sources as read from git history.

**Evidence.** `docs/research/x10-o2-cert-506-review.md` (this review); `docs/research/verify_506_x10_o2_cert.py` (PASS); `docs/research/verify_506_x10_o2_cert_audit.py` (PASS); target note repair R-O2CT-1.

**Failed approaches.** N/A (audit).

**Recommended next packet.** Either construct an explicit `O(L)`-amortized soft-score evaluator for a named `R2_open` subclass with proved separation/coverage at `C N*`, or prove an `O(nL)`-realizability obstruction for a precisely defined soft-score class. Do not upgrade O2 without the full P-complete + P-sound + certificate + O(nL) package.

**Branch and commit.** `research/506-s50-o2certaudit-20261223` (based on `origin/research/506-s50-o2cert-20261223`, `origin/optimal-noisy` merged).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2CT-1 (applied on this audit branch); O2 remains OPEN, no leaf is upgraded, and milestone 2 is not claimed complete.**
