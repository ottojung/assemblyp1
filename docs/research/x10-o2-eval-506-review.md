# Independent audit of O2 soft-score evaluation boundary note (#506 milestone 2, E13, X8', exactly epsilon = 1/20)

Status: **independent audit note.** Session 51, 2026-12-23, branch
`research/506-s50-o2evalaudit-20261223`, based on
`origin/research/506-s50-o2eval-20261223` at `d51aaf9f1cd832fc8207469cee23a74f81205b98`
with `origin/optimal-noisy` merged in. Exactly `epsilon = 1/20` symmetric
substitution throughout. No Lean, no manuscript change, no milestone
completion. **O2 stays OPEN; no leaf is upgraded; milestone 2 is not claimed
complete.**

This audit is independent in the sense that the concrete finite claims were
recomputed by a separate checker
([verify_506_x10_o2_eval_audit.py](verify_506_x10_o2_eval_audit.py), written
for this audit, no shared code with
[verify_506_x10_o2_eval.py](verify_506_x10_o2_eval.py)) and the mathematical
claims were checked against the repaired/audited source notes read from the
branch/`origin/optimal-noisy` tree: [r2-mass-506.md](r2-mass-506.md) (Thm 4.1,
Thm 4.2), [r2-open-506.md](r2-open-506.md) (Thm 2.1, Thm 3.2),
[r2-full-506.md](r2-full-506.md) (Thm 2.1/3.1/4.1/Cor 3.3) and their audits
([r2-mass-audit-506.md](r2-mass-audit-506.md),
[r2-open-audit-506.md](r2-open-audit-506.md),
[r2-full-audit-506.md](r2-full-audit-506.md)), plus
[x10-o2-cert-506.md](x10-o2-cert-506.md) /
[x10-o2-cert-506-review.md](x10-o2-cert-506-review.md) (R-O2CT-1). Agreement
does not promote a claim to a stronger epistemic class.

Notes read (as requested): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(scope lock), O2/E13 gap-map entry in [m2-gap-map-506.md](m2-gap-map-506.md),
target [x10-o2-eval-506.md](x10-o2-eval-506.md) and
[verify_506_x10_o2_eval.py](verify_506_x10_o2_eval.py),
[x10-o2-cert-506.md](x10-o2-cert-506.md) and review (R-O2CT-1),
[r2-open-506.md](r2-open-506.md) and audit, [r2-full-506.md](r2-full-506.md)
and audit, [r2-mass-506.md](r2-mass-506.md).

## 0. Verdicts

AUDIT-STATUS (this audit, for E13 / O2 soft-score eval boundary): **PASS with repairs R-O2EV-1** (typo only, applied on this audit branch). O2 stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Item | Verdict | Repairs |
|---|---|---|---|
| 1 | Target identification: boundary note (option 1 boundary form) for O2; no closure claimed; P-complete+P-sound+certificate+O(nL) package not claimed | **PASS** | -- |
| 2 | Named subclass R2_open^{pair} and family citation (r2-mass Thm 4.2 / r2-open Thm 2.1) are correctly scoped | **PASS** | -- |
| 3 | Score definition F_k and O(L)-amortized / O(nL+|g|) total cost claim (Lemma 2.3) are mathematically correct and honestly stated (word-RAM hashing model assumption explicit) | **PASS** | -- |
| 4 | Theorem 3.1 boundary: k<=L-1 gives M_k(S)=M_k(T) hence F_k(S,Y)=F_k(T,Y) (candidate-index blindness) is a valid consequence of imported r2-mass Thm 4.2; k==L is the hard-hit exact-window kind, Upoly-obstructed by imported r2-full Thm 4.1 (numbers/inequalities reproduced). No overclaim to all O(nL) scores | **PASS with repair** | R-O2EV-1 |
| 5 | "Rules out any score factoring through M_k(g) for k<=L-1 on this pair" is justified | **PASS** | -- |
| 6 | Scope/hygiene: exactly epsilon=1/20; O2/E13 stays OPEN; no label/milestone/Lean/manuscript upgrade; no new axiom/sorry/admit | **PASS** | -- |
| 7 | Verifier: target verifier passes; pinned/non-vacuous checks and semantic mutations; independent audit verifier checks concrete finite claims | **PASS** | -- |

No item FAILs.

## 1. Item-by-item

### 1. Target identification
The note is explicitly a boundary/obstruction note ("research note,
boundary/obstruction only"; "No full-read certificate is constructed;
`(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2` and milestone 2
remain open"). The verdict table marks O2 closed as **NO**, and the body gives
no P-complete/P-sound/certificate/O(nL) package and explicitly forbids
upgrading O2 without that package. Scope lock is restated (exactly
`epsilon=1/20`, unknown `h,B`, `N_A <= C N*(B,L,delta)` uniformly, worst-case
word-RAM `O(nL)`). No scope drift.

### 2. Named subclass and family citation
The pair `S = v AC v GT v CA`, `T = v GT v AC v CA` with explicit
`|v|=398` block `V_BLOCK`, `L_0=400`, `h=1200`, is the same pair as r2-mass
Theorem 4.2 and r2-open Theorem 2.1. r2-mass Thm 4.2 (audited, PASS with
repair in r2-mass-audit) gives `S,T in C_506 cap R2`, `N_k(S)=N_k(T)` for all
`k <= L-1`, and the L-spectrum difference. r2-open Thm 2.1 (audited PASS) gives
`S,T in C_506 cap R2_open` at `L=400` by the connector-distance argument
(`dmin = 2 < 127`). The citation "r2-mass Thm 4.2 / r2-open Thm 2.1" is
therefore correctly scoped: Thm 4.2 supplies membership/profile-equality,
Thm 2.1 supplies R2_open membership.

The family `R2_open^{pair}(L)` is hedged: "same-construction pair at a length
`L>=400` ... when the cited membership/difference checks are supplied" and
referenced to r2-full Theorem 4.1 at `L=1000`. This is appropriately scoped and
does not overclaim a general-L theorem.

### 3. Score definition and cost
Definition 2.2 defines `F_k(g,Y)` as the k-mer overlap count
`sum_{j=0}^{L-k} 1[Y[j:j+k] in supp(M_k(g))]`, with `M_k(g)(x)=N_k(g)(x)`. The
multiplicity-aware variant is mentioned and the blindness argument is correctly
stated as applying to every statistic factoring through `(M_k(g), M_k(Y))`
(equality of profiles implies equality of support/multiset). This is
mathematically correct.

Lemma 2.3 states the word-RAM model assumption explicitly (`Theta(log(nL+2))`
-bit words, hash/fingerprint table supporting expected O(1) lookup/insert).
The rolling-hash preprocessing gives `O(|g|)` time/words, per-read scan gives
`O(L)` time, total `O(nL+|g|)`. The note honestly states that the `|g|` term is
not literally `<= C nL` for `n=1, |g|>>L` but is dominated at
information-relevant budgets, and that scope lock requires `O(nL)` for `n>=1`
including preprocessing/output. This is an honest cost accounting, not an
O(nL)-package claim.

### 4. Theorem 3.1 boundary
Part (1), `k <= L-1`: by r2-mass Theorem 4.2, `N_k(S)=N_k(T)` for all
`k<=L-1`, hence `M_k(S)=M_k(T)`. Therefore the lookup structure and
`F_k(g,Y)` are identical for `g=S` and `g=T` on every read `Y`. The conclusion
that no selector/certificate/likelihood-style score in this class can prefer
`S` over `T` on any sample is a valid consequence of this candidate-index
identity. The note correctly distinguishes this from read-law blindness
(`q_S,q_T` differ, TV `49/22500`, imported r2-full Thm 2.1).

Part (2), `k==L`: a length-L read has one contiguous L-mer, so
`F_L(g,Y)=1[Y in A_g]` is the exact-window membership indicator, i.e. the
hard-hit exact-window kind (x10-o2-cert Def 1.1 / r2-full Def 4.1). The
imported obstruction numbers match r2-full Theorem 4.1 / Corollary 3.3
(audited, repaired): `KL in (7.30,7.31) x 10^-12` at `L=400` (giving
`n >= 2*Lambda_3/KL > 1.1 x 10^11` at `u=3` by the corrected Lambda_u form,
while `880000 * TV^2/2 > 3 ln 2` gives a sufficient unrestricted bound of
880000 reads); at `L=1000`, `KL in (1.2586,1.2588) x 10^-25` gives
`max(c_q,C_0) >= 2*Lambda_3/(KL*N*_ub) >= 6.7 x 10^6` against `(Upoly)`.
The independent audit verifier recomputes these arithmetic consequences from
the cited brackets.

Part (3) is a boundary summary combining (1),(2), r2-mass Thm 4.1 (single-block
span <=L-1 blindness), r2-open Thm 3.2 (sub-read interface obstruction), and
x10-o2-cert Lemma 3.1 (naive full likelihood cost). It is correctly labeled as
a gap/boundary statement and does not overclaim a general O(nL) lower bound.

Repair R-O2EV-1: fixed a stray LaTeX `$` in Theorem 3.1(1)
(`1 <= k <= L-1$` -> `1 <= k <= L-1`) in [x10-o2-eval-506.md](x10-o2-eval-506.md).
No mathematical meaning changed.

### 5. "Factors through M_k(g)" rule-out
Theorem 3.1(1) proves `M_k(S)=M_k(T)` for all `k<=L-1`. Any score/statistic
that is a function of `M_k(g)` and read-side data therefore evaluates
identically on candidates `S` and `T` for the same reads. This directly
justifies the statement "rules out any score factoring through M_k(g) for
k<=L-1 on this pair".

### 6. Scope/hygiene
Exactly `epsilon=1/20` is stated throughout. O2/E13 remain OPEN; no leaf is
upgraded; no milestone completion claimed. No Lean, no manuscript change, no
new axiom/sorry/admit. No other noise rates. The note is a boundary/obstruction
only.

### 7. Verifier
Target verifier `verify_506_x10_o2_eval.py` passes (`ALL CHECKS PASSED`). It
uses exact integer/Fraction arithmetic, no randomness, no floating point in
decisions. It checks: profile equality for selected k and a small structural
instance sweep; score equality on all 2400 pair windows and deterministic
mutations; k==L exact-window indicator; O(L) cost identity; imported hard-hit
KL/Upoly brackets; and semantic mutations (mutated S breaks equality, k==L
differs, a witness read changes score under mutated candidate index).

Independent audit verifier
[verify_506_x10_o2_eval_audit.py](verify_506_x10_o2_eval_audit.py) (this audit,
no shared code, stdlib only) independently checks: pair structure, full
small-instance k sweep, real-pair profile equality/difference including
3-vs-3 L-window multiset difference, score equality on deterministic read
samples including S-only/T-only L-windows, k==L indicator behavior, small
brute-force TV recomputation for the L=6 analogue (`TV = 196/(225*L)`), the
imported arithmetic brackets/consequences (1.1e11 lower bound, 880000
sufficient bound, 6.7e6 Upoly obstruction, L=400 not refuted), O(L) cost
identity, and mutation checks. It passes (`ALL CHECKS PASSED`).

## 2. Repairs made

- **R-O2EV-1** (typo, no mathematical change): in
  [x10-o2-eval-506.md](x10-o2-eval-506.md) Theorem 3.1(1), changed
  `1 <= k <= L-1$` to `1 <= k <= L-1`.

## 3. Remaining scope

This audit does not close O2. The missing object remains an explicit
full-span-L soft score with a proved O(L)-amortized evaluator and a
separation/coverage lemma at `C N*` on a named `R2_open` subclass, together
with the full P-complete + P-sound + certificate + O(nL) package; or a
stronger O(nL)-realizability obstruction for a precisely defined full-span-L
soft evaluator class. O2/E13 stays OPEN.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2EV-1 (typo only; repair applied on this audit branch); every packet item passes after the repair, and O2/E13 stays OPEN.**
