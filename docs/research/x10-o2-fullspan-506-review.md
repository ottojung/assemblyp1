# Independent audit of O2 full-span soft-score boundary note (#506 milestone 2, E13, X8', exactly epsilon = 1/20)

Status: **independent audit note.** Session 51, 2026-12-23, branch
`research/506-s50-o2fullspanaudit-20261223`, based on
`origin/research/506-s50-o2fullspan-20261223` at `265cf8951fd8451a12597eea6ccbf813d694b786`
with `origin/optimal-noisy` merged in. Exactly `epsilon = 1/20` symmetric
substitution throughout. No Lean, no manuscript change, no milestone
completion. **O2 stays OPEN; no leaf is upgraded; milestone 2 is not claimed
complete.**

This audit was performed from scratch (the auditor did not write the target).
Concrete finite claims were independently recomputed by
[verify_506_x10_o2_fullspan_audit.py](verify_506_x10_o2_fullspan_audit.py)
(stdlib only, no shared code with
[verify_506_x10_o2_fullspan.py](verify_506_x10_o2_fullspan.py), exact
integer/Fraction arithmetic, no randomness). Mathematical claims were checked
against repaired/audited source notes in this worktree:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock),
[x10-o2-eval-506.md](x10-o2-eval-506.md) /
[x10-o2-eval-506-review.md](x10-o2-eval-506-review.md) (R-O2EV-1),
[x10-o2-cert-506.md](x10-o2-cert-506.md) /
[x10-o2-cert-506-review.md](x10-o2-cert-506-review.md) (R-O2CT-1),
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md),
[r2-full-506.md](r2-full-506.md) / [r2-full-audit-506.md](r2-full-audit-506.md),
[r2-mass-506.md](r2-mass-506.md), and
[m2-gap-map-506.md](m2-gap-map-506.md). Agreement does not promote a claim to a
stronger epistemic class.

## 0. Verdicts

AUDIT-STATUS (this audit, for O2/E13 full-span soft-score boundary): **PASS with repairs R-O2FS-1, R-O2FS-2** (narrowing/precision repairs only, applied on this audit branch). O2 stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Item | Verdict | Repairs |
|---|---|---|---|
| 1 | Boundary classification correct: no O2 closure; no P-complete+P-sound+certificate+O(nL) package | **PASS** | -- |
| 2 | Span-<=L-1 profile-factorizing O(L)-scan scores are candidate-index blind on the explicit R2_open pair (valid consequence of imported M_k(S)=M_k(T) / profile equalities) | **PASS** | -- |
| 3 | Exact-window hard-hit span-L score is Upoly-obstructed (imported r2-full Thm 4.1 numbers/inequalities reproduced) | **PASS** | -- |
| 4 | Naive full LLR evaluation is O(hL) not O(nL) (cost accounting honest) | **PASS** | -- |
| 5 | "Ruled out" class is precisely defined and not overclaimed beyond it | **PASS with repair** | R-O2FS-2 |
| 6 | Scope/hygiene: exactly epsilon=1/20; O2/E13 stays OPEN; no new axiom/sorry/admit | **PASS with repair** | R-O2FS-1 |
| 7 | Verifier: target verifier passes; pinned/non-vacuous checks; independent audit verifier checks concrete finite claims | **PASS** | -- |

No item FAILs.

## 1. Item-by-item

### 1. Boundary classification
The note is explicitly a boundary/obstruction note ("research note,
boundary/obstruction only"; "No full-read certificate is constructed;
`(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2` and milestone 2
remain open"). The verdict table marks separation/coverage at `C N*` as **NO**
and O2 closed as **NO**. No P-complete/P-sound/certificate/O(nL) package is
claimed. The recommended next packet requires that full package before any O2
upgrade. No closure claim.

### 2. Profile-factorizing span-<=L-1 blindness
Definition 2.4 defines "profile-factorizing at span `k`" as a score whose value
on `(g,Y)` is a function of `(M_k(g), Y)` only (`k<=L`). Theorem 3.1(2) applies
the imported audited r2-mass Theorem 4.2 / r2-open profile equality:
`M_k(S)=M_k(T)` for every `1 <= k <= L-1` on the named pair/family
`R2_open^{pair}(L)`, `L in {400,1000}`. Therefore any profile-factorizing-at-
span-`k` score gives `Score(S,Y)=Score(T,Y)` for every read `Y` (and every read
sample), yielding zero candidate-separation information between `S` and `T`.
This is a valid consequence of the imported equalities.

The argument correctly identifies the obstruction as candidate-index blindness
(`M_k(S)=M_k(T)`), not read-law blindness; Theorem 3.1(1) separately records
`q_S != q_T` and positive TV on the pair.

Independent audit verifier confirms: L=400 profile equality for
`k in {1,2,5,10,50,199,200,399}` and inequality at `k=400` (including the
3-vs-3 L-window difference); overlap/support score equality for
`k in {1,3,7,50,200,399}` on deterministic sampled reads; exhaustive small
`L=6, h=18` same-construction instance confirms equality for all `k<=5` and
all `4^6` reads, with difference at `k=6`.

### 3. Exact-window hard-hit Upoly obstruction
Theorem 3.1(3) imports r2-full Theorem 4.1 / Corollary 3.3 (audited,
repaired): exact-window kind `F_L(g,Y)=1[Y in A_g]` is O(L)-amortized but
hard-hit. At `L=400`, `KL(p||p') in (7.30,7.31) x 10^-12` gives
`n >= 2*Lambda_3 / KL_hi > 1.13 x 10^11 >= 1.1 x 10^11` reads at `u=3`, while
`880000 * TV(q_S,q_T)^2 / 2 > 3 ln 2` gives a sufficient unrestricted bound of
880000 reads (`TV=49/22500`). At `L=1000`,
`KL in (1.2586,1.2588) x 10^-25` (note states the representative value
`1.2587 x 10^-25`, consistent with this bracket) gives
`max(c_q,C_0) >= 2*Lambda_3/(KL_hi * N*_ub(3000,1000,3)) >= 6.7 x 10^6`
against `(Upoly)` at `(L,B,h,u)=(1000,3000,3000,3)`. The L=400 Upoly-ratio
check is below 1/1000 (so L=400 is not a `(Upoly)` refutation, as r2-full also
states). The imported numbers/inequalities are reproduced consistently.

### 4. Naive full LLR evaluation cost
Theorem 3.1(1) gives the true log-likelihood formula
`ell(g,Y) := -log h_g + lse_{x=0}^{h_g-1}(sum_{i=0}^{L-1} log K(g_{x+i},Y_i))`,
which is full-span, soft, separable, and information-bearing on the pair
(imported r2-full Thm 2.1/2.2). Naive evaluation computes `h_g` window-products
of length `L`, cost `O(h_g L)` per read (`O(n h_g L)` total), which is not
`O(nL)` when `h_g` grows. Definition 2.3 and the ledger explicitly state the
`|g|`/`h_g` candidate/output-term caveat (`n=1, |g|>>L` is not literally
`<= C nL`; dominated at information-relevant budgets). This cost accounting is
honest and does not claim a universal lower bound.

### 5. "Ruled out" class precision
The note names profile-factorizing span-`<=L-1` scores, the exact-window
hard-hit member, and full-span non-factorizing soft surrogates including the
true LLR. The original Theorem 3.1(4) introduced symbols
`C_pf^{<=L-1} union C_hardhit union C_fullspan` and a case split that could be
read as a partition of all Def 2.2 scores, while only the exact-window member
`F_L` was actually imported/obstructed in the hard-hit case. That was an
over-broad presentation (not a false theorem, but an imprecise class boundary).

**R-O2FS-2** (narrowing, applied): rewrote Theorem 3.1(4) and its proof to name
cases (a)-(c) explicitly, state the obstruction for case (b) only for the named
exact-window member `F_L`, and state "This is a class boundary for these named
cases, not a partition of all Def 2.2 scores and not a claim that no other
O(nL) algorithm exists." No mathematical claim was strengthened.

### 6. Scope/hygiene
Exactly `epsilon=1/20` is fixed throughout (`K(a,a)=19/20`, `K(a,b)=1/60`).
No other noise rate is considered. O2/SUP'/X8'/E13/milestone 2 remain OPEN.
No Lean, no manuscript change, no new axiom/sorry/admit. The scope lock is
restated verbatim in the note.

**R-O2FS-1** (citation precision, applied): the note cited "the O2/E13 entry
of [m2-gap-map-506.md](m2-gap-map-506.md)" as an imported/build-on source, but
`m2-gap-map-506.md` contains no O2/E13 entry (checked by grep on the merged
worktree). The citation was narrowed to the actual audited sources and an
explicit parenthetical that no O2/E13 gap-map entry exists at audit time.
Consistent with this, no AUDIT-STATUS quote was added to `m2-gap-map-506.md`
(adding/upgrading an entry would be inappropriate; O2 remains OPEN).

### 7. Verifier
Target verifier passes:

```
python3 docs/research/verify_506_x10_o2_fullspan.py
# verify_506_x10_o2_fullspan: ALL CHECKS PASSED
```

It is stdlib-only, exact integer/Fraction arithmetic, no randomness, no
floating point in decisions. It checks: L=400 pair structure; profile equality
for selected `k<=L-1` and difference at `L`; profile-factorizing overlap score
blindness on deterministic sampled/mutated reads; small `L=6` same-construction
exhaustive profile-equality and score-blindness checks over all 4096 reads;
true full-span LLR/q_g information-bearing difference on the small instance;
naive O(hL) cost identity; imported hard-hit bracket arithmetic; and
mutation/negative-control checks.

Independent audit verifier
[verify_506_x10_o2_fullspan_audit.py](verify_506_x10_o2_fullspan_audit.py)
(stdlib only, no shared code, exact Fraction arithmetic, no randomness) passes:

```
python3 docs/research/verify_506_x10_o2_fullspan_audit.py
# verify_506_x10_o2_fullspan_audit: ALL CHECKS PASSED
```

It independently checks: pair construction; profile equality/difference
including the 3-vs-3 L-window multiset difference; candidate-index blindness on
deterministically generated reads; exhaustive small `L=6` same-construction
instance (all 4^6 reads) for both profile-factorizing blindness and true-LLR
information-bearing difference (TV recomputed as 98/675 > 0); naive cost
identity; imported hard-hit arithmetic consequences (`n_needed_400 > 1.13e11`,
sufficient 880000 bound, L=1000 Upoly lower bound `> 6.7e6`, L=400 non-refutation
against Upoly); and mutation/negative controls.

## 2. Repairs made

- **R-O2FS-1** (citation precision, no mathematical change): removed the
  dangling citation to a non-existent `O2/E13` entry in
  [m2-gap-map-506.md](m2-gap-map-506.md) from
  [x10-o2-fullspan-506.md](x10-o2-fullspan-506.md) and recorded that no such
  gap-map entry exists at audit time. No gap-map entry added/upgraded.
- **R-O2FS-2** (class-boundary narrowing, no mathematical strengthening):
  rewrote Theorem 3.1(4)/proof in [x10-o2-fullspan-506.md](x10-o2-fullspan-506.md)
  to make the case split an explicit boundary for named cases (a)-(c), with the
  hard-hit obstruction stated only for the exact-window member `F_L`, not a
  partition of all Def 2.2 scores.

## 3. Remaining scope

This audit does not close O2. The missing object remains an explicit full-span
non-factorizing soft score with a proved O(L)-amortized evaluator and a proved
separation/coverage lemma at `C N*` on a named `R2_open` subclass, together
with the full P-complete + P-sound + certificate + O(nL) package; or a stronger
O(nL)-realizability obstruction for a precisely defined superclass of full-span
soft window-sum/log-sum-exp evaluators containing the true LLR on an explicit
`R2_open` family. O2/E13 stays OPEN.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2FS-1/R-O2FS-2 (citation precision and class-boundary narrowing only; repairs applied on this audit branch); every packet item passes after the repairs, and O2/E13 stays OPEN.**
