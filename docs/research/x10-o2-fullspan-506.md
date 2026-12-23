# O2 full-span-L soft score boundary on `R2_open`: separable window-sum / LLR-surrogate class (#506, X8'/E13, exactly `epsilon = 1/20`)

Status: **research note, boundary/obstruction only.** Session 51, 2026-12-23,
branch `research/506-s50-o2fullspan-20261223`, based on
`origin/optimal-noisy`. Exactly `epsilon = 1/20` symmetric substitution
throughout; no other noise rate is considered. No Lean, no manuscript change,
no milestone completion. **No full-read certificate is constructed;
`(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2` and milestone 2
remain open.**

Audit repairs R-O2FS-1/R-O2FS-2 (2026-12-23, audit branch
`research/506-s50-o2fullspanaudit-20261223`): narrowed a dangling
`O2/E13 gap-map entry` citation (no such entry exists in
`m2-gap-map-506.md` at audit time) and narrowed Theorem 3.1(4) so the
case split is explicitly a boundary for the named cases, not a claimed
partition of all Def 2.2 scores; the exact-window obstruction is stated
only for the named exact-window member `F_L`. No mathematical claim was
strengthened; O2/E13 remains OPEN.

This note answers the post-o2-eval packet for O2/E13 by delivering **option
(2) in a precise boundary form** (and the option-(1) boundary lemma): it names
an explicit `R2_open` subclass/family, defines a precise full-span-L soft
window-sum / LLR-surrogate evaluator class, and proves an
O(nL)-realizability/information boundary for that class on the explicit
family. It does **not** exhibit an O(L)-amortized evaluator for the true full
LLR and does **not** prove a general lower bound for all O(nL) algorithms.

It builds only on repaired/audited forms of
[x10-o2-cert-506.md](x10-o2-cert-506.md) /
[x10-o2-cert-506-review.md](x10-o2-cert-506-review.md) (R-O2CT-1),
[x10-o2-eval-506.md](x10-o2-eval-506.md) /
[x10-o2-eval-506-review.md](x10-o2-eval-506-review.md) (R-O2EV-1),
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md),
[r2-full-506.md](r2-full-506.md) / [r2-full-audit-506.md](r2-full-audit-506.md),
and [r2-mass-506.md](r2-mass-506.md). (The packet frames this as O2/E13 in
the #506 X8'/R2_open context; `m2-gap-map-506.md` contains no O2/E13 entry
at audit time, so no gap-map entry is cited as evidence.)

Controlling scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Companion finite check:
[`verify_506_x10_o2_fullspan.py`](verify_506_x10_o2_fullspan.py) (standard
library only; exact integer/Fraction arithmetic; no floating point in
decisions; no randomness).

## 0. Verdict

| Deliverable | Status |
|---|---|
| Name an `R2_open` subclass/family | **YES.** `R2_open^{pair}(L)` = same-construction explicit pair/family (`L=400,h=1200` and `L=1000,h=3000`) in `C_506 cap R2_open` (r2-mass Thm 4.2 / r2-open Thm 2.1 / r2-full Thm 4.1, audited). |
| Define a precise full-span-L soft window-sum / LLR-surrogate evaluator class | **YES.** Definition 2.2 (separable window-sum / log-sum-exp scores) + Definition 2.3 (O(L)-amortized evaluator) + Definition 2.4 (profile-factorizing / full-span non-factorizing). |
| Prove O(nL)-realizability obstruction for that class on the explicit family | **YES, class-scoped boundary.** Theorem 3.2: every score in the defined class is either profile-factorizing at span `<=L-1` (candidate-index blind on `R2_open^{pair}`), or exact-window hard-hit (Upoly-obstructed), or full-span non-factorizing soft (information-sufficient in principle but no O(L)-amortized evaluator is established here; naive evaluation is `O(|g|L)` per read). No member is simultaneously proved O(nL)-realizable and C N*-separating on the explicit family. |
| Separation/coverage lemma at `C N*` for an O(L)-amortized full-span score | **NO.** Missing: an O(L)-amortized evaluator for a full-span non-factorizing soft score with a proved separation/coverage lemma at `C N*`. |
| O2 closed | **NO.** |

## 1. Setting and imports (audited)

`epsilon=1/20`, `K(a,a)=19/20`, `K(a,b)=1/60`. `C_506`, `q_S`,
`N*`, Definition V/P, `R2_open` are as in the audited notes.

Imported audited facts:

- **(R2-pair/family).** `S_L=v_L AC v_L GT v_L CA`, `T_L=v_L GT v_L AC v_L CA` lie in
  `C_506 cap R2_open` at `L=400,h=1200` and at `L=1000,h=3000` (r2-mass Thm 4.2,
  r2-open Thm 2.1/2.2, r2-full Thm 4.1; audited).
- **(Profile equality).** `N_k(S_L)=N_k(T_L)` as k-mer multisets for every
  `k <= L-1` (r2-mass Thm 4.2 / r2-open §2.1; audited).
- **(Read-law difference).** `q_{S_L} != q_{T_L}`; for `L=400`,
  `TV(q_S,q_T)=49/22500` and the endpoint-middle decomposition
  `q_S-q_T=(1/h)R tensor P_v` holds (r2-full Thm 2.1; audited). Hence the
  optimal full LLR is information-bearing on the pair.
- **(Hard-hit obstruction).** Exact-window kind has
  `KL(p||p') in (7.30,7.31) x 10^-12` at `L=400` and
  `KL=1.2587 x 10^-25` at `L=1000`, forcing `max(c_q,C_0) >= 6.7 x 10^6`
  against `(Upoly)` at `(L,B,h,u)=(1000,3000,3000,3)` (r2-full Thm 4.1/Cor 3.3;
  audited).
- **(Whole-interface sub-read obstruction).** No whole-interface sub-read branch
  is promise-certified on a home class containing `S_L` or `T_L` (r2-open
  Thm 3.2 repaired R1; audited). This constrains query/extent, not all
  full-span soft scores.

## 2. The class

### 2.1 Named family

**Definition 2.1 (named `R2_open` family).** `R2_open^{pair}(L)` is the audited
same-construction pair `{S_L,T_L} subset C_506(L) cap R2_open(L)` for
`L in {400,1000}` as above. Every statement below is scoped to this family.

### 2.2 Full-span-L separable window-sum / LLR-surrogate scores

**Definition 2.2 (separable window-sum / log-sum-exp score).** Fix a candidate
cyclic word `g` of length `h_g` and a read `Y in Sigma^L`, `Sigma={A,C,G,T}`.
A *separable window-sum score* is

```
W_{phi,Op}(g,Y) := Op_{x=0}^{h_g-1} ( b(g,x) + sum_{i=0}^{L-1} phi(g_{x+i}, Y_i, i) ),
```

where `phi : Sigma x Sigma x {0,...,L-1} -> R_bar` is a local position score,
`b(g,x)` is an optional boundary/weight term, and `Op` is either `sum` (linear
window-sum) or `lse` (log-sum-exp). The *true read log-likelihood* is the
special case

```
ell(g,Y) := -log h_g + lse_{x=0}^{h_g-1} ( sum_{i=0}^{L-1} log K(g_{x+i}, Y_i) ),
```

which is full-span (all `L` read positions), soft (all windows contribute
unless a term is `-infinity`), and separable by positions. An *LLR surrogate*
for a pair/candidate decision is any score obtained from one or more
`W_{phi,Op}(g,Y)` values by a fixed comparison/threshold rule (including
`ell(S,Y)-ell(T,Y)`).

### 2.3 O(L)-amortized evaluator

**Definition 2.3 (O(L)-amortized evaluator, word-RAM).** Assume the scope-lock
word-RAM model with `Theta(log(nL+2))`-bit words. An evaluator for a score
family is *O(L)-amortized* on candidate `g` if, after preprocessing `g` in
`O(|g|)` time and `O(|g|)` words, it computes the score for one length-`L` read
in `O(L)` time, so `n` reads take `O(nL + |g|)` time and `O(|g|+L)` working
words total. (The `|g|` candidate/output term is dominated by `nL` at
information-relevant budgets where `n >= N* >= c_B B^4/L` and `|g|<=B`, but is
not `<=C nL` for the degenerate case `n=1, |g|>>L`; this is stated explicitly,
as in x10-o2-eval Lemma 2.3.)

### 2.4 Profile-factorizing vs full-span non-factorizing

**Definition 2.4.** A score/evaluator is *profile-factorizing at span `k`*
(`k<=L`) if its value on `(g,Y)` is a function of `(M_k(g), Y)` only, where
`M_k(g)` is the k-mer profile/multiset of `g` (equivalently it can be computed
from a lookup structure built from `M_k(g)` without using the ordered cyclic
window sequence except through `M_k(g)`). It is *full-span non-factorizing* if
it depends on the ordered length-`L` window multiset/arrangement in a way not
determined by `M_{L-1}(g)`.

The k-mer overlap score `F_k(g,Y)=sum_{j=0}^{L-k} 1[Y[j:j+k] in supp(M_k(g))]`
of x10-o2-eval Def 2.2 is profile-factorizing at span `k` and is
O(L)-amortized (x10-o2-eval Lemma 2.3).

## 3. Boundary theorem

**Theorem 3.1 (class boundary on `R2_open^{pair}(L)`).** Let
`{S,T} = R2_open^{pair}(L)`, `L in {400,1000}`.

1. **(True LLR is full-span, soft, information-bearing, but naively non-O(L)).**
   The true log-likelihood `ell(g,Y)` is a separable full-span-L log-sum-exp
   score (Definition 2.2). On the pair, `q_S != q_T` and the optimal pairwise
   test has positive information (`TV(q_S,q_T)=49/22500` at `L=400`; audited).
   Naive evaluation of `ell(g,Y)` computes `h_g` window-products of length `L`,
   cost `O(h_g L)` per read (`O(n h_g L)` total), which is not `O(nL)` when
   `h_g` grows (r2-full §5 / x10-o2-cert Lemma 3.1).

2. **(Profile-factorizing span `<=L-1` => candidate-index blind).** For every
   `1 <= k <= L-1`, `M_k(S)=M_k(T)` (imported audited). Therefore every
   profile-factorizing-at-span-`k` score satisfies `Score(S,Y)=Score(T,Y)` for
   every read `Y` (and every read sample), so it gives zero candidate-separation
   information between `S` and `T` at every sample size. This includes every
   k-mer overlap / k-mer lookup scan evaluator of span `<=L-1`, regardless of
   its internal soft weights on read positions.

3. **(Exact-window hard-hit => Upoly-obstructed).** The span-`L` exact-hit
   member `F_L(g,Y)=1[Y in A_g]` is O(L)-amortized but is hard-hit; on the
   family it is Upoly-obstructed at `L=1000` (`max(c_q,C_0) >= 6.7 x 10^6`,
   `u=3`) and requires `>=1.1 x 10^11` reads at `L=400, u=3` against `880000`
   sufficient unrestrictedly (imported audited r2-full Thm 4.1).

4. **(Realizability boundary, named cases).** Consider the following named
   cases inside the Def 2.2 class: (a) profile-factorizing span-`<=L-1`
   scores; (b) the exact-window hard-hit member `F_L(g,Y)=1[Y in A_g]`
   (the exact-window kind of r2-full Def 4.1); (c) full-span non-factorizing
   soft surrogates, including the true LLR `ell`. No member of these named
   cases is simultaneously (i) proved O(L)-amortized in the sense of
   Definition 2.3 and (ii) proved to separate `R2_open^{pair}(L)` at budget
   `C N*` under the scope lock: case (a) fails candidate separation by (2);
   case (b) is O(L)-amortized but fails the information/Upoly threshold by
   (3); case (c) contains the information-sufficient true LLR but has no
   proved O(L)-amortized evaluator here (only the naive `O(h_g L)` evaluator
   is established).

*Proof.* (1) The formula is the definition of `q_g`; separability is by the
product-kernel coordinates. Information-bearing is r2-full Thm 2.1/2.2.
Naive cost is `h_g` windows times `L` coordinates. (2) By imported r2-mass
Theorem 4.2, `M_k(S)=M_k(T)` for `k<=L-1`; profile-factorization means the
score is a function of `M_k(g)` and `Y`, hence equal on `S,T` for the same
`Y`. (3) is imported r2-full Theorem 4.1 / Corollary 3.3 for the exact-window
kind `F_L`. (4) combines (2),(3),(1) for the named cases (a)-(c). This is a
class boundary for these named cases, not a partition of all Def 2.2 scores
and not a claim that no other O(nL) algorithm exists. `[]`

**Remark 3.2 (what would close this boundary).** A decisive positive step is an
explicit full-span non-factorizing soft score `S(g,Y)` together with a proved
O(L)-amortized evaluator (after `O(|g|)` preprocessing) and a proved
`(P-complete)`/`(P-sound)` separation/coverage lemma on a named `R2_open`
subclass at `C N*`. A decisive negative step is an O(nL)-realizability
obstruction for a precisely defined superclass of full-span soft window-sum
evaluators that contains the true LLR / all candidate smooth surrogates on an
explicit `R2_open` family. Neither is proved here.

## 4. Finite verifier

`python3 docs/research/verify_506_x10_o2_fullspan.py` checks: the explicit
`R2_open^{pair}(400)` profile equality for all `k<=L-1` and difference at `L`;
candidate-index blindness of profile-factorizing overlap scores for sampled
reads; the small `L=6` same-construction instance exhaustively for the same
property; the true-LLR formula identity on the small instance (full-span soft
score is information-bearing while profile-factorizing span-`<=L-1` scores are
blind); naive `O(hL)` cost accounting identity; and the imported hard-hit
numeric brackets.

## 5. Ledger

- **Question.** Option (1) or (2) for O2 (E13/X8', exactly `epsilon=1/20`) after x10-o2-eval: give a full-span-L soft score with proved O(L)-amortized evaluator and separation/coverage lemma at `C N*`, or give an O(nL)-realizability obstruction for a precise full-span-L soft window-sum/LLR-surrogate evaluator class on an explicit `R2_open` family.

- **Result (option 2, class boundary).** Named family `R2_open^{pair}(L)`, `L in {400,1000}`. Defined precise class: separable full-span-L window-sum / log-sum-exp / LLR-surrogate scores (Def 2.2), O(L)-amortized evaluator (Def 2.3), profile-factorizing vs full-span non-factorizing (Def 2.4). Theorem 3.1: profile-factorizing span-`<=L-1` members are candidate-index blind on the family (`M_k(S)=M_k(T)`, imported audited); exact-window hard-hit member is Upoly-obstructed (imported audited r2-full Thm 4.1); true full LLR is full-span soft and information-bearing but only naively `O(h_g L)` per read. Therefore no member of this class is simultaneously proved O(L)-amortized and C N*-separating on the explicit family. The missing object is an O(L)-amortized evaluator for a full-span non-factorizing soft score with a proved separation/coverage lemma at `C N*` (or an obstruction for that superclass).

- **Epistemic class.** Boundary/obstruction note. Profile equalities and hard-hit numbers are imported audited facts / exact finite checks. The LLR cost statement is the naive evaluation count. No O2 closure, no P-sound/P-complete/certificate/O(nL) package, no general O(nL) lower bound.

- **Assumptions.** Scope lock (joint-input-linear-goal-506.md); exactly `epsilon=1/20`; imported repaired/audited r2-open/r2-full/r2-mass/x10-o2-cert/x10-o2-eval statements as cited; word-RAM model as in Def 2.3.

- **Evidence.** `docs/research/x10-o2-fullspan-506.md`; `docs/research/verify_506_x10_o2_fullspan.py`; imported audited notes cited above.

- **Failed approaches / ruled out (this class).** All profile-factorizing span-`<=L-1` O(L)-scan scores (candidate-index blind on explicit pair). Exact-window hard-hit span-`L` score (Upoly-obstructed). Naive full LLR evaluation (not O(nL)).

- **Recommended next packet.** Either (1) construct an explicit full-span non-factorizing soft score with a proved O(L)-amortized evaluator (not O(L log L), not O(hL)) on a named `R2_open` subclass and prove a separation/coverage lemma at `C N*`, or (2) prove an O(nL)-realizability obstruction for a precisely defined superclass of full-span soft window-sum/log-sum-exp evaluators containing the true LLR on an explicit `R2_open` family. Do not upgrade O2 without the full P-complete + P-sound + certificate + O(nL) package.

- **Branch/commit.** `research/506-s50-o2fullspan-20261223` (based on `origin/optimal-noisy`).
