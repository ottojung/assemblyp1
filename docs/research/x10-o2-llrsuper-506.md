# O2: a superclass of full-span soft evaluators containing the true LLR, and the sharp boundary of the collapse obstruction (#506, X8'/E13, exactly `epsilon = 1/20`)

Status: **research note, boundary/obstruction only.** Session 50, 2026-12-23,
branch `research/506-s50-o2llrsuper-20261223`, based on
`origin/optimal-noisy` at `b7e156a5`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **No full-read certificate is
constructed; `(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2` and
milestone 2 remain open.** This note contains **no NOTE line and no gap-map
entry**: the O2/E13 leaf is not upgraded (see §10; `m2-gap-map-506.md` has no
O2/E13 entry at this time and none is added).

This note answers the packet "define a precise superclass of full-span soft
evaluators strictly containing the ruled-out window-sum/LLR-surrogate class
and the true full LLR, and prove an O(nL)-realizability or
information-threshold obstruction for it on an explicit `R2_open` family at
budget `C N*`; if the obstruction cannot reach the true LLR, prove the
sharpest honest boundary lemma". It delivers the superclass, the inclusion
arguments, a **collapse (aggregation) obstruction** with its exact boundary,
the **escape lemma** showing at what cost the true LLR escapes, and the
**information-threshold lemma** at `C N*` with exact numbers. It does not
obstruct the true LLR, and the true-LLR O(L) evaluator remains open.

It builds only on repaired/audited forms of
[x10-o2-fullspan-506.md](x10-o2-fullspan-506.md) /
[x10-o2-fullspan-506-review.md](x10-o2-fullspan-506-review.md)
(R-O2FS-1/R-O2FS-2), [x10-o2-eval-506.md](x10-o2-eval-506.md) /
[x10-o2-eval-506-review.md](x10-o2-eval-506-review.md) (R-O2EV-1),
[x10-o2-cert-506.md](x10-o2-cert-506.md) /
[x10-o2-cert-506-review.md](x10-o2-cert-506-review.md) (R-O2CT-1),
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md),
[r2-full-506.md](r2-full-506.md) / [r2-full-audit-506.md](r2-full-audit-506.md),
[r2-mass-506.md](r2-mass-506.md) and
[r2-mass-audit-506.md](r2-mass-audit-506.md) (audited, repairs applied). The
files `r2-open-506.md`, `r2-full-506.md`, `r2-mass-506.md` and their audits are
present in this worktree tree and are cited by filename; where an audit note
of a historical branch is not present, the repair is cited through the merged
note that carries it.

Controlling scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[`verify_506_x10_o2_llrsuper.py`](verify_506_x10_o2_llrsuper.py) (standard
library only; exact integer/`Fraction` arithmetic; every logarithm is a
rigorous rational `atanh` bracket with directed rounding; no floating point in
any assertion; no randomness -- the `L = 1000` seed word is the fixed-seed
deterministic construction of r2-full, `random.Random(506)`; 57958 checks, about
three minutes, 28 MB peak).

## 0. Verdict

| Deliverable | Status |
|---|---|
| Precise superclass strictly containing the ruled-out window-sum class and the true full LLR | **YES.** Definition 2.3 (`WSpan(E)`: soft window-local evaluators whose per-window local factor may read the whole `[0,L)` window, with an arbitrary fixed aggregator; `WSpan_full(E)` is the span-`L` sub-class). Inclusions: Theorem 2.6 (contains the x10-o2-fullspan Def 2.2 window-sum/lse class, and the multiplicity-aware overlap score of x10-o2-eval Def 2.2), Theorem 2.7 (contains the true LLR `ell`). |
| Obstruction for the superclass on an explicit `R2_open` family | **PARTIAL, exact for the aggregation-invariant sub-family.** Theorem 3.2: every member whose per-window factor `s_x` depends on `x` only through `g[x..x+r)` (`r <= L-1`) and whose aggregator is symmetric is candidate-index blind on `R2_open^{pair}(L)` at `L = 400` and `L = 1000`. Not an obstruction for all of `WSpan(E)`. |
| Does it reach the true LLR? | **NO.** Theorem 4.1 (escape lemma): symmetric-aggregation blindness is sharp at span `L-1` (it holds for span `<= L-1` and fails at span `L`, where `lse` escapes because `M_L(S) != M_L(T)`), and position weighting already escapes at span `L-2` and `L-1`. The true LLR has span `L` and is such a member. |
| Information-threshold obstruction at budget `C N*` | **YES, as a threshold lemma (Lemma 5.1).** `n D_B(q_S,q_g) >= Lambda_u` for every promise-certified branch; hence any per-read statistic with `KL <= 2 Lambda_u / N_ub` forces `max(c_q,C_0) >= 1` at `(L,B)`. For the pair the full-read LLR clears this threshold by an exact factor `>= 1.1 x 10^11` at `L = 400` and `>= 1.7 x 10^12` at `L = 1000` (Pinsker lower bound). The lemma reproduces the imported exact-window obstruction `6.7 x 10^6` at `L = 1000`. |
| O2 closed | **NO.** No `(P-complete)`, no `(P-sound)`, no certificate, no O(nL) package. |

Epistemic reading: this is a boundary for a named sub-family of a superclass
that contains the true LLR; it is not a realizability obstruction for the
superclass, and it is not a lower bound for general `O(nL)` algorithms.

## 1. Setting and imports (audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`. `C_506`,
`q_S(y) = (1/h) sum_x prod_i K(S_{x+i}, y_i)`, `N*`, Definition V/P and
`R2_open` are as in r2-open §1 / r2-full §1 / composition3-promise §1, §3.2
(audited).

Imported audited facts:

- **(R2-pair/family).** `S_L = v_L AC v_L GT v_L CA`,
  `T_L = v_L GT v_L AC v_L CA` lie in `C_506 cap R2_open` at `L = 400,
  h = 1200` (r2-mass Thm 4.2 + r2-open Thm 2.1), and the same construction at
  `L = 1000, h = 3000` is the second instance of r2-full Thm 4.1. Here
  `v_L = V_BLOCK` (a fixed `398`-mer) at `L = 400` and `v_L` is the fixed-seed
  word `random.Random(506).choices("ACGT", k = 998)` at `L = 1000`.
- **(Profile equality).** `N_k(S_L) = N_k(T_L)` as `k`-mer multisets for
  every `k <= L-1` (r2-mass Thm 4.2 and the marginal tower, Lemma 2.3 there).
- **(Read-law structure).** `q_S - q_T = (1/h) R (x) P_v`, all six differing
  windows are `(letter) v (letter)`, `rank R = 2`, `max |R| = 196/225`,
  `||R||_1 = 392/75`, `TV(q_S,q_T) = ||R||_1/(2h) = 49/22500` at `h = 1200`
  (r2-full Thm 2.1, r2-open Lemma 4.1; audited).
- **(Upoly).** `N*(B,L,2^-u) <= 4 B^4 (B+u)` for `B >= L >= 2`, `u >= 3`
  (psound-wide §4.1, audited PASS with `R-W4`).
- **(X5(2)).** `N*(B,L,delta) >= c_B B^4 t/L`, `c_B = 1/52500`, `B > L`
  (composition3-promise §4, audited).
- **(Necessary condition for branches).** For a promise-certified branch and
  a truth pair, `n D_B(q_S,q_g) >= Lambda_u` with
  `Lambda_u = -ln(2 sqrt(eps(1-eps)))`, `eps = 2^-u` (r2-full Thm 3.1,
  corrected form, audited with repair).

## 2. The superclass `WSpan(E)` and the inclusions

### 2.1 Definitions

**Definition 2.1 (window-local soft evaluator).** Let `g` be a candidate
cyclic word of length `h_g`, `Y in {A,C,G,T}^L` a read and `x in Z_{h_g}` a
window start. A *window-local soft score* is

```
s_x(g,Y) = F_local( g[x..x+L), Y ),      S(g,Y) = Agg( s_0, ..., s_{h_g-1} ),
```

where `F_local` is any fixed function of the **whole** length-`L` window and
the read (all `L` positions may be used), and `Agg` is a fixed aggregator of
the cyclic sequence of window scores. The *span* of `S` on `(g,Y)` is the
smallest `r` such that every `s_x` is a function of `g[x..x+r)` and `Y`
(positions `x..x+r-1` only); `S` is *full-span-L* if `r = L` is needed. `S` is
*soft* if `s_x` is a finite-valued function of all of `g[x..x+L)` (no
exact-match indicator is required anywhere).

**Definition 2.2 (aggregation classes).**
(i) `Agg` is *symmetric* if it is invariant under permutation of its arguments
(`sum`, `max`, `min`, any fixed function of the value multiset).
(ii) `Agg` is *affine* if `Agg(s) = c + sum_x a_x s_x` with fixed weights
`a_x`.
(iii) `Agg` is *window-local* if `S` is a sum over windows of a local factor,
`Agg(s) = sum_x f(s_x, x)` with `f` fixed.

The true read log-likelihood

```
ell(g,Y) = -log h_g + lse_{x=0}^{h_g-1} ( sum_{i=0}^{L-1} log K(g_{x+i}, Y_i) )
```

is `s_x = sum_i log K(g_{x+i}, Y_i)` with `Agg = lse` (plus `-log h_g`).

**Definition 2.3 (the superclass `WSpan(E)`).** `WSpan(E)` is the class of
Definition 2.1 window-local soft scores over the explicit family
`R2_open^{pair}(E)` (Definition 2.4) whose per-window factor `F_local` may
read the whole length-`L` window (span at most `L`; the class is not
restricted by span). `WSpan_full(E) subset WSpan(E)` is the sub-class of
span exactly `L`. It is a class of per-read scores; an *LLR surrogate* is any
score obtained from finitely many `WSpan(E)` values by a fixed comparison
rule (as in x10-o2-fullspan Def 2.2).

### 2.2 Named family

**Definition 2.4 (named `R2_open` family).** `R2_open^{pair}(E)` is the
audited pair `{S_{L_0}, T_{L_0}} in C_506(L_0) cap R2_open(L_0)` of
Theorem 2.5 at `L_0 = 400` (`h = 1200`), and the same construction at
`L_0 = 1000` (`h = 3000`) as used by r2-full Thm 4.1. Every statement below is
scoped to these two explicit instances unless stated otherwise.

**Theorem 2.5 (pair structure; recomputed here).** At both
`L_0 in {400, 1000}` with `h = 3L_0`: the two length-`L_0` window multisets agree
on `h - 3` windows and differ by three windows of multiplicity `+1` (endpoint
pairs `CG, TC, AA`) and three of multiplicity `-1` (endpoint pairs
`TA, CC, AG`); all six have `v` as middle `L_0 - 2` letters; `R` has the six
nonzero entries
`R(A,A) = -R(A,G) = -R(T,A) = R(T,C) = 196/225` and
`R(C,C) = -R(C,G) = -196/225`, `rank R = 2`, `||R||_1 = 392/75`; every row and
every column of `R` sums to `0`; `TV = 49/22500` at `L = 400` and
`49/56250` at `L = 1000`.

*Proof.* r2-full Thm 2.1 for `L = 400`; the `L = 1000` instance is the same
construction and is recomputed exactly by the verifier (Block A). `R` is the
same `4 x 4` matrix at both lengths because the six connector pairs are the
same. Row sums: `sum_y R(x,y) = sum_j eps_j K(a_j,x) sum_y K(b_j,y)
= sum_j eps_j K(a_j,x) = 0` since the first-letter multiset of the `+` windows
equals that of the `-` windows (`{C,T,A}`); column sums likewise. `[]`

### 2.3 Inclusions

**Theorem 2.6 (`WSpan` contains the ruled-out window-sum/LLR-surrogate
class).** Every score of x10-o2-fullspan Def 2.2 (`W_{phi,Op}(g,Y)
= Op_x ( b(g,x) + sum_i phi(g_{x+i}, Y_i, i) )`, `Op in {sum, lse}`) is a
`WSpan` member with `s_x = b(g,x) + sum_i phi(g_{x+i}, Y_i, i)` and the same
aggregator. The multiplicity-aware `k`-mer overlap score
`sum_j N_k(g)(Y[j..j+k])` of x10-o2-eval Def 2.2 is also a `WSpan` member:
`F_local(window, Y) = sum_j 1[Y[j..j+k] = window[x..x+k)]` (which reads only
`g[x..x+k)`), `Agg = sum`, span `k`. More generally every score that is a
function of `(M_k(g), Y)` with `k <= L` -- in particular the support version
`F_k` of x10-o2-eval Def 2.2 and every profile-factorizing score of
x10-o2-fullspan Def 2.4 -- is a `WSpan` member: take the identity local
factor `s_x = (Y, g[x..x+L))` and a symmetric aggregator that reads
`M_k` off the window multiset and then applies the score.
Hence `WSpan(E)` strictly contains the profile-factorizing class ruled out
by x10-o2-fullspan Thm 3.1(2) on `R2_open^{pair}`: strictness is Theorem 2.7
below (the true LLR is in `WSpan` and is information-bearing on the pair,
while every profile-factorizing span-`<= L-1` member is blind there).

*Proof.* The definitions match term by term (`phi` is a local position score,
`b` a boundary term, `Op` an aggregator). For the multiplicity-aware overlap,
`sum_x F_local(g[x..x+L), Y) = sum_x sum_j 1[Y[j..j+k] = g[x..x+k)]
= sum_j N_k(g)(Y[j..j+k])` because `sum_x [g[x..x+k) = w] = N_k(g)(w)` (the
marginal tower, r2-mass Lemma 2.3, audited). For a function of
`(M_k(g), Y)` with `k <= L`: the multiset of identity factors is
`{(Y, w) : w in M_L(g)}`, from which `(M_k(g), Y)` is a fixed function (the
marginal tower), and the aggregator is symmetric, so it is a `WSpan` member.
Strictness: x10-o2-fullspan Thm 3.1(2) and Theorem 4.1(2). `[]`

**Theorem 2.7 (`WSpan` contains the true full LLR).** `ell(g,Y)` is a
`WSpan` member (full-span-L, soft, `Agg = lse`, `F_local` separable as
`sum_i log K`), and for the pair `ell(S,Y) - ell(T,Y) = log(q_S(Y)/q_T(Y))`
is the optimal pairwise statistic, information-bearing on
`R2_open^{pair}(E)` (`TV = 49/22500 > 0` at `L = 400`, `q_S != q_T` at
`L = 1000`).

*Proof.* Definition 2.2 of x10-o2-fullspan; r2-full Thm 2.1/2.2 for the
information claim (audited). `[]`

**Inclusion picture (explicit, proved).** `{x10-o2-fullspan Def 2.2
window-sum/lse class} subset WSpan(E)` (Theorem 2.6) and
`{true LLR} subset WSpan(E)` (Theorem 2.7). The class ruled out earlier
(profile-factorizing at span `<= L-1`, x10-o2-fullspan Def 2.4) is also
contained in `WSpan(E)` (Theorem 2.6), but its blindness is a different
sufficient condition from the collapse.
Strictness relative to it is proved: `WSpan(E)` contains `ell`, every
function of `(M_{L-1}(g), Y)` is blind on the pair (imported `M_{L-1}`
equality), and `ell` separates the pair (Theorem 4.1(2)); so
`WSpan(E)` is not contained in the profile-factorizing span-`<= L-1` class.
At the aggregator axis `WSpan` widens x10-o2-fullspan Def 2.2 syntactically
(`Agg` is arbitrary, not only `sum`/`lse`); no non-expressibility claim for a
specific widened member is proved here (judgement: the widening is by
definition).

## 3. The collapse obstruction

### 3.1 Main theorem

**Theorem 3.1 (aggregation collapse; proved here).** Let `S(g,Y)` be a
window-local score of Definition 2.1 on a candidate `g`, and suppose its
per-window factor `s_x` depends on `x` only through `g[x..x+r)` with
`r <= L-1` (span `r`). Then for every read `Y`,

1. `s_x` is a function of the `r`-mer `g[x..x+r)` and `Y`;
2. if `Agg` is symmetric, and `M_r(S) = M_r(T)` as multisets, then
   `S(S,Y) = S(T,Y)` for every `Y`; in particular every symmetric-aggregation
   member of span `<= L-1` is candidate-index blind on `R2_open^{pair}(E)`;
3. if `Agg` is affine with weights `a_x` that are themselves a function of the
   `r`-mer `g[x..x+r)` only (in particular uniform `a_x = 1`), the same
   blindness holds, with the same hypothesis. Weights that depend on the
   remaining `L-1-r` letters of the window (or fixed non-uniform weights) are
   **not** covered: with `S = AAAACCCC`, `T = AACCAACC`, `s_x = 1[g_x = A]` and
   `a_x = 1[g[x..x+3) = AAA]` (or the fixed weight `a_4 = 1`, all other
   `a_x = 0`), the weighted sums are `2` for `S` and `0` for `T` (resp. `0`
   for `S` and `1` for `T`) although `M_1(S) = M_1(T)`.

*Proof.* (1) The window `g[x..x+L)` contains `g[x..x+r)`; if `s_x` does not
depend on the remaining letters, it is a function of the `r`-mer.
(2) As `x` ranges over `Z_{h_g}`, the multiset of `r`-mers `g[x..x+r)` is
exactly `M_r(g)`; by (1) the multiset of values `{s_x}` is the image of
`M_r(g)` under a fixed map, and a symmetric aggregator depends only on
that value multiset. (3) `sum_x a(g[x..x+r)) s_x` is
`sum_{w in M_r(g)} a(w) s(w,Y)`, a function of `M_r(g)` and `Y`. The
counterexample is checked exactly in the audit verifier (Block 4). `[]`

**Theorem 3.2 (the obstruction on `R2_open^{pair}(E)`; proved here from
imported profile equality).** At `L in {400, 1000}` the pair has
`M_k(S_L) = M_k(T_L)` for every `k <= L-1` (imported audited). Therefore
every `WSpan` member with span `<= L-1` and symmetric aggregation, or affine
aggregation with entry-dependent (in particular uniform) weights, is
candidate-index blind on the pair: `S(S_L,Y) = S(T_L,Y)` for every read `Y`
and every sample size `n`, giving zero candidate-separation information at
any budget. This covers, in particular, the multiplicity-aware overlap score
for every `k <= L-1` (span `k`) and every separable window-sum with `phi`
supported on `<= L-1` read positions and uniform weights.

## 4. Where the obstruction stops: the escape lemma

**Theorem 4.1 (escape lemma; proved here).**

1. **(Position weighting escapes at span `L-2` and `L-1`.)** For `r = L-2`
   (inside the span range covered by Theorem 3.1) and `x_0 = L-1` (at both
   `L = 400` and `L = 1000`) the `x_0`-window of `S_L` is a differing window
   (first letter `C`, at `L = 400`: `C v G`) while the `x_0`-window of `T_L`
   is its differing partner (first letter `T`: `T v A`); for the read
   `Y = S_L[x_0..x_0+L)` the factors `s_{x_0}` of `S_L` and `T_L` differ
   (checked exactly at both lengths; the same holds at `r = L-1`). The affine
   aggregator `sum_x w_x s_x` with `w_{x_0} = 1`, `w_x = 0` otherwise is a
   `WSpan` member of span `r` that separates the pair, while the uniform
   aggregator of the same `s_x` is still blind. Position weighting is
   therefore exactly what Theorem 3.1(3) cannot absorb.
2. **(The `lse` aggregator escapes.)** For the `lse` member with
   `phi = log K` (the true LLR) the pair is separated: at `L = 400` with the
   witness read `Y = A v A` the exact difference is
   `q_S(Y) - q_T(Y) = (196/225)(19/20)^{398}/1200 != 0`, which is Theorem 2.5
   plus the pointwise identity
   `q_S(Y) - q_T(Y) = (1/h) R(Y_0,Y_{L-1}) P_v(Y_{1..L-2})`
   (zero at, e.g., `Y = G v G` because `R(G,G) = 0`; this null witness shows
   the test is not vacuous).
3. **(Span `L` is the symmetric threshold.)** For every `r <= L-1` the
   hypothesis `M_r(S) = M_r(T)` of Theorem 3.1(2) holds, so every symmetric
   member of span `<= L-1` is blind; in particular the `lse` member truncated
   to span `L-1` is blind (its product sum is equal; checked in the audit
   verifier). At span `L` the hypothesis `M_L(S) = M_L(T)` fails (the
   `L`-spectra differ, imported audited), and the true `lse` member of item 2
   (span `L`) escapes. The symmetric-aggregation bound is therefore sharp at
   `L-1`, and position weighting (item 1) is already enough to escape at
   `L-2` and `L-1`.

**Boundary lemma (what the proof needs, and why the true LLR escapes).**
The collapse proof needs exactly: (i) span `r <= L-1`, so that the
`r`-mer multiset of `g` is `M_r(g)` and is equal for the two candidates; and
(ii) an aggregator that is invariant under the arrangement (symmetric) or
whose weights are functions of the local `r`-mer (in particular uniform).
The true LLR has span exactly `L`: `s_x` contains
`log K(g_{x+L-1}, Y_{L-1})`, which changes when `g[x+L-1]` changes
(`K(a,Y_{L-1})` differs between `a = Y_{L-1}` and `a != Y_{L-1}`, and all
kernel entries are positive), so it is not a function of any
proper window (fails (i); its `L`-window scores are exactly what distinguishes
`S` from `T`). Its aggregator `lse` is symmetric but not affine, so a
span-`<= L-1` truncation would still be caught by clause (2). It escapes at
span cost `L` and at evaluator cost: naive evaluation of `ell` is `O(h_g L)`
per read (imported cost accounting, r2-full §5 / x10-o2-cert Lemma 3.1), and
no `O(L)`-amortized evaluator for it is established here.

## 5. Information threshold at budget `C N*`

**Lemma 5.1 (information threshold; proved here from imported audited
facts).** Let `q = (H_q, N_q, out_q)` be a promise-certified branch with
constants `c_q`, `C_0`, let `S in C_506`, `|S| <= B`, and let `g in H_q` be a
candidate that is not a rotation of `S`, `B >= max(|g|, |S|)`. Let `Psi` be
any per-read statistic with laws `p` under `S` and `p'` under `g`, and
per-read `KL(p||p')`. Then for every `u >= 3`:

```
max(c_q, C_0) >= 2 Lambda_u / ( KL(p||p') * N_ub(B,u) ),
N_ub(B,u) = 4 B^4 (B+u) >= N*(B,L,2^-u),
```

so a statistic with `KL(p||p') <= 2 Lambda_u / N_ub(B,u)` forces only the
trivial `max(c_q, C_0) >= 1`: no branch constant above one is forced, i.e. the
statistic is not obstructed by this argument. Conversely, the smaller
`KL` is, the larger the forced constant is.

*Proof.* By r2-full Thm 3.1 (imported audited), any test of the statistic's
law that is complete on `g` and sound against `S` needs
`n D_B(p,p') >= Lambda_u`, hence `n KL(p,p')/2 >= n D_B >= Lambda_u`. With
`n = max(N_q, C_0 N*) <= max(c_q,C_0) N_ub` this gives
`max(c_q,C_0) >= 2 Lambda_u / (KL N_ub)`. If `KL <= 2 Lambda_u / N_ub` the
right side is `>= 1`, which is the trivial bound (`C_0 >= 1` in
Definition P). `[]`

**Numbers at the pair (exact, verifier Block E).** `Lambda_3 = ln(16/7)/2`
is bracketed by `4133/10^4 < Lambda_3 < 4134/10^4`.

- **True LLR escapes the threshold.** At `L = 400` (`B = h = 1200`):
  `N_ub = 4 * 1200^4 * 1203 = 9978163200000000`, the threshold is
  `2 Lambda_3 / N_ub ~ 8.28 x 10^-17`, and the Pinsker lower bound on the
  full-read per-read `KL` is `2 TV^2 = 9.485 x 10^-6`, a ratio `>= 1.1 x 10^11`.
  At `L = 1000` (`B = h = 3000`): `N_ub = 972972000000000000`, threshold
  `~ 8.50 x 10^-19`, Pinsker bound `2 * (49/56250)^2 = 1.518 x 10^-6`, ratio
  `>= 1.7 x 10^12`. (The `L = 400` escape factor `1.1 x 10^11` is numerically
  the same scale as the exact-window read requirement below, by the same
  `(19/20)^L` mechanism; this is an observation, not an identity.)
- **The exact-window kind is caught.** With the imported bracket
  `KL_win(L = 1000) in (1.2586, 1.2588) x 10^-25`, the lemma gives
  `max(c_q,C_0) >= 2 Lambda_3 / (KL_win N_ub) >= 6.7 x 10^6` at
  `(L,B,h,u) = (1000,3000,3000,3)`, exactly the imported r2-full Thm 4.1
  obstruction (reproduced, not improved). At `L = 400` the same formula gives
  a constant below `1/1000`: no refutation there (as in r2-full Remark 4.3).
- **The yardstick bracket.** `X5(2)` gives `N* >= 1200^4 * 3/(52500 * 400)
  = 2.96... x 10^5` at `B = h = 1200`, and `880000` reads suffice for the
  optimal two-point test at the pair (Bhattacharyya bound
  `880000 * TV^2/2 > 3 ln 2`); at `L = 1000` the sufficient bound is
  `5.5 x 10^6` reads and `880000` is not certified sufficient by this bound
  (`880000 * TV_{1000}^2/2 < 3 ln 2`). It is in fact insufficient: `X5(2)`
  at `B = h = 3000 > L = 1000` gives
  `N* >= 3000^4 * 3/(52500 * 1000) = 4.6... x 10^6 > 880000`. The pair is at
  a constant factor of the yardstick.

## 6. What this does and does not establish

**Proved here.** Theorem 2.5 (pair structure at both lengths, row/column sums
zero), Theorem 2.6/2.7 (inclusions), Theorem 3.1 (aggregation collapse,
three clauses), Theorem 3.2 (obstruction on the named family), Theorem 4.1
(escape lemma and the sharp boundary), Lemma 5.1 (information threshold) with
its arithmetic consequences.

**Imported audited.** Pair membership and profile equality (r2-mass Thm 4.2,
r2-open Thm 2.1); the read-law structure, `TV`, and the exact-window `KL`
brackets (r2-full Thm 2.1/4.1 and Cor 3.3); the necessary condition for
branches (r2-full Thm 3.1, corrected form); `(Upoly)` (psound-wide, audited
with `R-W4`); `X5(2)` (composition3-promise, audited); Definitions V/P.

**Computed exact (finite).** The verifier's 57958 checks: the `L = 1000`
pair structure; the witness/null-witness pointwise differences; the
endpoint-marginal identity `p_S - p_T = R/h`; the exhaustive `L = 6, h = 18`
instance (all 4096 reads, every local range `r <= L-2`, all `k`); the
aggregation-collapse checks at both lengths; the position-weighted escape;
the `Lambda_3`, `ln 2` and threshold brackets; the semantic mutations.

**Open.** An `O(L)`-amortized evaluator for the true LLR (or any full-span
non-collapsing soft score) on a named `R2_open` subclass with a
separation/coverage lemma at `C N*`; a `(P-complete)`/`(P-sound)` branch on
`R2_open`; `(SUP')`; `X8'`; `O2`; milestone 2.

**Not claimed.** No O2 closure, no P-complete + P-sound + certificate +
O(nL) package, no general lower bound for all `O(nL)` algorithms, no
obstruction for the true LLR or for all of `WSpan(E)`, no upgrade of any
gap-map leaf.

## 7. Why the true-LLR O(L) route stays open

`q_g(y) = (1/h_g) sum_x prod_i K(g_{x+i}, y_i)` is a contraction of a cyclic
chain of `h_g` states against `y`. Every window has probability at most
`(19/20)^L > 0`, so no pruning threshold separates windows: all `h_g`
windows contribute to every read (r2-full §5, x10-o2-cert Lemma 3.1). The
only exact structure the pair exposes is the low-rank endpoint form of
Theorem 2.5 (`q_S - q_T = R (x) P_v / h`), which is available for two named
candidates, not for an arbitrary candidate `g`; an `O(L)` evaluator for a
general `g` would have to compute the cyclic convolution of the candidate's
window weights with the read's per-position kernel factors, which is exactly
the open support/testing step of r2-open-wspec §5.5. Nothing here improves
it.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o2_llrsuper.py` runs 57958 exact checks
(standard library only; no shared code with the r2-* or x10-o2-* verifiers):

- **Block A.** Pair structure at `L = 400` and `L = 1000`: `h = 3L`, `h - 3`
  common windows, 3/3 differing windows with the endpoint pairs and middle
  `v`, full `k`-profile sweep at `L = 400` and a pinned `k` set at
  `L = 1000` (`1,2,3,5,10,50,100,200,499,500,999`), difference at `k = L`;
  the six `R` entries `+-196/225`, `||R||_1 = 392/75`, `rank R = 2`, zero
  row/column sums, `TV = 49/22500` and `49/56250`.
- **Block B.** `q_S - q_T = (1/h) R (x) P_v` at the witness read and the
  exact zero at the null witness, at both lengths; the endpoint marginal
  identity `p_S - p_T = R/h` with endpoint `TV` equal to full-read `TV`;
  identical single-position marginals; the exhaustive small instance
  (`L = 6`, `h = 18`, all 4096 reads) with the pointwise decomposition
  `q_S - q_T = R(y_0,y_{L-1}) P_v(y_{1..L-2})/h` and `TV = 98/675`.
- **Block C.** Aggregation collapse of affine and window-local symmetric
  members at both lengths and on the exhaustive small instance; closure of
  blindness under a fixed rule over finitely many collapsed values.
- **Block D.** Escape controls: position weighting separates at the
  connector while the uniform version collapses; the true LLR separates at
  `L = 400`; the endpoint member is `O(1)` per read after `O(h)` preprocessing
  and separates; the two-point sufficiency and yardstick arithmetic.
- **Block E.** `Lambda_3` bracket; the information threshold at both
  lengths with the Pinsker escape factors `>= 1.1 x 10^11` and
  `>= 1.7 x 10^12`; the reproduced exact-window obstruction `>= 6.7 x 10^6`
  at `L = 1000` and the non-refutation at `L = 400`; the naive `h`-fold cost
  identity.
- **Block F.** Semantic mutations: a mutated word breaks the profile
  equality the collapse uses; a mutated connector changes `R` and its column
  sums while row sums stay zero; the weighted escape and the uniform collapse
  are controlled; pinned constants (`TV`, `Lambda_3`) are not interchangeable;
  the null witness is exactly zero, so the separation checks are not vacuous.

## 9. What is proved, imported, finite, open

**Proved here.** Theorems 2.5, 2.6, 2.7, 3.1, 3.2, 4.1; Lemma 5.1.

**Imported audited.** The pair and profile equality; the read-law structure
and `TV`; the exact-window `KL`; the branch necessary condition; `(Upoly)`;
`X5(2)`; Definitions V/P. Agreement among notes does not promote a claim.

**Finite exact computations.** The verifier (Section 8), for the listed
instances only.

**Open.** The `O(L)`-amortized full-span soft evaluator with separation at
`C N*`; the full O2 package; the gap-map O2/E13 leaf.

## 10. Gap map

No NOTE line and no gap-map entry is added or upgraded: the O2/E13 leaf
stays OPEN, and every statement here is class-scoped. If a later audited form
of Lemma 5.1 is wanted as a gap-map node, it should be entered as an
obstruction under `X8'` with label OPEN, not as a proof.

## Ledger

- **Question.** Define a precise superclass of full-span soft evaluators
  strictly containing the ruled-out window-sum/LLR-surrogate class and the
  true full LLR, and prove an `O(nL)`-realizability or information-threshold
  obstruction for it on an explicit `R2_open` family at budget `C N*`; if the
  obstruction cannot reach the true LLR, prove the sharpest honest boundary
  lemma.

- **Result.** Superclass `WSpan(E)` (Def 2.3) with explicit inclusions
  (Thm 2.6 from x10-o2-fullspan Def 2.2 / x10-o2-eval Def 2.2; Thm 2.7 for
  the true LLR). Aggregation-collapse obstruction (Thm 3.1) giving
  candidate-index blindness of every span-`<= L-1` symmetric-or-entry-
  dependent-affine member on `R2_open^{pair}(E)` (Thm 3.2). Escape lemma
  (Thm 4.1): position weighting escapes at span `L-2` and `L-1`, symmetric
  aggregation stays blind through span `L-1`, the true LLR (span `L`)
  escapes, and the true LLR has no known `O(L)` evaluator. Information threshold (Lemma 5.1) at `C N*`: the full LLR clears
  it by `>= 1.1 x 10^11` (`L = 400`) and `>= 1.7 x 10^12` (`L = 1000`), and
  the lemma reproduces the exact-window obstruction `6.7 x 10^6`.

- **Epistemic class.** Boundary/obstruction note. Proved here: the collapse
  theorem, the escape lemma, the threshold lemma, the inclusions, the pair
  structure. Imported audited: the pair, profile equality, `TV`, exact-window
  `KL`, the branch necessary condition, `(Upoly)`, `X5(2)`. Finite exact:
  the verifier. No O2 closure, no general lower bound, no obstruction for the
  true LLR.

- **Assumptions.** Scope lock (joint-input-linear-goal-506.md); exactly
  `epsilon = 1/20`; `L in {400, 1000}` for the named family (`R2_open`
  exists at `L >= 400`); `u >= 3`; the word-RAM model of the scope lock for
  any evaluator statement.

- **Evidence.** `docs/research/x10-o2-llrsuper-506.md`;
  `docs/research/verify_506_x10_o2_llrsuper.py` (57958 exact checks);
  the imported audited notes cited in Section 1.

- **Failed approaches / ruled out (this class).** Span-`<= L-1`
  symmetric-aggregation and entry-dependent-affine window-local members
  (candidate-index blind on the pair). Position-unweighted separable window
  sums at span `<= L-1` (same). Not retried: `k <= L-1` factorizing
  blindness, the
  exact-window `F_L` hard-hit class, naive `O(hL)` LLR evaluation as an
  `O(nL)` route.

- **Recommended next packet.** Either (1) an `O(L)`-amortized evaluator for
  a full-span non-collapsing soft score (span `L`, non-symmetric or
  content-dependent aggregation) with a separation/coverage lemma at
  `C N*` on a named `R2_open` subclass, or (2) a realizability obstruction
  for `WSpan(E)` itself, which must now explain how it handles the `lse`
  aggregator and span-`L` windows, since the collapse argument provably
  cannot. Do not upgrade O2 without the full P-complete + P-sound +
  certificate + O(nL) package.

- **Branch/commit.** `research/506-s50-o2llrsuper-20261223`, based on
  `origin/optimal-noisy` at `b7e156a5`.
