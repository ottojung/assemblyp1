# Independent audit of the R2 promise-check note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-mbcaudit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited source is
`docs/research/regime-r2-promise-check-506.md` with
`docs/research/verify_506_regime_r2.py`, fetched from
`origin/research/506-s49-mbcheck-20261211` at `6036e7d`; the audited branch
was not edited. Context was read on `origin/optimal-noisy` at `af0df30`:
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, regimes `R0`-`R4`),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md),
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md),
[composition-506.md](composition-506.md) with
[composition-audit-506.md](composition-audit-506.md),
[composition2-promise-506.md](composition2-promise-506.md) with
[composition2-audit-506.md](composition2-audit-506.md), and
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with their
audits. The composition3 note was read on its own branch,
`research/506-s49-compose3-20261211` at `11c86b7`
(`docs/research/composition3-promise-506.md`), since it is not on this branch.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This audit settles no milestone, supplies no estimator, proves no general
lower bound, and makes no Lean claim.

Companion finite verifier:
[verify_506_regime_r2_audit.py](verify_506_regime_r2_audit.py) (standard
library only; independent re-implementation, importing neither the audited
verifier nor any other shipped verifier; exact `Fraction` arithmetic except
the explicitly labelled floating-point logarithms).

## 0. Verdicts

The five packet claims are audited separately; sub-verdicts are given where
one claim mixes a proved statement with an assumed one.

| # | Packet claim | Verdict |
|---|---|---|
| 1 | `B_R2` is P-complete on `W_band` at `N_q = 192 B^4 u/L <= (192/c_B) N*` reads in `O(nL)` work, with the imported decoder's scope `L >= 400` and the deterministic certificate | **PASS with stated repairs** (Sec. 2): use the audited amplification repair `g = t` blocks (or the sharper per-copy failure); state the `VERIFY_u`/`V4` interface. The scale, the `B > L` comparison and the certificate argument are correct. |
| 2 | B-scaled pairwise Chernoff benchmark `Omega(kappa L/B^4)`, constants, balanced second-moment condition, absolute `kappa = 8 lambda^4` only same-length | **PASS with stated repairs** for Lemma 4.1 and the constants (sign convention `Z = log(Q'/Q)`; `kappa = 2 lambda^2` also occurs same-length); **NOT ESTABLISHED** for the balanced condition: it is a hypothesis, and `a = 4` fails on an exact #506 class pair (Sec. 3.3); the inventory statement is **PASS with corrected wording** (Sec. 3.2). |
| 3 | Exact refutation: `(0011, 01)` at `L = 2` has identical score distributions and `KL = 0.5094` | **PASS** (Sec. 4): both words are in `C_506(2)`, the grouped score laws are identical as exact `Fraction`s, and `KL(q_01||q_0011) = 0.509402...` (the reverse KL is `0.949802...`). |
| 4 | Exact-window counting bypasses `(O3)` but loses `e^L` | **PASS with stated repairs** (Sec. 5): the mass bounds are exact; the loss is `e^{Theta(L)} = e^{0.0513 L}`, not literally `e^L`, and "not a route" is a scaling heuristic, not an impossibility proof. |
| 5 | Reduction of Definition P to the composite Chernoff statement of Sec. 6.3 | **PASS with stated repairs** for the reduction direction; **FAIL as stated** for "exactly what is needed" and "a proof needs (US) with `kappa = Omega(1)`" (Sec. 6): `(6.1)` is a necessary pairwise condition, not sufficient for the composite test; it is quantified over the wrong candidate class; and `(US)` is a KL bound, not a Chernoff bound. The claim that the composition theorem does not need cross-length `(US)` is **PASS** and consistent. |

## 1. What is re-derived and what is imported

Epistemic classes used below, kept distinct:

* **Source facts** (read, not re-proved here): Theorem 6.1 of
  `middle-band3-clustering-chernoff-506.md`; `X1` and `X5` of
  `composition-506.md`; Definition P of `middle-band-certified-audit-506.md`
  Sec. 4.1; the separation bounds of the nstar5/6/7/8 notes at their audited
  scopes.
* **Proofs re-derived in this audit**: the certificate argument
  `(V1)`-`(V3)` (Sec. 2.3), Lemma 4.1 after the sign repair (Sec. 3.1), the
  Chernoff/Pinsker arithmetic (Sec. 3.4), the mass bounds (5.2) (Sec. 5.1),
  and the necessity/sufficiency discussion of `(6.1)` (Sec. 6).
* **Finite computations** (evidence only): the exact pair of Sec. 4, the
  balanced-ratio computation of Sec. 3.3, the inventory census of Sec. 7,
  all in [verify_506_regime_r2_audit.py](verify_506_regime_r2_audit.py).
* **Hypotheses / heuristics**: the balanced second-moment condition with an
  absolute `a`; the "midpoint is the optimal threshold" sentence; the
  "exact-window counting is not a route" conclusion; the "a proof needs
  `(US)`" sentence.

## 2. Claim 1: `B_R2` is P-complete on `W_band`

### 2.1 The branch and the imported scope

`W_band` in the audited note is

    W_band = {S in C_506 : L >= L0 = 400, 6L/5 <= |S| < K,
              Hamming(W_x,W_y) >= 2L/5 - 1 for all x != y},

which is exactly the `WinSep(2/5 - 1/L)` class of
`middle-band3-clustering-chernoff-506.md` Definition 1.2 at `L >= L0 = 400`
(the `C_506` conjunct is redundant there for `L >= 6`, by its Lemma 1.4).
Theorem 6.1 of that note gives a deterministic length-blind estimator `E`
which, for every `S` of length `h` in the class, every `B >= h`, every
integer `t >= 3` and every `n >= C B^4 t/L` with `C = 3G = 192`, outputs `S`
up to rotation with error at most `2^-t`, in worst-case word-RAM `O(nL)`
including preprocessing and output. The audit
[middle-band3-audit-506.md](middle-band3-audit-506.md) accepts this with
repairs; the scope `L >= 400`, `G = 64`, `t >= 3` is recorded there as
constant-only.

The scale comparison is correct. `S in W_band` has `h >= 6L/5 > L` and
`B >= h`, so `B > L`; `X5(2)` of `composition-506.md` gives
`N*(B,L,2^-u) >= c_B B^4 u/L`, hence

    N_q(B,L,u) = 192 B^4 u/L <= (192/c_B) N*(B,L,2^-u),   c_q = 192/c_B.

The dispatch ceiling `U = max{u' : G u'^4 t <= nL}` satisfies `B <= U` by
`X1(1)` (here `G = 64` and `n >= 192 B^4 t/L = 3G B^4 t/L`), and
`n >= 192 B^4 t/L >= B` because `B >= L >= 2`, so the certificate output is
`O(h_g L) = O(nL)`.

### 2.2 Repair: the amplification block count

The audited note runs `E` with `g = ceil(t/3)` blocks. The middle-band3 audit
(`A.2.4`) found Lemma 3.8 **false as stated** in that form: from
`2^g (1/48)^{g/2}` the exponent is `1.7925 g`, not `2g`, so at `g = ceil(t/3)`
the failure is only `2^{-0.597t}`. Two repairs keep the theorem: take `g = t`
blocks (then `n/g >= 3G B^4/L` still follows from `n >= 3G B^4 t/L`), or use
the sharper per-copy failure `4e^{-0.02L}` with `g = ceil(t/3)` (giving
`2^{-3.77g} <= 2^{-1.26t}`). Neither changes `N_q = 192 B^4 u/L` or the
`O(nL)` work. The audited note should state which repaired form it imports;
as written it quotes the unrepaired Theorem 6.1.

### 2.3 The deterministic certificate

For `S in W_band` the decoder returns `g = S` up to rotation and the winning
block's multiset `M` is the exact window spectrum of `S` (all multiplicities
one). Then:

* `(V1)`: `h_g = h <= B <= U`, as in Sec. 2.1;
* `(V2)`: `M` is balanced and connected (it is the spectrum of a circular
  word);
* `(V3)`: `WinSep` makes all `L`-windows and all `(L-1)`-mers distinct
  (`middle-band3` Lemma 1.4 for `L >= 6`), so the spectrum graph is a single
  directed cycle with unit multiplicities, and the Euler spelling is `g` up
  to rotation.

These checks are deterministic and cost `O(h_g L)`. So the certificate half
is correct: the only probabilistic input is the decoder's `2^-u` error.

**Interface repair.** The audited note's `VERIFY` includes `(V4)` "if one is
available", but Proposition 3.1 proves only `(V1)`-`(V3)`. Since
`VERIFY_u` is a fixed predicate (Definition V of the composition), one of two
things must be said explicitly: if `VERIFY_u` contains a data test `(V4)`,
then P-completeness also needs `(V4)` to accept under the true candidate with
probability `1-2^-u` (a level statement, not proved); if `VERIFY_u` is
structural, P-completeness holds as proved but every data test must live
inside `out_q` and P-soundness is the only clause it can serve. The audited
note leaves this ambiguous.

**Verdict for claim 1: PASS with stated repairs** (amplification `g = t` or
the sharper per-copy failure; `VERIFY_u`/`V4` interface). The scope
`L >= 400`, the `B > L` scale comparison, the `N_q` constant and the
certificate argument are correct.

## 3. Claim 2: the B-scaled pairwise benchmark

### 3.1 Lemma 4.1: correct after a sign repair

The audited note writes `Z = log(Q/Q')` and `f(s) = log E_Q exp(sZ)`, then
claims `f(0) = f(1) = 0`, `f'(0) = -kl`, `f'(1) = kl'`. With that `Z`,
`f(1) = log E_Q (Q/Q')`, which is not zero in general, and
`f'(0) = E_Q log(Q/Q') = +KL(Q||Q')`. The correct convention is

    Z = log(Q'/Q),   f(s) = log E_Q exp(sZ),

for which indeed `f(0) = 0`, `f(1) = log E_Q (Q'/Q) = 0`,
`f'(0) = -KL(Q||Q') = -kl`, `f'(1) = E_{Q'} log(Q'/Q) = KL(Q'||Q) = kl'`,
and `C(Q,Q') = -min_{[0,1]} f`. With this convention the proof of Lemma 4.1
is correct:

* `f''(s) = Var_{Q_s}(Z) <= a kl` (where `Q_s prop Q^{1-s}Q'^s`) implies
  `f(s) <= -kl s + a kl s^2/2` on `[0,1]`, because the difference is concave
  with value and derivative zero at `0`;
* at `s = 1/a in [0,1]` this is `-kl/(2a)`, so `C >= kl/(2a)`.

The same argument applies with `(kl', a)` by exchanging the roles. The
constant in Corollary 4.2 is then right:

    n >= (2a ln2/(c_B kappa)) B^4 u/L,  C >= kappa L/(2a B^4)
    => n C >= u ln2 / c_B >= u ln2   (the proved c_B is tiny, c_B < 1),

and `C_0 = 2a ln 2/(c_B^2 kappa)` follows from `N* >= c_B B^4 u/L`. Two
minor repairs: the optimal sum error is `exp(-nC + o(n))`, so "sum of errors
`<= exp(-nC)`" should carry the polynomial factor (the per-error bound
`<= exp(-nC)` used for Corollary 4.2 is valid); and "its optimal threshold is
the midpoint of the two means" is a Gaussian-type heuristic, not proved
(the exact pair of Sec. 4 has `kl = 0.5094` and `kl' = 0.9498`, far from
symmetric).

### 3.2 The constants and the absolute-`kappa` inventory

The displayed constants are exact: `8 lambda^4 = 307328/50625 = 6.070677...`,
`32 lambda^4 = 1229312/50625 = 24.2827...`, `(28/31)^2 = 784/961`, and
`lambda * 30/31 = 28/31`. The normalizations are also exact algebra
(checked with `Fraction`s in the verifier):

| Case | Audited bound | Normalized `kappa` in `kappa L/B^4` |
|---|---|---|
| same length, `m >= 2` | `8 lambda^4/h^2` | `8 lambda^4` (absolute) |
| same length, `m = 1` | `(1/2)(4 lambda^2)/h^2 = 2 lambda^2/h^2` | `2 lambda^2` (absolute) |
| cross length, `k* = 1` | `2 lambda^2/(h^2 h'^2)` | `2 lambda^2/L` |
| cross length, proportional, `k* >= 2` | `8 lambda^4 (28/31)^{2k*-4} g^2/(h^2 h'^2)` | `<= 32 lambda^4/L` |

The audited note's sentence "the only case with an absolute-constant `kappa`
is the same-length case" is correct in the essential uniform sense, with two
corrections: (i) the same-length `m = 1` case has the absolute constant
`2 lambda^2`, not `8 lambda^4`; (ii) for cross-length pairs the normalized
`kappa` is `O(1/L)` only in the worst case `h, h' -> B`, `g = 2`. For a
particular cross-length pair with `g` large relative to `h, h'` the
normalized constant can be larger; the uniform-in-`L` statement is what has
no absolute constant.

The strongest cross-length bound is nstar8 Theorem 3,
`KL >= (1/2)(4 lambda^2)^m g^2/(h^2 h'^2)`, independently audited PASS in
[nstar8-audit-506.md](nstar8-audit-506.md). The audited note instead cites
"nstar6 audit Sec. 7" for this bound; that section is explicitly outside the
audited packet of nstar6, so the citation should be nstar8 Theorem 3 (or the
nstar6 audit remark should be labelled as an unaudited side computation).
This does not change the `kappa` conclusion.

### 3.3 The balanced second-moment condition is not established

Lemma 4.1 is correct but conditional on `max_{[0,1]} f'' <= a kl`. The
audited note treats this as a hypothesis ("Suppose ... holds with an absolute
`a`"), which is honest in the lemma, but the verifier's block 6 then uses
`a = 4.0` and block 5 checks only `s = 1/2` for the one-C family. The
condition is not proved for any infinite family, and `a = 4` is not universal:

**Finite computation (exact weights, floating-point logs).** For the #506
class pair `Q = q_01`, `Q' = q_0011` of Sec. 4,

    max_{s in [0,1]} Var_{Q_s}(log(Q'/Q)) / KL(Q||Q') = 5.2715169...,

attained at `s = 1` (the grid maximum is at the endpoint; `KL = 0.5094018`).
In the reverse direction the ratio is `2.8272... < 4`. So `a = 4` fails for an
explicit class pair, while `a = 6` covers it. The one-C family does have a
ratio below 4 (the maximum over the grid is about 2.02, at `s = 0`, not at
`s = 1/2`), so the verifier's `s = 1/2` check is not a check of the maximum
even there.

This is evidence about the hypothesis, not a refutation of Lemma 4.1: the
lemma holds for every pair with `a = max f''/kl`, which is finite. What is
missing is a uniform absolute `a`.

### 3.4 The Pinsker necessary condition

The audited note's (2.1) is correct: a branch with both errors `<= 2^-u`
induces a test with `TV >= 1-2^{1-u}`, so Pinsker gives
`KL(q_S||q_g) >= 2(1-2^{1-u})^2/n`. At `n >= C_0 N* >= C_0 c_B B^4 u/L`
this is `Omega(L/(B^4 u))` with the factor `1/(C_0 c_B)`, weaker than `(US)`
by `u` and constants. It is a necessary condition only.

**Verdict for claim 2: PASS with stated repairs** for Lemma 4.1 and the
constants (sign convention; `m = 1` constant; nstar8 citation; midpoint
heuristic). The balanced second-moment condition is **not established**:
it remains a hypothesis, and the value `a = 4` used by the audited verifier
is false on an exact #506 class pair.

## 4. Claim 3: the exact refutation `(0011, 01)` at `L = 2`

Re-derived independently in [verify_506_regime_r2_audit.py](verify_506_regime_r2_audit.py).

**Class membership.** `C_506(2)` is the set of primitive circular DNA words of
length `h >= 2` with singleton own-length `2`-spectrum fibre.

* `0011`: `h = 4`, primitive; its windows are `00, 01, 11, 10`, each once.
  A length-4 word with this spectrum has every position in a window, hence
  every letter in `{0,1}`; exhaustive enumeration of the `2^4` binary words
  finds exactly the rotation class of `0011`.
* `01`: `h = 2`, primitive; its windows are `01, 10`, each once. Exhaustive
  enumeration of the `2^2` binary words finds exactly the rotation class of
  `01`.

Neither is a rotation of the other (different lengths). This confirms the
audited note's membership claim, including its remark that the binary
enumeration is exhaustive.

**Score distributions.** With `W_g` the window set of `g = 0011` and
`T_g(y) = sum_{w in W_g} 57^{#matches(y,w)}`, the exact read laws
`q_g, q_S` (`Fraction`s over the 16 DNA words of length 2) group as

    T_g = 4    : 1/900   under q_0011 and under q_01
    T_g = 116  : 29/450  under q_0011 and under q_01
    T_g = 3364 : 841/900 under q_0011 and under q_01

so the two distributions are identical, not merely close. Since
`s_g = log q_g = log T_g - log h_g - L log 60`, every test based on `s_g`
alone has `alpha + beta = 1` exactly at every threshold (checked for every
threshold value in the support).

**The KL value.** With exact weights and floating-point logarithms,

    KL(q_01 || q_0011) = 0.5094018218...,
    KL(q_0011 || q_01) = 0.9498015517...

so the note's `0.5094` is the correct direction and the reverse value is
different. The identity (5.1) is correct as an identity; however the sentence
"The full likelihood ratio `s_g - s_S` has mean `KL` under `S`" has the sign
reversed: `E_{q_S}[s_g - s_S] = -KL(q_S||q_g)` (equivalently
`E_{q_S}[s_S - s_g] = KL(q_S||q_g)`).

**Scope.** The refutation kills every test whose statistic is a function of
`s_g` alone, at every threshold. It does not kill self-checks that use the
reads in another way (e.g. the exact spectrum counts of Sec. 5), and the note
does not claim that.

**Verdict for claim 3: PASS.**

## 5. Claim 4: exact-window counting bypasses `(O3)` but loses `e^L`

### 5.1 The mass bounds are exact

For a candidate `g` with simple spectrum `W` (`h_g` windows, all distinct)
and any window `w in W`,

    q_g(w) = h_g^{-1} sum_{w' in W} 60^{-L} 57^{#matches(w,w')}.

The term `w' = w` is `57^L`; every other term is at most `57^{L-1}` because
two distinct windows differ in at least one position. Hence

    60^{-L} 57^L / h_g <= q_g(w) <= 60^{-L} 57^L = (19/20)^L,

which is (5.2). The verifier checks both inequalities exactly for de Bruijn
candidates at `L = 2..6` (all windows distinct) and for `0011` at `L = 2`.

### 5.2 The loss is `e^{Theta(L)}`, and "not a route" is a heuristic

`(19/20)^L = e^{-0.0513... L}`, so the per-read signal of "read equals a
window of `g`" decays exponentially in `L`. At `n = O(B^4 u/L)` the expected
count under `q_g` is of order `B^4 (19/20)^L u/L`, which is below one once
`L > (4 ln B + O(ln L))/0.0513`. The audited note says "loses `e^L`"; the
correct statement is "loses `e^{Theta(L)}`" (the exponent is `0.0513...`,
not 1), and the conclusion depends on `B`: at `B = L = 400` the expected
count is below one, at `L = 100, B = L` it is far above one (the crossover
is `B* = 8.66` at `L = 100` and `B* = 574` at `L = 400`).

The same bound holds for Hamming balls of radius `r < L/5`: their
`q_g`-mass is of order at most `P(Bin(L,1/20) <= r)` (the `w' != w` terms are
exponentially small), still `e^{-Theta(L)}` for fixed `r`, while counting
membership costs `O(sum_{j<=r} binom(L,j) 3^j)` per read, so only `r = O(1)`
is affordable. Exact-window counting indeed bypasses `(O3)`:
membership is `O(L)` per read with a hash of the `L`-mers, no likelihood
evaluation is needed.

But this bounds one route, not all self-checks: it shows that a test using
only exact-window (or small Hamming ball) counts has an exponentially small
per-read signal, not that no `(P-sound)` test exists. The audited note's
verdict "not a uniform route" is the correct strength; "loses `e^L`" and
"not a route to (P-sound)" should not be read as a refutation.

**Verdict for claim 4: PASS with stated repairs** (the exact loss exponent and
the heuristic status of the conclusion).

## 6. Claim 5: the reduction to the composite Chernoff statement

### 6.1 The reduction direction

The audited note's `(6.1)` is

    n C(q_S,q_g) >= u ln 2 - O(1)  at  n >= C_0 N*(B,L,2^{-u}),

for every `g in W_band`, `S in C_506`, `|S| <= B`, `S` not a rotation of
`g`. If a branch's test has both errors `<= 2^{-u}` on the pair `(S,g)`, then
its Neyman-Pearson version does too, so standard Chernoff-Stein gives
`n C(q_S,q_g) >= u ln 2 - O(1)`. Thus `(6.1)` is a **necessary** pairwise
condition, and if it holds then the pairwise oracle test achieves both errors
`<= 2^{-u}` up to constants. This part of the reduction is correct.

It is not sufficient for the composite test. The branch does not know `S`,
and the GLR `sup_{S'} q_{S'}/q_g` has type-I error under `S` equal to
`P_S[sup_{S'} LR_{S'} >= T]`, which is at least the pairwise error and is not
bounded by it without a union or mixture control over the `~4^B` alternatives.
The audited note says this ("(ii) an `O(nL)` approximation of the GLR with a
second-moment control") and does not prove it. So the reduction is a plan for
a proof, not a proof; the note's own verdict "Definition P for R2 outright:
NOT PROVED" is accurate.

### 6.2 The candidate class in `(6.1)` is too narrow

`(P-sound)` is quantified over every `S in C_506`, `|S| <= B`, and over
whatever `g` the branch returns as a verified certificate. The decoder
`B_R2` is complete on `W_band` but has no output guarantee outside it: on a
truth outside `W_band` it may return any word `g` with `h_g <= U` and a
singleton spectrum. Restricting `(6.1)` to `g in W_band` therefore does not
cover the alternatives that `(P-sound)` must handle. Repair: quantify `(6.1)`
over every `g` that `VERIFY_u` can accept (equivalently every possible output
of `out_q`), or add a deterministic certificate condition that provably
restricts the output to `W_band` (which the branch cannot test without `h`).
On the same-length part of that larger class nstar6 already gives an absolute
constant; the cross-length part is where the gap is.

### 6.3 "A proof needs (US) with `kappa = Omega(1)`"

This sentence needs three repairs.

1. **`(US)` is a KL statement, not a Chernoff statement.** `C <= min(KL,KL')`,
   so a KL lower bound does not lower-bound the Chernoff exponent. Even with
   `(US)` one still needs the balanced second-moment condition (Lemma 4.1)
   or another lower bound on `C`. The note's own Sec. 2.3 makes exactly this
   point, so Sec. 6.3 contradicts Sec. 2.3.
2. **"Needs" is too strong.** `(US)` is sufficient for the pairwise KL input
   of a likelihood route; it is not necessary for `(P-sound)`. The Pinsker
   necessary condition (Sec. 3.4) is weaker by a factor `u`. A structural
   self-check (e.g. one using the singleton-spectrum certificate) might avoid
   pairwise separation entirely; nstar8 Sec. 8 says this explicitly.
3. **The open statement's `kappa` is dangling.** The displayed "Open
   (Composite Chernoff for R2)" quantified statement introduces an absolute
   `kappa > 0` but never uses it in the condition on `Psi`. Either drop it or
   state the separation at `kappa L/B^4` explicitly.

What is true is: at the proved lower-bound scale, a generic KL-based
self-check does need cross-length separation at `L/B^4`, i.e. an absolute
`kappa`, and the KL inventory supplies only `O(1/L)` cross-length. This is the
same qualification as the nstar8 audit (composition (b): "necessary at the
proved lower-bound scale; not sufficient").

### 6.4 The composition does not need cross-length `(US)`: consistent

The composition theorem and the R2 self-check are different obligations.

* `composition3-promise-506.md` (branch
  `research/506-s49-compose3-20261211` at `11c86b7`) Proposition 5.1''
  proves that Theorem 3.1'' uses only `X5` items 1-4 (`X5(1)` monotonicity,
  `X5(2)` the lower bound `N* >= c_B B^4 t/L`, `X5(3)`-`X5(4)` the `B = L`
  sandwich), never the uniform upper bound `X5(5)`, and never compares two
  read laws. The nstar8 audit agrees: "(a) Theorem 3.1' does not use
  cross-length `(US)`: PASS".
* `(P-sound)` for the R2 branch is a separate obligation of that branch.
  If it is discharged by a generic likelihood self-check, cross-length `(US)`
  enters there (with the qualifications above); if it is discharged
  structurally, it need not.

So there is no contradiction: the composition is conditional on each
branch's promise-soundness and does not itself need `(US)`; the audited R2
note's `(US)` remark concerns the branch's self-check. The note should say
this explicitly rather than leaving "a proof needs (US)" to be read as a
statement about the composition.

**Verdict for claim 5: PASS with stated repairs** for the reduction direction
(`(6.1)` is a correct necessary pairwise condition and a sufficient pairwise
ingredient); **FAIL as stated** for "exactly what is needed" (the candidate
class is too narrow and the composite test is not supplied) and for "a proof
needs (US) with `kappa = Omega(1)`" (KL is not Chernoff; necessity is not
proved; the `kappa` is dangling). The composition statement is consistent
with composition3 and the nstar8 audit.

## 7. Corrected statements (summary)

* **Prop. 3.1 (repaired).** Let `L >= 400`, `u >= 3`, `S in W_band`,
  `B >= |S|`, `n >= 192 B^4 u/L`. The estimator of Theorem 6.1, run with
  `g = u` blocks (or with the sharper per-copy failure at `g = ceil(u/3)`),
  returns `S` up to rotation with probability `>= 1-2^-u`, in `O(nL)` work.
  With `VERIFY_u` containing only `(V1)`-`(V3)` it returns a verified
  structural certificate; if `VERIFY_u` contains a data test, that test's
  level under the true candidate is an additional obligation.
* **Lemma 4.1 (repaired).** With `Z = log(Q'/Q)`,
  `f(s) = log E_Q e^{sZ}`, `C = -min_{[0,1]} f`,
  `f'(0) = -KL(Q||Q')`, `f'(1) = KL(Q'||Q)`. If
  `max_{[0,1]} f'' <= a KL(Q||Q')`, then `C >= KL(Q||Q')/(2a)`.
* **Balanced condition (corrected status).** It is a hypothesis. `a = 4`
  fails on the #506 class pair `(01, 0011)` (`max f''/KL = 5.2715...`); no
  uniform absolute `a` is proved.
* **Inventory (corrected).** Same length: `kappa = 8 lambda^4` (`m >= 2`)
  or `2 lambda^2` (`m = 1`). Cross length: no absolute `kappa` uniformly in
  `L`; the worst-case guaranteed values are `2 lambda^2/L` (`k* = 1`) and at
  most `32 lambda^4/L` (proportional), using nstar8 Theorem 3 as the
  strongest bound.
* **Exact-window loss.** `(19/20)^L = e^{-0.0513 L}`: the loss is
  `e^{Theta(L)}`, and the conclusion is a route obstruction, not an
  impossibility.
* **Composite statement.** `(6.1)` should quantify over every `g` accepted
  by `VERIFY_u`, and should be stated as a pairwise necessary condition (or
  as a sufficient condition together with a composite second-moment
  control). `(US)` supplies KL, not Chernoff; an absolute `kappa` for
  cross-length pairs is what a KL-based route needs, not what `(P-sound)`
  logically forces.

## 8. Finite verifier of this audit

`python3 docs/research/verify_506_regime_r2_audit.py` (38 checks, under one
second; independent code, no imports of shipped verifiers):

* block 1: the channel constants and the exact `kappa` normalizations
  (`8 lambda^4`, `2 lambda^2`, `2 lambda^2/L`, `32 lambda^4 (28/31)^{2k*-4}/L`);
* block 2: `K = min{k >= L : k^2 3136^L >= L^2 3307^L}` with `K > L`,
  `5K >= 6L` and `K4 > K` for `L = 2..200` (exact big integers; `5K = 6L`
  only at `L = 5`);
* block 3: the exact pair `(0011, 01)` at `L = 2`: primitivity, exhaustive
  singleton-fibre membership, identical grouped score laws, the two KL
  values, `alpha + beta = 1` at every threshold, and identity (5.1);
* block 4: the exact mass bounds (5.2) on de Bruijn candidates `L = 2..6`,
  the loss exponent `0.0513...`, and the `B`-dependence of the expected
  exact-window count;
* block 5: the balanced ratio over `s`, on the one-C family and on the exact
  pair (one-C max about 2.02; `(01, 0011)` max 5.2715 at `s = 1`; reverse
  direction 2.8272);
* block 6: the Chernoff arithmetic `n C = u ln 2 / c_B` and the Pinsker
  necessary condition algebra;
* block 7: a finite census of the separation inventory over binary
  `C_506` words (`L = 2`, `h <= 7`; `L = 3`, `h <= 6`), with all
  same-length and cross-length pairs satisfying the stated bounds (worst
  ratios above 1).

The exact checks are finite evidence for the listed instances; the universal
statements are the arguments of Secs. 2-6.

## 9. Ledger

**Question.** Independently audit the R2 promise-check note: (1) `B_R2`
P-complete on `W_band` at `N_q = 192 B^4 u/L`, `O(nL)`, with the imported
decoder's scope and the deterministic certificate; (2) the B-scaled pairwise
Chernoff benchmark, its constants, the balanced second-moment condition and
the absolute-`kappa` inventory; (3) the exact refutation `(0011, 01)`; (4)
exact-window counting versus `(O3)` and the `e^L` loss; (5) the reduction of
Definition P to the composite Chernoff statement, and its relation to the
composition not needing cross-length `(US)`.

**Result.** (1) PASS with repairs: the scale `192 B^4 u/L <= (192/c_B) N*`,
the `B > L` comparison, `L >= 400` and the certificate `(V1)`-`(V3)` are
correct; the imported Theorem 6.1 needs the audited amplification repair
(`g = t` or the sharper per-copy failure), and the `VERIFY_u`/`(V4)` interface
must be fixed. (2) PASS with repairs for Lemma 4.1 (sign convention) and the
constants; the balanced condition is not established, and `a = 4` is false on
the exact class pair `(01, 0011)` (ratio 5.2715 at `s = 1`); the absolute
`kappa = 8 lambda^4` is the same-length `m >= 2` value, `2 lambda^2` is the
same-length `m = 1` value, and no uniform absolute `kappa` exists cross-length
from the inventory. (3) PASS: both words are in `C_506(2)`, the score laws are
identical exactly, and `KL(q_01||q_0011) = 0.509402...`. (4) PASS with
repairs: the mass bounds are exact and the loss is `e^{Theta(L)}`; the "not a
route" conclusion is a heuristic. (5) PASS with repairs for the reduction
direction, FAIL as stated for "exactly what is needed" and "needs `(US)`":
`(6.1)` is necessary but not sufficient for the composite test, its candidate
class should be all `VERIFY_u`-accepted words, and `(US)` is KL, not Chernoff.
The composition theorem does not need cross-length `(US)`
(composition3 Proposition 5.1'', nstar8 audit composition (a)); the R2
self-check is a separate obligation.

**Epistemic class.** Independent analytical audit with exact finite checks.
The certificate argument, the sign-repaired Lemma 4.1, the Pinsker inequality
and the mass bounds are re-derived proofs; the pair, the balanced ratio and
the inventory census are finite computations (evidence only); the composite
statement and the "not a route" conclusions remain hypotheses/heuristics.
No Lean, no new estimator, no lower bound, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; Definition P of
`middle-band-certified-audit-506.md` Sec. 4.1 with the `VERIFY_u` interface of
`composition3-promise-506.md` Definition V; imported audited results at their
stated scopes (middle-band3 Theorem 6.1 with its audit repairs, `X1`/`X5`,
nstar5/6/7/8 bounds).

**Evidence.** The audited note and verifier at `6036e7d` (the audited verifier
re-run unchanged: 23 checks pass, reproducing the pair and the one-C table);
the context notes and audits on `origin/optimal-noisy` at `af0df30`;
composition3 at `11c86b7`; and
[verify_506_regime_r2_audit.py](verify_506_regime_r2_audit.py) (38 checks,
output described in Sec. 8).

**Failed approaches.** Treating the balanced second-moment condition as if
the audited verifier's `s = 1/2` value certified the maximum (the maximum is
at `s = 0` for one-C and at `s = 1` for the exact pair); using `a = 4`
without checking the pair; treating a KL lower bound as a Chernoff lower
bound (the note itself warns against this in Sec. 2.3); treating `(6.1)`
restricted to `g in W_band` as covering `(P-sound)`; reading "the composition
does not need `(US)`" as contradicting "a generic self-check needs `(US)`";
and treating the exact-window mass bound as a refutation rather than a route
obstruction.

**Recommended next packet.** (i) Prove or refute a uniform absolute
second-moment constant `a` for class pairs (the exact pair already rules out
`a = 4`; determine the true growth of `max_s f''/KL` in the worst case).
(ii) Decide cross-length `(US)` on `W_band` or on the full singleton-fibre
class, or prove a structural `(P-sound)` self-check that avoids pairwise
separation. (iii) Make the `VERIFY_u`/`(V4)` interface explicit and re-prove
`(P-complete)` with the amplification repair. (iv) Re-state the composite
open problem over all `VERIFY_u`-accepted candidates and without the
dangling `kappa`.

**Branch and commit.**
`research/506-s49-mbcaudit-20261211`; this note and its verifier are
committed on that branch (commit in the branch history). The audited branch
`research/506-s49-mbcheck-20261211` was not edited.
