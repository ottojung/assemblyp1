# Independent audit of the certified middle-band note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-mbsaudit-20261211`. The auditor wrote neither the audited
note nor the composition note. The audited objects are
`docs/research/middle-band-certified-branch-506.md` and
`docs/research/verify_506_middle_band_certified.py` at `0647f45` of
`origin/research/506-s49-mbsound-20261211` (the tip of that branch; the
off-support path step is commit `f516d23` on the same branch). The audited
branch was not edited. Context was read on `origin/optimal-noisy`:
`composition-506.md` with `composition-audit-506.md` (Definition 3.1, the
certified selector X3, and X8), `middle-band3-clustering-chernoff-506.md`
with `middle-band3-audit-506.md`, and `middle-band4-c1-length-506.md` with
`middle-band4-audit-506.md`. This audit settles no milestone, supplies no
estimator, proves no lower bound on `N*`, and makes no Lean claim.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite verifier:
[`verify_506_middle_band_certified_audit.py`](verify_506_middle_band_certified_audit.py)
(standard library only; exact integer/`Fraction` arithmetic except the two
labelled floating-point instances in its block 8). It is an independent
re-implementation and does not import the audited verifier.

## 0. Verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Lemma 1.1 (channel contraction) | **PASS** |
| 2 | Lemma 3.1(1) `M_k` balanced, connected, a spectrum | **PASS** |
| 3 | Lemma 3.1(2) singleton own-length fibre | **PASS with stated repairs** (uniqueness proof replaced by the excursion argument of §2; `A` nonempty/simple made explicit) |
| 4 | Lemma 3.1 primitivity | **PASS with stated repairs** (`A` nonempty, supplied by Lemma 3.2′) |
| 5 | Lemma 3.1(3) `‖q_{S_k}-q_g‖₁ ≤ 2l/h_k` | **PASS** |
| 6 | Lemma 3.2 (path `E = A +` segment exists) | **PASS with stated repairs** (the proof chooses `v`; arbitrary-`v` form repaired by the chord dichotomy of §2, which also removes the `h_g < 4^{L-1}` hypothesis) |
| 7 | Theorem 3.3 (all-input soundness incompatible with completeness on any simple `g`, any work budget) | **PASS with stated repairs** (probability reading; completeness invocation made explicit) |
| 8 | Corollary 3.4 (X8 as stated has no certified branch) | **PASS** (via the audited `W_band`; `(C1)` variant with the scope repairs of §3) |
| 9 | Audited finite verifier blocks 1, 1b, 1c, 2, 3, 5 | **PASS as finite evidence**; block 4 (promise arithmetic) **FAIL as stated** (weak disjunction; repaired in §5) |
| 10 | Definition 5.1 (promise-certified branch) | **PASS with stated repairs** (probability reading; completeness strengthened; see §4) |
| 11 | Lemma 5.2 (obstruction excluded by the promise) | **PASS with stated repairs** (large-`k` form; the audited `>1/4` sufficient condition is not necessary and can fail) |
| 12 | Lemma 5.3 (minimax separation) | **PASS** (infimum/`ε` clarification) |
| 13 | Proposition 5.4 (score self-check) | **FAIL as a usable interface** (Hoeffding core repairable only under added hypotheses; the range bound, the `C c_B` step, the `B=L` case and the expectation claim fail as stated; the score-separation hypothesis is false in the intended generality, §6) |
| 14 | Remark 5.5 (`KL ≥ 1/2` from Pinsker + Lemma 5.3) | **FAIL** (tensor/single-letter scaling error, §6.4) |
| 15 | `(O3)`, `|g| ≤ B`, score separation | `(O3)` and `|g| ≤ B`: **assumed, correctly labelled open** in the audited note. Score separation: **assumed in Prop. 5.4 and false** (§6.3). Expectation in `O(h_g L)`: **asserted without proof; FAIL as stated** (§6.2) |

The audited verifier passes unchanged (`OK: middle-band certified-branch
checks passed (66 blocks)`, run as a consistency check only).

Headline answers to the packet questions:

* **Q1.** Theorem 3.3 is correct after the repairs in rows 3, 4, 6, 7. Every
  member of the family `S_k` is primitive and in `C_506` (singleton
  own-length fibre), `‖q_{S_k} - q_g‖₁ ≤ 2l/h_k = O(1/|S_k|)`, and at any
  fixed `n` the conclusion follows by taking `k` large. The argument uses
  no work budget.
* **Q2.** Definition 3.1 is unusable for every regime, not only R2, in the
  precise sense of §3: the proof needs only one qualifying simple truth in
  the branch's home class, and the composition's home classes are length
  intervals (R0 explicit, R2 audited, R4 by a binary de Bruijn cycle,
  R1/R3 by the random-word bound sketched in §3). The composition theorem
  survives with promise-restricted branches: the corrected interface is
  §4, and the selector X3 still works with it (§4.2), with the audited
  constant repairs and one `k+1` union-bound repair.
* **Q3.** Lemma 5.2 and Lemma 5.3 are proved (after repairs). Of
  Proposition 5.4's three named conditions, `(O3)` is assumed (open
  interface, honestly labelled), `|g| ≤ B` is assumed (not checkable
  length-blind as stated), and the score-separation hypothesis is assumed
  and is false for close pairs. The additional expectation-computability
  claim is unproved. See §6 for the corrected conditional statement.

## 1. The probability reading of Definition 3.1

Definition 3.1 of `composition-506.md` quantifies clause 1 over "every read
string" and then bounds a probability. Read literally with the reads fixed,
the probability is over the branch's coins only, and for a deterministic
branch clause 1 would require one verified output to be correct for every
truth `S` simultaneously, which is impossible for trivial reasons unrelated
to Theorem 3.3. The audited note (§2) adopts the intended reading —
probability over the reads `Y ∼ q_S^{⊗n}` and the branch's randomness — and
this audit concurs: clause 2 is already probabilistic over the reads, and
the audited selector theorem X3 is proved under that reading. **Repair R0**
(apply to Definition 3.1, to Definition 5.1, and to the audited note's §2):
delete "every read string" and read every probability in clause 1 as
`Pr_{Y ∼ q_S^{⊗n}, coins}`. Theorem 3.3 is proved under R0; under the
literal reading the clause is unsatisfiable vacuously and Theorem 3.3
would not be needed. All statements below use R0.

## 2. The obstruction family (Lemmas 1.1, 3.1, 3.2)

### 2.1 Lemma 1.1: PASS

For circular words `S, S'` of lengths `h, h'`,
`q_S - q_{S'} = F^{⊗L}_*(M_S/h - M_{S'}/h')`, and a stochastic kernel
contracts `L1` on signed measures: `|(Kμ)(y)| ≤ Σ_w |μ(w)| K(y|w)`, and
summing over `y` gives `‖Kμ‖₁ ≤ ‖μ‖₁`. The audited proof is correct.
(Invertibility of `F` is not needed.)

Simple spectrum ⇒ one directed cycle: the audited note's §1 summary is
correct, and the imported source (`middle-band3-clustering-chernoff-506.md`
Lemma 1.4, audited PASS) gives it for `WinSep(2/5-1/L)` truths when
`L ≥ 6` (`2L/5-1 > 1`). `(C1)` truths also have simple spectra whenever
the class is nonempty (`24a ≥ 24 > 1` separates all windows and
`(L-1)`-mers; `middle-band4` Lemma 6.1 membership argument, audited).

### 2.2 Lemma 3.2′: the path exists for every `v` (repair of row 6)

The audited Lemma 3.2 proof chooses a support vertex `v` with an
off-support outgoing neighbour; the statement quantifies over a given `v`.
For an arbitrary given `v` all three non-cycle outgoing neighbours may lie
in the support `P` (extreme case: a Hamiltonian truth, `P` = all vertices).
The repair is a dichotomy that works for **every** `v` and needs no
`h_g < 4^{L-1}` hypothesis:

**Lemma 3.2′ (repaired).** Let `g` have a simple spectrum, `v ∈ P` with
cycle edge `e : v → T`. There is a path `A` from `v` to some `p ∈ P`,
nonempty and simple (except possibly `p = v` closing the path), whose
internal vertices lie outside `P` and whose edges are not in `M_g`.
Consequently `E = A +` (cycle segment `p → T`) is a path from `v` to `T`
of length `l ≤ h_g + 1 + (shortest outside path)`.

*Proof.* Let `e' ≠ e` be an outgoing edge at `v` in `B(4,L-1)`.
Case 1: some such `e'` has head `p ∈ P`. Take `A = [e']`; it has no
internal vertices, and `e' ∉ M_g` because `M_g` has the unique outgoing
edge `e` at `v`.
Case 2: every non-cycle outgoing neighbour is outside `P`. Pick one,
`v → u`, `u ∉ P`. By strong connectivity there is a path from `u` to `P`;
its prefix up to the first vertex of `P` stays outside `P` until its last
vertex `p`, and a shortest such prefix is simple. Prepending `v → u`
gives `A`; its internal vertices are outside `P` (in particular `v` cannot
recur internally, since `v ∈ P`), so every edge of `A` has an endpoint
outside `P` and is not in `M_g`. Append the cycle segment `p → T`
(length 0 iff `p = T`). ∎

The audited proof is Case 2 with `v` chosen rather than given; the repair
adds Case 1. In particular the Hamiltonian case `h_g = 4^{L-1}`, excluded
by the audited hypothesis, is covered by Case 1. Finite check: block 3 of
the companion verifier (L=2 word `0123` and the length-16 de Bruijn word
at `L=3`, both with support = all vertices) uses one-edge chords and the
family is singleton and primitive.

### 2.3 Lemma 3.1: balances PASS; uniqueness repaired

(1) Balance and connectedness: `M_g` balanced, `E - e` has the imbalance
of one edge `e`, so `M_k = kM_g - e + E` is balanced; its support contains
the cycle of `g` and `A`, hence is connected. **PASS.** Total length
`h_k = k h_g + l - 1` as stated.

(2) Singleton fibre: the audited proof writes the Euler type sequence as
`C^j A C^{k-j}`. With a mixed segment (`E = A +` segment of length ≥ 2)
that formula does not count multiplicities correctly (segment edges have
multiplicity `k+1`, `e` has `k-1`, so the cycle-edge sub-multiset is not
`kC`). The conclusion is nevertheless true; here is a correct proof.

*Repaired uniqueness proof.* In `M_k`, every vertex except `v` has a
unique outgoing edge *type*: support vertices have only their cycle edge
(with multiplicity `k` or `k+1`), and internal vertices of `A` have only
the next edge of `A` (multiplicity 1; `A` is simple). At `v` the outgoing
types are `e` and the first edge of `A`. Decompose a cyclic Euler circuit
into excursions from `v` (maximal subwalks from one visit to `v` to the
next). By forced types, each excursion is either

* a *cycle excursion*: `e` followed by the cycle from `T` back to `v`
  (the word `C_v`), or
* the *detour excursion*: `A` followed by the cycle from `p` back to `v`
  (using `R_p` for that cycle segment; `R_p` is empty iff `p = v`, and
  equals the long arc `T → … → v` iff `p = T`).

The detour excursion occurs exactly once (`A` edges have multiplicity 1),
and the cycle excursions are identical as type sequences. Rotating the
cyclic circuit to start at the detour gives the unique cyclic type
sequence `(A + R_p) · C_v^m`, where `m` is the multiplicity of `e` in
`M_k`. Existence is by balance + connectedness. A cyclic ordering of edge
types determines one circular word, so the own-length fibre is a
singleton. ∎

Multiplicity bookkeeping checks out in both cases: if `p = T` the segment
is empty, `m = k-1`, and the detour supplies the `(k)`-th copy of each
long-arc edge; if `p ≠ T` the segment `p → T` is `R_p + e`, `m = k`, and
the detour plus `k` cycle excursions give `k+1` copies of each segment
edge and `k` of the others. Finite evidence: blocks 1–3 (including the
mixed-segment candidate with segment length 5 at `L=9`).

Primitivity: every edge of `A` has multiplicity 1 in `M_k` (it is not in
`M_g`, `A` is simple, and `A` is nonempty by Lemma 3.2′). If `S_k = U^r`,
`r ≥ 2`, every window count would be divisible by `r`. Contradiction.
**PASS with repair R1:** `A` nonempty and simple must be hypotheses of
Lemma 3.1 (they hold for the `A` supplied by Lemma 3.2′; with `A` empty
and `k ≥ 2` the word `g^k` would be imprimitive, so this is not cosmetic).

(3) Distance: `M_k/h_k - M_g/h_g = [h_g(E-e) - (l-1)M_g]/(h_g h_k)` exactly
as audited, giving `≤ 2l/h_k` by Lemma 1.1. **PASS.** For fixed `g` (hence
fixed `l`), `‖q_{S_k} - q_g‖₁ = O(1/h_k)` and `h_k → ∞`.

Hence every `S_k` is in `C_506`: primitive, length `h_k ≥ L+1`, singleton
own-length fibre. **Rows 2–5 PASS (with R1).**

### 2.4 Theorem 3.3: PASS with stated repairs

Re-derivation. Fix simple `g`, integer `t ≥ 3`, and `n ≥ N_q(B_0,L,t)` for
some `B_0 ≥ |g|` (the completeness invocation the audited proof leaves
implicit; e.g. `B_0 = |g|`). Let `A` be "returns a verified certificate
for a rotation of `g`". Completeness under `q_g` gives a verified output
with probability `≥ 1-2^{-t}`; soundness at the truth `g` itself bounds
verified-and-wrong by `2^{-t}`; hence `P_{q_g}[A] ≥ 1-2^{1-t}` (this step
uses soundness at `g`, legitimate in a proof by contradiction against a
hypothetical certified branch). For `n` iid reads,
`TV(q_{S_k}^{⊗n}, q_g^{⊗n}) ≤ n·TV(q_{S_k},q_g) ≤ n‖q_{S_k}-q_g‖₁ ≤ 2ln/h_k`
(the audited note uses `‖·‖₁` where TV is half of it; the inequality as
written is still valid, loose by a factor 2). Choosing
`h_k ≥ 8ln2^t` gives `P_{q_{S_k}}[A] ≥ 1-2^{1-t}-2^{-(t+1)} ≥ 11/16 > 2^{-t}`
for `t ≥ 3` (at `t=3`: `1-1/4-1/16`; the bound is increasing in `t`).
Branch coins are independent of the reads, so the coupling transfers the
event `A`. On `A` the output is a verified rotation of `g` while
`|S_k| = h_k > h_g`, so it is wrong for `S_k`: clause 1 fails at `S_k`.
No property of the branch's computation is used. **PASS**, with repairs
R0 (reading), R1 (Lemma 3.1 hypotheses), Lemma 3.2′ (any `v`, no
`h_g < 4^{L-1}` needed), and the explicit `B_0, n` invocation. In
particular the audited parenthetical "any `WinSep` truth with `L ≥ 6`"
needs no packing bound: WinSep ⇒ simple ⇒ Lemma 3.2′ applies.

## 3. Corollary 3.4 and the other regimes (packet Q2, first part)

Corollary 3.4 as stated is **PASS**: `W_band` is nonempty (m-sequence
family, `middle-band3` Lemma 1.3, audited) and every truth in it is simple
(audited Lemma 1.4), so no branch complete on `W_band` — in particular no
branch for X8 with home class `{6L/5 ≤ |S| < K}` — can satisfy clause 1.
The `(C1)` variant holds for `(C1)` truths at `L ≥ 2^40` in the polynomial
sub-band (simple by §2.1, length `≤ L²`); the audited sentence should carry
that scope.

Generalisation. Theorem 3.3′ uses nothing about R2: it needs only *one*
simple truth `g` in the home class `H_q` (at the given `L`). Hence:

* **R2 (X8): refuted unconditionally** (audited `W_band`, `L ≥ 400`).
* **R0 (X10, `h = L`): refuted unconditionally.** `g = A^{L-1}C` is simple
  and primitive with singleton fibre for every `L ≥ 2` (its `L` windows
  place the single `C` in distinct positions; its `(L-1)`-mers are
  likewise distinct; verifier block 5 checks `L=2,3,5,10` exactly, and the
  argument is uniform in `L`). `|g| = L < 4^{L-1}` for `L ≥ 3` is not even
  needed after Lemma 3.2′.
* **R4 (X6, `h ≥ K4`): refuted for all large `L`.** The binary de Bruijn
  cycle over `{A,C}` of order `L-1` has length `2^{L-1}`: all `(L-1)`-mers
  over `{A,C}` occur once, hence windows and `(L-1)`-mers are distinct
  (simple), and `2^{L-1} ∈ [K4, 4^{L-1})` for large `L` since
  `K4 = max(64K, ⌈(4^LKL)^{1/4}⌉)` grows like `exp(0.35L)` while
  `2^{L-1} = exp(0.69L)`.
* **R1 (X9) and R3 (X7): refuted modulo the following existence repair.**
  A random cyclic word of length `h` has distinct windows and
  `(L-1)`-mers with positive probability when `h` is in R1/R3 and `L` is
  large: for `h` with `2L ≤ h ≪ 4^{(L-1)/2}` (R3 with `h = K`), two
  length-`(L-1)` substrings at cyclic offset `d` (taken with
  `min(d,h-d) ≥ L-1`) are independent strings, and for offset `< L-1`
  their equality imposes `L-1` independent equalities (the constraint
  graph is a forest of paths in the shift cosets because each coset has
  length `> L-1`); the union bound over `< h²/2` pairs is `o(1)`. For R1
  (`L < h < 6L/5`) the same count with `min(d,h-d) ≤ h/2` gives each
  collision probability `≤ 4^{-cL}` with `c ≥ 1/2 - o(1)`, again `o(1)`
  after the union bound. This gives a simple truth in the interval for
  all sufficiently large `L`, which is all that refuting the universal
  Xi statements requires (a certified branch must work at every `L`).

So Definition 3.1 is unusable for every regime **as the composition states
them** (full length intervals). The precise logical content is: *any*
branch complete on *any* qualifying simple truth violates clause 1. A
hypothetical future branch whose home class avoided all simple truths
would not be refuted by Theorem 3.3′ — but it would not cover its regime
either. X8 is the unconditional case; X10 and X6 are unconditional after
the explicit examples above; X7/X9 need the existence repair R2. In all
cases the all-input clause, not the middle-band estimator, is at fault.

## 4. The promise-restricted interface and the selector (packet Q2, second part)

### 4.1 Corrected interface

**Definition P (promise-certified branch, repaired).** A branch
`q = (H_q, N_q, out_q)` with `out_q` in worst-case `O(nL)` word-RAM work
is *promise-certified* with constants `C_0 ≥ 1` and `c_q` if:

* **(P-complete)** for every `S ∈ H_q`, `B ≥ |S|`, integer `u ≥ 3`, and
  `n ≥ N_q(B,L,u) ≤ c_q N*(B,L,2^{-u})`, `out_q` returns a verified
  certificate for a rotation of `S` with probability `≥ 1-2^{-u}`;
* **(P-sound)** for every `L ≥ 2`, `B ≥ L`, `S ∈ C_506` with `|S| ≤ B`,
  integer `u ≥ 3`, and `n ≥ C_0 N*(B,L,2^{-u})`,
  `Pr_{Y∼q_S^{⊗n}, coins}[out_q returns a verified (g,C) with g not a
  rotation of S] ≤ 2^{-u}`.

Differences from the audited Definition 5.1: R0 reading; completeness
strengthened to *verified correct* (the audited clause 2 says only
"returns a verified certificate", which under P-sound needs
`N_q ≥ C_0 N*` to conclude correctness — the strengthened form avoids
that coupling); the competitive scale `N_q ≤ c_q N*` made explicit (it is
needed by the composition and is part of each Xi). Since `N*` is
nondecreasing in `B`, (P-sound) for a given `S` is strongest at
`B = |S|`; the quantified form is equivalent to that case.

### 4.2 The selector X3 still works

**Proposition X3′.** Let `F` be a finite family of promise-certified
branches, `k = |F|`, run each at integer exponent `u = t + s`
(`t ≥ 3`, `2^s ≥ k+1`). Suppose the truth `S` lies in `H_{q*}` for some
scheduled `q*`, `|S| ≤ B`, and `n ≥ N_{q*}(B,L,u)` and
`n ≥ C_0 N*(B,L,2^{-u})` for every `q ∈ F` (with `C_0 = max_q C_{0,q}`).
Then the first-verified-certificate selector outputs a rotation of `S`
with probability `≥ 1-2^{-t}`, in `O(knL) = O(nL)` work.

*Proof.* Identical to the audited X3 proof, with (P-sound) invoked only
at the true `(S,B,n,u)` — which satisfies its hypothesis by assumption.
The selector errs only if some branch verifies a wrong word
(union bound `k·2^{-u}` by (P-sound), applied to the true truth in every
regime, since (P-sound) quantifies over all `S` with `|S| ≤ B`) or the
designated branch `q*` fails to return a verified rotation
(`2^{-u}` by (P-complete)). Total `≤ (k+1)2^{-u} ≤ 2^{-t}`. ∎

Two bookkeeping repairs relative to the composition note (both already
flagged in `composition-audit-506.md`, restated for the promise version):
(i) the union bound has `k+1` terms, so `2^s ≥ k+1` (equivalently run at
`t+s+1`); (ii) conversion to real `delta` (`u = ⌈t⌉ + s`, `ti ≤ 4t/3`,
`N*(B,L,u) ≤ 5^{⌈(u-t)/2⌉} N*(B,L,t)` by X2(c)) is absorbed by enlarging
the global constant `C` to dominate `C_0 · 5^{⌈(s+1)/2⌉}` and the audited
dispatch factors (`C c_B ≥ (4/3)G`, `C c_= ≥ 4G_=`). With those, the
composition implication `X1–X5 + (promise forms of X6–X10) ⇒ T` survives
verbatim: under the competitive promise `n ≥ C N*(B,L,delta)` every
scheduled branch is promise-sound at the true parameters, and the correct
branch is scheduled by the dispatch (X1, audited repairs). Outside the
promise the selector may fail; the target `T` never asks for correctness
there. The promise does not trivialise the interface: (P-sound) must
still be proved for each branch, for all truths `≤ B` including truths
outside `H_q`, at every `n` above threshold — that is exactly where the
open work (self-checks) sits.

## 5. Lemmas 5.2 and 5.3

### 5.1 Lemma 5.2: PASS with repair R3

If `S_k` is the truth, `|S_k| ≤ B`, the promise gives (using `B ≥ h_k > L`,
so the audited lower bound `N*(B,L,2^{-t}) ≥ c_B B⁴t/L` for `B > L`
applies; `c_B` from `bounded-defect-all-lengths-506.md` §7, audited)
`n ≥ C_0 c_B h_k⁴ t/L`. The obstruction needs `n ≤ h_k/(8l2^t)`. Both
together imply

    C_0 c_B · t · 8l · 2^t · h_k³ ≤ L.        (*)

The audited proof derives `C_0 c_B t 8l2^t ≤ 1/L²` from `h_k ≥ L` and
declares it false once the product exceeds `1/4`. With the audited
constant `c_B ≈ 1.9×10^{-5}` (`1/c_B ≈ 52482`) and `C_0 = 1`, the product
at `t=3, l=2` is `≈ 0.0073 ≤ 1/4`, so that sufficient condition can fail.
**Repair R3:** use (*) with `h_k → ∞`: for fixed constants, (*) fails
once `h_k³ > L/(C_0 c_B t 8l2^t)`, and Theorem 3.3′ is free to take `k`
that large. So: there is no tuple `(k,B,n,t)` with `k` large satisfying
both the promise and the coupling bound; the obstruction family (for
large `k`) is excluded. Verifier block 7 checks this arithmetic with
`C_0c_B = 1/52500`, where the product is `7.3×10^{-3} ≤ 1/4` yet
`h ≥ 7` is already excluded at `L=2,t=3,l=2`. Note the audited §4 item 4
("hence `2n/h ≥ 1`") does not follow from `h⁴ ≤ nL/(ct)` alone (constants
and the regime `n ≫ L` matter); the audited verifier's block 4 asserts it
only on a finite grid with a weak disjunction. Lemma 5.2′ is (*) plus
"`k` large"; no other conclusion (in particular no existence of
promise-sound branches) follows.

### 5.2 Lemma 5.3: PASS

If `TV(q_S^{⊗n}, q_{S'}^{⊗n}) < 1-2^{1-t}`, the best test has maximum
error `(1-TV)/2 > 2^{-t}` (also for randomized tests). An estimator with
sup-error `≤ 2^{-t}` on `{|.| ≤ B}` induces such a test (declare `S` iff
the output is a rotation of `S`), with both errors `≤ 2^{-t}` since `S'`
is not a rotation of `S`. At `n ≥ N*` an estimator with sup-error
`≤ 2^{-t} + ε` exists for every `ε > 0` (infimum form; with the
least-`n` form the `ε` is unnecessary), giving
`TV ≥ 1-2(2^{-t}+ε)` for all `ε`, hence `≥ 1-2^{1-t}`. **PASS**, with that
one-sentence clarification. Note Lemma 5.3 is a statement about the
`n`-fold tensor law; it does not by itself give single-read separation
(see §6.4).

## 6. Proposition 5.4 and Remark 5.5 (packet Q3)

The audited proposition assumes `(O3)` (deterministic `O(L)`-per-read
evaluation of `q_g`), `|g| ≤ B` with `n ≥ CN*`, `C ≥ 1`, and the score
separation `E_{q_S} s_g ≤ E_{q_g} s_g - 1/4` for all non-rotation
`S` with `|S| ≤ B`, where `s_g = log q_g`. It accepts iff
`|T - E_{q_g}s_g| ≤ 1/8`. I audit the four load-bearing steps.

### 6.1 The range bound is false; Hoeffding step repairable only with added hypotheses

The audited proof uses `-log h_g - L log 60 ≤ s_g(y) ≤ -log h_g`. The
upper bound claims `q_g(y) ≤ 1/h_g`. This is false: for
`g = A^{99}C`, `L=3`, `q_g(AAA) = 166421/200000 ≈ 0.832 > 1/100`
(verifier block 8, exact). In general `q_g(y) ≤ (19/20)^L` only, so the
range is `R ≤ log h_g + L log 60`, not `L log 60`. Hoeffding then gives
exponent `n/(32R²)` (two-sided at `1/8`), and the audited continuation
fails twice more: (i) "`n ≥ C c_B B⁴t/L ≥ L³t`" drops the factor `c_B` —
with `C=1` the inequality is false (verifier block 7: `c_B = 1/1000`,
`B=L=10`, `t=3` gives `3 < 3000`); one needs `C c_B ≥ 1`, i.e.
`C ≥ 1/c_B ≈ 52482`, which is available in the composition (where `C` is
chosen large) but is not the stated `C ≥ 1`; (ii) the lower bound
`c_B B⁴t/L` is valid only for `B > L` — at `B = L` the scale is
`Θ(L(t+ln L))` and `n/R² = O(t/L)`, so the audited exponent `≥ 4t` fails
at `B=L` regardless of constants. **Repair R4** (corrected conditional
lemma): assume `B > L`, `n ≥ 512 R² (t+1) ln 2` with
`R = log|g| + L log 60` (this follows from `n ≥ CN*` when `C c_B` and
`L` are large enough: `B⁴/(L(log B + L log 60)²)` is increasing in `B`
for `B ≥ L`, so the worst case is `B ≈ L`, of order `L/(log 60)²`), and
accept with threshold `1/16` around an estimate of `E_{q_g}s_g` accurate
to `1/32` (see §6.2). Then Hoeffding gives both errors `≤ 2^{-t}` *under
the separation hypothesis*. The `B=L` case is not covered by this test
proof (Lemma 5.3 still gives pair separation there, but not via this
score).

### 6.2 The expectation `E_{q_g}s_g` is not shown computable in `O(h_g L)`

The audited proof asserts "(the expectation is computable in `O(h_g L)`
from the spectrum)". `E_{q_g}s_g = -H(q_g) = Σ_y q_g(y) log q_g(y)` sums
over all `4^L` words `y`; `(O3)` evaluates one term in `O(L)`, giving
`O(4^L L)` total, and no `O(h_g L)` exact algorithm is known or argued.
**FAIL as stated.** Repair options (neither in the audited note):
(a) add an explicit oracle hypothesis (O3b); or (b) Monte Carlo:
simulate `M` reads from the known candidate `g` (cost `O(ML)` to generate
plus score under `(O3)`), average; with `M = n` the estimation error is
`≤ 1/32` with probability `≥ 1-2^{-(t+1)}` exactly under the exponent
hypothesis of R4, at total `O(nL)` work. (b) is a genuine repair route
conditional on `(O3)`, but it must be stated and charged to the error
budget; the audited text does not do this.

### 6.3 The score-separation hypothesis is false in the intended generality

For `s_g = log q_g`, `E_{q_S}s_g - E_{q_g}s_g = -KL(q_S‖q_g) -
(H(q_S)-H(q_g))` (audited Remark 5.5's identity is correct). The
hypothesis requires this to be `≤ -1/4` for **every** non-rotation
`S` with `|S| ≤ B`. Counterexample (analytic): fix `L`, let
`B → ∞`, `g_B = A^{B-1}C`, `S_B = A^{B-2}C` (both in `C_506`: primitive
with singleton fibre — the spectrum graph is a chain of `(L-1)`-mers
`A^{L-1} → A^{L-2}C → … → CA^{L-2} → A^{L-1}` with loops only at
`A^{L-1}`, whose Euler circuits all spell `A^{j-1}C`; cf.
`bounded-defect-all-lengths-506.md` §7, audited). The §7 derivation gives
`KL(q_{S_B}‖q_{g_B}) ≤ 57Lv_5/((B-1)²B²) = O(L/B⁴)`. Pinsker gives
`TV = O(√L/B²)`, and entropy continuity under an optimal coupling,
`|H(p)-H(q)| ≤ h₂(TV) + TV·L ln 4`, gives `|H(q_S)-H(q_{g_B})| =
O(L^{3/2}/B²) + o(1)`. Hence the mean gap tends to `0` as `B → ∞`, and
is `< 1/4` for all large `B` — the hypothesis fails for the pair
`(S_B, g_B)`. Finite instance (verifier block 8, labelled floats,
`L=3`): at `B=200`, `KL = 4.0×10^{-8}` and the gap
`E_{q_g}s_g - E_{q_S}s_g = 2.7×10^{-4} ≪ 1/4`. Consequence: with threshold
`1/8` the test accepts the wrong candidate `g_B` on truth `S_B` with
probability → 1. This is not a gap that constants can fix: close pairs
have per-read gap `Θ_B(1)` shrinking with `B`, while the threshold is a
constant. A likelihood-ratio (pairwise) test works at this scale
precisely because its threshold is the midpoint of the two means, which
a length-blind self-check does not know. **The separation hypothesis
must be deleted as a route to a general self-check**; what remains open
is a statistic with a proved, `B`-scaled separation lemma (e.g. a
spectrum-count statistic, or a two-sided comparison against a computable
reference law as the audited remark gestures at). The audited note's
understatement "not implied by Lemma 5.3" should be strengthened to
"false for close pairs".

### 6.4 Remark 5.5's `KL ≥ 1/2` is a scaling error

Lemma 5.3 lower-bounds the *tensor* TV. Pinsker on the tensor law gives
`n·KL(q_S‖q_g) ≥ 2 TV(q_S^{⊗n},q_g^{⊗n})² ≥ 2(1-2^{1-t})²`, i.e.
`KL_single ≥ Θ(1/n)`, not `≥ 1/2`. (For the adjacent pair above,
`KL_single = O(L/B⁴)` at `n ≈ B⁴t/L`, consistent.) The entropy clause is
also one-signed: if `H(q_S) < H(q_g)` the entropy term *opposes* the KL
term. **FAIL.** Corrected sentence: "If `H(q_S) ≥ H(q_g)` the gap is
`-KL(q_S‖q_g)`, which at `n ≥ N*` is only guaranteed `≥ 2(1-2^{1-t})²/n`
per read — far below any constant margin."

### 6.5 `(O3)` and `|g| ≤ B`: assumed, correctly labelled

`(O3)` (`O(L)`-per-read exact evaluation of `q_g(y) =
60^{-L}h_g^{-1} Σ_x 57^{m_x(y)}`) is assumed in Proposition 5.4 and
labelled open in Remark 5.5; no evaluation is constructed in the
repository (the Chernoff selector of `middle-band3` uses the same
interface). Precision (finite-word evaluation of `log q_g` with total
error `o(1)` in `T`) is part of `(O3)` and is unstated; it should be
folded into the interface. `|g| ≤ B` is assumed; a length-blind branch
cannot check it (its output length is bounded by functions of `n,L`
such as the dispatch ceiling `U ≥ B`, which points the wrong way). The
audited remark's proposed purity check is not carried out. Both are
therefore **open obligations**, not proved inputs. Summary for Q3:

* proved (after repairs): Lemma 5.2 (exclusion arithmetic), Lemma 5.3
  (minimax separation), and the Hoeffding core of Proposition 5.4 under
  R4's explicit exponent hypothesis;
* assumed and open: `(O3)` (incl. precision), `|g| ≤ B`, expectation
  estimation (O3b/MC repair);
* assumed and **false**: constant score separation `1/4`;
* false as stated: `q_g ≤ 1/h_g` range bound, `n ≥ L³t` step, `O(h_gL)`
  expectation claim, `KL ≥ 1/2` remark.

## 7. The audited finite verifier

Re-run unchanged: passes (`66 blocks`). Blocks 1, 1b, 2 are sound finite
evidence (balanced/connected/singleton/primitive at `L=3` for `k=1..7`,
the `L=9` band instance with exact `K=12`, and exact TV distances
decreasing below `2|E|/h_k`). Block 1c (mixed segment) is sound and is
the finite analogue of the repaired uniqueness proof. Block 3 (coupling
identities) is correct arithmetic. Block 4 is **weak as stated**: its
key assertion is a disjunction (`H³ ≤ n/(ct)` OR `L > n/(ct)`) that
passes on grid points where the first disjunct fails, and the note's §4
item 4 draws "`2n/h ≥ 1`" from `h⁴ ≤ nL/(ct)` without the needed regime
hypotheses. Block 5 (disjoint `1/4`-balls) is correct arithmetic for
`t ≥ 3` but is evidence for a histogram test, not for Proposition 5.4's
score test as used in §5. None of this affects the analytical verdicts
above; the companion verifier of this audit re-checks blocks 1–3, 5, 6
equivalents independently and repairs block 4 (blocks 6–7) and the score
claims (block 8).

## 8. Corrected statements (summary)

* **Theorem 3.3′.** Let `L ≥ 2`, `g ∈ C_506` simple, `t ≥ 3` integer, and
  `q` any branch (any work, any coins) complete on `g` at `t` (some
  `B_0 ≥ |g|`, `n ≥ N_q(B_0,L,t)`). Then `q` violates all-input soundness
  (R0 reading) on some `S_k ∈ C_506` with `|S_k| → ∞` as the chosen `k`
  grows. In particular no certified branch in the sense of Definition 3.1
  has a qualifying simple truth in its home class; applied to the
  composition's interval home classes this refutes X8 unconditionally,
  X10 and X6 by the explicit simple truths of §3, and X7/X9 modulo the
  existence repair R2.
* **Definition P** (§4.1) replaces Definition 3.1 clause 1 for the
  composition; **Proposition X3′** (§4.2) is the selector under P, and
  the composition implication survives with the audited constant repairs
  plus `2^s ≥ k+1`.
* **Lemma 5.2′** is (*) of §5.1.
* **Proposition 5.4′ (conditional only).** Under `(O3)` incl. precision,
  expectation estimation to `1/32` in `O(nL)` (O3b or the MC repair),
  `|g| ≤ B`, `B > L`, the exponent hypothesis `n ≥ 512R²(t+1)ln2`
  (`R = log|g| + L log 60`), and the separation hypothesis, the score
  test with threshold `1/16` errs with probability `≤ 2^{-t}`. The
  separation hypothesis is false for close one-C pairs (§6.3), so
  Proposition 5.4′ does **not** yield a promise-certified branch; it maps
  exactly what a future self-check must replace.

## 9. Finite verifier of this audit

`python3 docs/research/verify_506_middle_band_certified_audit.py`:

```
block1 0011: shortest E len 2 A len 1 seg len 1
block2 L9 band: K=12, shortest E len 7 mixed E len 13 seg len 5
block3 Hamiltonian: L2 chord E len 2 L3 de Bruijn chord E len 2
block4 TV k=1..4: 12593/67500, 12593/121500, 12593/175500, 12593/229500
block5 R0 A^(L-1)C: simple singleton for L=2,3,5,10
block6 coupling: OK for t=3..12
block7 promise: product=7.314e-03 <=1/4 yet h>=7 excluded
block8 range: q_A99C(AAA)=166421/200000 > 1/100 (s_g <= -log h is false)
block8 separation (floats) B=50: KL=6.594e-06 E_gap=3.728e-03 < 1/4
block8 separation (floats) B=200: KL=3.972e-08 E_gap=2.667e-04 < 1/4
OK: middle-band certified audit checks passed (138 checks)
```

Finite checks are evidence for the listed instances only; the universal
statements are the arguments above.

## 10. Ledger

**Question.** Independently audit the certified middle-band note:
(1) Theorem 3.3 and the family `S_k` (Lemma 1.1, Lemmas 3.1–3.2, the
`f516d23` off-support step); (2) consequences for Definition 3.1, the
composition theorem and selector X3 under a promise restriction;
(3) Lemmas 5.2, 5.3 and Proposition 5.4 with `(O3)`, `|g| ≤ B` and score
separation — proved vs assumed.

**Result.** Theorem 3.3 is correct after repairs (probability reading;
excursion uniqueness proof; dichotomy path for every `v`, removing the
`h_g < 4^{L-1}` hypothesis; explicit completeness invocation): all-input
soundness is incompatible with completeness on any simple truth, for any
work budget, via primitive singleton-fibre `S_k` with
`‖q_{S_k}-q_g‖₁ ≤ 2l/h_k`. Definition 3.1 is therefore unusable for every
composition regime (R2 unconditional; R0/R4 by explicit simple truths;
R1/R3 modulo a random-word existence repair), not only R2. The
composition survives with promise-certified branches (Definition P):
the selector X3′ works by the same proof, invoking (P-sound) only at the
true parameters, with enlarged constants. Lemma 5.2 (repaired large-`k`
form) and Lemma 5.3 are proved. Proposition 5.4 fails as a usable
interface: its range bound, `C c_B` step, `B=L` case and `O(h_gL)`
expectation claim are false or unproved as stated, `(O3)` and `|g| ≤ B`
remain assumed/open, and the constant score-separation hypothesis is
false for close pairs (gap `→ 0`; `2.7×10^{-4}` at `B=200,L=3`).

**Epistemic class.** Independent analytical audit with exact finite
checks. The obstruction, promise exclusion and minimax separation are
analytical proofs (re-derived); existence of simple truths in R1/R3 is a
sketched union bound (repair R2); score counterexamples are an analytic
asymptotic (one-C pair, imported audited KL bound) plus finite exact/
float instances. No Lean, no new estimator, no lower bound on `N*`, no
milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; R0 probability reading;
imported audited results at their stated scopes (middle-band3 (O0) and
Lemma 1.4, middle-band4 Theorem 2.1, the `B>L` lower bound `c_B B⁴t/L`,
composition X1/X2/X4/X5 with the composition audit's repairs); `(O3)`,
`|g| ≤ B`, expectation interface and separation only inside the
explicitly conditional Proposition 5.4′.

**Evidence.** Audited note and verifier at `0647f45` (verifier re-run:
66 blocks pass); composition note and audit, middle-band3/4 notes and
audits on `origin/optimal-noisy`; this audit's verifier (138 checks,
output in §9); exact counterexamples `q_{A^{99}C}(AAA)=166421/200000`
and the `B=200` one-C gap.

**Failed approaches.** In the audited note: the `C^jAC^{k-j}` uniqueness
formula for mixed segments (replaced by excursions); the arbitrary-`v`
Lemma 3.2 (repaired by the chord dichotomy); the `h_k ≥ L` Lemma 5.2
argument (replaced by (*)); the `q_g ≤ 1/h_g` range bound and dropped
`c_B` (counterexamples above); `O(h_gL)` expectation computability;
constant-margin score separation (false for close pairs); tensor/single
Pinsker scaling in Remark 5.5. In this audit: an initial attempt to
treat the `B=L` score case as repairable by constants (rejected: the
exponent is `O(t/L)` there); quoting the audited verifier's block 4 at
face value (rejected: weak disjunction).

**Recommended next packet.** (i) Adopt Definition P in the composition
note (replace Definition 3.1 clause 1, restate X6–X10 in promise form,
apply the `k+1` and constant repairs) so the conditional theorem's
hypotheses are at least satisfiable in principle. (ii) For one regime
(R2 first, where completeness is proved), construct a self-check with a
proved `B`-scaled separation lemma and `O(nL)` work — candidates:
spectrum-count goodness-of-fit at the candidate length with a
`(candidate, data)` two-sided statistic, or the MC-expectation repair of
§6.2 combined with a *scaled* (not constant) margin derived from
Lemma 5.3 applied at ceiling `max(B,|g|)`; discharge or remove
`|g| ≤ B` via a purity certificate on recovered clusters. (iii) Decide
`(O3)`: exact `O(L)`-per-read `q_g` evaluation with finite precision, or
a replacement statistic (exact spectrum counts are `O(L)` per read and
may bypass `(O3)` entirely). (iv) Write the R1/R3 simple-cycle existence
bound in full if interval-form Xi refutations are wanted in the
composition ledger.

**Branch and commit.** `research/506-s49-mbsaudit-20261211`; verifier
commit `f15983e`, this note committed on the same branch (tip after this
note). Audited branch `research/506-s49-mbsound-20261211` untouched.
