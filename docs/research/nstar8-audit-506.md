# Independent audit of the cross-length (US) note (nstar8) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-ns8audit-20261211`. The auditor wrote neither the audited
note nor its verifier. Audited source, fetched from
`origin/research/506-s49-nstar8-20261211` at `d7b5f6e`:

* `docs/research/nstar8-cross-length-us-506.md`, with
  `docs/research/verify_506_nstar8.py`.

Context read first: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), and on
`origin/optimal-noisy` (base `5a0eec5`):
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
with [nstar5-audit-506.md](nstar5-audit-506.md),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with
[nstar7-audit-506.md](nstar7-audit-506.md),
[composition-506.md](composition-506.md) with
[composition-audit-506.md](composition-audit-506.md). The promise
composition was read on `origin/research/506-s49-compose2-20261211` at
`de7dcec` (`docs/research/composition2-promise-506.md`,
`docs/research/verify_506_composition2.py`).

Scope is exactly the #506 lock: `epsilon = 1/20` symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; primitive circular truths with
singleton own-length `L`-spectrum fibre, unknown length `L <= h <= B`,
`L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common
length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, with
worst-case word-RAM `O(nL)`. No other noise rate is considered, no Lean
formalization is claimed, and no milestone completion is asserted. The
audited branch was not edited.

Companion finite verifier (independent code; it imports neither the
shipped nstar8 verifier nor any other branch verifier):

    python3 docs/research/verify_506_nstar8_audit.py

It ends with `all checks passed (20 checks)`. Exact integer and `Fraction`
arithmetic is used for every structural or algebraic claim; float
logarithms only for census KL values, which are finite evidence.

## 0. Verdict summary

Notation as in the audited note: `lambda = 14/15`, `h < h'`,
`g = gcd(h,h')`, `h = g a`, `h' = g b`, `gcd(a,b) = 1`, `a < b`,
`unit = g/(h h')`, `m` the least order of a non-zero coordinate marginal of
`D = p_S - p_T`, `u_W(K)` the number of `K`-mers occurring exactly once in
`W`.

| # | Claim (nstar8) | Verdict |
| --- | --- | --- |
| 1 | Lemma A, via BEST: in the order-`(L-1)` de Bruijn multigraph every branching vertex has exactly two edge types, one of multiplicity 1; hence some `L`-mer is unique; segment decomposition | **PASS with stated repair** (R1): the branching form and `u_S >= 1` are correct and the BEST citation is used correctly; the clause "each out-branching vertex is the tail of exactly one multiplicity-1 segment" is false (counterexample `001`, `L = 2`) |
| 2 | Theorem 2: `KL >= (1/2)(28/31)^{2K} u_T(K)^2 g^2/(h^2h'^2)` | **PASS** (data processing, Pinsker, the `(28/31)` contraction and the tensor step are all in the valid direction; exact collapse and TV bounds reproduced on a census) |
| 3 | Theorem 3: `KL >= max{(M),(U)}` with `(M) = (1/2)(4lambda^2)^m g^2/(h^2h'^2)` | **PASS** (support lemma re-derived, exact marginal collapse, mass bound; no four-entry or convexity step) |
| 4 | Theorem 4: `(US)` on the spread + bounded-`m`/diameter subclass, one-`C` constant `c = 1/120` | **PASS with stated repairs** (R2, R3): the DV--Bennett algebra and constants check out; `Tsel` needs a shift when `min J > 0`, and `(S)` should name the law of `X` explicitly |
| 5 | Composition (a): Theorem 3.1' does not use cross-length `(US)` | **PASS** (checked against the composition2 text; `X5` items 1--4 only, item 5 open and unused) |
| 6 | Composition (b): a generic KL self-check at `B^4 t/L` would need `(US)` | **PASS** (necessary at the proved lower-bound scale; not sufficient, as the note itself says) |
| 7 | Composition (c): length-first estimation is equivalent to cross-length discrimination | **PASS with stated qualification** (R4): the necessary direction is rigorous; the converse needs a union bound not supplied by `(US)` alone |
| 8 | Labels: float-log census as evidence, `(US)` as open | **PASS** |

No claim of the audited note is a **FAIL**. The audited note's own verifier
passes unchanged (`all checks passed (29 checks)`), run as a consistency
check only.

## 1. Lemma A (BEST theorem)

### 1.1 The proof chain

Let `S` be primitive of length `h`, `L <= h`, with singleton own-length
`L`-spectrum fibre, and `G_S` its order-`(L-1)` de Bruijn multigraph (edges =
occurring `L`-mers, multiplicity = count). The identification
"same `L`-spectrum = Eulerian circuit of `G_S`" is correct: the `h` windows
of a word of length `h` are the edges of a closed Eulerian trail, and
conversely a trail read from any start gives a word with that spectrum.
Singleton fibre gives one rotation class; primitivity gives `h` distinct
linear rotations.

**BEST citation.** The standard theorem says that in a strongly connected
Eulerian digraph the number of Eulerian circuits (cyclic edge-instance
sequences) is `T_r * prod_v (outdeg(v)-1)!`, where `T_r` is the number of
arborescences directed toward `r` and loops count in `outdeg`. Fixing a
first edge instance `e*` chooses one linear representative per cyclic
circuit, so "circuits starting with `e*`" also equals
`T_r * prod_v (outdeg(v)-1)!`. This is exactly how the note uses it
(`G_S` is connected Eulerian, hence strongly connected on its edges). The
citation is correct, including the loop convention: loops contribute to
`outdeg` in the factorial but never lie in an arborescence.

**The count.** A type word starting at `r` with first type `e0` has
`(prod_e m_e!)/m_{e0}` instance labellings with the first instance fixed;
singleton fibre plus primitivity says the type words are exactly the
`m_{e0}` rotations of `S` at occurrences of `e0`. Cancelling gives

    T_r * prod_u (outdeg(u)-1)! = prod_e m_e!.        (*)

The arborescence argument then gives `T_r >= prod_{u != r} m_{e_u}` for one
fixed underlying simple arborescence, and every factor
`m_{e_u} F_u` (and `F_r`) is a positive integer, so all are `1`. This forces
the root to have two types `(1, d_r-1)` and every other branching vertex to
have two types with the chosen one of multiplicity `1`. Reversal gives the
incoming statement. The factorial inequality
`prod m_i! <= (S-1)!` for `k >= 2` parts is correct (merge two parts using
`a! b! <= (a+b-1)!`), with equality only for two parts one of which is `1`;
the stronger `prod m_i! <= (S-k+1)!` is also correct.

**Case 1** (one outgoing type at every vertex): connectedness gives one
simple cycle, balance forces all multiplicities equal, primitivity forces
the common value `1`. Correct (the one-vertex loop case is primitive only at
`h = 1`, outside `h >= L >= 2`).

The finite census in the audited verifier (42 and 65 binary classes at
`L = 2,3`, 640 DNA classes at `L = 2`) is reproduced by my independent
enumeration, which additionally extends it to binary `h <= 10`,
`L = 2,3,4` (51, 86, 165 classes) and DNA `h <= 6`, `L = 2,3`
(640, 942 classes). I also checked the BEST identity `(*)` with `T_r` by an
exact directed Matrix-Tree determinant on 79 binary singleton words. Both
pass.

### 1.2 Repair R1: the segment clause

The note says (Lemma A(3)):

> each out-branching vertex is the tail of exactly one multiplicity-1
> segment.

This is false. Counterexample: `S = 001`, `L = 2` (primitive, singleton
fibre). The order-1 de Bruijn graph has edges `00` (loop at `0`),
`01` (`0 -> 1`), `10` (`1 -> 0`), all of multiplicity `1`. The vertex `0`
is out-branching with two outgoing types, both of multiplicity `1`. The
segments are `[00]` and `[01,10]`, both multiplicity `1`, both starting at
`0`.

Corrected statement:

> each out-branching vertex is the tail of **at least one**
> multiplicity-`1` segment; the number of multiplicity-`1` segments it
> starts is `1` when its total outdegree is at least `3`, and `2` when its
> total outdegree is `2`. In particular `u_S >= 1` (indeed
> `u_S >=` the number of out-branching vertices).

The repair does not touch case 1, the branching form (Lemma A(2)), or the
conclusion `u_S >= 1`: every out-branching vertex has at least one
multiplicity-`1` outgoing type, and distinct tails start distinct segments.
The claim "multiplicity-`1` segments are exactly the unique `L`-mers"
remains correct: segments have constant multiplicity by balance at
`(1,1)`-vertices, so a unique edge and its whole segment are multiplicity
`1`, and conversely.

## 2. Theorems 2 and 3

### 2.1 Theorem 2

The chain is

    KL(q_S||q_T) >= KL(K^{tensor K} P_S^{(K)} || K^{tensor K} P_T^{(K)})
                  >= (1/2) ||K^{tensor K} D^{(K)}||_1^2
                  >= (1/2) (28/31)^{2K} ||D^{(K)}||_1^2
                  >= (1/2) (28/31)^{2K} u_T(K)^2 unit^2.

Every step is in the valid direction: data processing (marginalizing the
read), Pinsker, and the lower l1 bound. The contraction constant is exact:
`K^{-1} = (15/14) I - (1/14) Pi` and every column of `|K^{-1}|` sums to
`59/56 + 3/56 = 31/28`, so `||K v||_1 >= (28/31) ||v||_1` for signed `v`;
the `1 -> 1` norm of a Kronecker product is the product of the norms.
Proposition 4.1 is correct: for `w` unique in `T` with `s = n_S(w)`,
`|s/h - 1/h'| = unit |s b - a| >= unit` because `s b = a` is impossible for
`s >= 0`, `b > a >= 1`; summing over disjoint unique `w` gives the bound.
For `w` unique in `S` the difference is `unit |b - t a|`, non-zero when
`a > 1`. If `D^{(K)} = 0` then `u_T(K) = 0` (and `U_S(K)` is empty when
`a > 1`), so the bound is never applied with a positive right side and a
zero left side.

### 2.2 Theorem 3

**Support lemma.** I re-derive it by a shorter induction than the Fourier
slicing cited from nstar6: write a signed measure `mu` on `Sigma^m` as
`sum_a mu_a tensor delta_a` over the last coordinate. Each slice `mu_a` has
all marginals of order `< m-1` zero. If only one slice is non-zero, the
marginal of `mu` on the first `m-1` coordinates is `mu_a`, which must
vanish, contradiction. So at least two slices are non-zero, each has
support `>= 2^{m-1}` by induction, and `|supp mu| >= 2^m`; the base `m = 1`
is total mass zero plus non-zero. This holds over any finite alphabet, no
group structure needed.

**Collapse.** For `|J| = m` with `D_J != 0` and `D` of total mass zero with
all lower marginals zero, expanding `K^{tensor m}` in `Pi_T` leaves only
`lambda^m D_J`, because `Pi_T D_J` is a lower marginal for `T != J` and the
total mass times uniform for `T = J`. Correct.

**Mass.** Entries of `D_J` are integer multiples of `unit`, and
`|supp D_J| >= 2^m`, so `||D_J||_1 >= 2^m unit`. Then Pinsker gives

    KL >= (1/2) lambda^{2m} ||D_J||_1^2
        >= (1/2) (4 lambda^2)^m g^2/(h^2 h'^2).

The corollaries follow (`m = 1`: `2 lambda^2 g^2/(h^2h'^2)`; `m >= 2`,
`g >= 2`: `>= 32 lambda^4/B^4`), and at `m = 2` this is exactly the audited
nstar5 `k* = 2` bound `8 lambda^4 g^2/(h^2h'^2)`.

**No four-entry and no convexity step.** The proof uses one exact marginal
and Pinsker; it never claims four non-zero entries of a tensor (the step
that the nstar5 audit rejected) and never bounds the KL of a mixture by an
average (the step that the nstar4 audit rejected). The note explicitly
records both as failed approaches.

**Finite check.** My independent census covers cross-length binary pairs
with `h' <= 9` at `L = 2,3,4` (738, 1691 and 4087 pairs). For every pair it
checks, with exact `Fraction` arithmetic, `|supp D_J| >= 2^m`, that entries
are multiples of `unit`, and the exact collapse
`K^{tensor m} D_J = lambda^m D_J`; it checks `(M)` and `(U)` at every
`K <= L` against float KL, and the exact TV bounds of Proposition 4.1. All
pass. The witness `000111`/`00001111` at `L = 2` is also checked: exact-log
`KL = 0.013655...` is below the unqualified `2 lambda^4/h'^2` but above
`(M)`.

## 3. Theorem 4

**DV--Bennett.** From `KL(P||Q) = sup_f {E_P f - log E_Q e^f}` and
`f = t(G - E_Q G)`, Bennett's mgf bound gives
`KL >= t Delta - sigma^2 t^2` for `0 <= t M <= 1`. Maximizing over
`[0, 1/M]` gives `min(Delta^2/(4 sigma^2), sigma^2/M^2)`; if the
unconstrained optimum is outside, the value at `1/M` is
`(Delta M - sigma^2)/M^2 > sigma^2/M^2`. The interval version follows
because `min(a/s, s/b)` is at least `min(a/s_up, s_low/b)` on
`[s_low, s_up]`. Correct.

**Constants.** With `n = |Tsel| >= L/(2(D0+1))`,
`Delta >= n (2lambda)^m unit/2`, `sigma^2 in [n 60^{-M0}/2, n(C1+1/4)]`
and `M = n`, the two terms give

    L lambda^2/(8(D0+1)(C1+1/4) B^4)   and   (60^{-M0}/2) L/B^4,

and the `L < 2D0+2` case follows from `(M)`. Hence
`c = min{lambda^2/(D0+1), lambda^2/(8(D0+1)(C1+1/4)), 60^{-M0}/2}`. At
`(M0,D0,C1) = (1,0,1)` this is `1/120`. Conditional variances are in
`[n 60^{-m}/2, n/4]` because `phi(1-phi) >= 60^{-m}/2` on
`[60^{-m}, 1-60^{-m}]`. All correct.

**Repairs.**

* R2: `Tsel = {0, D0+1, ...} intersect [0, L-1-diam(J)]` assumes
  `min J = 0`. If `min J = j_0 > 0`, the translate `J + t` leaves the read at
  the top end. Repair: use `Tsel = {t in Z : J+t subseteq [0,L-1]}`
  (enumerated as `t = -j_0 + i(D0+1)`); its size is at least
  `(L-diam(J))/(D0+1) - 1 >= L/(2(D0+1))` for `L >= 2(D0+1)`, so every use of
  `n` is unchanged. (Simply shifting to `J - j_0` is not a repair: that
  marginal need not be non-zero.)
* R3: `(S)` writes `Var_{X uniform on T}`. It is used as the variance of
  `E[F1|X]` when `X` is uniform on the `h'` positions of `T` (law of total
  variance for the `T`-read). Stating the law explicitly removes the
  ambiguity.

**Finite check.** For one-`C` instances `h = 8,10,11,20`, `L = 2,3,4`, exact
moments give `Var(E[F|X]) <= L` (so `C1 = 1`), `sigma^2 >= (59/3600)L`, and
float `KL` above the DV bound (e.g. `h = 20`, `L = 4`:
`Var = 0.1343`, `KL = 1.984e-4 >= 9.598e-5`). This is a check of instances
only; the theorem itself is the analytical DV argument, conditional on
`(S)`.

Theorem 4 is **not** a uniform `(US)` theorem: `c` depends on
`(M0,D0,C1)`. The note says so and uses it only as a subclass statement /
necessary-condition analysis. That is the correct epistemic level.

## 4. The composition claim

Checked directly against `composition2-promise-506.md` at `de7dcec`.

**(a) Theorem 3.1' does not need cross-length `(US)`: PASS.**
Theorem 3.1' assumes `X1'`, `X2'`, `X4`, `X5` items 1--4 and
`X6'`--`X10'`. Its yardstick uses are `X5(2)` (the lower bound
`N* >= c_B B^4 t/L`, inside `X1'(3)`), `X5(1)` (monotonicity), `X5(4)` (the
`B = L` gate), and `X2'(c)` (the `N*` stability factor `125`). None of these
is pair separation; `X3'` is the promise selector. `X5` item 5
(`N* <= C B^4 t/L`) is explicitly OPEN and unused. The note's reading is
accurate.

**(b) A generic KL self-check at `B^4 t/L` would need `(US)`: PASS.**
For a candidate `g` that is not a rotation of `S`, a likelihood-ratio check
between `q_g` and `q_S` has error exponent `n KL(q_S||q_g)` (Stein). At
`n ~ B^4 t/L` this is at least `c t` for every candidate exactly when
cross-length `KL >= c' L/B^4`. Same-length candidates are already covered
by the audited nstar6 bound `8 lambda^4/h^2 >= 8 lambda^4/B^2`, whose
exponent at that `n` is `>= 8 lambda^4 B t/L >= 8 lambda^4 B t`, far above
`t`. Since `N* >= c_B B^4 t/L`, this is the worst case. This is a
*necessary* condition, not a sufficient one: a union bound over `~4^B`
candidates would need `t` comparable to `B`, as the note itself says in
part (a). The note's phrasing "would need" is therefore right, and its
"even if `(US)` held it would not by itself give item 5" is right too.

**(c) Length-first estimation: PASS with qualification R4.**
The two-point argument is rigorous: if `KL(q_S||q_T) = o(L/B^4)` along a
sequence of cross-length pairs, then at `n ~ B^4 t/L` we have
`n KL -> 0`, hence `TV -> 0` by Pinsker, while any estimator with error
`<= 1/8` for both truths would force `TV >= 3/4`. So no estimator, length
first or otherwise, can do the first step at the competitive scale without
cross-length separation. The dispatch `U` is a function of `n` alone, not a
read-based length estimate, as stated.

Qualification: "equivalent" should read "requires at its first step", not
"equivalent". Cross-length separation at `L/B^4` is necessary for exact
length estimation at `n ~ B^4 t/L`; it is not sufficient by itself, since a
length estimator must also union-bound over all candidate lengths and all
truths of each length, which `(US)` alone does not supply. What is exact is
the pairwise discrimination scale.

The further statements are consistent: with only `KL >= c/B^4` the same
pairwise step works at `n ~ B^4 t` (not the competitive scale unless
`N*` is larger by a factor `L`, which is open); at `B = L` the sharp
`N*(L,L) = Theta(L(t+ln L))` makes `B^4 t = L^4 t` non-competitive outright
(a fact I check for `L = 40..1000` against the audited upper bound
`15000 L(t+ln L)`). A counterexample to `(US)` would raise `N*` along that
sequence and would leave Theorem 3.1' itself unaffected.

## 5. Labels and evidence

`(US)` is stated as OPEN in the summary table, in Section 1 and in the
ledger, with no counterexample found. Float-log values (census minima
`5.336`, `6.701`; family ratios `5.47`, `55.7`, `110.5`, `140.6`) are
explicitly labelled finite evidence, not proof, and the final uniform
question is not claimed. The `c = 5` value is labelled a conjecture. No Lean
claim and no milestone completion is made. The audited note's claim
"no family with ratio tending down" is a statement about tested families
only, and is labelled as such. **PASS**.

The note also correctly treats nstar7 as unverified (even though an audit
now exists on `origin/optimal-noisy`) and in any case does not rely on it:
`(M)` at `m >= 2` dominates `8 lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)`.

## 6. Consolidated repairs

| # | Location | Repair |
| --- | --- | --- |
| R1 | Lemma A(3) | "exactly one multiplicity-1 segment" -> "at least one; exactly one iff total outdegree `>= 3`, two if outdegree `= 2`"; counterexample `001`, `L = 2` |
| R2 | Theorem 4 | define `Tsel = {t : J+t subseteq [0,L-1]}` (the displayed set assumes `min J = 0`) |
| R3 | Theorem 4 | state `(S)` for `X` uniform on the `h'` positions of `T` |
| R4 | Sec. 8, part 3 | "equivalent" -> "necessary at its first step; sufficiency needs a union bound over lengths and truths" |
| R5 | Sec. 8, part 1 | `X5(1)` and `X5(4)` are also used by Theorem 3.1'; the point is that none is pair separation, not that item 2 is the only yardstick use |

None of R1--R5 changes a proved bound or a conclusion of the audited note.

## 7. Finite verifier

`verify_506_nstar8_audit.py` (independent; standard library only) checks:

1. the channel constants `lambda = 14/15`, `4 lambda^2 > 1`,
   `8 lambda^4 = 307328/50625`, and `||K^{-1}||_{1->1} = 31/28` exactly;
2. the Lemma A census with branching form, `u_S >= 1`, and the corrected
   segment bookkeeping (binary `h <= 10`, `L = 2,3,4`; DNA `h <= 6`,
   `L = 2,3`), plus the explicit `001` counterexample to the original
   segment clause;
3. the BEST identity `T_r * prod(outdeg-1)! = prod m_e!` (singleton fibre)
   with `T_r` by exact directed Matrix-Tree determinant on 79 binary words;
4. the cross-length census at `L = 2,3,4` (`h' <= 9`): support `>= 2^m`,
   `unit` divisibility, exact marginal collapse, exact Proposition 4.1 TV
   bounds, and `(M)`, `(U)` against float KL;
5. the witness `000111`/`00001111`: the unqualified nstar5 `k* = 2` bound
   fails while `(M)` holds;
6. Theorem 4 one-`C` instances (exact moments, `(S)` with `C1 = 1`,
   DV bound), the `1/120` constant, and the conditional-variance bounds;
7. the composition arithmetic: the `ceil(t)` counterexample, the exponent
   bookkeeping at `n = B^4 t/L` (`ct` versus `ct/L`), the two-point
   Pinsker implication, and the non-competitiveness of `B^4 t` at `B = L`.

## Ledger

* **Question.** Is the nstar8 note correct on (1) Lemma A via BEST, (2)
  Theorems 2/3 and their contraction/tensor steps, (3) Theorem 4 and
  `c = 1/120`, (4) the composition claims, and (5) its evidence labels?
* **Result.** Yes, with repairs R1--R5. Lemma A's branching form,
  `u_S >= 1` and the BEST use are correct; its segment sentence is false as
  written (R1, counterexample `001`). Theorem 2 and Theorem 3 are correct,
  with no four-entry or convexity step. Theorem 4 is correct conditional on
  `(S)`, with the `Tsel` shift and the law of `X` made explicit (R2, R3).
  Theorem 3.1' indeed does not use `(US)`; a generic KL self-check at
  `B^4 t/L` needs it; length-first estimation needs it at its first step
  (R4). Labels are correct.
* **Epistemic class.** Independent audit of analytical lemmas/theorems;
  exact finite computations for the census, collapse, TV and BEST checks;
  float-log values only as labelled evidence. No Lean claim, no new lower
  bound, no milestone completion.
* **Assumptions.** Exactly `epsilon = 1/20`; #506 singleton-fibre primitive
  circular truths; `L <= h < h' <= B`, `L >= 2`; common read length `L`;
  oriented uniform-start reads; the composition interface Definition P as
  in the audited composition2 note.
* **Evidence.** The audited note and verifier at `d7b5f6e`; the
  composition2 note at `de7dcec`; the context notes and audits on
  `origin/optimal-noisy` at `5a0eec5`; `verify_506_nstar8_audit.py`
  (`all checks passed (20 checks)`).
* **Failed approaches.** The note's original segment sentence (refuted by
  `001`); applying `(S)` to `Tsel` without shifting `J`; reading
  "equivalent" for length-first estimation as a proved converse; checking
  BEST on non-primitive or non-singleton words (the fibre may contain an
  imprimitive class, so "linear words = rotations" fails).
* **Recommended next packet.** Either prove the spread hypothesis `(S)`
  from Lemma A's corrected segment structure, or exhibit a clustered family
  in the exact missed class of Sec. 6.3; in parallel, a generic
  promise-sound self-check with a B-scaled separation lemma remains the
  shared open obligation of the composition (and is where `(US)` would be
  consumed).
* **Branch and commit.** `research/506-s49-ns8audit-20261211`; this note
  and `verify_506_nstar8_audit.py` are committed on it (first commit
  `1bd6fa1`, with the R2 wording repair in the following commit).
