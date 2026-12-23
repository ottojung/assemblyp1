# O2 coverage obstruction: full-span `WSpan` statistics whose laws coincide on a home-class pair (#506, X8'/E13, exactly `epsilon = 1/20`)

Status: **research note, boundary/obstruction only.** Session 51, 2026-12-23,
branch `research/506-s50-o2coverage-20261223`, based on
`origin/optimal-noisy` at `8d000a9e`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **No full-read certificate is
constructed; `(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2` and
milestone 2 remain open.** This note contains **no NOTE line and no gap-map
entry**: the `O2`/`E13` leaf is not upgraded, and `m2-gap-map-506.md` is not
modified.

This note answers option (2) of the post-`wspanobstr` recommendation recorded
in [x10-o2-wspanobstr-506.md](x10-o2-wspanobstr-506.md) §Ledger (audited in
[x10-o2-wspanobstr-506-review.md](x10-o2-wspanobstr-506-review.md), repairs
R-O2WO-1..7): a **coverage obstruction**, i.e. a home class containing two
distinct truths on which a given full-span `WSpan` statistic has identical
laws, which rules out a branch without contradicting the no-information
theorem (Theorem 4.1 there).

It builds only on repaired/audited forms of
[x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) /
[x10-o2-llrsuper-506-review.md](x10-o2-llrsuper-506-review.md)
(R-O2LS-1..5), [x10-o2-fullspan-506.md](x10-o2-fullspan-506.md) /
[x10-o2-fullspan-506-review.md](x10-o2-fullspan-506-review.md)
(R-O2FS-1..2), [x10-o2-wspanobstr-506.md](x10-o2-wspanobstr-506.md) /
[x10-o2-wspanobstr-506-review.md](x10-o2-wspanobstr-506-review.md)
(R-O2WO-1..7), [r2-open-506.md](r2-open-506.md) /
[r2-open-audit-506.md](r2-open-audit-506.md) (R1-R4),
[r2-full-506.md](r2-full-506.md) / [r2-full-audit-506.md](r2-full-audit-506.md)
(R1-R10) and [r2-mass-506.md](r2-mass-506.md) /
[r2-mass-audit-506.md](r2-mass-audit-506.md). Agreement among notes does not
promote a claim to a stronger epistemic class.

Controlling scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[verify_506_x10_o2_coverage.py](verify_506_x10_o2_coverage.py) (standard
library only; exact integer/`Fraction` arithmetic; no floating point in any
assertion; the only randomness is fixed-seed words and factor tables; `187`
checks, about `1` s and `30` MB peak; the check count is pinned inside the
script).

## 0. Verdict

| Deliverable | Status |
|---|---|
| Precise coverage obstruction (home class with two truths, identical observables-law, branch ruled out) | **YES, for `Z`-observing interfaces** (Theorem 2.4 with Lemma 2.3), instantiated on explicit full-span `WSpan` members (Theorems 4.1-4.3, 4.5). |
| Exact property of the observable that carries the obstruction | **YES** (Theorem 5.1): per-candidate law identity `law(Z(C,.)|q_{g1}) = law(Z(C,.)|q_{g2})` for every queryable `C`; equivalently the home class must be `Z`-separating. |
| Which `WSpan` statistics escape | **YES** (Theorem 5.2): the full-span raw-read member `Z_rd(C,Y) = Y` and the true LLR `ell` escape every pair with `q_{g1} != q_{g2}`; the equality-count member is obstructed on every pair. So no class-level coverage obstruction of `WSpan(E)` or `WSpan_full(E)` exists. |
| Contradiction with `wspanobstr` Theorem 4.1 (no information obstruction) | **NONE** (§6): the obstructed members have zero information for the observable between the two truths, while the class still contains separating members. |
| `O2` closed | **NO.** No `(P-complete)`/`(P-sound)` branch, no certificate, no `O(nL)` package, no upgrade of `E13`. |

Epistemic reading: the note proves a coverage schema and its exact boundary.
It is a statement about stated interface classes and about the observable
algebra of `WSpan` members; it is not a lower bound for general `O(nL)`
algorithms and it does not obstruct the true LLR.

## 1. Setting and imports (audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, so
`K(a,b)` depends only on whether `a = b`. `Sigma = {A,C,G,T}`.
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton;
a circular word is a rotation class `[S]`, and `[S] != [T]` means that `S` is
not a rotation of `T`. For one read

```
q_S(y) = (1/h) sum_{x in Z_h} prod_{i=0}^{L-1} K(S_{x+i}, y_i),   y in Sigma^L.
```

`N*`, Definition V (the fixed deterministic `O(nL)` verifier `VERIFY_u`) and
Definition P (`(P-complete)` on a home class `H_q`, `(P-sound)` against every
`S in C_506` with `|S| <= B`) are as in
[composition3-promise-506.md](composition3-promise-506.md) §1, §1.2, §3.2
(audited). `R2_open` is as in [r2-open-506.md](r2-open-506.md) §1.2
(audited).

`WSpan` members are Definition 2.1/2.3 of
[x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) (audited, R-O2LS-1..5): a
member is a pair `(F, Agg)` and

```
Z(g,Y) = Agg( F(g[0..L),Y), F(g[1..L+1),Y), ..., F(g[h_g-1..h_g-1+L),Y) ),
```

with `F` an arbitrary fixed function of the whole length-`L` window and the
read, `Agg` an arbitrary fixed aggregator of the cyclic argument sequence.
`WSpan_full(E)` is the sub-class of span exactly `L` (Definition 2.1: the
smallest `r` such that every window value is a function of `g[x..x+r)` and
`Y` is `r = L`).

Imported audited facts, used only in their repaired forms:

- **(R2-pair).** `S_L = v_L AC v_L GT v_L CA` and `T_L = v_L GT v_L AC v_L CA`
  lie in `C_506 cap R2_open` at `L = 400`, `h = 1200`, with `v_400` the
  `398`-mer `V_BLOCK` ([r2-mass-506.md](r2-mass-506.md) Theorem 4.2 +
  [r2-open-506.md](r2-open-506.md) Theorem 2.1; audited). At `L = 1000`,
  `h = 3000`, `v_1000` is `random.Random(506).choices("ACGT", k = 998)`; the
  same construction is the second explicit instance of
  [r2-full-506.md](r2-full-506.md) Theorem 4.1, and the structural facts
  below are recomputed there and here, but its `C_506` membership is **not**
  re-proved in this note (the singleton-fibre argument of r2-mass is stated
  at `L = 400`).
- **(Profile equality.)** `N_k(S_L) = N_k(T_L)` as `k`-mer multisets for
  every `k <= L-1` (r2-mass Theorem 4.2, audited).
- **(Sub-read blindness.)** If `N_{k0}(S) = N_{k0}(T)`, `k0 <= h`, then for
  every finite set of read positions of extent `E <= k0` the joint law of
  the letters is the same under `S` and under `T`
  ([r2-open-506.md](r2-open-506.md) Lemma 3.1, repaired statement,
  audited).

## 2. The coverage obstruction schema

### 2.1 `Z`-observing branches

**Definition 2.1 (`Z`-observing branch).** Let `Z` assign a value `Z(C,Y)` to
every candidate word `C` and read `Y`. A branch `q = (H_q, N_q, out_q)` is
`Z`-*observing* if its output is a deterministic function of its coins and of
the sequence

```
(C_1, Z(C_1,Y_1)), ..., (C_n, Z(C_n,Y_n)),
```

where the candidate `C_j` queried on read `j` is chosen adaptively from the
earlier pairs and the coins. This is an interface restriction in the same
sense as the sub-read class of [r2-open-506.md](r2-open-506.md) Definition
3.1: it constrains what the whole interface may see, not the truth.

**Definition 2.2 (`Z`-law blindness).** For truths `g1, g2` and a bound `B`,
`Z` is `(g1,g2)`-*law-blind up to* `B` if for every word `C` with `|C| <= B`

```
law( Z(C,Y) : Y ~ q_{g1} )  =  law( Z(C,Y) : Y ~ q_{g2} ).
```

**Lemma 2.3 (law transfer; proved here).** *If `Z` is `(g1,g2)`-law-blind up
to `B` and `q` is `Z`-observing with every queried or output word of length
at most `B`, then for every `n >= 1` the law of `out_q`'s output is the same
under `Y_1..Y_n ~ q_{g1}^{tensor n}` and under `q_{g2}^{tensor n}`.*

*Proof.* Condition on the coins. By induction on `j`, the joint law of
`((C_1,Z_1),...,(C_j,Z_j))` is the same under both truths: `C_{j+1}` is a
function of the past, and given the past the conditional law of
`Z_{j+1} = Z(C_{j+1}, Y_{j+1})` is the law of `Z(C_{j+1},.)` under `q_{g_i}`,
which is the same for `i = 1, 2` by Definition 2.2 (the reads are iid and
independent of the past). The output is a function of the final transcript.
Averaging over the coins concludes. `[]`

**Theorem 2.4 (coverage obstruction; proved here).** *In the setting of
Lemma 2.3, let `g1, g2` be distinct rotation classes with
`B >= max(|g1|,|g2|)`, let `u >= 3` and let
`n >= max(N_q(B,L,u), C_0 N*(B,L,2^-u))`.
1. If `g1, g2 in H_q`, then `(P-complete)` fails for at least one of
   `g1, g2` at `(B,u,n)`.
2. If `g1 in H_q` and `g2 in C_506` (not necessarily in `H_q`), then `q` is
   not promise-certified at `(B,u,n)`.

*Proof.* Let `D` be the common output law of Lemma 2.3 and let `E_i` be the
event "the output is a pair whose word is a rotation of `g_i`". By
Definition V every returned pair is verified, so `E_i` is also the event
"the output is a verified certificate for a rotation of `g_i`". Since
`[g1] != [g2]`, a word cannot be a rotation of both, so `E_1 cap E_2 = empty`.

1. `(P-complete)` at `g_i` requires `D(E_i) >= 1 - 2^-u`. Hence
   `1 >= D(E_1) + D(E_2) >= 2 - 2^{1-u}`, which forces `2^{1-u} >= 1`,
   i.e. `u <= 1`.
2. `(P-complete)` gives `D(E_1) >= 1 - 2^-u`. Under the truth `g2`, the same
   `D` is the output law, and on `E_1` the output is a verified certificate
   for a rotation of `g1`, which is not a rotation of `g2`. Since
   `g2 in C_506` and `|g2| <= B`, `(P-sound)` at `g2` bounds this probability
   by `2^-u`. Hence `1 - 2^-u <= 2^-u`, i.e. `2^-u >= 1/2`, `u <= 1`. `[]`

Item 1 uses `(P-complete)` at both truths only and no `(P-sound)`; item 2 uses
`(P-complete)` at one truth and `(P-sound)` at the other, exactly as in the
sub-read obstruction of [r2-open-506.md](r2-open-506.md) Theorem 3.2. Item 2
is the stronger form: the home class need contain only one of the two
law-blind truths. The two-point conclusion is the `WSpan` analogue of
[x10-k16-506.md](x10-k16-506.md) Theorem A.

## 3. Three mechanisms producing the law identity

### 3.1 Mechanism A: read-symmetry blindness

**Theorem 3.1 (read-symmetry blindness; proved here).** *Let `rho` be a
bijection of `Sigma^L` with `q_{rho g}(rho y) = q_g(y)` for every truth `g`
and read `y`, where `rho g` is the corresponding word symmetry. If the
`WSpan` member `Z` satisfies `Z(C, rho Y) = Z(C,Y)` for every `C` and `Y`,
then `Z` is `(g, rho g)`-law-blind up to every `B`.*

*Proof.* `Y' ~ q_{rho g}` iff `rho^{-1} Y' ~ q_g`; hence

```
law( Z(C,Y') : Y' ~ q_{rho g} ) = law( Z(C, rho Y) : Y ~ q_g )
                               = law( Z(C,Y)  : Y ~ q_g ).  []
```

The two channel symmetries used below are proved here:

**Lemma 3.1 (reversal).** *For every circular word `g` and read `y`,
`q_{rev g}(rev y) = q_g(y)`, where `rev` reverses the read and the circular
word.*

*Proof.* Expanding the definition and substituting `j = L-1-i` in the
product gives `q_{rev g}(rev y) = (1/h) sum_x prod_j K(g_{h-L-x+j}, y_j)`.
The map `x |-> (h-L-x) mod h` is a bijection of `Z_h`, so the sum is
`h q_g(y)` up to the factor `1/h`. `[]`

**Lemma 3.2 (letter permutation).** *For every permutation `pi` of `Sigma`
and every `g`, `y`: `q_{pi g}(pi y) = q_g(y)`.*

*Proof.* `K(pi a, pi b) = K(a,b)` because `K` depends only on the equality
of its arguments, and `pi` preserves equality. Term by term. `[]`

### 3.2 Mechanism B: sub-read read dependence

**Theorem 3.2 (sub-read mechanism; proved here from the audited blindness).**
*Let `g1, g2` be circular words of equal length with
`N_{L-1}(g1) = N_{L-1}(g2)`. Suppose `Z(C,Y) = Z_0(C, phi_C(Y))`, where for
every `C`, `phi_C(Y)` depends only on the letters of `Y` in one interval of
length at most `L-1` (the interval may depend on `C`). Then `Z` is
`(g1,g2)`-law-blind up to every `B`.*

*Proof.* Fix `C`. The interval `I_C` has extent `<= L-1`, so by the imported
audited sub-read blindness the law of `phi_C(Y)` is the same under `q_{g1}`
and `q_{g2}`; applying the fixed map `Z_0(C,.)` gives the claim. `[]`

### 3.3 Mechanism C: read-independent values

**Theorem 3.3 (deterministic mechanism; proved here).** *If `Z(C,Y) = f(C)`
does not depend on `Y`, then `Z` is `(g1,g2)`-law-blind for every pair and
every `B`.*

*Proof.* Both laws are the point mass at `f(C)`. `[]`

Mechanisms A and B are not exhaustive: they are the exact law identities
this note can certify. An accidental law coincidence `Z(C,.)_#q_{g1} =
Z(C,.)_#q_{g2}` with no symmetry is not excluded, but none is proved here.

## 4. Instances: explicit full-span `WSpan` members

Throughout this section `S = S_L`, `T = T_L` are the audited pair, `h = 3L`,
and `L = 400` unless stated otherwise. For a candidate `C` write
`M_L(C)` for its cyclic `L`-window multiset, and for `w in M_L(C)` write
`C[x..x+L)` for the window at start `x`.

### 4.1 The equality-count member

**Definition 4.1.** `F_eq(w) = 1[w_0 = w_{L-1}]` and `Agg` is any symmetric
aggregator. Equivalently `Z_eq(C,Y) = Agg( {1[C_x = C_{x+L-1}] : x in Z_{h_C}} )`
and, for `Agg = sum`, `Z_eq(C,Y) = E(C) := #{x : C_x = C_{x+L-1}}`.

**Theorem 4.1 (equality-count coverage obstruction; proved here).**
1. `Z_eq` is a `WSpan` member of span exactly `L` (`F_eq` reads both window
   endpoints; no `r <= L-1` prefix of a window determines both).
2. `Z_eq(C,Y) = f(C)` does not depend on the read.
3. At the pair: `E(S) = E(T)` (`260` at `L = 400`, `780` at `L = 1000`,
   exact), and the multiset of `F_eq`-values over the six differing windows
   is `{0,0,1}` for both `S` and `T`. Hence `Z_eq(S,Y) = Z_eq(T,Y)` for every
   `Y` and every symmetric `Agg`.
4. No `Z_eq`-observing branch is promise-certified on a nonempty home class at
   any `B` for which `C_506` contains a truth other than the class of `g1`
   with length at most `B` (Theorem 2.4(2)); in particular its home class
   contains at most one rotation class.

*Proof.* Items 1-2 are the definitions (`F_eq` depends on positions `x` and
`x+L-1` only). Item 3: the differing windows are `(letter) v (letter)` with
endpoint pairs `CG, TC, AA` for `S` and `TA, CC, AG` for `T` ([r2-full-506.md
Theorem 2.1](r2-full-506.md) and §2.1 there, audited); `AA` and `CC` are the
loops, so both multisets are `{0,0,1}`, and the common windows cancel. Item 4
is Theorem 3.3 with Theorem 2.4: any two distinct rotation classes in `H_q`
are law-blind. `[]`

Remark 4.1: item 4 is a statement about the member `Z_eq` only. It is
degenerate by design (a full-span member that is read-independent): it shows
that full span does not imply informativeness, and it is the extremal
obstructed member. It is not an obstruction of `WSpan(E)`.

### 4.2 A read-dependent member on the audited pair

**Definition 4.2.** Fix a nonconstant `phi : Sigma^{L-1} -> Q` (for example
`phi(z) = sum_i (i+1) * index(z_i)`). Put

```
F_mix(w,Y) = 1[w_0 = w_{L-1}] + phi(Y_1,...,Y_{L-1}),   Agg = sum,
Z_mix(C,Y) = E(C) + h_C * phi(Y_1,...,Y_{L-1}).
```

**Theorem 4.2 (mixed-member coverage obstruction on the pair; proved here).**
`Z_mix` is a `WSpan` member of span exactly `L`, is `(S,T)`-law-blind, and
`Z_mix(S,Y) = Z_mix(T,Y)` for every `Y`. Hence no `Z_mix`-observing branch is
promise-certified on a home class containing `S` or `T` (Theorem 2.4(2)), in
particular not on one containing both (both in `C_506 cap R2_open` at
`L = 400`).

*Proof.* `F_mix` reads both endpoints, so the span is `L`. The read
dependence is `phi(Y_1..Y_{L-1})`, an interval of length `L-1`, and
`N_{L-1}(S) = N_{L-1}(T)` (audited), so Mechanism B (Theorem 3.2) applies.
`E(S) = E(T)` gives the pointwise identity. Theorem 2.4 concludes. `[]`

This member is read-dependent and full-span, but its read dependence is
sub-read; the law identity is the transported sub-read blindness. It shows
that the coverage mechanism contains the sub-read mechanism on the pair.

### 4.3 An orientation-blind member on a reversal pair

**Definition 4.3.** With `K_C(x) = prod_i K(C_{x+i}, Y_i)` (the read likelihood
of the window at `x`),

```
F_or(w,Y) = prod_i K(w_i,Y_i) + prod_i K(w_i,Y_{L-1-i}),   Agg = sum,
Z_or(C,Y) = sum_x [ K_C^Y(x) + K_C^{rev Y}(x) ] = h_C [ q_C(Y) + q_C(rev Y) ].
```

**Theorem 4.3 (orientation-blind coverage obstruction; proved here).**
1. `Z_or` is a `WSpan` member of span exactly `L` (each product reads all `L`
   positions of the window).
2. `Z_or(C, rev Y) = Z_or(C,Y)` for every `C, Y`.
3. Hence `Z_or` is `(g, rev g)`-law-blind for every truth `g` (Mechanism A
   with Lemma 3.1).
4. At `g = S = S_400`, `rev S` is not a rotation of `S` (exact finite check)
   and `rev S in C_506 cap R2_open` (Lemma 4.4). Hence no `Z_or`-observing
   branch is promise-certified on a home class containing `S` or `rev S`
   (Theorem 2.4(2)), in particular not on one containing both.

*Proof.* Item 1: the two products use positions `i` and `L-1-i`, hence all of
`[0,L)`. Item 2: reversing `Y` swaps the two products term by term and
`q_{rev Y}` is the second summand. Item 3 is Theorem 3.1. Item 4 is Lemma
4.4 and Theorem 2.4. `[]`

Remark 4.3: `F_or` is also invariant under reversal of the candidate window
(the two products swap), so `Z_or(S,.) = Z_or(rev S,.)` pointwise as well.
But the identity used by Theorem 2.4 is the per-candidate one of Definition
2.2 for **every** `C`, which is what read-reversal blindness gives; the
pointwise identity at the two truths alone would not suffice for the
adaptive-query transfer of Lemma 2.3.

**Lemma 4.4 (symmetry preservation; proved here).** *Let `rho` be the
reversal of a circular word or a letter permutation. Then `rho` maps
`C_506` onto itself and `R2_open` onto itself (same `L`, same `h`).*

*Proof.* `rho` is a bijection of length-`h` words commuting with rotation.
Primitivity is preserved. The `L`-spectrum of `rho g` is the `rho`-image of
`N_L(g)`, so the fibre of `rho g` is the `rho`-image of the fibre of `g`: a
singleton. The multiset of pairwise Hamming distances of `L`-windows is
preserved (`rho` preserves equality of letters, and reversal maps windows to
reversed windows, preserving Hamming distance), hence `dmin` is preserved;
`R2`, `W_band` and `H_gamma3` depend only on `h`, `L`, `C_506` and `dmin`.
`[]`

### 4.4 A letter-permutation instance

**Theorem 4.5 (equality-pattern member; proved here).** *Let `pi` be a
permutation of `Sigma` and let `F_pat(w,Y)` depend on `Y` only through its
equality pattern (e.g. `F_pat(w,Y) = 1[w_0 = w_{L-1}] + 1[Y_0 = Y_1]`), with
any `Agg`. Then `Z_pat(C, pi Y) = Z_pat(C,Y)` for all `C,Y`, so `Z_pat` is
`(g, pi g)`-law-blind for every `g` (Lemma 3.2 and Mechanism A). With
`pi` a transposition and `g = S`, `pi S` is not a rotation of `S` (exact
check) and `pi S in C_506 cap R2_open` (Lemma 4.4).*

*Proof.* `F_pat` is invariant under any letter permutation of the read, and
`K(pi a, pi b) = K(a,b)`; apply Theorem 3.1. `[]`

## 5. Boundary: what the home class needs, which statistics escape

**Definition 5.1 (`Z`-separating).** A set `H subseteq C_506` is `Z`-*separating*
at `B` if for every `g1 in H` and every `g2 in C_506` with `|g2| <= B` and
`[g2] != [g1]` there is a word `C` with `|C| <= B` such that

```
law( Z(C,Y) : Y ~ q_{g1} )  !=  law( Z(C,Y) : Y ~ q_{g2} ).
```

**Theorem 5.1 (exact boundary; proved here).**
1. If a home class `H_q` is not `Z`-separating, then every `Z`-observing
   branch with that `H_q` is not promise-certified (Theorem 2.4(2)).
2. In particular, if `H_q` contains two distinct rotation classes on which
   `Z` is law-blind, then `(P-complete)` fails on one of them
   (Theorem 2.4(1), which uses no `(P-sound)`).
3. `Z`-separation is necessary but not sufficient: it constructs no branch,
   verifier or certificate.
4. A singleton home class `{g1}` is `Z`-separating exactly when `Z` separates
   `g1` from every other truth `g2` with `|g2| <= B`; no two-truth argument
   applies to the pair inside the class.

*Proof.* Item 1 is Definition 2.2 plus Theorem 2.4(2). Item 2 is Theorem
2.4(1): a non-separated pair inside `H_q`. Item 3: the obstruction argument
needs a non-separated pair; with separation there is no law identity to
exploit, but nothing is constructed either. Item 4: there is no second truth
in the home class, and the cross-truth separation is Definition 5.1. `[]`

**Theorem 5.2 (escapes; proved here).** *Let `g1, g2` be truths with
`q_{g1} != q_{g2}` (the audited pairs have `TV > 0`), and let
`B >= max(|g1|,|g2|)`, with `Z`-separation read at `B` (Definition 5.1).*
1. **(Raw-read member.)** `F_rd(w,Y) = (w_0, w_{L-1}, Y)`, `Agg = ` third
   projection, is a full-span `WSpan` member with `Z_rd(C,Y) = Y`. It is
   `(g1,g2)`-separating: its law under `q_{g_i}` is `q_{g_i}` itself.
2. **(True LLR.)** `Z = ell`, `ell(C,Y) = log q_C(Y)` (a `WSpan` member by
   llrsuper Theorem 2.7). Suppose both `C = g1` and `C = g2` were blind, i.e.
   `law_{q_{g1}} ell(g_i,.) = law_{q_{g2}} ell(g_i,.)` for `i = 1, 2`. Equal
   laws have equal means, so `E_{q_{g1}} log q_{g_i} = E_{q_{g2}} log q_{g_i}`;
   subtracting the equality for `i = 2` from the one for `i = 1` gives
   `E_{q_{g1}} log(q_{g1}/q_{g2}) = E_{q_{g2}} log(q_{g1}/q_{g2})`, i.e.
   `KL(q_{g1}||q_{g2}) = -KL(q_{g2}||q_{g1})`, impossible since both are
   `>= 0` and the first is `> 0`. Hence `ell` is `(g1,g2)`-separating.
3. **(Equality-count.)** `Z_eq` is not separating on any pair (Theorem 4.1).

*Proof.* Item 1: `F_rd` reads both endpoints (span `L`) and `Agg` returns
`Y`; an injective observable separates distinct read laws. Item 2: the
two-candidate sign argument above (blindness at both candidates would force
`KL(q_{g1}||q_{g2}) = -KL(q_{g2}||q_{g1})`). Item 3: Theorem 4.1. `[]`

Summary of the instances (all at exactly `epsilon = 1/20`):

| member | truth pair | law identity from | coverage obstruction |
|---|---|---|---|
| `Z_eq` (`F_eq`, symmetric `Agg`) | every pair | Mechanism C | yes: no nonempty home class |
| `Z_mix` (`F_eq + phi`, `Agg = sum`) | audited `{S,T}` | Mechanism B (sub-read) | yes on `S` or `T` |
| `Z_or` (orientation-blind LLR, `Agg = sum`) | `{S, rev S}` | Mechanism A (reversal) | yes on `S` or `rev S` |
| `Z_pat` (equality pattern, any `Agg`) | `{g, pi g}` | Mechanism A (letters) | yes on `g` or `pi g` |
| `Z_rd` (raw read, span `L`) | every pair with `q_{g1} != q_{g2}` | injective observable | no (escapes) |
| `ell` (true LLR) | every pair with `q_{g1} != q_{g2}` | `KL` sign at two candidates | no (escapes) |

Judgement: the mechanisms of §3 are not claimed to exhaust all possible law
coincidences; the table records the identities proved in this note.

**Corollary 5.3 (no class-level coverage obstruction).** There is no pair of
truths at which every full-span `WSpan` member is law-blind (`Z_rd` escapes
every pair, Theorem 5.2(1)), and there are members that are law-blind at
every pair (`Z_eq`). Hence a coverage obstruction of `WSpan(E)` or of
`WSpan_full(E)` as a class does not exist; only member-specific obstructions
do. This is the sharpest form this route admits.

Remark 5.4 (what a coverage proof of O2 would need). By Theorem 5.1 a
coverage argument can close O2 only if it exhibits an `O(L)`-evaluable
`WSpan` member `Z` that is `Z`-separating on a home class covering all of
`R2_open` at `B`, together with a `Z`-observing branch carrying
`(P-complete)` and `(P-sound)`. None of the three is proved here or in the
accepted notes. The negative side is complete in the following sense: for a
given member the exact criterion of Definition 5.1 decides the coverage
route, and §4 exhibits members on the obstructed side.

## 6. Compatibility with the accepted notes and with Theorem 4.1

1. **`wspanobstr` Theorem 4.1 (no information obstruction) is not
   contradicted.** It is an existential statement: some full-span
   `O(L)`-evaluable member has per-read `KL >= 2 TV^2 = 9.485... x 10^-6`
   between `S` and `T`, so the audited necessary condition forces no
   constant above `C_0 >= 1`. The present note is a universal statement
   about the *rules that observe a fixed member*: for `Z_eq` (and for any
   member with per-candidate law identity) the observable has `KL = 0`
   between the two truths, and no rule can be complete on both. The two
   statements concern different members; `WSpan(E)` contains both the
   obstructed ones and the separating ones (Theorem 5.2). In particular no
   information obstruction of the class is claimed here.
2. **The collapse of `llrsuper` (span `<= L-1`) is not contradicted.** The
   collapse gives candidate-index blindness for span `<= L-1`; the members
   of §4 have span exactly `L`, and the law identity here is a different,
   distribution-level statement (across truths at a fixed candidate, not
   across candidates at a fixed read), not a strengthening of
   candidate-index blindness.
3. **`r2-open` Theorem 3.2 (sub-read) is not contradicted.** The sub-read
   obstruction is about the extent of the queried read positions of the
   whole interface; Theorem 4.2 here is about a `WSpan` statistic whose read
   dependence is sub-read, i.e. a special case at the statistic level, and
   the conclusions are of the same two-point type but for different
   interface classes.
4. **No leaf is upgraded.** The `E13` entry of
   [m2-gap-map-506.md](m2-gap-map-506.md) stays `OPEN`; the note proposes no
   label change and edits no gap-map entry.

## 7. What is proved, imported, computed, open

**Proved here.** Lemma 2.3 (law transfer); Theorem 2.4 (coverage
obstruction); Theorem 3.1 (read-symmetry blindness); Lemmas 3.1-3.2
(reversal and letter-permutation identities); Theorem 3.2 (sub-read
mechanism); Theorem 3.3 (deterministic mechanism); Theorem 4.1
(equality-count obstruction); Theorem 4.2 (mixed member on the pair);
Theorem 4.3 (orientation-blind member on a reversal pair); Lemma 4.4
(symmetry preservation); Theorem 4.5 (equality-pattern member); Theorem 5.1
(exact boundary); Theorem 5.2 (escapes); Corollary 5.3.

**Imported audited.** `C_506`, `q_S`, `N*`, Definitions V/P
(composition3, audited); the pair `S, T in C_506 cap R2_open` and the
profile equality (r2-mass Theorem 4.2, r2-open Theorem 2.1, audited); the
six differing windows and the connector matrix (r2-full Theorem 2.1,
audited); the sub-read blindness (r2-open Lemma 3.1, repaired, audited); the
`WSpan` definitions (llrsuper Definition 2.1/2.3, audited).

**Exact finite computations.** The companion verifier: the pair structure and
pinned constants at `L = 400` and `L = 1000` (`E(S) = E(T)`, the six
endpoint pairs, `R`, `TV`), the reversal and letter-permutation identities,
and the exhaustive small instance `L = 6, h = 18` where the per-candidate law
equalities and the non-vacuity of the escapes are computed exactly over all
`4096` reads (integer read weights over the common denominator `60^L`).

**Open.** Whether there is a `WSpan` member that is `Z`-separating on all of
`R2_open` together with a `Z`-observing promise-certified branch; an
`O(L)`-amortized evaluator for the cyclic product-sum `q_g(Y)`; a
`(P-complete)`/`(P-sound)` branch on `R2_open`; `(SUP')`; `X8'`; `O2`;
milestone 2. Also open: whether accidental (non-symmetry, non-sub-read) law
coincidences exist for `WSpan` members, and whether `q_{g1} = q_{g2}` can
hold for two distinct `C_506` truths of different lengths (§3.3 of the
`wspanobstr` note is not extended here).

**Not claimed.** No `O2` closure; no general lower bound for all `O(nL)`
algorithms; no class-level coverage obstruction of `WSpan(E)`; no
obstruction of the true `lse` member; no upgrade of any gap-map leaf.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o2_coverage.py` runs `187` checks
(standard library only; exact integers and `Fraction`s; no floating point in
any assertion; no randomness beyond fixed-seed words and factor tables; the
total check count is pinned in the script, so a change of content fails the
pin):

- **Block A.** The pair at `L = 400` and `L = 1000`: `h = 3L`, `h-3` common
  windows, the six differing windows with middle `v` and endpoint pairs
  `CG, TC, AA` / `TA, CC, AG`, `M_{L-1}` equality, `E(S) = E(T)` (`260` and
  `780`), the `F_eq`-value multisets `{0,0,1}`, the exact matrix `R`
  (six entries `+-196/225`), `||R||_1 = 392/75`, `TV = 49/22500` and
  `49/56250`.
- **Block B.** Read-independence of `Z_eq` for several candidates, reads and
  symmetric aggregators; span-`L` witness (two windows with equal interior
  and different endpoint equality).
- **Block C.** The exhaustive small instance `L = 6`, `h = 18`,
  `v = AGTC`: all `4096` reads, exact `q_S`, `q_T`, `q_{rev S}`; the
  reversal and letter-permutation identities for all reads; `M_5`
  equality and `M_6` difference; brute-force `TV = 98/675 = ||R||_1/(2h)`;
  per-candidate law equality for `Z_or` under `(S, rev S)` and for `Z_mix`
  under `(S, T)`; non-vacuity: at `C = S` the endpoint-profile and exact-hit
  laws differ on `(S, rev S)`; `Z_eq`'s law is a point mass while `Z_or`'s is
  not.
- **Block D.** The normal form at `L = 400` for fixed-seed factor tables and
  several aggregators; the sufficient six-multiset condition, and separation
  by the sorted aggregator when the six-multisets differ.
- **Block E.** Semantic mutations: a one-letter mutation of `v` in one truth
  breaks the `(L-1)`-profile equality (the unmutated pair keeps it);
  swapping `S` and `T` flips the sign of the connector matrix; a factor table
  with unequal six-multisets makes the symmetric score differ at some read;
  at both lengths `rev S` and `pi S` are not rotations of `S`, `S` and
  `rev S` are primitive, and the `L`-spectrum of `rev S` is the reversal of
  that of `S`.
- **Block F.** Arithmetic: `2^{1-u} < 1` for `u >= 3`; the two-point bound
  `2(1-2^-u) > 1`.

## 9. Gap map

No NOTE line and no gap-map entry is added or upgraded: the `O2`/`E13` leaf
stays `OPEN` in [m2-gap-map-506.md](m2-gap-map-506.md), and the entry's
existing NOTE/STATUS/AUDIT fields are unchanged (the gap-map verifier's
per-entry field uniqueness forbids a second NOTE field without rewriting the
entry, and no label change is justified).

## Ledger

- **Question.** After the merged `wspanobstr` audit, deliver option (2) for
  `O2` (`X8'` on `R2_open`, exactly `epsilon = 1/20`): a precise coverage
  obstruction -- a home class containing two distinct truths on which a given
  full-span `WSpan` statistic has identical laws, ruling out a branch at
  budget `C N*` without contradicting the no-information theorem -- or the
  sharpest boundary lemma: which property of the home class is needed and
  which `WSpan` statistics escape.

- **Result.** Delivered as a boundary with explicit instances. Coverage
  obstruction schema: for a `Z`-observing interface, per-candidate law
  identity `law(Z(C,.)|q_{g1}) = law(Z(C,.)|q_{g2})` for every queryable `C`
  transfers through adaptive queries and iid reads (Lemma 2.3), and then
  `(P-complete)` fails on at least one of two home-class truths
  (Theorem 2.4(1)), or, if only one is in the home class and `(P-sound)`
  holds, the branch is not promise-certified at all (Theorem 2.4(2)).
  Three mechanisms give the identity: read-symmetry blindness
  (Theorem 3.1, with the reversal and letter-permutation identities),
  sub-read read dependence (Theorem 3.2), determinism (Theorem 3.3). Explicit
  full-span members: the equality-count member is obstructed on every pair
  and admits no nonempty home class (Theorem 4.1); the mixed member
  is obstructed on `S` or `T` of the audited pair (Theorem 4.2); the
  orientation-blind member is obstructed on `S` or `rev S` (Theorem 4.3), and
  `rev S` is again in `C_506 cap R2_open` (Lemma 4.4); the equality-pattern
  member is obstructed on `g` or `pi g` for a letter permutation
  (Theorem 4.5). Exact boundary: the home class must be `Z`-separating
  (Theorem 5.1); the raw-read member and the true LLR escape every pair with
  distinct read laws, while the equality-count member is never separating
  (Theorem 5.2), so no class-level coverage obstruction exists
  (Corollary 5.3). `O2` stays OPEN.

- **Epistemic class.** Boundary/obstruction note. Proved here: the transfer
  lemma, the coverage theorem, the three mechanisms, the symmetry identities,
  the four instances, the boundary and the escapes. Imported audited: the
  pair membership and profile equality, the connector structure, the
  sub-read blindness, the `WSpan` definitions. Exact finite: the companion
  verifier. No `O2` closure, no general lower bound, no class-level
  obstruction, no obstruction of `lse`.

- **Assumptions.** Scope lock (joint-input-linear-goal-506.md); exactly
  `epsilon = 1/20`; `L = 400` for the audited membership (the `L = 1000`
  instance is structural only); Definitions V and P; `u >= 3` (the proof's
  arithmetic only needs `u >= 2`).

- **Evidence.** `docs/research/x10-o2-coverage-506.md`;
  `docs/research/verify_506_x10_o2_coverage.py`; the imported audited notes
  of §1.

- **Failed approaches / ruled out (this note).** `Z`-observing branches on
  `Z_eq` home classes of size `>= 2` (Theorem 4.1); `Z_mix`-observing
  branches on home classes containing the pair (Theorem 4.2);
  `Z_or`-observing branches on reversal pairs (Theorem 4.3); the hope of a
  class-level coverage obstruction (Corollary 5.3). Not retried: the
  sub-read interface (r2-open), the profile-factorizing span-`<= L-1` class
  (llrsuper/fullspan), the exact-window hard-hit kind (r2-full), the
  information route (wspanobstr Theorem 4.1).

- **Recommended next packet.** For the positive direction: an `O(L)`-amortized
  exact or certified-bounded-precision evaluator for the cyclic product-sum
  `q_g(Y)` on a named `R2_open` subclass, with a separation/coverage lemma at
  `C N*` (option (1) of the `wspanobstr` recommendation, still open). For the
  negative direction: an accidental law-coincidence search over `WSpan`
  members (beyond symmetry and sub-read mechanisms) at a small instance,
  which is the only remaining way a coverage obstruction could hit a member
  that is not already covered here. Do not upgrade `O2` without the full
  `(P-complete)` + `(P-sound)` + certificate + `O(nL)` package.

- **Branch/commit.** `research/506-s50-o2coverage-20261223`, based on
  `origin/optimal-noisy` at `8d000a9e`; the packet commit contains this note
  and its verifier only.
