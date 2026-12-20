# Vertex-degree balance for `TB`: the difference circulation, induced-graph rigidity, and the full-window obstruction to `J* = TB` (#506, milestone 2, leaf O1)

Status: **research note; new proofs here modulo the audited imports named
below; exact finite computations; no Lean; no manuscript change;
independently audited 2026-12-20 (PASS with repairs R-O1T-1-R-O1T-8, applied
here; see [x10-o1-tbdec-506-review.md](x10-o1-tbdec-506-review.md)).**
Session 50, 2026-12-20, branch
`research/506-s50-o1tbdec-20261220`, based on `origin/optimal-noisy` at
`cc0fd14c`. Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate. Milestone 2 is **not** claimed, no general lower bound is proved, and
leaf O1 stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Inputs read on `origin/optimal-noisy`: the O1 and E10 entries of
[m2-gap-map-506.md](m2-gap-map-506.md) with all `AUDIT-STATUS` paragraphs;
[m2-route-review2-506.md](m2-route-review2-506.md) with
[m2-route-review2-506-audit.md](m2-route-review2-506-audit.md)
(R-M2R2-1..5); [x10-o1-jp-506.md](x10-o1-jp-506.md) with
[x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) (R-O1JP-1..7);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-rig-506.md](x10-o1-rig-506.md) with
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1..6);
[x7-q3-506.md](x7-q3-506.md) with [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); and the earlier O1 packets with their reviews --
[x7-o1-arm-506.md](x7-o1-arm-506.md),
[x7-o1-tag0-506.md](x7-o1-tag0-506.md),
[x7-o1-tb-506.md](x7-o1-tb-506.md) with
[x7-o1-tb-review-506.md](x7-o1-tb-review-506.md) (R-TB1-R-TB7),
[x7-o1-r0-506.md](x7-o1-r0-506.md),
[x10-o1-share-506.md](x10-o1-share-506.md),
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) and
[x10-o1-l5-506.md](x10-o1-l5-506.md). The balance note
[x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md) is cited for the
divisibility `p/gcd(p,w) | M_t(C)(a,b)` (context only: no argument below
uses it). Only repaired forms are used;
R-M2R2-1..5, R-O1JP-1..7, R-O1P-1..3, R-O1R-1..6, R1-R5, R-TB1..7,
R-r0-1..6, R-S1..8, R-F1..2, R-L5-1..4 and every earlier repair stay in
force.

Companion finite check:
[`verify_506_x10_o1_tbdec.py`](verify_506_x10_o1_tbdec.py) (standard library
only; exact integers and `Fraction`s; no floating point in any decision;
the check total is pinned in the script and asserted at the end, and every
block failure is fatal). It checks the computed claims of this note: the
vertex-balance structure on an explicit instance, the induced-graph
criterion, the exact constraint reduction by Gaussian elimination, the
`L = 400` constants, and semantic mutations. It checks no analytical proof,
and its exhaustive statements are complete only for the stated bounds.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **computed exact** (exact bounded computation,
evidence for the finite statement only), **open**, **conjecture**
(labelled), **obstructed** (for the named method only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | At the vertex degree `(L-1)` under balance: `c_S(u) = (h/p) c_C(u)` for every `(L-1)`-mer; for simple `C`, `h/p` is an integer, `D = c_S - (h/p) c_C` is a circulation with `out_D = in_D = 0`, and `p \| w` | **PROVED here** (Theorem 2.1); `p \| w` is the audited Corollary 3.3 form |
| 2 | If `r0 = L`: `D != 0` for every `C_506` truth, every vertex-pattern numerator is `0`, and every full-window numerator is `N_e = p \|D(e)\|`; a separating single pattern has `N >= p` | **PROVED here** (Theorem 2.1, Corollary 2.2) |
| 3 | If every `(L-2)`-mer of `C` occurs exactly once, then the induced de Bruijn graph on `V(C)` is the cycle `C` and `D = 0`, so no `PB1` truth with such a `C` has `r0 = L` | **PROVED here** (Lemma 3.2, Theorem 3.3) |
| 4 | If the subgraph of edges whose tail has out-degree `>= 2` is acyclic, then `D = 0` | **REFUTED** (verifier [B]: a nonzero zero-divergence flow on an acyclic high-degree subgraph), so only item 3 stands |
| 5 | Exact reduction of all balance constraints on `D` to `out_D = 0` plus the offset sets containing `L-1` | **PROVED here** (Proposition 4.1), checked by exact linear algebra |
| 6 | The reduced system can have nonzero solutions: an explicit `L = 3` instance with `D != 0` satisfying every constraint at `r <= L-1`, with `C` not simple, and (outside `C_506`) fibre `12` | **COMPUTED EXACT** (Proposition 4.3); so the method of item 3 does not settle `r0 = L` in general |
| 7 | `TB subset J*` / `TB = J*`; `TB cap C_506` empty or not; `r0 <= L-1` in general; shared-one exclusion; length rigidity | **OPEN** (unchanged; R-O1P-1, R-TB1, R-O1JP-4, Conjectures 5.1 of the share note and 2.3 of the rig note) |
| 8 | `O1` / Milestone 2 / Lean / manuscript | **OPEN / NOT CLAIMED / NOT DONE / NOT CHANGED** |

The honest summary: at the vertex degree the balance equations determine the
whole window multiset of the truth *at the vertices*; the difference from
`(h/p)` copies of `C` is a circulation `D` with zero out- and in-degree, and at
`r0 = L` every separating single pattern is a full-window `L`-mer with
numerator `p |D(e)|`. A sufficient rigidity condition is new: if every
`(L-2)`-mer of `C` occurs exactly once, then `D = 0` and `r0 <= L-1`. But
the reduced constraint system does
have nonzero solutions in general (explicit `L = 3` instance), so a proof of
`D = 0` must use more than the balance constraints: the singleton-fibre
condition, the simplicity of `C`, or `L >= 400`; none of these is turned
into a proof here. Consequently `TB subset J*` is not proved: the full-window family
does separate at `r0 = L`, but the `J*` threshold `N^2 >= (560 L/C_eff) V_v`
for its exact chain maximum is not established.

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x10-o1-pair-506.md](x10-o1-pair-506.md) Sec. 1.1 (which
follows [x7-o1-tb-506.md](x7-o1-tb-506.md) Sec. 1.1, source facts):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA truths
of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n`
iid uniform-start oriented length-`L` reads; the estimator sees `n, L,
delta` and the reads, never `h` or `B`. Regimes `R0`-`R4`,
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
`V = 3307/3136`, `D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`,
`X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`. On `R3`,
`not (D) <=> h^4 < L 4^L`.

For a circular word `X` write `M_t(X)(a,b) = #{x : X_x = a, X_{x+t} = b}`
and, for an offset set `A subset [0,L-1]`, `T_A(X)(phi) = #{x : X_{x+a} =
phi(a) for every a in A}`. **Pair balance** of `S = C^m W` (`C` primitive of
length `p >= L`, `W` nonempty of length `w`, `h = mp + w`, `m >= 1`) means
`M_t(S)/h = M_t(C)/p` for every `0 <= t <= L-1`; `g = gcd(p,w)`,
`p = g p'`, `w = g w'`, `h = g h'`. `PB1`, `Res*`, `TB`, `A3*` and `Ar*` are
as in [x7-o1-tag0-506.md](x7-o1-tag0-506.md) Sec. 4.1 and
[x7-o1-tb-506.md](x7-o1-tb-506.md) Secs. 1.4, 4.3: `PB1` is the set of truths
`S in C_506 cap R3` with `L >= 400`, `B >= |S|`, `u >= 3`,
`n >= N_7(B,L,u)`, `D <= n/4`, whose eligible chain has `J = 1`, varying
cycle `C` of length `p >= L`, written `S = C^m W` with `W` nonempty and
pair-balanced against `C`; `TB = PB1 \ A3*`.

For a degree-`r` pattern `P` with normalized offsets
`(0, o_1, ..., o_{r-1})`, span `b = o_{r-1}` and `q = L - b >= 1`:

```
d_h(P) = #{x mod h : (S_x, S_{x+o_1}, ..., S_{x+o_{r-1}}) = P},
e_P    = #{x mod p : (C_x, C_{x+o_1}, ..., C_{x+o_{r-1}}) = P},
N_P(S) = |p d_h(P) - e_P h|            (pure numerator).
```

`r`-balance of `S` against `C` means `T_A(S) = (h/p) T_A(C)` for every `A`
with `|A| = r`; the **minimal separating degree** `r0` is the least `r` at
which this fails. In `PB1`, `C` is a simple cycle of the spectrum graph: its
`p` windows and its `p` vertices `(L-1)`-mers are distinct, so
`T_A(C)(u) = 1` on its vertices at the vertex degree.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Balance divisibility | at a balanced degree, `p' \| e_phi`, support equality, and at most `g` supported patterns per offset set | [x10-o1-pair-506.md](x10-o1-pair-506.md) Theorem 3.1; [x7-balance-506.md](x7-balance-506.md) Theorem 2.1 (R1-R3) |
| Vertex separation | if `S` is `(L-1)`-balanced against a simple `C`, then `p \| w` | [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 3.3 (R-O1P-1 scope: the `r0 <= L-1` conclusion is **not** imported) |
| `r0` range | `r0 <= L`; `r0 in [4,L]` for triple-balanced truths | [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3 (R-TB1); [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2 |
| Joint arm | product weights, exact chain maximum, `(P-complete)` on `J*`, cost | [x10-o1-jp-506.md](x10-o1-jp-506.md) Theorems 4.1-4.2, 5.3, 6.1 (R-O1JP-1..7) |
| Euler-fibre identity | `F(c) >= t_w prod(out-1)!/prod c!` | [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.4 (R-r0-1..6) |

No import is used outside its audited scope.

## 2. The vertex degree under `(L-1)`-balance

Throughout this section `S = C^m W` is a `PB1` truth, `C` is its varying
cycle (primitive, length `p >= L`), `W` is nonempty with `h = mp + w`, and
`S` is **`(L-1)`-balanced** against `C`. Write `c_S(e)` for the multiplicity
of the length-`L` window `e` in `S`, and `c_C(e)` for that in `C`.

### 2.1 The difference circulation

**Theorem 2.1 (proved here).** Under the hypotheses of this section, with
`kappa := h/p`:

1. `c_S(u) = kappa c_C(u)` for every `(L-1)`-mer `u`;
2. if `C` is a simple cycle of the spectrum graph (in particular in `PB1`),
   then `kappa` is an integer, `p | w`, and `c_S(u) = kappa` on the vertices
   of `C`;
3. `D := c_S - kappa c_C` is a circulation with `out_D(u) = in_D(u) = 0` at
   every vertex;
4. every vertex-pattern numerator vanishes, `N_P(S) = 0`;
5. for every `L`-mer `e` (full-window pattern), `N_e(S) = p |D(e)|`;
6. if `C` is simple and `S in C_506`, then `D != 0`.

*Proof.* (1): at `A = (0,1,...,L-2)` the pattern is a vertex and
`T_A(X)(u)` is the out-degree of `u` in the spectrum graph of `X`, so
`T_A(C)(u) = c_C(u)`. Balance gives `c_S(u) = (h/p) c_C(u)`. (2): for a
simple `C`, `c_C(u) = 1` at its `p` vertices, so `kappa` is an integer;
then `h = kappa p` and `h = mp + w` give `w = (kappa-m)p`. (3):
`out_D(u) = c_S(u) - kappa c_C(u) = 0` by (1), and likewise `in_D(u) = 0`
because both spectra are Eulerian. (4): for a vertex pattern `P = u`,
`e_P = c_C(u)` and `d_h(P) = c_S(u) = kappa c_C(u)`, so
`N_P = |p kappa c_C(u) - h c_C(u)| = 0`. (5): for a full-window pattern
`P = e`, `e_P = c_C(e)` and `d_h(P) = c_S(e)`, so
`N_e = |p c_S(e) - h c_C(e)| = p |c_S(e) - kappa c_C(e)| = p |D(e)|`.
(6): if `C` is simple and `D = 0`, then `c_S = kappa c_C` and the spectrum
graph is `kappa` parallel copies of the simple cycle `C`; every Euler
circuit is a repetition of `C`, so `S` is a rotation of `C^kappa`. Since
`W` is nonempty, `h > mp >= p`, so `kappa >= 2`, and `C^kappa` is
imprimitive, contradicting `S in C_506`. `[]`

Item (2) contains the audited Corollary 3.3 of
[x10-o1-pair-506.md](x10-o1-pair-506.md) in the simple case; it is re-derived
here as part of the structure and not upgraded. Items (1), (3)-(5) need no
simplicity.

**Corollary 2.2 (proved here).** If `C` is simple and `r0 = L`, then every
single pattern of degree `<= L-1` has numerator `0`, every separating single
pattern has degree exactly `L` (a full-window `L`-mer), some such pattern
has `N >= p`, and `p | w` (so `g = p`).

*Proof.* `r0 = L` means balanced at every `r <= L-1`, so Theorem 2.1
applies; (4) gives zero at the vertex degree and the intermediate degrees
are balanced by definition. At degree `L` the patterns are the `L`-mers and
(6),(5) give `N_e = p|D(e)| >= p` for some `e`. `p | w` gives `g = p`. `[]`

Remark 2.3: `r0 = L` is the case the pair note could not cover: the vertex
arm has `N_P = 0` on every vertex pattern (Corollary 2.2), so it cannot fire,
and no costed fixed-degree arm exists at `r0 = L` (Obstruction 6.2 of
[x10-o1-pair-506.md](x10-o1-pair-506.md)). This note does not close it.

## 3. The induced de Bruijn graph

### 3.1 The graph and its edges

**Definition 3.1.** `G(C)` is the subgraph of the order-`(L-1)` de Bruijn
graph induced on the vertex set `V(C)`: `u -> v` is an edge iff
`suffix_{L-2}(u) = prefix_{L-2}(v)`.

**Lemma 3.2 (proved here).** Let `u_i = C_i C_{i+1} ... C_{i+L-2}`,
`i in Z_p`.

1. `G(C)` contains the cycle `C` (`u_i -> u_{i+1}`).
2. The outgoing neighbours of `u_i` are exactly the vertices `u_j` with
   `C_j ... C_{j+L-3} = C_{i+1} ... C_{i+L-2}`, i.e. the occurrences of the
   `(L-2)`-mer at position `i+1`.
3. `G(C) = C` if and only if every `(L-2)`-mer of `C` occurs exactly once.

*Proof.* (1)-(2): `u_i -> u_j` iff `C_{i+1..i+L-2} = C_{j..j+L-3}`, and the
right side is the `(L-2)`-mer at `j`. (3): if all `(L-2)`-mers are distinct,
the only `j` is `i+1`, giving exactly the cycle; if the `(L-2)`-mer at
position `i+1` also occurs at `j != i+1`, then `u_i -> u_j` is an extra
edge. `[]`

### 3.2 Rigidity criteria

**Theorem 3.3 (proved here).** If `G(C) = C`, then `D = 0`. Hence no `PB1`
truth whose `C` has distinct `(L-2)`-mers has `r0 = L`.

*Proof.* `D` is a circulation with `out_D = 0` on the directed cycle `G = C`:
at each vertex the unique outgoing edge has weight `out_D(u) = 0`, so every
edge weight is `0`. Then Theorem 2.1(6) fails, so `r0 != L`. `[]`

**Remark 3.4 (a tempting generalization is false; verifier [B]).** Let `H`
be the set of edges of `G(C)` whose tail has out-degree `>= 2`. It is
tempting to argue that `D = 0` when `H` is acyclic, because a nonzero `D` has
at least two outgoing support edges at every tail of its support. That
argument is invalid: at a vertex `v` which is only a *head* of support edges,
`out_D(v) = 0` holds with no outgoing support edge, so a nonzero flow with
`out_D = in_D = 0` can live on a DAG as a matching of sources to sinks. The
verifier exhibits one at `L = 5`, `C = 00101`, where `H` is acyclic (two
vertices with out-degree `2`, no edges out of their targets) and the
`out = in = 0` space is one-dimensional. So only Theorem 3.3 stands; the
general criterion is the exact nullspace of Proposition 4.1.

## 4. The exact constraint system and the obstruction

### 4.1 Reduction to offset sets containing `L-1`

For an occurrence of the pattern at `A` starting at `y`, the window starting
at `x = y - min A` contains it at positions `x + a`, `a in A`. So

```
T_A(X)(phi) = sum_e c_X(e) [e_A = phi]                                    (*)
```

(the offset positions are unchanged). Hence balance of `S` against `C` at
degree `r` is `sum_e D(e) [e_A = phi] = 0` for every `A` with `|A| = r` and
every `phi`.

**Proposition 4.1 (proved here).** The system `(*)` for all `1 <= r <= L-1`
is equivalent to:

1. `out_D(u) = 0` for every vertex `u` (the case `A = (0,1,...,L-2)`);
2. for every offset set `A` with `L-1 in A`, `|A| <= L-1`, and every
   `phi`: `sum_{e : e_A = phi} D(e) = 0`.

*Proof.* If `L-1 not in A`, then `A subset [0,L-2]` and `e_A` depends only
on the tail vertex of `e`, so `(*)` reads
`sum_{u : u_A = phi} out_D(u) = 0`, which follows from (1). If `L-1 in A`,
`(*)` is (2). Conversely `A = (0,...,L-2)` is the vertex degree, giving
(1). `[]`

The case `A = {L-1}` of (2) is `in_D = 0`; the pair constraint of
Theorem 2.1 is `A = {0,L-1}`. The system (2) is the exact content of "the
truth is balanced up to degree `L-1`"; it is a linear system on the edge
weights of `G(C)`.

### 4.2 A nonzero solution

**Proposition 4.3 (computed exact; verifier [A]).** At `L = 3`,
`C = 0001011`, `W = 1001001`, `m = 1`, `S = C W` (length `h = 14`,
`p = 7`, `k = 2`):

1. `S` is primitive and pair-balanced at `t = 0,1,2`, and the remaining
   degree-2 constraint `A = {1,2}` holds as well (checked in verifier [A]),
   so it is `(L-1)`-balanced;
2. `c_S(u) = 2 c_C(u)` at every `(L-1)`-mer `u` (here `C` is not a simple
   cycle: its `2`-mers repeat), and `D = c_S - 2 c_C` is nonzero (eight
   nonzero entries) with `out_D = in_D = 0` and `sum_{e : e_A = phi} D(e)
   = 0` for every `A` containing `2` with `|A| <= 2`;
3. the own-length fibre of `c_S` has size `12`, so this `S` is not in
   `C_506`, and it lies outside the home slice `L >= 400` in any case.

This shows that the balance system alone does not force `D = 0` when
simplicity of `C` is dropped: a proof of `r0 <= L-1` must use the
singleton-fibre condition (`F(c_S) = 1`), the simplicity of `C`, or
`L >= 400`, exactly as the R-O1P-1 repair concluded for the earlier
attempt. Within simplicity the verifier searches `L = 3, 4, 5` (binary,
`|C| <= 2L+1`, `|W| <= 2L+1`, `m <= 3`, `|S| <= 3L+6`) and finds **no**
instance with `D != 0`; this is finite evidence only, complete for the
stated bounds. The verifier also records that at `L = 3`, `C = 001` the
circulation space with `out = in = 0` is one-dimensional but the
constraints of Proposition 4.1 kill it, so the constraint system is strictly
stronger than the circulation condition.

## 5. What this gives toward `J* = TB`, and what remains

**Proved.** At `r0 = L` the separating single patterns are full-window
`L`-mers with `N_e = p |D(e)| >= p` (Corollary 2.2), and `p | w`. The
rigidity criterion of Theorem 3.3 gives `r0 <= L-1` for the explicit class
of `C` with distinct `(L-2)`-mers. The exact
constraint system on `D` is Proposition 4.1.

**Not proved; `O1` stays OPEN.**

1. `D = 0` (equivalently `r0 <= L-1`) in general: Proposition 4.3 gives a
   nonzero solution of the whole system at `L = 3` with non-simple `C`
   (fibre `12`); within simplicity the bounded search finds none, and no
   argument using `F(c_S) = 1` or `L >= 400` is found. This is the R-O1P-1
   question, still **OPEN**.
2. `TB subset J*`: to put a `TB` truth with `r0 = L` in `J*` one needs a
   product weight with `G_v^2 >= (560 L/C_eff) V_v`. The full-window single
   pattern has `G_v = N_e >= p`, but the exact chain maximum `V_v`
   ([x10-o1-jp-506.md](x10-o1-jp-506.md) Theorem 4.2) depends on the chain
   and on `D`; no bound `V_v <= N_e^2 C_eff/(560 L)` is proved. At `L = 400`,
   `p = L` and `C_eff = C'` (e.g. `Q = 2`) the base bounds `Var <= V^{L-1}`
   (vertex degree) and `Var <= V^L` (full window) give
   `560 V^{L-1} L/C' = 283530... > 400^2` and
   `560 V^L L/C' = 298990... > 400^2` (exact rationals, verifier [C]), so at
   `C_eff = C'` the base bound alone does not put even the smallest `r0 = L`
   truth in `J*`. The comparison is not uniform in `Q`: at `Q = 3`
   (`C_eff = C_Q(3) = 22548731222`) the full-window comparison reverses,
   `560 V^L L/C_eff = 16610... < 400^2` (checked in the audit verifier
   [verify_506_x10_o1_tbdec_audit.py](verify_506_x10_o1_tbdec_audit.py)), so
   the recorded obstruction is specific to `C_eff = C'`; the exact chain
   maximum is computed in `O(1)` per weight but is a data-dependent rational.
3. `TB cap C_506` emptiness: no explicit `TB` truth is exhibited and none is
   excluded; the searches recorded in the share/fibre/L5 notes find no
   triple-balanced truth in their ranges.
4. Shared-one exclusion and length rigidity: untouched here (Conjectures
   5.1 of [x10-o1-share-506.md](x10-o1-share-506.md) and 2.3 of
   [x10-o1-rig-506.md](x10-o1-rig-506.md) stay **OPEN**).

The next useful packet on this route is a proof that `F(c_S) = 1` forces
`D = 0` (which would give `r0 <= L-1`), or a proof that `V_v` for a
separating full-window weight is below the `J*` threshold, or an explicit
`TB` truth. The first would settle the R-O1P-1 question that this note only
reduces.

## 6. Verifier

`python3 docs/research/verify_506_x10_o1_tbdec.py` (exact integers and
`Fraction`s only; the total check count is pinned and asserted at the end;
a failing block is fatal):

* `[A]` the vertex-balance instance of Proposition 4.3: `L = 3`, `p = 7`,
  `h = 14`, `k = 2`, primitivity, pair balance at every `t < L`,
  `c_S(u) = 2 c_C(u)`, `D` circulation and nonzero, every reduced constraint,
  fibre size `12`, and the `C_506` rejection `F != 1`;
* `[B]` the induced-graph criterion: `C = 0011`, `L = 5` (all `(L-2)`-mers
  distinct, `G(C) = C`, out-zero circulation dimension `0`); `C = 00101`,
  `L = 5` (a repeated `(L-2)`-mer, `G(C) != C`, acyclic high-degree subgraph
  but out-zero circulation dimension `1`, refuting the tempting extension);
  `C = 001`, `L = 3` (cyclic high-degree subgraph, out-zero circulation
  dimension `1`, killed by the Proposition 4.1 constraints);
* `[C]` the `L = 400` exact constants: `K = 16356417`, the vertex threshold
  `N >= 4164745301`, `R0 = 22`, and the base-variance comparisons
  `560 V^{L-1} L/C' > L^2`, `560 V^L L/C' > L^2`;
* `[D]` semantic mutations: a mutated `C` must break pair balance; a
  mutated `D` must break `out_D = 0`; a mutated `k` must break a vertex
  count; a repeated `(L-2)`-mer (`00101` against `0011`) must change the
  induced graph; a mutated numerator formula and a mutated threshold
  constant must be rejected.

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock (leaf
O1, `X7'` on the dense-intermediate regime `R3`; estimator knows neither
`h` nor `B`; `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case `O(nL)`): decide `TB = PB1 \ A3*` -- prove that some
product weight separates every truth of `TB` (in particular every
triple-balanced truth, the subset with `r0 in [4,L]`; the missing input for
`J* = TB`), or give an explicit `TB` truth; alternatively decide the
shared-one exclusion or length rigidity, which would empty the two-petal
part of `TB`.

**Result.** The vertex-degree structure is settled exactly (Theorem 2.1):
under `(L-1)`-balance, `c_S(u) = (h/p) c_C(u)` at every `(L-1)`-mer (and
`h/p` is an integer when `C` is simple), `D = c_S - (h/p) c_C` is a
circulation with `out_D = in_D = 0`, `p | w`, `D != 0` in `C_506`, vertex
numerators vanish and full-window numerators are `p |D(e)|` (Corollary 2.2: at `r0 = L` every
separating single pattern is full-window with `N >= p`). New rigidity
criterion: if every `(L-2)`-mer of `C` occurs exactly once, then `D = 0` and
`r0 <= L-1` (Lemma 3.2, Theorem 3.3); this is a genuine subcase of the open R-O1P-1
statement. The tempting extension to an acyclic high-degree subgraph is
refuted exactly (Remark 3.4). The balance constraints on `D` reduce exactly to
the offset sets containing `L-1` (Proposition 4.1), and that reduced
system has an explicit nonzero solution at `L = 3` with fibre `12`
(Proposition 4.3), so `D = 0` cannot be proved from balance alone. `TB
subset J*` is **not proved**: the full-window family separates, but the
threshold against its exact chain maximum is not bounded (at `L = 400`,
`p = L`, `C_eff = C'`: `560 V^{L-1} L/C' = 283530... > L^2` and
`560 V^L L/C' = 298990... > L^2`, exact; at `C_eff = C_Q(3)` the
full-window comparison reverses). `TB cap C_506`
stays **OPEN**; `O1` stays **OPEN** on `Res400`; no selector or constant
changes.

**Epistemic class.** New analytical proofs (Theorem 2.1, Corollary 2.2,
Lemma 3.2, Theorem 3.3, Proposition 4.1) modulo the audited imports of
Sec. 1.2; exact finite computations (`verify_506_x10_o1_tbdec.py`, blocks
`[A]`-`[E]`; Proposition 4.3, the bounded simplicity search and the
`L = 400` comparisons); explicitly
labelled open remainders (`D = 0`, `TB subset J*`, `TB`, shared-one, length
rigidity). Not an audit, not a Lean result; nothing is upgraded.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; oriented uniform-start reads of common length `L`; `N*`
knows `B` but not `h`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** Proofs in Sections 2-5; exact computations checked by
`verify_506_x10_o1_tbdec.py` (the `L = 3` instance is complete for its
parameters, the fibre count is an exact Euler enumeration, and the linear
algebra is exact over `Q`).

**Failed approaches.** (i) Proving `D = 0` from `out_D = 0` and the
circulation property alone: refuted by an explicit `L = 3` circulation
(Proposition 4.3) and by the `L = 3` `C = 001` instance where the system is
needed. (ii) The R-O1P-1 proof via nonnegativity of the circulation's
out-degrees: already removed by the audit (a nonzero circulation with zero
out-degree exists) and not retried. (iii) Bounding the full-window chain maximum by the base `V^L` (or by the
vertex bound `V^{L-1}`) to reach the `J*` threshold at `p = L`: at
`C_eff = C'` the exact comparison fails (`298990... > 160000`, resp.
`283530... > 160000`); at `C_eff = C_Q(3)` it reverses
(`16610... < 160000`), so this is an obstruction only at `C_eff = C'`. (iv) The vertex-pattern arm
at `r0 = L`: every vertex numerator is `0` (Corollary 2.2), so it cannot
fire. (v) Proving `D = 0` from acyclicity of the high-degree subgraph: the
zero-divergence flow only forces `2` outgoing support edges at tails, not at
heads; the verifier gives a nonzero flow on an acyclic instance (Remark
3.4).

**Recommended next packet.** (a) Prove `F(c_S) = 1 => D = 0` at the vertex
degree (equivalently `r0 <= L-1`), using the singleton fibre beyond balance;
the `L = 3` solution has `F = 12`, which is consistent with this. (b) Bound
the exact chain maximum of a separating full-window weight by
`N^2 C_eff/(560 L)` to obtain `TB subset J*` at `r0 = L`. (c) Shared-one
exclusion and length rigidity, untouched here. (d) Independent audit of
this note.

**Branch and commit.** `research/506-s50-o1tbdec-20261220`, based on
`origin/optimal-noisy` at `cc0fd14c`; this note, its verifier and the O1
gap-map update are committed on it (signed).

## Repairs (2026-12-20, independent audit)

Applied by [x10-o1-tbdec-506-review.md](x10-o1-tbdec-506-review.md); every
earlier repair (R-M2R2, R-O1JP, R-O1P, R-O1R, R1-R5, R-TB, R-r0, R-S, R-F,
R-L5) stays in force.

* **R-O1T-1 (Corollary 2.2 proof).** "(5) gives zero at the vertex degree"
  corrected to "(4)": (4) is the vanishing of the vertex-pattern numerator;
  (5) is the full-window formula.
* **R-O1T-2 (base-bound comparisons: Sec. 5 item 2, Result, failed approach
  (iii), gap-map paragraph).** The `J*` threshold is `(560 L/C_eff) V_v`, so a
  comparison made with `C'` establishes the obstruction only at
  `C_eff = C'`; and the full-window base is `V^L`, not `V^{L-1}` (that is the
  vertex-degree base). The text now states both exact comparisons at
  `C_eff = C'` and records that the full-window one reverses at `Q = 3`
  (`C_eff = C_Q(3) = 22548731222`: `16610... < 400^2`); no uniform-in-`Q`
  obstruction is claimed.
* **R-O1T-3 (Ledger Question).** "`TB` (triple-balanced truths)" and "every
  triple-balanced truth" restored to `TB = PB1 \ A3*` with the
  triple-balanced truths as the `r0 in [4,L]` subset: by R-TB1 and R-O1JP-4,
  at larger `L`, `TB` also contains truths with `r0 = 3`.
* **R-O1T-4 (inputs paragraph).** The balance note is cited for the
  divisibility `p/gcd(p,w) | M_t(C)(a,b)` but no argument below uses it; "is
  used for" narrowed to "is cited for ... (context only)".
* **R-O1T-5 (Proposition 4.3 item 1).** At `L = 3`, pair balance covers the
  offset sets `{0}`, `{0,1}`, `{0,2}` but not `{1,2}`; the remaining degree-2
  constraint is checked in verifier [A] and is named explicitly.
* **R-O1T-6 (honest summary).** The list of resources a proof of `D = 0`
  would need now includes the simplicity of `C`, as Sec. 4.2 already states.
* **R-O1T-7 (Verifier section, `[D]`).** "a mutated `(L-2)`-mer" narrowed to
  "a repeated `(L-2)`-mer (`00101` against `0011`)", which is what the check
  compares.
* **R-O1T-8 (O1 gap-map paragraph).** The cross-reference "Theorems 3.2-3.3"
  corrected to "Lemma 3.2 and Theorem 3.3" (the note has no Theorem 3.2).
