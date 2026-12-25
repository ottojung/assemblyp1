# Lemma UNIT-Euler: balanced directed multigraph to cyclic quotient word (#506)

Status: research note, 2026-12-25. Scope: exactly `epsilon = 1/20`, milestone 3 (Lean)
support for Lemma UNIT. This note supplies one combinatorial step only: the
existence of a quotient cyclic word from a balanced divided multigraph. It does
not claim the full Lemma UNIT, milestone 2/3 completion, or a Lean proof.

## Question

Lemma UNIT (long-exact-repeat-proposer-506.md §4A) says: for a primitive
`S in C_506(L)`, the gcd of all `L`-mer counts of `S` is `1`. Its proof
divides every `L`-mer multiplicity by a common divisor `g > 1` and needs the
resulting balanced multigraph to spell a shorter cyclic word `S'` whose
`L`-spectrum is the divided spectrum. The spectrum-power half (SpectrumPower.lean)
and the non-primitivity of proper powers are already formalized. The missing
step is this Euler-circuit / spelling step. `AssemblyP1/BESTCyclic.lean`
packages cyclic edge orderings and their conversion to rooted tours; the
existence of such an ordering is Euler's theorem.

## Precise statement

Let `S` be a cyclic word of length `h >= L >= 2` over an alphabet, and let
`G_S` be its order-`(L-1)` de Bruijn multigraph:

- vertices: distinct `(L-1)`-windows `F_x = S[x, x+L-1)`;
- edges: one edge for each distinct `L`-window `W` of `S`, from `W[0,L-1)` to
  `W[1,L)`, with multiplicity `m_W = c(W)` (the cyclic count of that
  `L`-mer).  Positions `x` with the same `L`-window collapse to this single
  edge; the cyclic word `S` traverses every such edge at least once.

Because `S` is cyclic, `G_S` is balanced: for every vertex `v`,
`indeg(v) = outdeg(v) = c(v)` (the count of the corresponding `(L-1)`-window).
The support of `G_S` is strongly connected, since `S` itself is a closed walk
that uses every distinct `L`-window (hence every edge of `G_S`) at least once.

**Lemma UNIT-Euler (quotient existence).** If an integer `g >= 2` divides every
edge multiplicity `m_e` of `G_S`, then the divided multigraph `G'` with the
same vertices and edge set, but multiplicity `m'_e = m_e / g`, is balanced and
has strongly connected support. Hence `G'` has an Euler circuit `C'` of length
`M = h / g`. Let `e_0, ..., e_{M-1}` be the edges of `C'` in cyclic order.
Define a cyclic word `S'` of length `M` by

```
S'[i] = first symbol of e_i.
```

Then for every `L`-mer `u`,

```
c_{S'}(u) = c_S(u) / g.
```

Consequently the `g`-fold power `(S')^g` has the same `L`-spectrum as `S`
(SpectrumPower.spec_pow), and for `g >= 2` it is not primitive
(SpectrumPower.pow_not_primitive).

This is the witness direction needed by Lemma UNIT: if `S` were primitive and in
`C_506(L)`, the existence of `S'` would make `(S')^g` a second member of the
own-length `L`-spectrum fibre, contradicting `C_506(L)` membership.

## Proof sketch

1. **Balancedness and strong connectivity are inherited.** Dividing every
   multiplicity by `g` preserves the equality `indeg(v) = outdeg(v)` and leaves
   the support unchanged. The support is strongly connected because it carries
   the Euler circuit `S` of `G_S`.

2. **Euler circuit existence.** A finite directed multigraph whose support is
   strongly connected on its non-isolated vertices and which is balanced at
   every vertex has an Euler circuit (Euler's theorem). Here `G'` has
   `M = sum_e m'_e = (sum_e m_e)/g = h/g` edges, so the circuit has length `M`;
   the division is integral because `h = sum_e m_e` is a sum of multiples of `g`.

3. **Spelling.** The circuit satisfies `head(e_i) = tail(e_{i+1})` cyclically,
   i.e. `e_i[1, L-1) = e_{i+1}[0, L-2)`. Define `S'[i] = e_i[0]`. By
   induction along the cycle (Lemma W of long-exact-repeat-proposer-506.md),
   `S'[i + j] = e_i[j]` for `0 <= j < L` (indices modulo `M`), so the
   `i`-th `L`-window of `S'` is exactly `e_i`. Thus each edge label occurs once
   per circuit position, and its multiplicity in `S'` is its multiplicity in
   `G'`, namely `m_e / g`.

4. **Spectrum of the power.** By SpectrumPower.spec_pow, every `L`-window count
   of `(S')^g` is `g` times the corresponding count of `S'`, hence equals
   `c_S(u)`. By SpectrumPower.pow_not_primitive, `(S')^g` is not primitive for
   `g >= 2`.

5. **BESTCyclic.lean.** The module `AssemblyP1/BESTCyclic.lean` supplies the
   combinatorial packaging used for the Lean side: `Cycle` is exactly a cyclic
   ordering of edges with head/tail adjacency; `rootedListOfCycle` and
   `cycleOfRootedList` convert between such cyclic orderings and rooted tours;
   `normalized_cycle_count` and `root_independent_tree_count` give the BEST
   count. For this step, existence comes from Euler's theorem; BESTCyclic is the
   form in which the resulting ordering is consumed when formalizing the
   quotient word and, later, the counting half of Lemma UNIT.

## Parameters

- `h = |S|`, with `h >= L >= 2`.
- `g >= 2` a common divisor of all `L`-mer counts `m_e`.
- `M = h / g` (the length of `S'` and of the Euler circuit of `G'`).
- `L` is the read / window length; vertices have length `L - 1`.
- The spelling needs no lower bound on `M` relative to `L`; Lemma W covers
  closed walks of any length `M >= 1`. If `M < L`, then `S'` is not itself an
  admissible genome (length below `L`), but `(S')^g` has length `h >= L` and the
  spectrum equality still holds.
- Multiplicity cap: each `m'_e >= 1` is possible; zero-multiplicity edges are
  absent from the support and do not affect strong connectivity.

## Relation to Lemma UNIT

Lemma UNIT combines this step with:

- SpectrumPower.spec_pow: `(S')^g` has the same `L`-spectrum as `S`.
- SpectrumPower.pow_not_primitive: `(S')^g` is not primitive for `g >= 2`.
- The definition of `C_506(L)`: a primitive word whose own-length `L`-spectrum
  fibre is a singleton.

Given a primitive `S in C_506(L)` with a common divisor `g > 1`, the quotient
word `S'` produced here would yield a second, non-primitive member of the
fibre, contradicting membership. Hence no such `g` exists. The primitivity and
`C_506`-membership bookkeeping are not part of this note; they are the
remaining assembly.

## What remains

- Connect `IsPrimitive` in `AssemblyP1/SpectrumPower.lean` to the project's
  cyclic-primitivity notion used for `C_506(L)`.
- Assemble Lemma UNIT in Lean from this note, SpectrumPower, and the
  `C_506` definition.
- No claim is made here about milestone 2 or milestone 3 completion.

## Finite verification

`scripts/verify_506_lemma_unit_euler.py` checks the combinatorial step on small
cyclic words: it builds `G_S`, divides multiplicities by a common divisor `g`,
finds an Euler circuit of `G'` by Hierholzer's algorithm, spells `S'`, verifies
the divided `L`-mer counts, verifies the spectrum equality for `(S')^g`, and
checks primitivity. It prints `OK` on success and fails under `--mutate`.

## Ledger

- Question: state the Euler-circuit half of Lemma UNIT (balanced directed
  multigraph -> cyclic word with spectrum `c/g`) precisely enough to close the
  quotient-existence step.
- Result: Lemma UNIT-Euler as above: divided balanced strongly connected
  multigraph has an Euler circuit; spelling gives `S'` with divided spectrum;
  combined with SpectrumPower this yields the contradiction used by Lemma UNIT.
- Epistemic class: mathematical proof sketch / combinatorial lemma statement;
  not Lean-checked; no completion claim.
- Assumptions: `h >= L >= 2`; `g >= 2` divides all `L`-mer counts; `G_S`
  balanced and strongly connected (follows from `S` cyclic); Euler's theorem for
  directed multigraphs; Lemma W for spelling.
- Evidence: finite checker
  `scripts/verify_506_lemma_unit_euler.py` (Hierholzer spelling and spectrum
  equality on small words); `AssemblyP1/BESTCyclic.lean` and
  `AssemblyP1/SpectrumPower.lean` for the Lean-side packaging.
- Failed approaches: none recorded for this step; the earlier "easy half"
  note (lean-506-spectrum-power-506.md) deliberately left this step open.
- Recommended next packet: assemble Lemma UNIT in Lean by combining this note
  with SpectrumPower and the project's primitivity / `C_506` definitions, then
  an independent audit packet.
- Branch and commit: `research/506-s51-lemmauniteuler-20261225`.
