# Heavy-rank round: at most one out-branching vertex on a simple heavy cycle

Issue #506, round 10. Fixed read length \(L \ge 2\) only; no variable-\(L\)
statement is made or pursued here. Date checked: 2026-12-08 UTC.

This note records a kernel-checked formalization of §2 of
`heavy-cycle-runs-506.md` (the "at most one out-branching vertex on a heavy
cycle" lemma), built from the already verified BEST tree-weight formula and
the already verified local degree restrictions. It does not reprove the
count-one lemma or the heavy-degree lemma.

## Modules

* `AssemblyP1/HeavyCycleBranching.lean` -- abstract weighted BEST-graph
  statement, the arborescence construction, and the BEST weight inequality.
* `AssemblyP1/HeavyCycleSpectrum.lean` -- instantiation on the actual
  read-count spectrum of a primitive circular DNA genome with a singleton
  complete-spectrum fibre.

Build check:

```
lake build AssemblyP1.HeavyCycleSpectrum
```

The final modules depend only on `propext`, `Classical.choice` and
`Quot.sound` (`#print axioms` in both modules). There is no `sorry`, `admit`
or new `axiom`.

## Concrete vocabulary

For \(c : (\mathrm{Fin}\,L \to \alpha) \to \mathbb{N}\) on length-\(L\)
read types:

* `Branching c v`: two distinct positive outgoing read types at the
  de Bruijn vertex \(v\).
* `AtMostTwoOut c`, `HeavyOutUnique c`: the two local restrictions. Both
  are derived from normalized BEST weight one by calling
  `SingletonBESTDegree.not_three_out_of_bestWeight_one` and
  `SingletonBESTDegree.heavy_out_unique_of_bestWeight_one`; they are not
  reproved.
* `BestOne c`: `bestWeight c v = 1` at every vertex of positive outgoing
  degree.
* `localDegree c v`: `1` at a branching vertex, `max 1 (d v)` otherwise,
  where `d v` is the total outgoing multiplicity.
* `HeavyCycle c p`: a simple directed cycle indexed by `Fin p`
  (`[NeZero p]`), with injective vertex map `vert`, edge types `edge i`
  from `vert i` to `vert (i + 1)`, and `2 ≤ c (edge i)` for every `i`.
* `OutsideTree C`: a rank on vertices together with a positive outgoing
  choice at every outside vertex of positive degree, such that the rank
  strictly decreases along the chosen edge and is at least `p` outside
  the cycle.

## Kernel-checked statements

### Local BEST identity

`treeCount_mul_factorial_eq`: from `bestWeight c r = 1`,

\[
 \tau_r(c)\prod_v (d_v-1)! = \prod_e c_e! .
\]

`localDegree_mul_factorial`: using the two local restrictions,

\[
 \mathrm{localDegree}(v)\,(d_v-1)! = \prod_{e:\ \mathrm{tail}(e)=v} c_e! .
\]

At a branching vertex the positive outgoing counts are \(a,1\), so the
ratio is one; at a nonbranching vertex the unique outgoing type has
multiplicity \(d_v\).

`treeCount_eq_prod_local`: consequently

\[
 \tau_r(c) = \prod_v \mathrm{localDegree}(v).
\]

### Type arborescence

`cycleRank root i` is the number of successor steps from \(i\) to `root`
on the cyclic index set (`Fin p` as an additive group). It strictly
decreases along `i ↦ i + 1` for every \(i \ne \mathrm{root}\)
(`cycleRank_next_lt`).

`cycleChoice C O root` chooses the heavy cycle successor at every active
cycle vertex away from the root and the outside choice elsewhere.
`totalRank C O root` combines the cyclic rank with the outside rank;
`cycleTypeTree_rank` proves the rank-decrease certificate, giving

`cycleTypeTree C O root : TypeTree c (C.vert root)`.

The outside part is constructed rather than assumed: `EdgePath` is the
type of positive directed paths, `distToCycle` is the shortest path length
to the cycle, and `outsideTreeOfReach` turns any `ReachesCycle C` input
into `OutsideTree C` using a shortest-path first edge
(`exists_decreasing_edge`).

### The weight inequality

`two_mul_prod_local_le_treeWeight`: if `root` and `j` are distinct cycle
vertices and both are branching, then

\[
 2\prod_v \mathrm{localDegree}(v)
 \le \prod_{v \in \mathrm{Active}} c_{t(v)},
\]

where \(t\) is `cycleTypeTree C O root`. At nonbranching vertices the
chosen multiplicity equals \(d_v\) and cancels; at `j` the chosen cycle
edge is heavy, contributing the factor two.

### Main structural theorem

`branching_unique_on_heavy_cycle`: for `BestOne c`, a heavy cycle `C`
and an outside tree `O`,

\[
 \forall i\,j,\quad \mathrm{Branching}(v_i) \to
 \mathrm{Branching}(v_j) \to i = j .
\]

So a simple heavy cycle has at most one out-branching vertex. Combining
the weight inequality with `treeCount_eq_prod_local` and the
single-tree lower bound for the weighted arborescence sum gives
`2 * treeCount ≤ treeCount`, hence `treeCount = 0`, contradicting the
positive tree count implied by normalized BEST weight one.

### Actual spectrum

`HeavyCycleSpectrum.branching_unique_of_primitive_singleton`: for a
primitive circular DNA genome \(S\) with
`spectrumFibreCard S L = 1` and a heavy cycle \(C\) of
`readCount S L`, at most one vertex of \(C\) is out-branching.

The two inputs are discharged on the actual object:

* `BestOne (readCount S L)` from
  `SingletonBESTDegree.bestWeight_one_of_primitive_singleton`;
* `ReachesCycle C` from `truth_strongly_connected` (the window support is
  strongly connected), after identifying the positive read support with
  the window support (`support_readCount_eq`).

## Interfaces left explicit

* `HeavyCycle` is data: the theorem is conditional on a given simple heavy
  cycle. Existence of a heavy cycle, and the note's separate claim that
  every heavy cycle carries a branching vertex (from primitivity and
  strong connectivity), are not among the checked statements here.
* `OutsideTree` is the distance-decreasing interface. On the actual
  spectrum it is fully constructed from strong connectivity; for a
  general `c` it is an explicit hypothesis, though `ReachesCycle` already
  suffices via `outsideTreeOfReach`.
* The note's remaining clauses (the unique non-cycle entrance/exit of
  count one, the dual in-branching statement, contiguous runs, and the
  packing bound) are different statements and are not claimed here.

These are analytical or unformalized interfaces, not hidden assumptions
of the checked theorem: the checked statement lists every one of them as
a hypothesis or as constructed data.
