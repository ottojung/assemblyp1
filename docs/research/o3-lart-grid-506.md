# Finite-gap LART grid for left-captured O3-type windows (#506, exactly `epsilon = 1/20`)

Status: small exact packet note; not independently audited; not Lean-checked. 2026-12-31, written against `origin/optimal-noisy`. It builds on the merged [three-block-o3-506.md](three-block-o3-506.md), the DA end-extremes extension `o3-da-end-extremes-extension-506.md` (Lemma D(c), merged packet commit `79fe676e4`), and the one-end LART note `o3-one-end-lart-506.md` (Definition, Lemma 1, Corollary 2; merged packet commit `87580f437`). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Labels: [proved], [numerical], [judgement]. Links are relative to `docs/research/`.

## Question

Extend the fixed-gap LART certificate (handover priority 3, three-block certificates for O3-type truths) by a finite gap grid: name the left-captured bounded-tail-distance O3 subclass certified by an affordable constant-grid LART family, and obstruct coverage of the full left-captured class by any fixed finite grid below the arithmetic threshold.

## 0. Imports

As in the imported notes [imported, audited where stated there]. `L >= 400`, `lambda = L-1`. `S` is a primitive circular word of length `h > L`; `c(Q)` is the cyclic count of a sub-pattern `Q`; Lemma C2 gives `c(P) >= c(F)` for a sub-pattern `P` of a `lambda`-window `F`. An O3-type window `F` has `c(F)=1` and three near-copies differing from `F` only at variant columns `a_1<a_2<a_3` with `a_{i+1}-a_i >= beta` ([three-block-o3-506.md](three-block-o3-506.md), Definition). For split `k=b1+b2+b3 <= beta`, DA is obstructed on the one-end-captured class (Lemma D(c) of `o3-da-end-extremes-extension-506.md`). For a feasible tail gap `g`, `LART_{k,b1,b2,b3,g}` is the left-anchored rigid-tail family with `A1=[0,b1)`, `A2(d)=[d-b2,d)`, `A3_g(d)=[d+g-b3,d+g)`, admissible `d in [b1+b2, lambda-g]` (`o3-one-end-lart-506.md`, Definition). Write `D32 := a_3-a_2` for the tail distance.

## 1. Finite-gap LART grid

**Definition (LART grid).** [definition] Fix a split `k=b1+b2+b3 <= beta` and a finite set `G` of feasible tail gaps (`b3 <= g <= lambda-b3-(b1+b2)` for every `g in G`). Define
`LART_G(F) := union_{g in G} LART_{k,b1,b2,b3,g}(F)`.
This is an affordable `O(|G|*L)` family (one sliding parameter `d` per fixed gap). For a contiguous step `s := b2+b3-1 >= 1` and base `g_0`, define the contiguous grid
`G_m(g_0) := {g_0 + j*s : j=0,...,m-1}` (only those members that are feasible).

## 2. Grid dichotomy and bounded-tail-distance subclass

**Lemma 1 (finite-gap grid dichotomy).** [proved] Let `F` be a left-captured O3-type window (`a_1 < b1`) with variant columns `a_1<a_2<a_3`, gap `beta`, split `k=b1+b2+b3 <= beta`, and let `G` be a finite set of feasible tail gaps.

(a) *Grid certificate form.* If some `g in G` has nonempty
`I(g) := [a_2+1, a_2+b2] ∩ [a_3+1-g, a_3+b3-g] ∩ [b1+b2, lambda-g]`,
then for any `d in I(g)`, `P^{LART}_{d,g}(F)` covers all three variant columns and is a count-1 certificate iff no other `lambda`-window anchor of `S` agrees with `F` at `a_1,a_2,a_3` (Lemma 1(a) of `o3-one-end-lart-506.md`).

(b) *Grid obstruction.* If `I(g)` is empty for every `g in G`, then no member of `LART_G(F)` covers both `a_2` and `a_3`; every member leaves `a_2` or `a_3` uncovered and has count `>= 2 > c(F)` (Lemma 1(b) of `o3-one-end-lart-506.md`, applied to each `g`).

(c) *Arithmetic tail-distance window.* For a feasible `g`, the arithmetic intersection `[a_2+1,a_2+b2] ∩ [a_3+1-g,a_3+b3-g]` is nonempty iff
`D32-b2+1 <= g <= D32+b3-1`, equivalently `g-b3+1 <= D32 <= g+b2-1` (an interval of `s=b2+b3-1` integer values of `D32`). When moreover `a_2 >= b1+b2-1` and `a_3+b3 <= lambda`, this arithmetic condition implies `I(g)` nonempty (Lemma 1(c) of `o3-one-end-lart-506.md`).

(d) *Contiguous-grid coverage and obstruction.* Let `G_m(g_0)` be a contiguous feasible grid with step `s=b2+b3-1`. The arithmetic D32-values covered by `G_m(g_0)` are exactly the interval
`J_m(g_0) := [g_0-b3+1, g_0-b3+1 + m*s - 1]` (length `m*s`, a disjoint union of the per-gap windows). Consequently:
- any left-captured O3 window with `D32 in J_m(g_0)` and `a_2>=b1+b2-1`, `a_3+b3<=lambda` is `LART_{G_m(g_0)}`-compatible (extension);
- for any finite feasible gap set `G` and any integer interval `U..D` of feasible interior D32-values, if `D-U+1 > |G|*s` then some `D32 in U..D` is covered by no `g in G` (pigeonhole obstruction); in particular no fixed constant-size grid covers all feasible tail distances when `lambda` is large.

*Proof.* (a),(b) are the per-gap Lemma 1(a),(b) of `o3-one-end-lart-506.md` unioned/quantified over `g in G`. (c) is Lemma 1(c): the two length-`b2`/`b3` intervals intersect iff `a_2+1 <= a_3+b3-g` and `a_3+1-g <= a_2+b2`, i.e. `g <= D32+b3-1` and `g >= D32-b2+1`. The interior-range implication is Lemma 1(c). (d) For `g_j=g_0+j*s`, the covered D32 interval is `[g_j-b3+1, g_j+b2-1] = [g_0-b3+1+j*s, g_0-b3+1+(j+1)*s-1]`; these are adjacent and disjoint, so their union over `j=0,...,m-1` is `[g_0-b3+1, g_0-b3+1+m*s-1]`. For the obstruction, each `g in G` covers at most `s` integer D32-values by (c), hence `G` covers at most `|G|*s` values of the interval `U..D`. ∎

**Corollary 2 (named next subclass: bounded-tail-distance left-captured).** [proved + numerical] Fix split `k=b1+b2+b3<=beta` and a contiguous feasible grid `G_m(g_0)`.
- [proved] The *left-captured `G_m(g_0)`-bounded-tail-distance* O3 subclass (left-captured, interior `a_2>=b1+b2-1`, `a_3+b3<=lambda`, and `D32=a_3-a_2 in J_m(g_0)`) admits an affordable `O(m*L)` 3-variant-column certificate-form family `LART_{G_m(g_0)}`. The complementary *left-captured grid-incompatible* subclass (same side conditions but `D32 notin J_m(g_0)`) is obstructed for this fixed grid (every member count `>=2`).
- [proved] This extends fixed-gap LART: a window may be incompatible with a single `g` but compatible with another `g'` in the grid (a different tail-distance window).
- [proved] No fixed constant-size grid covers the full feasible interior left-captured tail-distance range once that range exceeds `|G|*s`; covering that full range needs at least `ceil((D-U+1)/s)` gaps (affordable only as `O(L^2)` in the worst bad case, not claimed).
- [numerical] Constructed left-captured witness (`L=1000,h=7000,lambda=999,k_S=39`, split `(13,13,13)`, `s=25`): for columns `(5,450,800)` (`D32=350`) the single gap `g=100` is obstructed but grid `G_2(100)={100,125}` is still obstructed while `G_11(100)` (covering up to D32 362) certifies it; for `(5,450,520)` (`D32=70`) gap `g=100` is incompatible but `g=70`/`G_1(70)` certifies; a D32 outside a chosen grid is obstructed on that grid and certified after extending the grid.

This is not a complete family for all one-end-captured O3-type windows, not a data-chosen gap rule, not a full left-captured closure, and not milestone 2 closure.

## 3. Verifier

[verify_506_o3_lart_grid.py](verify_506_o3_lart_grid.py) (`python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim per block and exits 1.

Blocks: **[A]** arithmetic grid coverage/obstruction (Lemma 1(c)-(d)); **[B]** constructed left-captured witnesses: single-gap obstruction but grid extension, and grid obstruction outside covered interval; **[C]** original O3 is not left-captured (sanity, grid not applicable); **[D]** links resolve.

## Ledger

- **Question.** Extend fixed-gap LART by a finite gap grid for left-captured O3 windows; name the bounded-tail-distance subclass and give the fixed-grid obstruction (#506 M2, exactly `epsilon=1/20`).
- **Result.** Defined `LART_G` / contiguous `G_m(g_0)` (`O(|G|*L)` candidates). Lemma 1: per-gap dichotomy lifts to the grid; arithmetic D32 compatibility is `g-b3+1 <= D32 <= g+b2-1`; contiguous grid covers exactly interval `J_m(g_0)` of length `m*s`; any fixed grid misses some feasible D32 when the range exceeds `|G|*s`. Corollary 2 names the left-captured bounded-tail-distance subclass and the grid-incompatible obstruction.
- **Epistemic class.** [proved] Definition, Lemma 1, Corollary 2 logical/arithmetic boundary. [numerical] constructed witnesses and count checks. [imported] Lemma C2, Lemma 2(1), Lemma D(c), LART Lemma 1.
- **Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h>=L>=2`, common `L`, $n$ iid uniform-start oriented reads, estimator gets neither $h$ nor $B$, target $N_A <= C N^*(B,L,\delta)$, $0<\delta<=1/8$, worst-case $O(nL)$). Witness uses `L=1000`, `h=7000`.
- **Evidence.** `docs/research/o3-lart-grid-506.md`; `python3 -I docs/research/verify_506_o3_lart_grid.py` (`OK`); `python3 -I docs/research/verify_506_o3_lart_grid.py --mutate` (fails); `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** A fixed constant-size gap grid cannot cover the full left-captured tail-distance range (pigeonhole). A data-chosen gap is not claimed; scanning all gaps is `O(L^2)`.
- **Recommended next packet.** Either (i) a data-chosen or two-parameter affordable rule (with a fixed-family/sample-union event) that selects a compatible gap for left-captured windows without `O(L^2)` enumeration, or (ii) a symmetric right-captured RART-grid note plus a combined one-end-captured bounded-tail-distance statement.
- **Branch/commit.** `research/506-s51-o3-family6-20261231` (this commit).
