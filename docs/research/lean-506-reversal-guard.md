# Reversal symmetry of the 5% read law in Lean, with the strong guard and the `H_R1` branch still open (#506 milestone 3)

Status: **research note plus kernel-checked Lean module**. Session 50,
2026-12-13, branch `research/506-s50-leanrev-20261213`, based on
`origin/optimal-noisy` at `0c0f8510`. Exactly `epsilon = 1/20`; no other
noise rate is considered. No milestone completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2/3: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This note changes no goal and proves no general lower bound.

Companion finite verifier:
[verify_506_lean_rev.py](verify_506_lean_rev.py) (standard library only,
exact `Fraction` arithmetic, no randomness, no floating point in any
decision). It is a supplement for small instances, not a proof.

## 0. Result

Kernel-checked in the new module `AssemblyP1/Noisy5Reversal.lean`
(namespace `AssemblyP1.Noisy5Reversal`), for the repository's existing 5%
read law `noisy5Law = noisyLaw (1/20)` (`AssemblyP1/Noisy5AdjacentLower`):

| Note statement (`x10-wholeread-decoder-506.md` on `origin/research/506-s50-wholeaudit-20261213`, audited PASS for Theorem A) | Lean object | Status |
|---|---|---|
| Theorem A: `q_{rev S}(y) = q_S(rev y)` | `noisy5Law_revGenome` | **kernel-checked for every `L`** (no `L >= 2` needed) |
| clean-law core of Theorem A | `readLaw_revGenome` | **kernel-checked** |
| channel reversal covariance | `readChannel_revRead`, `transform_revRead` | **kernel-checked** |
| Corollary A1: reversal-invariant statistics are indistributed | `eventProb_revGenome_of_invariant`, `eventProb_revGenome_statistic` | **kernel-checked** |

Exact statements:

* `readLaw_revGenome (S : DNAGenome) (L : ℕ) (y : DNARead L) :
  readLaw (revGenome S) L y = readLaw S L (revRead y)`
* `readChannel_revRead {ε : ℝ} {L : ℕ} (x y : DNARead L) :
  readChannel ε (revRead x) y = readChannel ε x (revRead y)`
* `noisy5Law_revGenome (S : DNAGenome) (L : ℕ) (y : DNARead L) :
  noisy5Law (revGenome S) L y = noisy5Law S L (revRead y)`
* `eventProb_revGenome_of_invariant {n L : ℕ} (S : DNAGenome)
  (E : (Fin n → DNARead L) → Prop) (hE : ∀ r, E (fun i => revRead (r i)) ↔ E r) :
  eventProb (noisy5Law (revGenome S) L) n E = eventProb (noisy5Law S L) n E`
* `eventProb_revGenome_statistic {n L : ℕ} {β : Type} (S : DNAGenome)
  (F : (Fin n → DNARead L) → β) (a : β) (hF : ∀ r, F (fun i => revRead (r i)) = F r) :
  eventProb (noisy5Law (revGenome S) L) n (fun r => F r = a) =
    eventProb (noisy5Law S L) n (fun r => F r = a)`

Here `revRead y = fun i => y (Fin.rev i)` and `revGenome S` is the circular
word `i ↦ S.sym (Fin.rev i)` of the same length; `readLaw` and `noisy5Law`
are the repository definitions (`ResearchPopulation.readLaw`,
`Noisy5AdjacentLower.noisy5Law`). This is Theorem A of the note at its
audited scope, with the corollary requested by the packet (Corollary A1).
The Lean form of Corollary A1 is the coin-free case: `F` is a statistic of
the read tuple only, since branch coins are not modelled in this module;
the source corollary allows `F` to use the branch's coins as well.

## 1. Proof outline in Lean

1. `readChannel_revRead`: the product channel is a product over positions, and
   reversal is a permutation of `Fin L` (`Equiv.prod_comp` for the involution
   `Fin.rev`).
2. `transform_revRead`: reindexing the transform sum by the read involution,
   using step 1.
3. `revGenome_window`: for the start permutation
   `revStart t = -(t + L) mod h`, the `t`-th window of `revGenome S` is the
   reversal of the `revStart t`-th window of `S`. The index identity is pure
   modular arithmetic, proved by casting to `ZMod h` (`window_index`,
   `nat_eq_of_cast_eq`); `revStart` is an involution (`revStart_involutive`).
4. `readLaw_revGenome`: `circularReadPMF` is a sum over starts of indicators of
   windows; step 3 turns the left side into the sum over the reindexed starts.
5. `noisy5Law_revGenome`: `noisyLaw = transform (1/20) (readLaw)`, steps 2 and 4.
6. `eventProb_revGenome_of_invariant`: the `n`-fold likelihood of a reversed
   tuple under `rev S` equals the likelihood of the tuple under `S` (step 5
   coordinatewise), and the event is invariant, so reindexing the tuple sum by
   the involution `revTupleEquiv` gives the claim. `..._statistic` is the
   specialization `E = (F = a)`.

No hypothesis beyond the definitions is used; in particular no `L >= 2`, no
primitivity, no promise class.

## 2. What is not formalized

* **Lemma A2 of the note** (`(P-complete)` impossibility for an indistributed
  output): it speaks about the note-level `(P-complete)` predicate, branch
  home classes and Definition P, which are not Lean objects in this
  repository. The statistical content is elementary (disjoint events with
  equal probabilities give success `<= 1/2`), but formalizing it faithfully
  would require that whole branch/obligation vocabulary, so it is left open
  here rather than restated with weaker invented definitions.
* **Theorem B / Corollary B3 (mirror family)**: not attempted here.
* **(2) The strong length guard** (`full-read-bl-guard-strong-506.md`):
  its **deterministic core is kernel-checked** here, modulo the one audited
  import (I-TINY), in `AssemblyP1/Noisy5BLGuardCore.lean`; see Section 2.1.
  Still open: `Lemma CV`, `Lemma Q0`, the Proposition CONC concentration
  events and the error bound of `Psi_U`.
* **(3) The `H_R1` branch of `X10'`** ([x10-decoder-506.md](x10-decoder-506.md)):
  not formalized in this packet. Theorem A12 needs a de Bruijn multigraph of
  the cyclic 9-mer spectrum, `R1mult`, Euler circuits and 9-mer rigidity;
  none of that vocabulary exists in Lean yet.

## 2.1 The strong-guard deterministic core (kernel-checked)

`AssemblyP1/Noisy5BLGuardCore.lean` (namespace `AssemblyP1.Noisy5BLGuardCore`)
defines the population statistics of Section 4 of
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) on the
repository's `DNAGenome`/`DNARead` types:

* `Wblock S L = sum_a Var_W(count_a(W))` (definition `Wblock`, over the
  uniform-start clean length-`L` window), `Wlet = lam5^2 * Wblock` with
  `lam5 = 14/15`;
* `Pdiff S g = lam5^2 L^2 sum_a (p_a(S) - p_a(g))^2`,
  `gamma S g a = lam5 |p_a(S) - p_a(g)|`, `gammaLet = Wlet + Pdiff`;
* `lagGenome R_S(t;a,b)`, `lagRead R_g(t;a,b)`,
  `Delta S g s a b = R_S(h-L+s;b,a) - R_g(s;b,a)`,
  `Dmax S g = max_{1<=s<=L-1, a, b} |Delta|`;
* `TinyEmpty L`: exactly (I-TINY), the audited imported emptiness statement
  of `full-read-bl-e9word-506.md` (Theorem EMPTY-TINY-E2 plus its Section 4.3
  corollary), as a hypothesis.

Kernel-checked:

* `genomeCount_sum`, `readCount_sum`, `genomeFreq_sum`, `readFreq_sum`;
* `freq_gap_quantum`: a nonzero letter-frequency gap is at least
  `1/(L h)` (the note's small-letter quantum);
* `lemma_split`: for every `S` with `L < |S| < 2L`, `L >= 18`, primitive `S`,
  every primitive length-`L` word `g` and `TinyEmpty L`,
  `Dmax >= 1/(50|S|)` or some letter has `gamma_a^2 >= 49/(225 L^4)` or
  `gamma_a^2 >= 1/(2000 L^3)`, or `Wlet >= 1/(500 sqrt L)`.

This is exactly the note's deterministic case split, from (I-TINY) and the
definitions; `#print axioms lemma_split` reports only the standard three
axioms. The probabilistic half of the guard (Lemma CV, Lemma Q0,
Proposition CONC, the `Psi_U` error bound, and the composition with the tag
mechanism) is not formalized.

## 3. Build and axiom evidence

Environment: billy-dev (4 cores, 15 GB RAM, no swap), Lean `v4.34.0`,
`LEAN_NUM_THREADS=4`, one `lake build` at a time. The worktree's `.lake` was
populated by copying the package tree and the compiled `lib` from an
already-built checkout of the same commit (no Mathlib build from source; the
package files are not modified). The copied `lib` traces did not match this
worktree's paths, so lake replayed/rebuilt the library; the build was
interrupted several times by the host (SIGKILL with no Lean error line) and
each time resumed from lake's cache.

```
LEAN_NUM_THREADS=4 lake build --wfail AssemblyP1.Noisy5Reversal
Build completed successfully (9150 jobs).
info: AssemblyP1/Noisy5Reversal.lean:261:0: 'AssemblyP1.Noisy5Reversal.readLaw_revGenome' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1/Noisy5Reversal.lean:262:0: 'AssemblyP1.Noisy5Reversal.noisy5Law_revGenome' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1/Noisy5Reversal.lean:263:0: 'AssemblyP1.Noisy5Reversal.eventProb_revGenome_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: AssemblyP1/Noisy5Reversal.lean:264:0: 'AssemblyP1.Noisy5Reversal.eventProb_revGenome_statistic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For `AssemblyP1/Noisy5BLGuardCore.lean` (Section 2.1):

```
LEAN_NUM_THREADS=4 lake build --wfail AssemblyP1.Noisy5BLGuardCore
Build completed successfully (9151 jobs).
info: AssemblyP1/Noisy5BLGuardCore.lean:354:0: 'AssemblyP1.Noisy5BLGuardCore.lemma_split' depends on axioms: [propext, Classical.choice, Quot.sound]
```

And for the root, with both modules imported:

```
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
Build completed successfully (10033 jobs).
```

The five endpoints are also registered in `AssemblyP1.lean` with their
`#print axioms` lines. Neither module uses `sorry`, `admit` or `axiom`, the
root log contains no `sorryAx`, and the only axioms reported are the three
standard ones.

## 4. Finite verifier

`python3 docs/research/verify_506_lean_rev.py` (exact `Fraction`
arithmetic):

```
[ok] [A] 5% channel rows sum to 1 and K(a,b) = K(b,a) (exact)
[ok] [B] q_rev(S)(y) = q_S(rev y) for 49040 (S, y) pairs and q_S is a probability law (exact)
[ok] [C] invariant statistic F has the same law under S and rev S for every S of length 3 (exact, n = 2, L = 2)
[ok] [C] chiral S = ACGT: oriented law differs from rev S, invariant statistic does not (exact)
[ok] [D] binary words L=2..6: 288672 pairs satisfy (BND) or (UM) or (Q) or the tiny residual; all 60 residual S are imprimitive (finite instance of (I-TINY))
OK: all reversal and guard-core checks passed (49040 read-law checks)
```

`[B]` enumerates all circular words `S` with `h = |S| ∈ {2,3,4}` and all reads
`y` with `L ∈ {0,..,4}` (`h = 4` only for `L <= 3`), and `[C]` is Corollary A1
on a toy branch at `n = 2`, `L = 2`, including a chiral truth where the
oriented law differs but the reversal-invariant statistic's law does not.
`[D]` is the finite binary instance of the deterministic guard core of
Section 2.1: for every `L = 2..6`, `h = L+1..2L-1`, `S` of length `h` and `g`
of length `L` over `{A,C}`, exact `Fraction` computation of `W_block`,
`Pdiff`, `gamma_a` and `Dmax` shows the Lemma SPLIT alternatives hold
outside the tiny residual (equal frequencies, `gamma_Let < 1/(250 sqrt L)`
checked squared, `Dmax < 1/(50h)`), and every pair of that residual has
imprimitive `S` (the finite instance of the audited import (I-TINY)).
These are finite instances; the general statements are the Lean theorems.

## Ledger

- **Question.** Formalize Theorem A of
  `x10-wholeread-decoder-506.md` at exactly
  `epsilon = 1/20` in the existing repository 5% channel, together with the
  corollary that a branch depending only on a reversal-invariant statistic has
  the same output law under `S` and `rev S`.
- **Result.** Kernel-checked: `noisy5Law_revGenome`, the clean-law core
  `readLaw_revGenome`, the channel covariance `readChannel_revRead` /
  `transform_revRead`, and the event/statistic forms of Corollary A1
  (`eventProb_revGenome_of_invariant`, `eventProb_revGenome_statistic`), for
  every read length and every circular genome, at exactly `1/20`; and, modulo
  the audited import (I-TINY) only, the deterministic core of the strong guard
  (`Wblock`, `Wlet`, `Pdiff`, `gamma`, `gammaLet`, `Delta`, `Dmax`,
  `TinyEmpty` definitions, `freq_gap_quantum` and `lemma_split`), in
  `AssemblyP1/Noisy5BLGuardCore.lean`.
- **Epistemic class.** Kernel-checked Lean (the mathematical argument is the
  independently audited Theorem A/Corollary A1 of the note); exact finite
  verifier as a supplement.
- **Assumptions.** The existing repository model and 5% channel only
  (`noisy5Law`, `readLaw`, `DNAGenome`, `DNARead`); no new modelling
  assumption, no new axiom.
- **Evidence.** `AssemblyP1/Noisy5Reversal.lean`, `lake build --wfail`, the
  `#print axioms` lines of the module, and `verify_506_lean_rev.py`.
- **Failed approaches / obstacles.** None for Theorem A itself. Lemma A2 was
  not formalized because it needs the note-level `(P-complete)`/branch
  vocabulary. For the guard, the probabilistic half (`Lemma CV`, `Lemma Q0`,
  `Proposition CONC`, the `Psi_U` error bound) was left open: its inputs
  ((I-VAR), (I-LET1), (I-VTEST), Bernstein) are not yet Lean objects, and only
  the deterministic split was in reach in this packet. The mirror family and
  the `H_R1` branch are open as described in Section 2.
- **Recommended next packet.** Formalize the probabilistic half of the strong
  guard from the audited imports: Lemma CV and Lemma Q0 (the centred letter
  statistic and its variance) over `Wlet`, then the Bernstein events of
  Proposition CONC; separately, formalize the `R1mult` graph core of
  Theorem A12 (loop lemma, single non-loop cycle, forced Euler traversal).
- **Branch and commit.** `research/506-s50-leanrev-20261213`, based on
  `origin/optimal-noisy` at `0c0f8510`.
