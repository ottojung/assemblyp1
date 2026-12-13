# Independent audit of the reversal/guard Lean packet (#506 milestone 3, exactly `eps = 1/20`)

Status: **independent audit, not the author's note.** Overall verdict:
**PASS with repairs** (documentation and verifier only; no defect found in a
Lean statement or proof). Exactly `eps = 1/20`; no other noise rate is
considered. No milestone completion is claimed, and this audit proves no
general lower bound.

Audited branch: `origin/research/506-s50-leanrev-20261213` at `0a7c8794`
(commits `9dd741f5` reversal, `0a7c8794` guard core), based on
`origin/optimal-noisy` at `0c0f8510`. Merge target checked:
`origin/optimal-noisy` at `214a96ce`. This audit lives on
`research/506-s50-leanrevaudit-20261213`, based on the audited branch, with a
repair commit and this note. The worktree is
`/workspace/assemblyp1-session50-20261212/leanrevaudit`.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. Statements say what the notes claim (definitions, vacuity, ranges) | **PASS with repair** (R-B, R-C, R-D: note wording only) |
| 2. Proof hygiene (`sorry`, `axiom`, `#print axioms`) | **PASS** |
| 3. Build of both modules and the root with `--wfail` | **PASS** |
| 4. Merge with current `origin/optimal-noisy` and rebuild | **PASS** |
| 5. Note states status honestly and `check-research-docs.py` passes | **PASS with repair** (R-A verifier, R-E stale recommendation) |

No repair changes a Lean statement or proof. The repairs are one verifier
comparison and note wording.

## 1. Method and definitions read

I read the two new modules in full and every definition the endpoints
depend on: `Genome`, `Genome.window` and `Genome.cycl`
(`AssemblyP1/SourceFaithfulIs.lean`), `circularReadPMF`
(`AssemblyP1/FiniteReadRecoveryGenome.lean`), `readLaw`
(`AssemblyP1/ResearchPopulation.lean`), `baseChannel`, `readChannel`,
`transform`, `noisyLaw` (`AssemblyP1/NoisyReadModel.lean`), `noisy5Law`
(`AssemblyP1/Noisy5AdjacentLower.lean`), `tupleLikelihood`, `eventProb`
(`AssemblyP1/FiniteReadRecovery.lean`), `IsPrimitive`
(`AssemblyP1/PopulationReduction.lean`), and the guard statistics
`Wblock`, `Wlet`, `Pdiff`, `gamma`, `gammaLet`, `lagGenome`, `lagRead`,
`Delta`, `Dmax`, `TinyEmpty` (`AssemblyP1/Noisy5BLGuardCore.lean`).

The read model is the oriented uniform-start circular window law: reads are
forward windows of the truth, no complementary strand, and `noisy5Law` is
`transform (1/20) (readLaw S L)`. `baseChannel (1/20)` is `19/20` on a
match and `1/60` off it. This is exactly the model of
`x10-wholeread-decoder-506.md` on current `origin/optimal-noisy`, whose
`rev(S)_i = S_{h-1-i}` and `rev(y)_i = y_{|y|-1-i}` agree with
`revGenome` (`S.sym (Fin.rev i)`, no complement) and `revRead`
(`y (Fin.rev i)`).

## 2. Item 1 - statements: PASS with repair (note wording only)

* **Theorem A.** The source states `q_{rev S}(y) = q_S(rev y)` for every
  circular `S`, every read `y`, `L >= 2`; `noisy5Law_revGenome` proves it for
  every `L` (a strictly stronger statement, not a weakening) and every
  `S : DNAGenome`, `y : DNARead L`. `readLaw_revGenome`,
  `readChannel_revRead` and `transform_revRead` are the displayed
  intermediate identities; `readChannel_revRead`/`transform_revRead` are
  general in `eps`, which is only a stronger algebraic identity (the claimed
  law is `noisy5Law`, i.e. `eps = 1/20`).
* **TinyEmpty versus (I-TINY).** `TinyEmpty L h2` is
  `forall S g, L < |S| -> |S| < 2L -> S primitive ->`
  `(forall a, p_a(S) = p_a(g)) -> gamma_Let < 1/(250 sqrt L) ->`
  `Dmax < 1/(2|S|) -> False`. That is word for word the audited (I-TINY) of
  [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
  (Section 1 scope table), which is Theorem EMPTY-TINY-E2 plus the
  Section 4.3 corollary of
  [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md): no primitivity
  of `g` and no `E_9` are assumed. It is **not stated more strongly** than
  the audited import.
* **Lemma SPLIT.** `lemma_split` concludes exactly the three alternatives
  `(BND) Dmax >= 1/(50h)`, `(UM) exists a, gamma_a^2 >= 49/(225 L^4) or
  gamma_a^2 >= 1/(2000 L^3)`, `(Q) Wlet >= 1/(500 sqrt L)`, with
  `Delta_{s,a,b} = R_S(h-L+s;b,a) - R_g(s;b,a)` and `Dmax` the max over
  `1 <= s <= L-1`. `hL : 18 <= L` is the range claimed in the note (the
  source proof does not need it, but the guard only uses it at `L >= 18`);
  `g` primitivity is in the source's Lemma SPLIT context ("a primitive
  length-`L` word `g`"). The extra hypothesis is not used in the proof.
* **Corollary A1.** `eventProb_revGenome_of_invariant` and
  `eventProb_revGenome_statistic` are the coin-free form of the source
  Corollary A1: `F` depends on the read tuple only, and branch coins are not
  modelled. This is a special case, not an overstatement, but the note now
  says so explicitly (R-D).

No hypothesis that can never hold, no conclusion assumed as a hypothesis,
no definition that trivialises a claim, no swapped quantifier, no constant
hidden in a hypothesis and no range narrower than the note claims was found.
`TinyEmpty` is a hypothesis by design, exactly as the note says; the
conclusion `lemma_split` is therefore conditional on (I-TINY), which is the
audited import and not reproved here.

## 3. Item 2 - proof hygiene: PASS

Grep over the two new modules for `sorry`, `admit`, `axiom`, `constant`,
`opaque`, `implemented_by`, `extern`, `unsafe`, `native_decide` and
`set_option`: the only hit is the prose "no new axiom" in
`Noisy5Reversal.lean`. No `set_option` override exists in either module.

Independent `#print axioms` (a throw-away `/tmp` file importing both modules,
not committed) reports, for every endpoint,

```
readLaw_revGenome, readChannel_revRead, transform_revRead,
noisy5Law_revGenome, eventProb_revGenome_of_invariant,
eventProb_revGenome_statistic, freq_gap_quantum, lemma_split
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

- only the three allowed axioms. The same three are printed for the five
  endpoints registered at the end of `AssemblyP1.lean`. No `sorryAx`
  appears in any of the three build logs.

## 4. Item 3 - build: PASS

In my worktree, with `.lake/packages` and the compiled `.lake/build` copied
from the existing checkout (the original was not modified), Lean
`v4.34.0`, one build at a time:

```
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5Reversal
  -> Build completed successfully (9150 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardCore
  -> Build completed successfully (9151 jobs).
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
  -> Build completed successfully (10033 jobs).
```

All three exit `0`, with no warnings and no `sorryAx`. The job counts
reproduce the note's `9150 / 9151 / 10033` exactly (the note used
`LEAN_NUM_THREADS=4`; the count does not depend on it).

## 5. Item 4 - merge with current `origin/optimal-noisy`: PASS

Current `origin/optimal-noisy` is `214a96ce` (fetched
`214a96ce27148b4c9a33a1a53bd38871c0bb49c9`). Between the branch base
`0c0f8510` and `214a96ce` only 39 documentation files changed; no Lean
source, `lakefile.lean` or toolchain file changed.

```
git merge-tree --write-tree origin/optimal-noisy <audit branch>
  -> tree c320df4b..., exit 0 (no conflicts)
git checkout -B audit-merge-test origin/optimal-noisy
git merge --no-ff <audit branch>
  -> merge commit 3e464d2f (local scratch branch, not pushed), no conflicts
LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1
  -> Build completed successfully (10033 jobs), exit 0
```

The merge is clean and the merged tree still builds at the same job count.
The scratch merge commit was not pushed to `optimal-noisy` (or anywhere).

## 6. Item 5 - note honesty and documentation check: PASS with repair

The note's status section and Section 2 are honest about the boundary: it
labels Theorem A and the split as kernel-checked, labels (I-TINY) as an
imported audited hypothesis, and explicitly lists as **not** formalized
Lemma CV, Lemma Q0, the Proposition CONC concentration events, the `Psi_U`
error bound, Lemma A2 and the `H_R1` branch of `X10'`. It claims no
milestone completion and no general lower bound. `python3
scripts/check-research-docs.py` passes.

Defects found and repaired (R-A to R-E below):

* `verify_506_lean_rev.py` `[D]` compared `Wlet + Pdiff` with
  `1/(62500 L)` directly, while the docstring and note describe
  `gamma_Let < 1/(250 sqrt L)` checked in squared form. The comparison is
  now `(Wlet + Pdiff)^2 < 1/(62500 L)` (`gamma_Let >= 0`), so the residual
  is the actual (I-TINY) residual. The corrected check still gives 60
  residual pairs, all with imprimitive `S`, and the script still exits `0`.
* the note's proof outline cited a non-existent lemma `index_identity`
  (the Lean name is `window_index`);
* the note said "every length-`L` word `g`" where both the Lean signature
  and the source Lemma SPLIT have primitive `g`;
* the note did not disclose that the Lean Corollary A1 is the coin-free
  case;
* the "Recommended next packet" still recommended the deterministic split
  that this packet had already formalized.

## 7. Repairs applied

Repairs are in commit `69626eaf` on
`research/506-s50-leanrevaudit-20261213` (based on the audited branch), signed
like the repository's other commits. No Lean file was changed, so no Lean
statement changed and the build evidence above carries over unchanged.

* **R-A** `verify_506_lean_rev.py` `[D]`: use
  `(Wlet + Pdiff) ** 2 < Fraction(1, 62500 * L)` (squared form of
  `gamma_Let < 1/(250 sqrt L)`).
* **R-B** `lean-506-reversal-guard.md`: `index_identity` -> `window_index`.
* **R-C** `lean-506-reversal-guard.md`: "every length-`L` word `g`" ->
  "every primitive length-`L` word `g`" for `lemma_split`.
* **R-D** `lean-506-reversal-guard.md`: disclose that the Lean Corollary A1
  is the coin-free case (branch coins are not modelled).
* **R-E** `lean-506-reversal-guard.md`: replace the stale next-packet
  recommendation with the probabilistic half (Lemma CV, Lemma Q0,
  Proposition CONC) and the `R1mult` graph core.

## Ledger

- **Question.** Is the Lean work of
  `origin/research/506-s50-leanrev-20261213` (tip `0a7c8794`) sound,
  faithful to its notes and to the audited sources at exactly
  `eps = 1/20`, and safe to merge into current `origin/optimal-noisy`?
- **Result.** Yes, with repairs: no defect in a Lean statement or proof;
  all endpoints depend only on `propext`, `Classical.choice`, `Quot.sound`;
  the three claimed build counts reproduce; the merge with `214a96ce` is
  conflict-free and builds. Repairs R-A to R-E are documentation/verifier
  only.
- **Epistemic class.** Independent audit of kernel-checked Lean (reproduced
  locally), plus exact finite verifier evidence. (I-TINY) remains an
  imported audited hypothesis, not reproved here.
- **Assumptions.** The package tree and compiled library were copied from
  the existing checkout; the original was not modified. The audited branch
  is based on `0c0f8510`, not on current `optimal-noisy`; the merge was
  tested separately.
- **Evidence.** Build logs for `9150`, `9151` and `10033` jobs; independent
  `#print axioms`; the corrected verifier run; the clean merge tree and the
  merged rebuild; `check-research-docs.py` passing.
- **Failed approaches.** Tried to make `TinyEmpty` stronger than (I-TINY)
  (it is not), to find a vacuous or trivialising statement, a hidden
  constant, or a quantifier swap (none found), and to break the merge
  (it is clean).
- **Recommended next packet.** The probabilistic half of the strong guard
  from the audited imports: Lemma CV, Lemma Q0, Proposition CONC and the
  `Psi_U` error bound; separately the `R1mult` graph core of Theorem A12.
- **Branch and commit.** `research/506-s50-leanrevaudit-20261213`, based on
  `origin/research/506-s50-leanrev-20261213` (`0a7c8794`); repair commit
  `69626eaf`; this audit note is the tip commit of the branch.
