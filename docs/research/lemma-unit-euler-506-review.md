# Independent audit: Lemma UNIT-Euler half note (#506)

**Date:** 2026-12-25  
**Audit target:** `origin/research/506-s51-lemmauniteuler-20261225` at
`f20829746737d1f7ac93ee8a169aad47cdeef235`
("research: Lemma UNIT Euler-circuit half note and verifier (#506)"). Audited from scratch
in worktree `lemmauniteuleraudit` on branch
`research/506-s51-lemmauniteuleraudit-20261225`, based on the target commit with
`origin/optimal-noisy` merged in for integration context. The audited files
`docs/research/lemma-unit-euler-506.md` and `scripts/verify_506_lemma_unit_euler.py`
were compared against the target commit; only the repairs listed below changed the note.

**Scope:** exactly the #506 milestone-2 scope lock
(`docs/research/joint-input-linear-goal-506.md`): exactly `epsilon = 1/20`,
primitive circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching permitted, estimator receives neither `h` nor `B`. This
note is one combinatorial support step for the Euler-circuit half of Lemma UNIT;
it does not claim milestone 2/3 completion, a Lean proof, or a full Lemma UNIT
assembly.

**Sources read:** `HANDOVER.md` (workspace root), `docs/research/joint-input-linear-goal-506.md`,
target note `docs/research/lemma-unit-euler-506.md`, target verifier
`scripts/verify_506_lemma_unit_euler.py`, `docs/research/long-exact-repeat-proposer-506.md`
(§1.1, §4A, Lemma W), `docs/research/lean-506-spectrum-power-506.md`,
`AssemblyP1/SpectrumPower.lean`, `AssemblyP1/BESTCyclic.lean`.

## Item 1 — Statement and proof correct and scoped

**PASS with repairs R-LUE-1, R-LUE-2, R-LUE-3.**

The lemma states: for a cyclic word `S` of length `h >= L >= 2`, if `g >= 2`
divides every edge multiplicity `m_e` of the order-`(L-1)` de Bruijn multigraph
`G_S`, then the divided multigraph `G'` is balanced with strongly connected
support, hence has an Euler circuit `C'` of length `M = h/g`; spelling
`S'[i] = first symbol of e_i` gives a cyclic word of length `M` with
`c_{S'}(u) = c_S(u)/g` for every `L`-mer `u`; therefore `(S')^g` has the same
`L`-spectrum as `S` and is non-primitive for `g >= 2`.

Checks:

- **Balancedness.** For each vertex `v` (a distinct `(L-1)`-window), the outgoing
  multiplicities sum to `c(v)` and the incoming multiplicities sum to `c(v)`,
  because every occurrence of `v` is extended by exactly one letter on each side.
  Since `g` divides every edge multiplicity, it also divides `c(v)`; division
  preserves equality of in- and out-degrees. Correct.
- **Strong connectivity.** `G_S` carries the closed walk `S`, which uses every
  distinct `L`-window at least once, so its support is strongly connected;
  division leaves the support unchanged. Correct. (R-LUE-2 clarifies the wording.)
- **Euler circuit.** A finite directed multigraph that is balanced and whose
  support is strongly connected on its non-isolated vertices has an Euler
  circuit; its length is the number of edges `sum_e m'_e = (sum_e m_e)/g`.
  Since `h = sum_e m_e` is a sum of multiples of `g`, `M = h/g` is an integer.
  Correct. (R-LUE-3 makes the integrality explicit.)
- **Spelling.** The circuit satisfies `head(e_i) = tail(e_{i+1})` cyclically, so
  Lemma W applies and gives `S'[i+j] = e_i[j]` for `0 <= j < L` (indices
  modulo `M`), including when `M < L`; thus the `i`-th cyclic `L`-window of
  `S'` is exactly `e_i`. Each distinct `L`-mer label therefore occurs
  `m_e/g = c_S(u)/g` times in `S'`. Correct. The verifier independently
  checks this spelling identity on all test words, including `M < L` cases such
  as `aaaa` at `L = 2`.
- **Spectrum of the power.** `S'` has length `M`, so `(S')^g` has length
  `gM = h`. By `AssemblyP1/SpectrumPower.spec_pow`, its `L`-spectrum is `g`
  times that of `S'`, hence equals the `L`-spectrum of `S`. By
  `SpectrumPower.pow_not_primitive`, `(S')^g` is not primitive for `g >= 2`.
  Correct.
- **Scope.** The note explicitly leaves the primitivity/`C_506(L)` bookkeeping and
  the Lean assembly to later work, and states that it makes no milestone-2/3
  completion claim. The graph is over the fixed DNA `epsilon = 1/20` route only
  through its downstream use; the combinatorial step itself is alphabet-generic,
  matching `SpectrumPower.lean`. Consistent with the scope lock.
- **Graph definition precision.** The original wording described one edge "for each
  position `x`" with multiplicity `c(W_x)`, which could be read as `h` parallel
  edges rather than one edge per distinct `L`-window. The intended graph (used by
  the verifier and by the proof) has one edge per distinct `L`-window, with
  multiplicity its count. R-LUE-1 rewrites this clause accordingly.

No false closure or milestone-completion claim was found.

## Item 2 — Rerun verifier and `--mutate`

**PASS.**

Commands run (single process, foreground):

```sh
python3 scripts/verify_506_lemma_unit_euler.py
python3 scripts/verify_506_lemma_unit_euler.py --mutate
```

Output:

```text
OK: lemma-unit-euler-506 checks passed
FAIL: (2, 1)
```

Exit codes `0` and `1` respectively. The verifier builds `G_S`, divides
multiplicities by a common divisor `g`, finds an Euler circuit of `G'` by
Hierholzer's algorithm, spells `S'`, verifies the divided `L`-mer counts and the
spectrum equality for `(S')^g`, and checks primitivity on 12 test words with
`gcd >= 2` (including `M < L` cases), plus a primitive word with gcd 1. The
`--mutate` run corrupts a checked claim and fails, as required.

## Item 3 — Arithmetic checked

**PASS.**

- `h = sum_e m_e` (each position contributes one `L`-mer), and each `m_e` is
  divisible by `g`, so `h` is divisible by `g` and `M = h/g` is an integer.
  (R-LUE-3 now states this.)
- The divided graph has `sum_e m_e/g = h/g = M` edges, so the Euler circuit has
  length `M`.
- For each vertex, `indeg = outdeg = c(v)` originally, and both become
  `c(v)/g` after division; no fractional degrees occur because `c(v)` is a sum
  of multiples of `g`.
- Spelling gives `M` positions, so `S'` has length `M`, and `(S')^g` has length
  `gM = h`, matching the original length. The verifier confirms
  `len(power) == h` on every test.
- The verifier's `is_primitive` and count identities are internal consistency
  checks, not new arithmetic claims.

## Item 4 — No closure or milestone-2/3 claim

**PASS.**

The note's status line states it is a research note for milestone-3 Lean support
and "does not claim the full Lemma UNIT, milestone 2/3 completion, or a Lean
proof." Its ledger records epistemic class "mathematical proof sketch /
combinatorial lemma statement; not Lean-checked; no completion claim." The
"What remains" section lists the still-open assembly steps. No overclaim was
found.

## Repairs applied in place

- **R-LUE-1.** Rewrote the graph-definition clause so it describes one edge per
  distinct `L`-window with multiplicity equal to that window's count, rather
  than one edge "for each position `x`".
- **R-LUE-2.** Clarified that `G_S` is strongly connected because `S` uses
  every distinct `L`-window (hence every edge) at least once.
- **R-LUE-3.** Made explicit that `M = h/g` is integral because `h` is a sum of
  multiples of `g`.

## Integration check

`git merge-tree --write-tree origin/optimal-noisy HEAD` (after applying the
repairs) exited `0` with tree `32874f764786cb600213fde3b0ee840796cb14b5`,
i.e. the audit branch merges cleanly into `origin/optimal-noisy`. 
`python3 scripts/check-research-docs.py` passes after the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs R-LUE-1..R-LUE-3**
