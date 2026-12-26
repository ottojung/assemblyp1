# Review: Lean formalization of Lemma PC (periodic window counts), `AssemblyP1.«leanm3lemma-pc-506»`

**Date:** 2026-12-26  
**Branch:** `research/506-s51-leanm3lemmapc-20261225` (based on `origin/optimal-noisy` at `1fe7df28`)  
**Target files:** `AssemblyP1/leanm3lemma-pc-506.lean`, `AssemblyP1.lean` (one added escaped import)  
**Source statement:** [lemma-pc-periodic-window-counts-506.md](lemma-pc-periodic-window-counts-506.md)  
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), #506 milestone 2 (combinatorics-on-words supporting lemma only; no algorithm, noise model, sample-complexity, or milestone-completion claim).

## Item 1 — Precise statement formalized

**PASS.**

The module works for an arbitrary alphabet `Fin q` (with `q > 0` only where a break
letter is quantified), a circular word `S : Nat → Fin q` of length `h > 0`, and a
periodic phase word `P : Nat → Fin q` of period `p > 0`. Primitiveness and `p < h`
are not required: they are not used by the five counting identities once the GAP
condition is imposed, so the formal statement is a harmless strengthening of the
combinatorial note. No infinite-unbroken-periodicity case is silently assumed: the
GAP condition is an explicit hypothesis for the positive formulas, and the failure
case is explicitly proved in item (3).

All indices are modular in the following definitions (`x % h`, `phi % p`), encoded
in `Init` without `Finset`/`ZMod`:

- `rmatch h p S P x phi l` is the Boolean assertion that
  `S[(x+i)%h] = P[(phi+i)%p]` for all `i < l`.
- `lmatch h p S P e psi l` is the same match ending at position `e` with end phase
  `psi`, encoded as a right match starting `l` positions earlier.
- `breakAfter h p S P e psi = !decide (S[e%h] = P[psi%p])`, and
  `breakBefore h p S P x phi = !decide (S[(x+h-1)%h] = P[(phi+p-1)%p])`.
- `N h p k S P phi = count_{x < h} rmatch ... k` and
  `c h p lam S P phi = count_{x < h} rmatch ... lam`.
- `Td h p d S P psi` counts breaks after `e` with `lmatch ... d`;
  `T h p lam S P psi = Td h p lam S P psi`.
- `Gap h p k lam S P` states: for all `e psi`, a break after `e` at phase `psi`
  together with an order-`k` backward match implies an order-`lam` backward match.
  This is equivalent to "no maximal `P`-match has length in `[k, lam - 1]`".
- `aClosed phi psi k lam p` is the given closed form, and `aBrute` is the
  indicator count over `d ∈ [k, lam - 1]` with `d ≡ psi - phi (mod p)`.
- The two pattern words are `suffixWord P p start d b` (a `d`-prefix of `P` ending
  at that phase, followed by break letter `b`) and `prefixWord P p phi d b`
  (`b` followed by the `d`-window of `P` starting at `phi`); `cWord` counts their
  cyclic occurrences in `S`. `StartCount` counts starts with break-before and
  forward match.

The five formal endpoints, with exact names in namespace
`AssemblyP1.leanm3lemmaPC506`, are:

1. **Positions** (`positions_N`, `positions_c`):
   ```lean
   N h p k S P phi = countUpTo h (fun x => rmatch h p S P x phi k)
   c h p lam S P phi = countUpTo h (fun x => rmatch h p S P x phi lam)
   ```
   Both are definitional (`rfl`).

2. **Count formula** (`count_formula`), under `k < lam`, `0 < h`, `0 < p`,
   `phi < p`, and `Gap h p k lam S P`:
   ```lean
   c h p lam S P phi =
     N h p k S P phi -
       sumUpTo p (fun psi => aClosed phi psi k lam p * T h p lam S P psi)
   ```
   The arithmetic identity `aClosed = aBrute` is proved separately as
   `aClosed_eq_aBrute` under `0 < p` and `k < lam`.

3. **Necessity** (`necessity_no_gap`), under `k < lam`, `0 < h`, `0 < p` and
   `¬ Gap h p k lam S P`:
   ```lean
   ∃ phi, phi < p ∧
     c h p lam S P phi <
       N h p k S P phi -
         sumUpTo p (fun psi => aClosed phi psi k lam p * T h p lam S P psi)
   ```
   Thus, exactly as in the note, failure of GAP makes the right-hand side strictly
   too large for some phase (not merely non-equal).

4. **End patterns** (`end_patterns`), under `0 < q`, `k < lam`, `0 < h`, `0 < p`,
   `psi < p`, and `Gap`:
   ```lean
   T h p lam S P psi =
     sum_{b < q} (if letter b = P psi then 0 else
       cWord h S (suffixWord P p ((psi+p-(k%p))%p) k (letter b)) (k+1))
   ∧
   T h p lam S P psi =
     sum_{b < q} (if letter b = P psi then 0 else
       cWord h S (suffixWord P p ((psi+p-(lam%p))%p) lam (letter b)) (lam+1))
   ```
   Here the sums are `sumUpTo q` and the condition excludes the continuing letter
   `P[psi]`, exactly the nonmatching break letter `b != P[psi]`.

5. **Start patterns** (`start_patterns`), under the same hypotheses with
   `phi < p`:
   ```lean
   StartCount h p lam S P phi =
     sum_{b < q} (if letter b = P ((phi+p-1)%p) then 0 else
       cWord h S (prefixWord P p phi k (letter b)) (k+1))
   ∧
   StartCount h p lam S P phi =
     sum_{b < q} (if letter b = P ((phi+p-1)%p) then 0 else
       cWord h S (prefixWord P p phi lam (letter b)) (lam+1))
   ```
   The auxiliary `StartCount_eq_of_gap` proves that under GAP, counting starts of
   maximal matches with length at least `k` equals counting starts with length at
   least `lam`.

## Item 2 — Proof structure (all kernel-checked, no gaps)

**PASS.**

The formal proof follows the note but replaces finite-set manipulation by explicit
prefix sums over `Nat`:

- `N_decomp` proves the decomposition of `N_phi` into `c(F_phi)` plus the sum over
  offsets `t = 0, ..., lam-k-1` of `Td` at `k+t` and phase `(phi+k+t) mod p`.
  It uses the forward match/break characterization and a telescoping shift.
- `Td_eq_T_under_gap` shows that under `Gap`, each `Td` term with `k+t <= lam`
  equals `T` for `lam`.
- `sumUpTo_phase_fiber` collects offsets by phase `psi mod p`; combined with
  `aClosed_eq_aBrute` it gives `count_formula`.
- `aClosed_eq_aBrute` reduces the congruence count to a periodic block sum:
  `sum_mod_block`, `sum_mod_period`, `sum_mod_prefix`, and the shift
  `sum_mod_shift_zero`.
- `not_gap_witness` extracts a break/end phase with `lmatch k` true and
  `lmatch lam` false; after reducing `e` and `psi` modulo `h` and `p`, the proof
  picks `phi = (psi + p - (k % p)) % p`, proves `Td k > T lam` at that phase via
  `countUpTo_lt` and `T_le_Td`, and uses the strict sum comparison plus
  `N_decomp` to derive `necessity_no_gap`.
- For item (4), `sum_suffix_occurrences` counts occurrences of the letter-appended
  suffix word and collapses the outer letter sum onto the unique letter actually
  read at the end position; `count_Bd_eq_Td` identifies the resulting cyclic
  pattern count with `Td`, and `Td_eq_T_under_gap` converts to `T`.
- For item (5), `sum_prefix_occurrences` performs the mirror collapse for
  break-before/forward-match starts and shifts the start index; under GAP,
  `StartCount_eq_of_gap` uses forward extension `rmatch_of_start_under_gap`,
  whose existence argument `exists_break_ahead` is finite because `h*p` is a
  positive period bound, and whose backward obstruction is
  `breakBefore_false_of_lmatch`.

No `sorry`, `admit`, or new `axiom` occurs in the module (checked textually and by
the kernel).

## Item 3 — Build and import check

**PASS.**

The module is self-contained in Lean's `Init` (no Mathlib import, no Finset/Fintype),
so it was checked directly with the pinned Lean 4.34.0 toolchain binary:

```sh
export LEAN=/mnt/slow-drive/workspace/assemblyp1-session51-20261223/elan/toolchains/leanprover--lean4---v4.34.0/bin/lean
$LEAN AssemblyP1/leanm3lemma-pc-506.lean
```

Output: none; exit code `0` (clean compilation, no warnings).

The module was also compiled to an `.olean` with `-R .` and imported through the
escaped root-module name used in `AssemblyP1.lean`:

```sh
$LEAN -R . -o /tmp/opencode/axiom_build/AssemblyP1/leanm3lemma-pc-506.olean \
  AssemblyP1/leanm3lemma-pc-506.lean
LEAN_PATH=/tmp/opencode/axiom_build $LEAN /tmp/opencode/check_repo_axioms.lean
```

Output: none except the `#print axioms` lines below; exit code `0`. `AssemblyP1.lean`
now contains `import AssemblyP1.«leanm3lemma-pc-506»` after the existing imports,
so the module is registered in the root build (the Lake file's `.andSubmodules`
glob also covers it). The shared slow-drive I/O contention prevented a full Lake
wrapper invocation from completing promptly, but direct Lean compilation plus
explicit import of the escaped module name checks the same source and module path
without building Mathlib.

## Item 4 — `#print axioms` exact output

**PASS.**

Command:

```sh
LEAN_PATH=/tmp/opencode/axiom_build $LEAN /tmp/opencode/check_repo_axioms.lean
```

Exact output:

```text
'AssemblyP1.leanm3lemmaPC506.positions_N' does not depend on any axioms
'AssemblyP1.leanm3lemmaPC506.positions_c' does not depend on any axioms
'AssemblyP1.leanm3lemmaPC506.aClosed_eq_aBrute' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.count_formula' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.T_le_Td' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.necessity_no_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.end_patterns' depends on axioms: [propext, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.StartCount_eq_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AssemblyP1.leanm3lemmaPC506.start_patterns' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All dependencies are subset of the permitted standard axioms
`[propext, Classical.choice, Quot.sound]`; there is no `sorryAx` or nonstandard
axiom.

## Item 5 — Documentation integrity and merge check

**PASS.**

`python3 scripts/check-research-docs.py` prints:

```text
research documentation integrity checks passed
```

`git merge-tree --write-tree origin/optimal-noisy HEAD` was run after committing
the module, import registration, and this review note; it exited `0` with no
conflict messages, so the branch merges cleanly into `origin/optimal-noisy`.

## What this does not claim

This is a Lean formalization of the five combinatorial items of Lemma PC only. It
does not formalize `XREP`/`XREP-R`, the periodic-run algorithm, the noisy read
model, or any #506 milestone-2/3 algorithmic conclusion, and it does not remove the
`GAP_P(k)` hypothesis.

Overall for merge into `optimal-noisy`: **PASS**
