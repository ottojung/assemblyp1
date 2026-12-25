# Lemma PC: periodic window counts as a combinatorics-on-words lemma (#506, exactly `epsilon = 1/20`)

Status: research note; not independently audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy`. It extracts and restates, in self-contained combinatorics-on-words form, **Lemma PC (periodic counts)** from [periodic-run-counts-506.md](periodic-run-counts-506.md) §1.1 (audited, PASS with repairs R-PR-1..R-PR-5). It adds no new claim, no algorithm, and no milestone completion. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

Inside a long run of a periodic word `P` (for example `A^1002`), the short patterns that `XREP` relies on do not occur a small number of times: every short piece of the run occurs about a thousand times. Lemma PC gives an exact identity for the number of occurrences of a long periodic `lambda`-window `F_phi = P^inf[phi, phi + lambda)` in terms of (i) the number of positions where the match with the periodic word `P` has length at least `k`, and (ii) the number of maximal `P`-matches of length at least `lambda` that end at each phase. The identity holds exactly when no maximal `P`-match has a "medium" length in `[k, lambda - 1]` (the condition `GAP_P(k)`); and it fails, in a precise and detectable way, when such a medium match exists.

This is a statement about words only. It does not depend on the read model, the noise channel, or the assembly algorithm.

## Conventions

- `S` is a primitive circular word of length `h` over a finite alphabet.
- `P` is a primitive word of length `p = |P|`, `p < h`.
- `P^inf[phi, phi + n)` is the length-`n` prefix of the periodic infinite word starting at phase `phi` (indices mod `p`).
- `lambda = L - 1` with `L >= 3` the read length; `1 <= k <= lambda - 1`.
- `l_phi(x) = max{l : S[x + i] = P[phi + i] for 0 <= i < l}` (indices of `S` mod `h`, of `P` mod `p`).
- `N_phi = #{x in Z_h : l_phi(x) >= k}`.
- `c(F_phi) = #{x in Z_h : l_phi(x) >= lambda}` (cyclic occurrences of the `lambda`-window `F_phi = P^inf[phi, phi + lambda)`).
- A **maximal `P`-match** is an arc `[a, a + r)` (indices mod `h`) with a phase `phi in Z_p` such that `S[a + i] = P[phi + i]` for `0 <= i < r`, with a break on both sides: `S[a - 1] != P[phi - 1]` and `S[a + r] != P[phi + r]`. Its length is `r` and its **end phase** is `psi = phi + r mod p`.
- `T_psi =` number of maximal `P`-matches of length at least `lambda` with end phase `psi`.
- `GAP_P(k)`: no maximal `P`-match has length in `[k, lambda - 1]`.

The auxiliary count `a(phi, psi)` is

```
a(phi, psi) = #{ d in [k, lambda - 1] : d ≡ psi - phi (mod p) }.
```

In closed form, with `delta = (psi - phi - k) mod p`:

```
a(phi, psi) = floor((lambda - 1 - k - delta) / p) + 1   if delta <= lambda - 1 - k,
            = 0                                           otherwise.
```

## Statement

**Lemma PC (periodic counts).** [proved; verifier [A] of [periodic-run-counts-506.md](periodic-run-counts-506.md): 413339 cases; this note's verifier: 2,632,436 checks]

1. **Positions.** `N_phi = #{x : l_phi(x) >= k}` and `c(F_phi) = #{x : l_phi(x) >= lambda}`.

2. **Count formula.** If `GAP_P(k)` holds, then for every phase `phi in Z_p`,

   ```
   c(F_phi) = N_phi - sum_{psi in Z_p} a(phi, psi) * T_psi.
   ```

3. **Necessity.** If `GAP_P(k)` fails, the right-hand side exceeds `c(F_phi)` for some `phi`.

4. **End patterns.** If `GAP_P(k)` holds, then for every `psi in Z_p`,

   ```
   T_psi = sum_{b != P[psi]} c(kappa_{psi - k} b)
         = sum_{b != P[psi]} c(F_{psi - lambda} b),
   ```

   where `kappa_{psi - k} = P^inf[psi - k, psi - k + k)` is a `k`-mer and `F_{psi - lambda} = P^inf[psi - lambda, psi - lambda + lambda)` is a `lambda`-window, and `c(Q)` counts cyclic occurrences of `Q` in `S`.

5. **Start patterns.** If `GAP_P(k)` holds, then for every `phi in Z_p`, the number of maximal `P`-matches of length at least `lambda` that start with phase `phi` equals

   ```
   sum_{b != P[phi - 1]} c(b kappa_phi)
   = sum_{b != P[phi - 1]} c(b F_phi).
   ```

## Proof idea

- **(1)** is the definition of `l_phi`: a position `x` contributes to `N_phi` exactly when its match length is at least `k`, and to `c(F_phi)` exactly when it is at least `lambda`.

- **(2)** The difference `N_phi - c(F_phi)` counts positions with `k <= l_phi(x) <= lambda - 1`. Each such position `x` has its match end `e = x + l_phi(x)` at a break with end phase `psi = phi + l_phi(x) mod p`; the maximal match ending at `e` contains `[x, e)` and, by `GAP_P(k)`, has length at least `lambda`. Conversely, for a maximal match of length `r >= lambda` ending at `e` with end phase `psi`, and for each `d in [k, lambda - 1]` with `d ≡ psi - phi (mod p)`, the position `x = e - d` has `l_phi(x) = d`. Distinct pairs `(e, d)` give distinct `x`. Counting these `d`'s gives `a(phi, psi)`.

- **(3)** Without `GAP_P(k)`, some maximal match has length `r in [k, lambda - 1]`; it contributes an extra term for `phi = psi - k`, making the right-hand side strictly larger than `c(F_phi)`.

- **(4)** and **(5)** An occurrence of `kappa_{psi-k} b` (resp. `F_{psi-lambda} b`) with `b != P[psi]` is a match of length at least `k` (resp. at least `lambda - 1`) ending at a break; by `GAP_P(k)` it extends to a maximal match of length at least `lambda`, and distinct ends give distinct occurrences. The starts are the mirror image.

The verifier [verify_506_lemma_pc_periodic_window_counts.py](verify_506_lemma_pc_periodic_window_counts.py) checks all five items by brute force on primitive binary words with `h <= 9`, ternary words with `h <= 6`, 20 planted random words over four letters, and an explicit arithmetic grid; cases where a match is never broken (infinite periodicity) are excluded, exactly as in the audited verifier of [periodic-run-counts-506.md](periodic-run-counts-506.md).

## Explicit parameters

- `h = |S| >= 4` (circular), `S` primitive.
- `p = |P| >= 2`, `P` primitive, `p < h`.
- `L` with `3 <= L <= h`, `lambda = L - 1`.
- `k` with `1 <= k <= lambda - 1`.
- Alphabet arbitrary; the brute-force checks use binary, ternary and four-letter alphabets.

## What this note does not claim

- No milestone 2 or milestone 3 completion. Lemma PC is a supporting combinatorics-on-words lemma used by `XREP-R`/`XREP-RM`; it is not a reconstruction algorithm and not a Lean formalization.
- No new obstruction removal: `GAP_P(k)` is a hypothesis, and its failure mode is recorded (item (3)) rather than repaired here.
- No statement about reads, noise, or sample complexity.

## Verifier

`python3 -I verify_506_lemma_pc_periodic_window_counts.py` prints `OK: 2632436 checks passed (Lemma PC: periodic window counts)`. With `--mutate` it prints `MUTATION: caught` and exits 1.

## Ledger

**Question:** State Lemma PC (periodic window counts) as a self-contained combinatorics-on-words lemma, with proof idea and explicit parameters, and provide a finite verifier.

**Result:** Note [lemma-pc-periodic-window-counts-506.md](lemma-pc-periodic-window-counts-506.md) with the five-item statement above; verifier [verify_506_lemma_pc_periodic_window_counts.py](verify_506_lemma_pc_periodic_window_counts.py) passes (`OK: 2632436 checks`) and `--mutate` fails.

**Epistemic class:** [proved] as imported from the audited [periodic-run-counts-506.md](periodic-run-counts-506.md) (Lemma PC, PASS with repairs R-PR-1..R-PR-5); finite checks [numerical].

**Assumptions:** `S` and `P` primitive, `p < h`, `3 <= L <= h`, `1 <= k <= lambda - 1`, `GAP_P(k)` for items (2), (4), (5).

**Evidence:** the audited periodic-run-counts note; the verifier above.

**Failed approaches:** none new; this note does not repair `GAP_P(k)` failures (those are obstructions handled elsewhere).

**Recommended next packet:** (per handover priority 7) Lemma UNIT's Euler-circuit half using `AssemblyP1/BESTCyclic.lean`, or Markov + union bound combined into the LO-P theorem statement over finite read spaces.
PY