# Lemma PC-sum: coefficient mass identity for periodic window counts (#506, exactly `epsilon = 1/20`)

Status: research note; not independently audited; not Lean-checked. 2026-12-26, written against `origin/optimal-noisy`. It records one small exact corollary of the audited [Lemma PC](lemma-pc-periodic-window-counts-506.md) (periodic window counts), namely the row/column mass identity of the coefficient `a(phi, psi)` and the resulting total-mass identity for periodic window counts. It adds no new claim, no algorithm, and no milestone completion. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

Lemma PC counts, for each phase `phi`, how many cyclic positions of a circular word `S` see a long periodic `lambda`-window `F_phi`. The correction term is a weighted sum over end phases `psi` with coefficients `a(phi, psi)`. This note isolates the small combinatorics-on-words/counting fact behind that correction: every offset `d` between `k` and `lambda - 1` contributes to exactly one end phase for a fixed start phase, and to exactly one start phase for a fixed end phase. Therefore the total correction mass over all phases is exactly `(lambda - k)` times the total number of maximal `P`-matches of length at least `lambda`.

## Conventions

As in [lemma-pc-periodic-window-counts-506.md](lemma-pc-periodic-window-counts-506.md): `S` is a primitive circular word of length `h`; `P` is primitive of length `p < h`; `lambda = L - 1` with `3 <= L <= h`; `1 <= k <= lambda - 1`; indices of `S` are mod `h` and indices of `P` are mod `p`.

- `l_phi(x) = max{l : S[x + i] = P[phi + i] for 0 <= i < l}`.
- `N_phi = #{x in Z_h : l_phi(x) >= k}`.
- `c(F_phi) = #{x in Z_h : l_phi(x) >= lambda}`, where `F_phi = P^inf[phi, phi + lambda)`.
- `T_psi` is the number of maximal `P`-matches of length at least `lambda` with end phase `psi`.
- `T_total = sum_{psi in Z_p} T_psi` is the total number of maximal `P`-matches of length at least `lambda`.
- `GAP_P(k)`: no maximal `P`-match has length in `[k, lambda - 1]`.
- `a(phi, psi) = #{ d in [k, lambda - 1] : d ≡ psi - phi (mod p) }`.

## Statement

**Lemma PC-sum (coefficient mass).** [proved elementary; finite checks [numerical]]

Let `p >= 1`, `1 <= k <= lambda - 1`, and `phi, psi in Z_p`.

1. **Row sum.** `sum_{psi in Z_p} a(phi, psi) = lambda - k`.
2. **Column sum.** `sum_{phi in Z_p} a(phi, psi) = lambda - k`.
3. **Diagonal invariance.** `a(phi + t, psi + t) = a(phi, psi)` for every `t in Z_p`.
4. **Closed form.** With `delta = (psi - phi - k) mod p`,
   `a(phi, psi) = floor((lambda - 1 - k - delta) / p) + 1` if `delta <= lambda - 1 - k`, and `0` otherwise.
5. **Total-mass corollary under GAP.** Assume `GAP_P(k)`. Then
   `sum_{phi in Z_p} (N_phi - c(F_phi)) = (lambda - k) * T_total`,
   equivalently
   `sum_{phi in Z_p} c(F_phi) = sum_{phi in Z_p} N_phi - (lambda - k) * T_total`.

## Proof

For (1), fix `phi`. For each `d in [k, lambda - 1]` there is a unique residue class `psi ≡ phi + d (mod p)` in `Z_p`, and conversely this `d` contributes to `a(phi, psi)` exactly for that `psi`. The interval `[k, lambda - 1]` has cardinality `lambda - k`, so the sum is `lambda - k`.

For (2), fix `psi`; the same argument uses the unique `phi ≡ psi - d (mod p)`.

For (3), the congruence `d ≡ (psi + t) - (phi + t) (mod p)` is the same as `d ≡ psi - phi (mod p)`.

For (4), the residues counted are `k + delta, k + delta + p, ...` up to `lambda - 1`; this is the stated floor expression.

For (5), Lemma PC(2) gives, under `GAP_P(k)`,
`N_phi - c(F_phi) = sum_{psi in Z_p} a(phi, psi) * T_psi`.
Summing over `phi` and exchanging finite sums yields
`sum_phi (N_phi - c(F_phi)) = sum_psi T_psi * sum_phi a(phi, psi) = (lambda - k) * sum_psi T_psi`
by (2). The equivalent form is algebraic rearrangement.  QED.

## Explicit parameters

- `h = |S| >= 4` (circular), `S` primitive.
- `p = |P| >= 1`, `P` primitive, `p < h`.
- `L` with `3 <= L <= h`, `lambda = L - 1`.
- `k` with `1 <= k <= lambda - 1`.
- Arbitrary finite alphabet; the finite checks use binary, ternary and four-letter alphabets.

## What this note does not claim

- No milestone 2 or milestone 3 completion. This is a small counting identity supporting Lemma PC; it is not a reconstruction algorithm and not a Lean formalization.
- No repair of `GAP_P(k)` failures.
- No statement about reads, noise, or sample complexity.

## Verifier

`python3 -I verify_506_lemma_pc_periodic_window_sum.py` checks (1)-(4) on an explicit arithmetic grid and checks (1)-(5) by brute force on primitive circular words (binary `h <= 8`, ternary `h <= 6`, bounded primitive-pattern samples, and planted four-letter cases), excluding cases where a P-match is never broken (the same infinite-periodicity exclusion as the Lemma PC verifier). With `--mutate` it introduces a wrong off-by-one row sum and exits 1.

## Ledger

**Question:** Record one small exact coefficient-mass identity underlying Lemma PC (periodic window counts), with a finite verifier.

**Result:** Lemma PC-sum states and proves the row/column/diagonal/closed-form identities for `a(phi,psi)` and derives the total-mass corollary `sum_phi (N_phi-c(F_phi)) = (lambda-k) T_total` under `GAP_P(k)`.

**Epistemic class:** (1)-(4) [proved] elementary counting; (5) [proved] corollary of audited Lemma PC(2) under `GAP_P(k)`; finite checks [numerical].

**Assumptions:** For (5), the same as Lemma PC(2): `S,P` primitive, `p < h`, `3 <= L <= h`, `1 <= k <= lambda - 1`, `GAP_P(k)`.

**Evidence:** this note's proof; [lemma-pc-periodic-window-counts-506.md](lemma-pc-periodic-window-counts-506.md); verifier `verify_506_lemma_pc_periodic_window_sum.py`.

**Failed approaches:** none; this is a bookkeeping identity, not a GAP repair.

**Recommended next packet:** use Lemma PC-sum as the mass-side sanity check when combining Lemma PC with Markov/union-bound LO-P estimates over finite read spaces (handover priority 7), or proceed to Lemma UNIT's Euler-circuit half.
