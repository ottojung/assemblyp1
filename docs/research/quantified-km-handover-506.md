# Quantified `K_M` handover note (#506 M2, epsilon=1/20)

Status: small exact proof-hygiene note (no closure claim). 2026-12-31.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.

## Located source mention (unquantified `K_M`)

`docs/research/tournament-bgl-506.md` Lemma M states:

> "There is an absolute `K_M` such that, for a circular word `g` of length
> `h >= L >= 2`, the test \"`g in C_506(L)`\" ... can be decided
> deterministically and exactly in at most `K_M h^4` word operations."

The same file also records "`K_M` is not quantified here" (R-BG-4/R-BG-5) and
uses a placeholder `K_M = 10^9` in one merged bound discussion. This note
supplies an explicit quantified bound.

## Explicit quantified `K_M`

For a candidate circular word of length `h >= 2`, Lemma M's CRT/BEST mod-prime
membership test uses

- `need(h) = 2h + h*ceil(log2 h) + 1` (bit budget; `4^h*h! < 2^need(h)`),
- `X(h)` = least prime threshold with `S(X(h)) := sum_{p<=X(h)} floor(log2 p) >= need(h)`,
- `P(h) = pi(X(h))` primes,
- per prime `p <= X(h)`: at most `h^3 + 3*h^2 + 4*h` mod-`p` residue operations
  (Gaussian elimination on an `(V-1)x(V-1)` minor, `V<=h`, plus factorial/products),
- sieve overhead at most `X(h)*bitlen(X(h))`,
- primitivity/graph overhead at most `h^2 + h`.

Hence

`K_M^{res}(h) <= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h`.

**Explicit bound (the deliverable).** For all `h >= 2`,

`K_M^{res}(h) <= 20 * h^4`

mod-`p` residue-arithmetic operations (`+,-,*,inverse mod p`, `p <= X(h)`).

In the `c0*log2(nL+2)`-bit word-RAM model (R-BG-1, unchanged), residues are
below `X(h)^2 <= poly(nL)` under Guard M, so one residue operation costs
`C_word(c0) = O(1/c0)` word operations and

`K_M_word(h) <= 20 * C_word(c0) * h^4`.

Therefore an explicit absolute-in-`h` constant is

`K_M := 20 * C_word(c0)` (word ops), equivalently `K_M^{res} := 20` (residue ops).

This is sufficient and not claimed optimal. It makes the placeholder
`K_M = 10^9` safe and makes any `K_M <= 2^4123`-style caveat vacuous for this
bound.

## What is checked / what is imported

- [proved: finite, verifier] For `2 <= h <= 20000`: `need(h)` formula, exact
  prime-sum stopping rule for `X(h)`, `X(h) <= 8*(h*log2(h)+2*h)+64`,
  `P(h) <= 3*h+20`, and `K_M^{res}(h) <= 20*h^4` (max ratio `11.875` at `h=2`).
- [proved: arithmetic, verifier] Asymptotic implication for `h >= 20000` under
  imported Rosser-Schoenfeld envelopes (`pi(x) < 1.25506*x/ln(x)`, `x>1`;
  `theta(x) < 1.01624*x`, `x>0`) and the cited Lemma-M envelope
  `X(h) <= h*(8*log2(h)+17)`: `P(h)/h <= 15` on a checked grid to `10^9` with
  analytic limit `1.25506*8/ln(2) = 14.4849... < 15`, and representative large-`h`
  totals `<= 16*h^4 < 20*h^4`.
- [imported, not reproved here] The asymptotic Rosser-Schoenfeld prime-count
  envelope used by Lemma M / tournament-bgl; correctness of Lemma M's CRT/BEST
  test itself (already in `verify_506_tournament_bgl.py` / audit).

No missing quantified constant remains for this K_M mention: the explicit
bound above is the quantified `K_M`. The only non-finite ingredient is the
standard RS asymptotic envelope, which is cited/imported (not a closure gap
for this hygiene item).

## Verifier

- `python3 -I docs/research/verify_506_quantified_km_handover.py`
- `python3 -I docs/research/verify_506_quantified_km_handover.py --mutate`

The verifier is stdlib-only and deterministic. It checks the finite range and
the asymptotic arithmetic implication, and `--mutate` flips both paths.
