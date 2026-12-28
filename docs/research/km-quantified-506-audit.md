# Audit: km-quantified-506 (K_M quantification for Lemma M, M2)

**Verdict: PASS (with minor repairs R-KMQA-1..R-KMQA-4).**

Audited target: `origin/research/506-km-quantified-20261228` @
`7b1325c36af82d2b2e180ece287bae58366fc356` (note
`docs/research/km-quantified-506.md`, verifier
`docs/research/verify_506_km_quantified.py`).

Scope lock (unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.

## Checklist

1. **K_M bound / citation chain:** PASS. The note gives an explicit bound
   `K_M^{res}(h) <= 20*h^4` (residue-op normalization) and
   `K_M_word(h) <= 20*C_word(c0)*h^4` (word-RAM, R-BG-1 dependence kept).
   Derivation chain is explicit (D1 need, D2 X threshold, D3 prime count P,
   D4 per-prime/total). Correctness source is Lemma M in
   [tournament-bgl-506.md](tournament-bgl-506.md) (audited PASS R-BG-1..R-BG-10)
   plus BEST/fibre identity as cited there; RS (1962) is cited for the
   asymptotic shape. The note does not re-prove Lemma M correctness (stated).

2. **Arithmetic/inequalities:** PASS (core), with rigor-label repairs below.
   - D1: `need(h)=2h+h*ceil(log2 h)+1 = 2h+h*max(1,bitlen(h-1))+1` is correct
     (`ceil(log2 h)=max(1,bitlen(h-1))` for integer `h>=2`; spot-checked
     h=2,4,5). `4^h*h! <= 2^(2h+h*ceil(log2 h)) < 2^need(h)` is correct.
   - D2 lower-bound algebra: `S(X)<=theta(X)/ln 2 < 1.01624*X/ln 2` (RS 3.15)
     and `need(h)>=h*(log2(h)+2)` give
     `X(h) >= need(h)*ln(2)/1.01624 >= 0.682*h*(log2(h)+2)`. Correct
     (`ln(2)/1.01624 = 0.68207...`).
   - D3: `pi(x) < 1.25506*x/ln(x)` (RS 3.6) gives the stated P/h envelope;
     analytic limit `1.25506*8/ln(2)=14.4849... < 15` is correct. Finite bound
     `P(h) <= 3*h+20` for `2<=h<=20000` implies `P(h) <= 15*h` on that range
     since `3*h+20 <= 15*h` for `h>=2`. Correct.
   - D4 counting: sieve `<= X*bitlen(X)` (conservative), Gaussian elimination
     on `(V-1)x(V-1)`, `V<=h`, `<= h^3` residue ops (conservative), factorial/
     product/comparison overhead `<= 3*h^2+4*h` (conservative), graph/primitivity
     `<= h^2+h`. Total formula is algebraically consistent.
   - Spot manual check (h=2): need=7, primes 2,3,5,7,11 give X=11,P=5,S=9;
     total = 11*4 + 5*(8+12+8) + 4+2 = 44+140+6 = 190 <= 320 = 20*2^4. Matches
     verifier.

3. **Verifier run / non-vacuous:** PASS.
   - `python3 -I docs/research/verify_506_km_quantified.py` => `OK: K_M quantified (h<=20000 finite: max T/h^4=11.875000 at h=2, X=11, P=5; max P/h=2.500000; max asymptotic P/h grid=13.506728; K_M_res factor 20)` (exit 0).
   - `python3 -I docs/research/verify_506_km_quantified.py --mutate` => finite mutation caught (`(2, 190, 80)`) and asymptotic mutation caught (`(20000, 13.28366571512777, ...)`), exit 1. Non-vacuous on both paths.

4. **No closure claim / no scope drift:** PASS. The note states "no math/closure
   claim" and "No closure claim for milestone 2" repeatedly; it only quantifies
   Lemma M's constant. Scope is exactly M2 `epsilon=1/20` context and cites the
   scope lock. No other noise rates, no milestone completion claim.

5. **`python3 scripts/check-research-docs.py`:** PASS (`research documentation integrity checks passed`).

## Repairs

- **R-KMQA-1 (minor, duplication/provenance).** `docs/research/506-proof-hygiene-km-lemma-m-506.md`
  and `docs/research/verify_506_proof_hygiene_km_lemma_m.py` already exist on
  `origin/optimal-noisy` with the same bound/formula and near-identical verifier
  logic. The new packet duplicates them under new names. The note acknowledges
  the existing hygiene note as "same bound" but does not mark itself as
  superseding/duplicate. Recommend consolidating to one canonical note/verifier
  or explicitly marking relation (supersedes / duplicate) to avoid two competing
  K_M artifacts.

- **R-KMQA-2 (moderate, rigor label).** The headline states
  `K_M^{res}(h) <= 20*h^4` for all `h >= 2` and the epistemic class says
  "proved ... arithmetic implication from the stated RS/envelope bounds", but
  the `h > 20000` branch is conditional on: (a) imported RS envelope
  `X(h) <= h*(8*log2(h)+17)` (not derived here; Lemma M states O(h log h) and a
  finite check to 20000 only), (b) `P(h)/h <= 15` checked on a 10% multiplicative
  grid to `10^9` plus analytic limit, without a monotonicity proof for every
  integer, and (c) the total `T/h^4 <= 16` checked at 4 representative points,
  not on the grid. The text partly qualifies this, but the headline/summary read
  stronger than the evidence. Recommend rephrasing the all-`h>=2` asymptotic part
  as "conditional on imported RS envelope; grid/limit arithmetic evidence" or
  adding a monotonicity/total-grid argument.

- **R-KMQA-3 (minor, citation precision).** D2/D3 call `X(h) <= h*(8*log2(h)+17)`
  for `h >= 20000` a "cited/audited envelope". Lemma M/tournament-bgl cites RS
  for the O(h log h) stopping rule and checks `X <= 8*(h*log2(h)+2*h)+64` only
  for `h <= 20000`; it does not state this constant envelope for all
  `h>=20000`. The algebra `64 <= h` relaxes the finite-checked form, but the
  base inequality for `h>20000` is still an imported RS consequence, not a
  cited theorem in this form. Recommend labeling it "imported RS asymptotic
  envelope (not re-proved here)".

- **R-KMQA-4 (minor, verifier evidence).** The verifier grid-checks `P(h)/h`
  over `h<=10^9` but checks total `T/h^4` only at four representative points.
  Checking `T/h^4` on the same grid would align the evidence with the stated
  asymptotic total claim (cheap given the existing loop).

## Non-issues / confirmations

- The note preserves Lemma M's correctness claim as unchanged and separates it
  from the quantification.
- Word-RAM model dependence (`C_word(c0)`, R-BG-1) is kept explicit.
- The `K_M <= 2^4123` / `10^9` placeholder context is mentioned only as context;
  no closure or policy change.
- No `sorry/admit/axiom` impact (docs/verifier only).
