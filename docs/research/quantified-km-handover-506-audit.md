# Audit: quantified `K_M` handover note (#506 M2, epsilon=1/20)

Status: **PASS (defensible proof-hygiene bound, with scoping caveats).**
2026-12-31. Independent audit of commit `567c5a46d`
(`docs/research/quantified-km-handover-506.md`,
`docs/research/verify_506_quantified_km_handover.py`).
Scope: #506 milestone 2 only, exactly `epsilon=1/20`. No M2 closure claim.

## What was checked

- Source verifier run: `python3 -I docs/research/verify_506_quantified_km_handover.py`
  -> PASS (`max K_M^res(h)/h^4 = 11.875` at `h=2`, finite `h<=20000`).
- Mutation: `python3 -I docs/research/verify_506_quantified_km_handover.py --mutate`
  -> exits 1 (both finite and asymptotic tightened-factor mutations fail as
  expected).
- Audit verifier: `python3 -I docs/research/verify_506_quantified_km_handover_506_audit.py`
  and `--mutate` (exits 1).

## Source-location check (correctly sourced)

`tournament-bgl-506.md` Lemma M states the unquantified claim
("There is an absolute `K_M` ... at most `K_M h^4` word operations") and the
cost discussion makes `K_M` depend on `c0` (R-BG-1). Theorem TOUR2/Guard M
uses a placeholder `K_M = 10^9` and states "`K_M` is not quantified here
(repair R-BG-4, R-BG-5)". The note correctly locates these mentions and its
scope is limited to this proof-hygiene quantification. No closure claim.

## Mathematical audit

1. **`need(h)` / bit budget (correct).** `need(h)=2h + h*ceil(log2 h) + 1`.
   Since `4^h*h! <= 2^{2h}*2^{h*ceil(log2 h)} < 2^{need(h)}`, the CRT
   modulus product `>=2^{S(X(h))} >= 2^{need(h)} > 4^h*h! >= Delta` is sound.
   The verifier's `max(1, bitlen(h-1)) == ceil(log2 h)` for integer `h>=2`.

2. **Finite range (correct, independently rechecked).** For `2<=h<=20000` the
   exact prime-sum stopping rule gives `X(h) <= 8*(h*log2(h)+2*h)+64`,
   `P(h) <= 3*h+20`, and `K_M^res(h)/h^4 <= 11.875` (max at `h=2`).

3. **Per-prime residual-op bound (defensible safe upper bound, not tight).**
   Source states `O(V^3+h)=O(h^3)` per prime for a `(V-1)x(V-1)` Laplacian
   minor (`V<=h`) plus factorial/products. The note's explicit
   `h^3 + 3*h^2 + 4*h` is a defensible generous upper bound for Gaussian
   elimination + matrix/factorial/product accounting (counting mod-`p`
   `+,-,*,inverse` as unit residue operations, as declared). It is not a
   step-by-step derivation from a specific elimination algorithm; the
   `20*h^4` margin makes this non-fragile.

4. **Sieve/graph overhead accounting (minor unit/scope caveat).** The note
   includes `X(h)*bitlen(X(h))` (sieve/bit work) and `h^2+h`
   ("primitivity/graph overhead") inside `K_M^{res}` named as residue
   operations. Source states graph building is `O(hL log h) <= O(h^3)`.
   This is a unit-mixing/understated-component wording issue, but it does
   **not** break the bound: adding an explicit `h^3` graph-building term gives
   `P(h)*(h^3+3h^2+4*h) + X(h)*bitlen(X(h)) + h^3 + h^2 + h <= 20*h^4`
   (finite max still `< 12.5`; asymptotic dominated by `15*h^4`). The bound
   should be read as a safe word/residue-operation envelope.

5. **Asymptotic `P(h)/h` bound (defensible; original evidence was grid+limit).**
   The note cites RS envelopes `pi(x) < 1.25506*x/ln(x)`, `theta(x) < 1.01624*x`
   and the Lemma-M envelope `X(h) <= h*(8*log2(h)+17)`, then checks a grid and
   states the analytic limit `14.4849... < 15`. The grid alone is not a proof
   for all `h>=20000`, but the bound is provable: with
   `L=ln(h)`, `x_upper=h*(8*L/ln2+17)`, `x_lower=h*(L+2ln2)/c_theta`,
   one gets `P(h)/h < c_pi*(8/ln2*L+17)/(L+ln((L+2ln2)/c_theta)) <=
   c_pi*(11.54156*L+17)/(L+2.4078) < 1.25506*11.54156 = 14.4854 < 15`
   for all `L>=ln(20000)`. The audit verifier checks this algebraic envelope.

6. **Asymptotic total (defensible).** Using `P(h) <= 15*h` and
   `X(h) <= h*(8*log2(h)+17)`, total <= `15*h^4 + 45*h^3 + O(h log^2 h)
   <= 16*h^4 < 20*h^4` for `h>=20000`; the audit verifier checks this
   symbolically/arithmetically over the same bound family.

7. **Word-RAM scaling (correctly scoped).** `K_M := 20*C_word(c0)` follows
   from source R-BG-1 (`X(h)^2 <= poly(nL)` under Guard M, so residue values
   fit in O(1) c0-words). This is model-scoped, not an absolute bit-operation
   constant; the note states this.

## Verdict

PASS. The explicit `K_M^{res}(h) <= 20*h^4` / `K_M := 20*C_word(c0)` bound is
defensible and correctly sourced as a quantification of the previously
unquantified Lemma-M `K_M` mention. Caveats: per-prime coefficient is a safe
upper-bound envelope (not a tight derivation), sieve/graph terms are
unit-mixed in wording, and the original note's asymptotic evidence should be
read together with the algebraic envelope above. No M2 closure claim.

## Audit verifier

- `python3 -I docs/research/verify_506_quantified_km_handover_506_audit.py`
- `python3 -I docs/research/verify_506_quantified_km_handover_506_audit.py --mutate`
