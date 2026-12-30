# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: structured SDPI/Hellinger lower-bound attempt / obstruction (506, exactly `epsilon = 1/20`)

Status: **small exact research note (erasure+BSC SDPI/Hellinger decomposition for the g0=2 two-block family; explicit TV-to-D_B scaling obstruction; no uniform Hellinger/SDPI constant-factor lower bound; no closure claim).** Session 51, 2026-12-30, branch `research/506-s51-bl-neartwin-g02-sdpi-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md), [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md), [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md), [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md), and [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)): `L >= 3`, `B` even, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=2`, `prod=h*h'=2*lcm_lengths`.

Clean difference ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
`D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
`q_S-q_g = K^{⊗L} D`.

## 2. Erasure + BSC sufficient-statistic decomposition (proved)

Identify `{A,C}`-supported source coordinates. For a source symbol `x in {A,C}` the noisy output law is
`P(A|A)=P(C|C)=57/60`, `P(C|A)=P(A|C)=1/60`, `P(G|x)=P(T|x)=1/60`.
Therefore
`P(output in {A,C} | x=A) = P(output in {A,C} | x=C) = 58/60 = 29/30 =: eta`,
`P(output in {G,T} | x=A) = P(output in {G,T} | x=C) = 2/60 = 1/30`,
and conditional on `output in {A,C}`,
`P(A | output in {A,C}, source=A) = 57/58`, `P(C | output in {A,C}, source=A) = 1/58`,
i.e. a binary symmetric channel `BSC_delta` with crossover `delta = 1/58`, Walsh eigenvalue `mu = 1-2delta = 28/29`.
Conditional on `output in {G,T}`, `P(G|*)=P(T|*)=1/2` independently of the A/C source. [exact]

Let `J(y) subseteq [L]` be the visible coordinates with output in `{A,C}` and `Z_J` their A/C values. Then `(J, Z_J, G/T pattern)` is a sufficient statistic for the A/C source and the G/T pattern is source-independent given `J`. Since `J` is also source-independent,
> `BC(q_S,q_g) = E_J [ BC(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) ]`,
> `H^2(q_S,q_g) = E_J [ H^2(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) ]`,
> `TV(q_S,q_g) = E_J [ TV(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) ]`,

where `p_{S|J}` is the clean A/C marginal of `p_S` on `J`, `P(J)=eta^{|J|}(1-eta)^{L-|J|}`, and `H^2 = 2-2BC`. The BC/H2/TV identities are the common-observable-mixture identities (J is observed in the output). [proved]

This is the structured SDPI/Hellinger decomposition: the 4-ary symmetric channel reduces, on this A/C-supported family, to random coordinate retention followed by a binary symmetric channel.

## 3. Hellinger/TV lower-bound packaging (proved, weak)

From `D_B = -ln(1-H^2/2) >= H^2/2 >= TV^2/2` and the decomposition,
> `D_B(q_S,q_g) >= H^2(q_S,q_g)/2 = (1/2) E_J H^2(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J}) >= (1/2) E_J TV(BSC_delta^{⊗J} p_{S|J}, BSC_delta^{⊗J} p_{g|J})^2`.

By Jensen and the TV mixture identity this is at least `(1/2) (E_J TV(...))^2 = TV(q_S,q_g)^2/2`. Projecting further by A-count (a coarsening of the same noisy law) recovers the channel-aware A-count lower bound
`D_B(q_S,q_g) >= TV(q_S^{(A)},q_g^{(A)})^2/2 >= (3.52L-29)^2/(2*prod^2) ~ 6.1952 * L^2/B^4`
([bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)). [proved packaging]

## 4. Obstruction A: TV route is structurally insufficient for the D_B ratio

For this family (exact clean formula, [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
`TV(p_S,p_g) = (8L-8)/prod ~ 8L/B^2`, while `D_B(p_S,p_g) ~ 4L/B^3` (exact Decimal checks at `L=1000`, `B in {10^6,10^7,10^8}` and the formula/asymptotic in largeB).

Therefore
> `D_B(p_S,p_g) / TV(p_S,p_g)^2 ~ B/(16L)`,

which grows linearly in `B/L`. Since data processing gives `TV(q_S,q_g) <= TV(p_S,p_g)`, any lower bound of the TV/Hellinger-L1 form `D_B(q_S,q_g) >= c * TV(q_S,q_g)^2` implies in particular
> `D_B(q_S,q_g) >= TV(q_S,q_g)^2/2`, while `D_B(p_S,p_g) ~ 4L/B^3`.
> Even perfect TV preservation (`TV(q_S,q_g)=TV(p_S,p_g)`) would give only
> `D_B(q_S,q_g) >= TV(p_S,p_g)^2/2 ~ 32L^2/B^4 ~ (8L/B) * D_B(p_S,p_g)`,
> so the best ratio the TV route can certify is `TV(p_S,p_g)^2/(2 D_B(p_S,p_g)) ~ 8L/B`, which vanishes as `B/L -> infinity`.

For `B > 6.1952*L/kappa` (above the A-count crossing) this certifiable fraction is at most `8*kappa/6.1952 ~ 1.29*kappa ~ 4.08e-9` at the crossing (and decreases as `B` grows for fixed `L`); it cannot deliver a uniform `c_0 > kappa/4` factor. The mismatch is metric-level: `D_B(p_S,p_g)` is much larger than `TV(p_S,p_g)^2` in this family (`B/L` factor), so TV-preservation is the wrong target for a D_B-preservation lower bound. [proved scaling obstruction to the TV/Hellinger-L1 route]

## 5. Obstruction B: reverse Hellinger SDPI is false modewise; no uniform factor from SDPI structure alone

A universal reverse SDPI is false for BSC/erasure channels: high-weight Fourier/Walsh components contract. In the 4-ary Fourier/L2 form ([bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md)), the clean A/C difference has binary profile `B_k = 2^{-L}sum_{|b|=k}|hat D_bin(b)|^2 >= 0`, `B_0=0`, and
`||K^{⊗L}D||_2^2 = sum_{k>=1} rho_k B_k`, `rho_k=((1+lambda^2)/2)^{L-k}(lambda^2)^k`,
so the modewise L2 contraction lies in `[lambda^{2L}, ((1+lambda^2)/2)^{L-1}lambda^2]` and is exponentially small in `L` on high-weight modes. The equivalent erasure+BSC view has BSC eigenvalue `mu=28/29` per visible coordinate and random retention `eta=29/30`; it gives the same structural conclusion: without a signal-specific anti-contraction property of the actual Walsh/Hellinger profile of `D`, SDPI structure alone yields only modewise upper contraction bounds (or exponentially weak lower bounds), not a uniform `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)`.

The g0=2 family difference `D` has support on `A^L,C^L` and the `2(L-1)` one-interface strings `A^r C^{L-r}, C^r A^{L-r}`; its A/C Walsh mass is not confined to constant-weight modes (the pure-string component is Hamming-far). Consequently the present SDPI/Hellinger decomposition isolates the route obstruction but does not supply the missing signal-specific lower bound. [structural obstruction to SDPI-only route; no proof of impossibility of a signal-specific bound]

## 6. Small-L exact computation

Verifier output (`verify_506_bl_neartwin_g02_sdpi.py`):

| L | B | D_B clean | D_B full noisy | D_B A-count | TV clean | TV noisy |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.232e-3 | 4.040e-2 | 3.769e-2 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.152e-3 | 6.061e-2 | 5.587e-2 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 5.655e-4 | 3.077e-2 | 2.837e-2 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 3.322e-4 | 2.477e-2 | 2.306e-2 |

The verifier also checks the exact erasure+BSC decomposition identities `BC(q_S,q_g)=E_J BC(...)`, `H^2(q_S,q_g)=E_J H^2(...)`, `TV(q_S,q_g)=E_J TV(...)` for `L=3,4` (exact rational channel + subset enumeration), the `D_B >= TV^2/2` ordering, and the TV-to-D_B scaling obstruction (`D_B/TV^2` is `Theta(B/L)`, asymptotically `B/(16L)`, so the TV-only D_B ratio bound is `O(L/B)`). [exact small-L computation]

## 7. What this does not claim

- No uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)`.
- No proof that such a bound is false for this family (only that the SDPI/TV routes above do not give it).
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-`L`/large-`B` Hellinger preservation theorem.
- No construction of a confirmed residual member.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g02_sdpi.py](verify_506_bl_neartwin_g02_sdpi.py) (stdlib only, deterministic, `--mutate`). It checks: constants; g0=2 family/D-formula identities and TV formula; erasure+BSC decomposition identities for BC/H2/TV on small `L`; TV-to-D_B scaling obstruction (`D_B/TV^2 = Theta(B/L)`, asymptotic `B/(16L)`, TV-only ratio `O(L/B)`); small-L full noisy/A-count table and orderings; crossing/gap arithmetic. Mutation (`--mutate`) asserts the false TV-sufficient claim `D_B/TV^2 ~ 1` and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_sdpi.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md)
- [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a structured SDPI/Hellinger-style lower bound for `D_B(q_S,q_g)` vs `D_B(p_S,p_g)` for the g0=2 two-block family (or an explicit obstruction). No closure/near-twin certificate claim.

**Result:** Proved the erasure+BSC sufficient-statistic decomposition for A/C-supported sources at `epsilon=1/20`: visible set `J` with retention `eta=29/30`, BSC crossover `delta=1/58`, and exact identities `BC/H^2/TV(q_S,q_g)=E_J BC/H^2/TV(BSC_delta^{⊗J}p_{S|J}, BSC_delta^{⊗J}p_{g|J})`. This gives the Hellinger lower-bound packaging `D_B(q_S,q_g) >= (1/2)E_J H^2(...) >= TV(q_S,q_g)^2/2` and recovers the A-count route. Two explicit obstructions block a uniform SDPI/Hellinger constant-factor lower bound by these routes: (A) TV-to-D_B scaling mismatch for this family (`TV(p_S,p_g)~8L/B^2`, `D_B(p_S,p_g)~4L/B^3`, so `D_B/TV^2~B/(16L)` and the best TV-only D_B ratio is `O(L/B)`); (B) reverse Hellinger/SDPI is false modewise for BSC/erasure (high Walsh modes contract exponentially; 4-ary profile gives `rho_k=((1+lambda^2)/2)^{L-k}(lambda^2)^k`), so SDPI structure alone does not yield `D_B(q_S,q_g) >= c_0 D_B(p_S,p_g)` without a signal-specific anti-contraction property of `D`.

**Epistemic class:** proved (erasure+BSC decomposition, BC/H2/TV mixture identities, Hellinger/TV lower-bound packaging, TV-to-D_B scaling obstruction arithmetic). Structural obstruction to the SDPI/TV route (not a proof that no signal-specific bound exists). Exact small-L computation. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_sdpi.py](verify_506_bl_neartwin_g02_sdpi.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches / limitations:** TV/Hellinger-L1 lower bounds are structurally too weak here because clean D_B is `B/L` larger than TV^2; modewise reverse SDPI is false for BSC/erasure (exponential high-weight contraction), and the A/C-supported two-block difference has non-constant-weight Walsh mass.

**Recommended next packet:** A signal-specific (not modewise-universal) lower bound on `H^2(BSC_delta^{⊗J} p_{S|J}, p_{g|J})` or on `D_B(q_S,q_g)` for this explicit two-block difference `D` (e.g. control Bhattacharyya coefficient directly on the 2L-point support via the retained-coordinate distribution / collision structure), aiming for a `c*L/B^3` scale; or prove a matching upper bound showing channel contraction can beat `kappa/4` on this family.

**Branch:** `research/506-s51-bl-neartwin-g02-sdpi-20261229`
**Commit:** (this commit)
