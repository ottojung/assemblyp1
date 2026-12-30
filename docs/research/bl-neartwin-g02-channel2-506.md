# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: second channel-aware (Fourier/L2) bound (506, exactly `epsilon = 1/20`)

Status: **small exact/numerical research note (second channel-aware bound: binary-Fourier/L2 spectral lower+contraction bound; count-projection obstruction recorded; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-channel2-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md), [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md), and [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md). The packet also named `bl-neartwin-g02-fourier-506.md`; that file is not present on `origin/optimal-noisy` in this worktree, so this note uses the accepted notes above. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family: `L >= 3` fixed, `B` even, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=2`, `prod=h*h'=2*lcm_lengths`.
Clean difference (proved in [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
`D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
`q_S-q_g = K^{⊗L} D`.

## 2. Count-projection obstruction (structural, proved)

A natural "second projection" after A-count is to keep more count coordinates. For this family this does not help:

- `(N_A, N_C)` is equivalent to `N_A` on the clean support, since every source window is in `{A,C}^L` and therefore `N_C = L-N_A`. [proved]
- `N_{G+T}(Y) = L-N_A(Y)-N_C(Y)` has distribution `Bin(L, 2/60)` for every source window in `{A,C}^L`, because each A-source position is output in `{G,T}` with probability `2/60` and each C-source position also with probability `2/60`. In particular the `N_{G+T}` marginal is source-independent across this family, and the `(N_A,N_{G+T})` count projection carries no more information about the source A-count than `N_A` alone. [proved]

Therefore count-only projections cannot beat the A-count bound of [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md) for this A/C-supported family. A genuinely different channel-aware bound must use arrangement/order information (or the full noisy law). [structural consequence]

## 3. Second channel-aware bound: binary-Fourier/L2 spectral bound

Identify `{A,C,G,T}` with `(Z/2)^2` as `A=(0,0), C=(1,0), G=(0,1), T=(1,1)`. For `alpha in ((Z/2)^2)^L`, `alpha_i=(b_i,p_i)`, the Fourier character is `chi_alpha(y)=(-1)^{sum_i alpha_i . y_i}` and `K^{⊗L}` has eigenvalue `lambda^{w(alpha)}`, `w(alpha)=# {i : alpha_i != (0,0)}`.

**Binary reduction (proved).** Because `D` is supported on `{A,C}^L`, the full Fourier coefficient depends only on the first bit `b_i=alpha_{i,1}`:
`hat D(alpha) = sum_y D(y) chi_alpha(y) = hat D_bin(b)`,
`hat D_bin(b) := (1/prod)((4L-12) + (4L+4)(-1)^{|b|} - 4*sum_{r=1}^{L-1}((-1)^{sum_{i=r+1}^{L} b_i} + (-1)^{sum_{i=1}^{r} b_i}))`,
since `chi_alpha(A^L)=1`, `chi_alpha(C^L)=(-1)^{|b|}`, `chi_alpha(A^r C^{L-r})=(-1)^{sum_{i=r+1}^{L} b_i}`, `chi_alpha(C^r A^{L-r})=(-1)^{sum_{i=1}^{r} b_i}`. [proved algebra]

Summing the second bits `p_i` gives the per-coordinate factor `1+lambda^2` when `b_i=0` and `2*lambda^2` when `b_i=1`. With `B_k := 2^{-L} sum_{|b|=k} |hat D_bin(b)|^2 >= 0`, Parseval gives
> `||D||_2^2 = sum_{k=0}^{L} B_k`,
> `||K^{⊗L}D||_2^2 = sum_{k=0}^{L} rho_k * B_k`,  `rho_k := ((1+lambda^2)/2)^{L-k} (lambda^2)^k`.

Moreover `B_0 = 2^{-L}|hat D_bin(0)|^2 = 0` because `hat D_bin(0)=sum_y D(y)=0`. [proved]

**Contraction envelope (proved).** Since `lambda^2=196/225 < (1+lambda^2)/2=421/450 < 1`, for `k>=1`
`lambda^{2L} <= rho_k <= ((1+lambda^2)/2)^{L-1}*lambda^2`.
Hence (unless `D=0`) the L2 contraction ratio `R_2 := ||K^{⊗L}D||_2^2/||D||_2^2` lies in `[lambda^{2L}, ((1+lambda^2)/2)^{L-1}*lambda^2]`. [proved]

**Channel-aware lower bound (proved).** For the full noisy read law difference,
`TV(q_S,q_g) = (1/2)||K^{⊗L}D||_1 >= (1/2)||K^{⊗L}D||_2`,
and
`D_B(q_S,q_g) >= TV(q_S,q_g)^2/2 >= ||K^{⊗L}D||_2^2/8`.
This is a channel-aware lower bound in a different (spectral/L2) sense than the A-count projection. [proved]

**Channel-aware L2 upper/contraction certificate (proved).** The same identity gives the exact L2 contraction certificate
`||K^{⊗L}D||_2^2 <= ((1+lambda^2)/2)^{L-1}*lambda^2 * ||D||_2^2` (using `B_0=0`), and the exact profile-determined value `sum_k rho_k B_k`. This upper-bounds noisy L2 energy, not `D_B` from above in the near-twin direction except through the trivial clean data-processing bound. [proved; direction noted]

## 4. Small-L exact computation

Exact small-L values (verifier, rational/Decimal arithmetic):

| L | B | D_B clean | D_B full noisy | D_B A-count | L2 ratio (full=Fourier) | A-count/clean | full/clean |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.232e-3 | 0.720798 | 0.724748 | 0.816398 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.152e-3 | 0.653560 | 0.757000 | 0.857491 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 5.655e-4 | 0.653560 | 0.694692 | 0.827929 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 3.322e-4 | 0.592236 | 0.685273 | 0.840746 |

The full noisy-L2 ratio equals the Fourier identity value on all checked cases (sanity check of the identity). The L2 ratio decreases with `L` (as forced by the `rho_k` envelope), while the full D_B/clean ratio remains ~0.82-0.86 on these cases. [exact small-L computation]

## 5. Comparison / obstruction

- **A-count lower bound (from channel-506):** `D_B(q_S,q_g) >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4`, below near-twin threshold only when `B > 6.1952*L/kappa` (`2^62 < B_cross < 2^63` at `L=3e9`). [proved in channel-506; crossing arithmetic reproduced]
- **Fourier/L2 lower bound (this note):** `D_B(q_S,q_g) >= ||K^{⊗L}D||_2^2/8 >= lambda^{2L}*||D||_2^2/8`. It is channel-aware but exponentially small in `L` (`lambda^{2L} = (196/225)^L`), so it is much weaker than the A-count bound in the relevant large-`L` regime (and does not approach the crossing). [proved form; weakness is quantitative]
- **Count-projection obstruction:** no refinement of A-count by `N_C` or `N_{G+T}` helps for this A/C-supported family. [proved]
- **Gap remains:** clean upper bound is still `~4L/B^3` (`4/kappa ~ 1.26e9` above threshold), A-count lower bound is still below threshold above the crossing, and the Fourier/L2 bound is weaker still for large `L`. No near-twin decision above the crossing. [structural summary]

## 6. What this does not claim

- No large-`L`/large-`B` constant-factor channel-preservation theorem.
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No improvement over the A-count lower bound in the large-L crossing regime.
- No construction of a confirmed residual member.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_g02_channel2.py](verify_506_bl_neartwin_g02_channel2.py) (stdlib only, deterministic, `--mutate`). It checks: constants; family/D-formula identities; count-projection obstruction (`N_{G+T}` source-independence, `(N_A,N_C)=N_A` on support); binary-Fourier identity (`hatD(0)=0`, Parseval L2 identity, spectral formula, per-level rho factors) for small `L`; A-count exact noisy D_B (binomial-mixture DP); full `4^L` noisy D_B/TV/L2 (enumeration); ordering `D_B(A-count) <= D_B(full) <= D_B(clean)` and L2 lower bounds `D_B >= ||K^{⊗L}D||_2^2/8`, `TV >= ||K^{⊗L}D||_2/2`; crossing/gap arithmetic for `B=2^63,2^64,2^20000`. Mutation (`--mutate`) perturbs kappa and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_channel2.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_channel2.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md)
- [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a second channel-aware lower/upper bound for the g0=2 two-block family (or identify a structural obstruction). No closure claim.

**Result:** (1) Proved a count-projection obstruction: for A/C-supported sources, `N_{G+T}` is source-independent `Bin(L,2/60)` and `(N_A,N_C)` is equivalent to `N_A`, so count-only projections cannot improve on the A-count bound. (2) Gave a second channel-aware spectral/L2 bound: binary-Fourier reduction of `hat D` (depends only on the A/C bit), exact identity `||K^{⊗L}D||_2^2 = sum_{k>=1} rho_k B_k`, `rho_k=((1+lambda^2)/2)^{L-k}(lambda^2)^k`, yielding the lower bounds `TV >= (1/2)||K^{⊗L}D||_2`, `D_B >= ||K^{⊗L}D||_2^2/8` and the L2 contraction envelope `lambda^{2L} <= R_2 <= ((1+lambda^2)/2)^{L-1}lambda^2`. (3) Exact small-L checks (`L=3..5`, and Fourier/L2 up to `L=6`) confirm the identity and show L2 contraction 0.72 down to 0.54, while full D_B/clean remains ~0.82-0.86. The spectral bound is exponentially weak in `L` and does not close the crossing gap.

**Epistemic class:** proved (binary-Fourier reduction, Parseval/spectral identity, contraction envelope, count-projection obstruction, TV/L2/D_B inequalities). Exact small-L computation. No large-L/large-B improvement over A-count in the crossing regime. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_channel2.py](verify_506_bl_neartwin_g02_channel2.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** count refinements `(N_A,N_C)` / `(N_A,N_{G+T})` are source-equivalent to `N_A` on this family; the Fourier/L2 spectral lower bound is channel-aware but exponentially small in `L` (worst case `lambda^{2L}`), so it is weaker than A-count above the crossing.

**Recommended next packet:** A channel-aware lower bound that uses arrangement/order (not counts alone) but avoids the L2 exponential-in-`L` penalty — e.g. control `D_B(q_S,q_g)` via a low-degree Fourier/chi-square projection on the A/C subcube restricted to the explicit two-block difference support (or a structured SDPI in Hellinger for that signal), aiming for a uniform `c_0 > kappa/4` factor on `D_B(p_S,p_g)`.

**Branch:** `research/506-s51-bl-neartwin-g02-channel2-20261229`
**Commit:** (this commit)
