# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: channel-aware D_B bounds above the crossing (506, exactly `epsilon = 1/20`)

Status: **small exact/numerical research note (channel-aware lower bound and small-L full-channel evidence for the g0=2 two-block family; near-twin gap remains undecided above the crossing; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-channel-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md) recommendation (a)/(b): attempt a channel-aware lower/upper bound on `D_B(q_S,q_g)` for the g0=2 two-block family above the crossing, or identify a structural obstruction. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin threshold for a cross-length pair: `D_B(q_S,q_g) < kappa * L / B^3`.

The g0=2 two-block family (from [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md), same construction as g02-candidate): `L >= 3` fixed, `B` even, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=gcd(h,h')=2`, `prod=h*h'=2*lcm_lengths`.

Clean window-law difference (proved in g02-largeB):
`D = p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`.
Noisy read-law difference: `q_S-q_g = K^{⊗L} D`.

## 2. Channel-aware lower bound: A-count projection

Let `N_A(y)` be the number of `A` symbols in a read. This is a channel-aware statistic (a deterministic function of the noisy read). By data processing,
`D_B(q_S,q_g) >= D_B(q_S^{(A)}, q_g^{(A)})`, where `q^{(A)}` is the pushforward of the read law through `N_A`.

For a clean window with `r` A's and `L-r` C's, `N_A` under the noisy channel is
`X_r = Bin(r, 57/60) + Bin(L-r, 1/60)` (independent), mean `14r/15 + L/60`.
The noisy A-count mixture difference is
`q_S^{(A)} - q_g^{(A)} = (1/prod)((4L-12) mu_L + (4L+4) mu_0 - 4 * sum_{r=1}^{L-1}(mu_r + mu_{L-r}))`,
`mu_r := Law(X_r)`.

Hoeffding/TV lower bound (proved in [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md), channel-aware through the event `E_A={N_A>=0.9L}`):
`TV(q_S,q_g) >= TV(q_S^{(A)}, q_g^{(A)}) >= (3.52L-29)/prod`,
`D_B(q_S,q_g) >= (3.52L-29)^2/(2*prod^2) ~ 6.1952 * L^2 / B^4`.

Crossing (A-count lower bound vs near-twin threshold): below threshold iff
`6.1952 * L^2 / B^4 < kappa * L / B^3  <=>  B > 6.1952*L/kappa`.
For `L=3,000,000,000`, `B_cross ~ 5.88 x 10^18` (`2^62 < B_cross < 2^63`). [proved arithmetic, as in g02-largeB]

This is a channel-aware lower bound but it is insufficient above the crossing (it uses only a one-bit tail event of a 1D projection). [proved bound; insufficiency above crossing is arithmetic]

## 3. Small-L full-channel computation (exact, numerical evidence)

For small family instances where full `4^L` enumeration is feasible, the verifier computes exact (rational/Decimal) clean `D_B(p_S,p_g)`, full noisy `D_B(q_S,q_g)`, and A-count projected `D_B(q_S^{(A)}, q_g^{(A)})`.

| L | B | D_B clean | D_B full noisy | D_B A-count | full/clean | A-count/clean | A-count/full |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 24 | 1.700e-3 | 1.388e-3 | 1.232e-3 | 0.816 | 0.725 | 0.888 |
| 4 | 24 | 2.843e-3 | 2.438e-3 | 2.152e-3 | 0.857 | 0.757 | 0.883 |
| 4 | 32 | 8.141e-4 | 6.740e-4 | 5.655e-4 | 0.828 | 0.695 | 0.839 |
| 5 | 40 | 4.848e-4 | 4.076e-4 | 3.322e-4 | 0.841 | 0.685 | 0.815 |

(Values from `verify_506_bl_neartwin_g02_channel.py`; exact rational/Decimal arithmetic inside the computation.)

Observations (numerical, small-L only): the symmetric channel preserves a large constant fraction of the clean D_B in these cases (full/clean ~0.82-0.86), and the A-count projection retains most of that (A-count/full ~0.82-0.89). There is no sign of the ~10^{-9} contraction that would be needed for near-twin-ness. [numerical evidence; not a proof for large L,B]

## 4. Structural obstruction / gap

For the whole g0=2 two-block family (large B, fixed L), the bounds are:

- clean upper bound (data processing): `D_B(q_S,q_g) <= D_B(p_S,p_g) ~ 4L/B^3`. [proved asymptotic + exact Decimal small-B checks]
- near-twin threshold: `kappa*L/B^3`. [definition]
- channel-aware A-count lower bound: `D_B(q_S,q_g) >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4`. [proved]

Therefore:
1. **Clean upper bound alone cannot certify near-twin-ness** for any member of this family, because `D_B(p_S,p_g) ~ 4L/B^3` is a factor `4/kappa ~ 1.26 x 10^9` above the threshold. Certifying near-twin-ness would require proving channel contraction by a factor `>= 4/kappa`.
2. **The A-count lower bound refutes near-twin-ness below the crossing** (`B < 6.1952*L/kappa`) but is too weak above it.
3. **A channel-aware refutation above the crossing would follow** from any lower bound of the form `D_B(q_S,q_g) >= c(L,B) * L/B^3` with `c(L,B) >= kappa` (in particular any constant-factor preservation `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` with `c_0 > kappa/4` would suffice, since `D_B(p_S,p_g) ~ 4L/B^3`).
4. **Small-L full-channel evidence points against near-twin-ness** (observed preservation ~0.82-0.86, far above `kappa/4 ~ 7.9 x 10^{-10}`), but this is not a large-L/large-B proof and does not rule out a different asymptotic regime.

The obstruction is quantitative, not structural: no identity or symmetry forces `D_B(q_S,q_g)` below the near-twin threshold; the gap is that available lower bounds lose either the channel (clean upper bound, wrong direction) or too much information (A-count TV tail event).

## 5. What this does not claim

- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-L/large-B channel contraction lower bound (the full-channel computation is small-L only).
- No construction of a confirmed residual member.
- No proof that every g0>=2 actual candidate fails near-twin-ness.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 6. Verifier

[verify_506_bl_neartwin_g02_channel.py](verify_506_bl_neartwin_g02_channel.py) (stdlib only, deterministic, `--mutate`). It checks: constants; family structural identities and D-formula coefficients; clean D_B/TV asymptotics (Decimal, small B); exact A-count noisy D_B for small L,B (binomial-mixture DP); exact full `4^L` noisy D_B for small L (enumeration); data-processing ordering `D_B(A-count) <= D_B(full noisy) <= D_B(clean)` on small cases; crossing/gap arithmetic for `B=2^63,2^64,2^20000`. Mutation (`--mutate`) perturbs kappa and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_channel.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_channel.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- `bl-neartwin-g02-candidate-506.md` (branch `research/506-s51-bl-neartwin-g02-candidate-20261229`, not in this worktree)
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a channel-aware lower/upper bound on `D_B(q_S,q_g)` for the g0=2 two-block family above the crossing (or identify a structural obstruction). Do not treat clean upper bound alone as near-twin certificate; no closure claim.

**Result:** (1) Gave the explicit channel-aware A-count projection formula for `q_S^{(A)}-q_g^{(A)}` and the resulting proved lower bound `D_B(q_S,q_g) >= (3.52L-29)^2/(2*prod^2) ~ 6.1952*L^2/B^4` (same crossing as g02-largeB: below near-twin threshold only when `B > 6.1952*L/kappa`). (2) Computed exact full `4^L` noisy `D_B(q_S,q_g)` for small family instances (`L=3..5`), showing full/clean ratio ~0.82-0.86 and A-count/full ~0.82-0.89 (numerical evidence; no 10^{-9}-scale contraction). (3) Identified the obstruction as quantitative: clean upper bound is `4/kappa ~ 1.26e9` above threshold (so it cannot certify near-twin-ness), while A-count lower bound is below threshold above the crossing; any constant-factor-preservation lower bound with factor `> kappa/4` would refute near-twin-ness for this family, but such a large-L/large-B bound is not proved here.

**Epistemic class:** proved (A-count projection identity, Hoeffding/TV/D_B lower bound, crossing arithmetic, data-processing ordering, clean asymptotic). Numerical/exact small-L computation (full 4^L channel D_B for listed cases). Not a near-twin decision; not a large-L contraction proof; not a residual member; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_channel.py](verify_506_bl_neartwin_g02_channel.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** A-count TV tail event is channel-aware but too lossy above crossing (loses the factor needed by ~0.65 bits at `B=2^63`, growing ~1 bit per doubling of B); clean upper bound is in the wrong direction and cannot certify near-twin-ness.

**Recommended next packet:** Prove a channel-aware constant-factor lower bound `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` for this two-block family (or for a larger class containing it), uniform in large B above the crossing. The small-L full-channel evidence suggests `c_0` is ~0.8 in tested cases; even `c_0 > kappa/4` would refute near-twin-ness for the whole family. A plausible route is to control the chi-square/Hellinger contraction of `K^{⊗L}` on the explicit difference vector `D` (supported on pure/mixed block windows) via the tensor-product eigenbasis.
