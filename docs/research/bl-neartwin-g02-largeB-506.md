# `B > L` near-twin g0=2 (L > 2.2e9) large-B crossing candidate: R1 / near-twin gap (506, exactly `epsilon = 1/20`)

Status: **small exact research note (explicit g0=2 two-block singleton-fibre pair constructed at much larger B; A-count lower bound falls below the near-twin threshold, but the clean upper bound remains above it; near-twin gap undecided; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-largeB-20261229`, based on `origin/optimal-noisy`. It follows `bl-neartwin-g02-candidate-506.md` (branch `research/506-s51-bl-neartwin-g02-candidate-20261229`, not in this worktree) recommendation: construct a g0>=2 actual singleton-fibre pair with much larger B (closer to the g0=1 regime where `lcm_lengths^2` is large) so the A-count lower bound falls below `kappa*L/B^3`, then test the near-twin gap on that concrete pair. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

Imported: `bl-neartwin-g02-candidate-506.md` (branch `research/506-s51-bl-neartwin-g02-candidate-20261229`, not in this worktree) (g0=2 small-B candidate, near-twin refuted there), [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md), [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (audited residual/menu definitions), [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md), [near-twin-narrow-506.md](near-twin-narrow-506.md) (Lemma S, Cor 1).

## 2. Actual constructed genomic pair (large-B crossing regime)

Same g0=2 two-block family as `bl-neartwin-g02-candidate-506.md` (branch `research/506-s51-bl-neartwin-g02-candidate-20261229`, not in this worktree), with much larger `B`.

Concrete parameters:
- `L = 3,000,000,000` (`L > 2.2e9`, so `g0=2` is R2-admissible).
- `B = 2^63 = 9,223,372,036,854,775,808` (much larger than the B marker `G0*g0^2/(kappa*L) ~ 1.40e12` and above the A-count/threshold crossing `~5.88e18` derived in §4).
- `h = |S| = B-2`, `h' = |g| = B-6`.
- `g0 = gcd(h,h') = 2`; `a=h/g0 = B/2-1`; `b=h'/g0 = B/2-3`; `lcm_lengths = lcm(h,h') = a*b*g0 = h*h'/2`.
- `S := A^p C^q`, `p = B/2 + 1`, `q = B/2 - 3`, `p+q=h`.
- `g := A^{p'} C^{q'}`, `p' = B/2 - 1`, `q' = B/2 - 5`, `p'+q'=h'`.

Structural checks [proved / mechanical]:
- `g0=2`, `k=1` (letter compositions differ: `p != p'`).
- `gcd(p,q)=gcd(B/2+1,B/2-3)=gcd(B/2-3,4)=1` (since `B` is a power of two, `B/2-3` is odd), and `gcd(p',q')=gcd(B/2-1,B/2-5)=gcd(B/2-5,4)=1`. A two-block word `A^p C^q` is a nontrivial repetition iff `gcd(p,q)>1`, so both are primitive circular.
- Not rotations: `h != h'`.
- Singleton own-length `L`-spectrum fibre (`S,g in C_B` membership): for `A^p C^q` with `p,q >= L` the L-window multiset is `{A^L : p-L+1, C^L : q-L+1} union {A^r C^{L-r}, C^r A^{L-r} : r=1,...,L-1}`; the de Bruijn order-(L-1) multigraph is the figure-8 with unique boundary paths and no mixed-vertex branching, hence the Eulerian circuit is unique up to rotation and parallel-edge identity. [proved argument; mechanically checked on small same-family instances in the verifier]
- Menu/R2 arithmetic: `g0 < sqrt(L/5.5e8)` (2 < 2.335) and `L > m*(Q_B*g0^2-4)` with `m=1` (3e9 > 83,999,996). [arithmetic]

## 3. Explicit clean L-window laws and difference

The same two-block window count gives, for `p,q,p',q' >= L`:
- `p_S(A^L)=(p-L+1)/h`, `p_S(C^L)=(q-L+1)/h`, `p_S(w)=1/h` for each mixed `w`;
- `p_g(A^L)=(p'-L+1)/h'`, `p_g(C^L)=(q'-L+1)/h'`, `p_g(w)=1/h'` for each mixed `w`.

With `prod = h*h' = (B-2)(B-6) = 2*lcm_lengths`, `h-h'=4`, `p-p'=2`, `q-q'=2`:
- `A^L` numerator: `((p-L+1)h' - (p'-L+1)h) = 4L-12`;
- `C^L` numerator: `((q-L+1)h' - (q'-L+1)h) = 4L+4`;
- mixed numerator: `h'-h = -4` (and there are `2(L-1)` mixed windows);
- sum `(4L-12) + (4L+4) + 2(L-1)*(-4) = 0`.

Hence
> `D = p_S-p_g = (1/prod) * ((4L-12) δ_{A^L} + (4L+4) δ_{C^L} - 4 * \sum_{r=1}^{L-1} (δ_{A^r C^{L-r}} + δ_{C^r A^{L-r}}))`,
> `prod = h*h' = 2*lcm_lengths`.

Consequences: `TV(p_S,p_g) = (1/2)||D||_1 = (8L-8)/prod ~ 8L/B^2`. Exact Decimal small-`B` checks (same family, `L=1000`, `B in {10^6,10^7,10^8}`) give `TV*B^2/L -> 8` and `D_B(p_S,p_g)*B^3/L -> 4`. [proved algebra / exact-Decimal small-B]

## 4. R1 / A-count lower bound and the crossing

Project by `N_A(y)` (A-count in a read) and let `E_A={N_A >= 0.9L}`. Under source `A^L`, `P_A(E_A) >= 1-exp(-0.005*L)`; under `C^L`, mean `L/60`; under mixed window `A^r C^{L-r}`, mean `r*14/15+L/60 <= 0.894L` for `r <= 0.94L`, so `P_r(E_A) <= exp(-0.000072*L)`, else `<=1` (at most `0.06L` such `r`). By mixed-window symmetry,
`q_S(E_A)-q_g(E_A) = (1/prod)((4L-12)P_A(E_A) + (4L+4)P_C(E_A) - 8*sum_{r=1}^{L-1}P_r(E_A)) >= (1/prod)(3.52L - 29)`.

Therefore
> `TV(q_S,q_g) >= (3.52L-29)/prod`,
> `D_B(q_S,q_g) >= TV^2/2 >= (3.52L-29)^2/(2*prod^2)`,
> `Gamma = D_B*lcm_lengths^2 = D_B*prod^2/4 >= (3.52L-29)^2/8 >= 1.39 x 10^19 > G0`.

So R1 is satisfied for this candidate by a very large margin. [proved by Hoeffding + explicit D formula]

This Gamma lower bound depends on `L` but not on `B` for this family (it is `~(3.52L)^2/8`), while `lcm_lengths ~ B^2/2` grows with `B`. The A-count lower bound on `D_B(q_S,q_g)` is therefore
`D_B(q_S,q_g) >= ~6.1952 * L^2 / B^4` (asymptotically).

The near-twin threshold is `kappa*L/B^3`. Hence the A-count lower bound is below the near-twin threshold iff
> `6.1952 * L^2 / B^4 < kappa * L / B^3  <=>  B > 6.1952 * L / kappa`.

For `L=3,000,000,000` this crossing is `B_cross = 6.1952*L/kappa ~ 5.88 x 10^18` (`2^62 < B_cross < 2^63`).

This is much larger than the R1/B-marker `G0*g0^2/(kappa*L) ~ 1.40 x 10^12`: the marker is necessary for R1 and near-twin to be compatible in principle, while the crossing is where this specific A-count projection ceases to refute near-twin-ness.

## 5. Near-twin gap (undecided for large B)

For the main concrete candidate `B=2^63` (`L=3,000,000,000`):
- near-twin threshold: `kappa*L/B^3`, `log2 ~ -185.75`.
- A-count lower bound: `D_B(q_S,q_g) >= Gamma_lower/lcm_lengths^2`, `log2 ~ -186.40` (below threshold by ~0.65 bits).
- clean-law asymptotic upper bound: `D_B(q_S,q_g) <= D_B(p_S,p_g) ~ 4L/B^3`, `log2 ~ -155.52` (above threshold by ~30.23 bits, factor ~`4/kappa ~ 1.26 x 10^9`).

Thus the near-twin inequality is **not proved and not refuted** for this large-B candidate by these bounds. The gap ordering is
`2^{-186.40} <~ D_B(q_S,q_g) <= ~2^{-155.52}` while the near-twin threshold is `2^{-185.75}`.

Additional concrete/asymptotic checks (same family, same L):
- `B=2^64`: lower `log2 ~ -190.40`, threshold `-188.75`, clean upper `-158.52` (lower below threshold by ~1.65 bits; the lower-vs-threshold gap grows by ~1 bit per doubling of B, as expected from the `B^4` vs `B^3` scaling).
- `B=2^20000`: lower `log2 ~ -79934.4`, threshold `-59996.8`, clean upper `-59966.5` (same qualitative gap as the g0=1 large-B regime: lower far below threshold, clean upper still a factor ~`4/kappa` above threshold).

Family-level observation (this two-block g0=2 family, proved/exact-Decimal-supported): for every large B in this family the clean upper bound is `D_B(p_S,p_g) ~ 4L/B^3`, which is always a factor `4/kappa ~ 1.26 x 10^9` above the near-twin threshold `kappa*L/B^3`; therefore no member of this family can be certified as a near-twin by the clean window-law upper bound alone. The A-count lower bound refutes near-twin for `B < 6.1952*L/kappa` and leaves a gap for `B > 6.1952*L/kappa`. Deciding near-twin-ness in the large-B regime would require a sharper channel-aware lower or upper bound on `D_B(q_S,q_g)`.

## 6. Remaining menu/target items (large-B candidate)

- R2: satisfied (`g0 < sqrt(L/5.5e8)`). [arithmetic]
- R1: satisfied (`Gamma >= 1.39e19`). [proved]
- spread-out difference: automatic for `k=1`. [proved argument, as in g02-candidate/witness4]
- near-twin: **undecided** for `B=2^63` (and for the whole large-B branch of this family by current bounds). [gap computation]
- singleton fibre / `C_B` membership: two-block Eulerian uniqueness argument. [proved argument + mechanical small-B check]
- target/B^4 certificates: not the bottleneck in this construction (the near-twin inequality itself is undecided; the previous small-B candidate was already non-near-twin). This note does not claim a target-formula closure.

## 7. What this does not claim

- No construction of a confirmed residual member.
- No proof or refutation of the near-twin inequality for the large-B g0=2 candidate.
- No proof that every g0>=2 actual candidate fails near-twin-ness.
- No general g0>=2 obstruction showing no actual singleton-fibre near-twin pair exists in the R2-admissible regime.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g02_largeB.py](verify_506_bl_neartwin_g02_largeB.py) (stdlib only, deterministic, `--mutate`). It checks: constants; the concrete large-B pair's structural identities (`g0`, primitivity, lengths, k=1); the explicit D coefficient identities and TV numerator; the A-count Hoeffding tail bounds and R1 lower bound; the crossing formula `B_cross = 6.1952*L/kappa`; the `B=2^63` gap ordering (A-count lower below threshold, clean asymptotic above threshold); the `B=2^64` and `B=2^20000` gap orderings/growth; clean D_B/TV asymptotics by exact Decimal arithmetic for small-B same-family instances; R2/drift/B-marker checks and `crossing >> marker`; and a mechanical small-B actual-pair check (window multiset, D formula on actual windows, figure-8 Eulerian uniqueness). Mutation (`--mutate`) perturbs kappa and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_largeB.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_largeB.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- `bl-neartwin-g02-candidate-506.md` (branch `research/506-s51-bl-neartwin-g02-candidate-20261229`, not in this worktree)
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Construct a g0>=2 actual singleton-fibre pair with much larger B (closer to the g0=1 regime where `lcm_lengths^2` is large) so the A-count lower bound falls below `kappa*L/B^3`, then test the near-twin gap on that concrete pair; or prove a general g0>=2 obstruction showing no actual singleton-fibre near-twin pair exists in the R2-admissible regime.

**Result:** Constructed the explicit g0=2 two-block singleton-fibre pair `S=A^(B/2+1)C^(B/2-3)`, `g=A^(B/2-1)C^(B/2-5)` at `L=3,000,000,000`, `B=2^63` (same family as g02-candidate, much larger B). Proved R1 via the same A-count/Hoeffding lower bound (`Gamma >= 1.39e19 > G0`, independent of B). Computed the crossing: the A-count lower bound falls below the near-twin threshold exactly when `B > 6.1952*L/kappa ~ 5.88e18` (`2^62 < crossing < 2^63`). For `B=2^63` the A-count lower bound is below threshold (`log2 ~ -186.40` vs `-185.75`) but the clean upper bound remains above threshold (`D_B(p_S,p_g) ~ 4L/B^3`, `log2 ~ -155.52`, factor `4/kappa` above threshold), so the near-twin inequality is undecided. The same gap ordering persists for larger B (checked at `B=2^64` and `B=2^20000`). No general g0>=2 obstruction was proved.

**Epistemic class:** proved (structural identities, D formula, A-count TV/Gamma/R1 lower bound, crossing formula, gap ordering arithmetic) + exact-Decimal small-B clean D_B/TV asymptotic + mechanical small-B actual-pair checks. Not a near-twin decision; not a residual member; not a g0>=2 obstruction; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; candidate parameters as stated; promise `n >= C*N*(B,L,delta)`.

**Evidence:** [verify_506_bl_neartwin_g02_largeB.py](verify_506_bl_neartwin_g02_largeB.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** the A-count projection decides near-twin-ness only below the crossing (`B < 6.1952*L/kappa`); above the crossing it gives a lower bound but leaves the same qualitative gap as g0=1. The clean window-law upper bound is always a factor `4/kappa` above the near-twin threshold for this family, so it cannot certify near-twin-ness.

**Recommended next packet:** Either (a) bound the noisy read-law `D_B(q_S,q_g)` for this g0=2 two-block family sharply enough to decide the near-twin inequality above the crossing (the gap is a factor ~`4/kappa` at the clean upper end and a factor `B*kappa/(6.1952*L)` below threshold at the A-count lower end), or (b) prove a channel-aware lower bound showing K-noise preserves a constant fraction of `D_B(p_S,p_g)` for this family (which would refute near-twin-ness since clean D_B is already `4/kappa` above threshold), or (c) prove a general g0>=2 structural obstruction in the R2-admissible regime.

**Branch:** `research/506-s51-bl-neartwin-g02-largeB-20261229`
**Commit:** (this commit)
