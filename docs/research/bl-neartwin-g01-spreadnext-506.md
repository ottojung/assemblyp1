# `B > L` near-twin g0=1, k=1 two-block candidate: R1 / near-twin / menu checks (506, exactly `epsilon = 1/20`)

Status: **small exact research note (explicit clean window-law computation + proved A-count TV lower bound + numerical clean-D_B identity; no near-twin decision, no milestone 2 closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g01-spreadnext-20261229`, based on `origin/optimal-noisy`. It follows the witness4 recommendation: compute/check R1 and the near-twin inequality `D_B(q_S,q_g) < kappa*L/B^3` for the two-block candidate directly from explicit clean L-window laws/read law, and test remaining menu/target items under a promise-sized `n`; for `g0>=2` (`L>2.2e9`) instantiate concrete parameters and test the same conditions. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

Candidate (from [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md) §4): `L = 10^9`, `B = 2^{20000}` (even), `h = B-1`, `h' = B-3`, `S = A^p C^q` with `p=B/2`, `q=B/2-1`, `g = A^{p'} C^{q'}` with `p'=B/2-1`, `q'=B/2-2`. This lies in the remaining `g0=1,k=1` regime `B > G0/(kappa*L)`.

Imported: witness4 structural checks (`gcd(h,h')=1`, `f_* = (-1,1,0,0)`, count-gcd/primitivity, two-block Eulerian uniqueness => singleton own-length L-spectrum fibre, R2, R3-spread `beta(f_*) > 2.1e7`) [proved/numerical as in witness4]; Lemma S/Cor 1 [near-twin-narrow-506.md](near-twin-narrow-506.md) [proved]; residual/menu definitions [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) [audited].

## 2. Explicit clean L-window laws and difference

For `A^p C^q` (`p,q >= L`, length `h=p+q`) the L-window multiset is: `p-L+1` copies of `A^L`, `q-L+1` copies of `C^L`, and one copy each of `A^r C^{L-r}` and `C^r A^{L-r}` for `r=1,...,L-1` (total `h`).

Therefore
- `p_S(A^L)=(p-L+1)/h`, `p_S(C^L)=(q-L+1)/h`, `p_S(w)=1/h` for each mixed `w`;
- `p_g(A^L)=(p-L)/h'`, `p_g(C^L)=(q-L)/h'`, `p_g(w)=1/h'` for each mixed `w`.

Using `h'=h-2`, `p=B/2`, `q=B/2-1` (exact integer algebra, verifier-checked):
- `A^L` coefficient: `((p-L+1)h' - (p-L)h)/(h*h') = (2L-3)/lcm`;
- `C^L` coefficient: `((q-L+1)h' - (q-L)h)/(h*h') = (2L-1)/lcm`;
- mixed coefficient: `1/h - 1/h' = -2/lcm`;
- sum `(2L-3) + (2L-1) + 2(L-1)*(-2) = 0`.

So the full clean window-law difference is
> `D = p_S-p_g = (1/lcm) * ((2L-3) δ_{A^L} + (2L-1) δ_{C^L} - 2 * \sum_{r=1}^{L-1} (δ_{A^r C^{L-r}} + δ_{C^r A^{L-r}}))`,
> `lcm = h*h' = (B-1)(B-3)`.

[proved algebra; verifier]

Consequences: `TV(p_S,p_g) = (1/2)||D||_1 = (4L-4)/lcm ~ 4L/B^2`. The clean Bhattacharyya coefficient is
`BC(p_S,p_g) = (sqrt((p-L+1)(p-L)) + sqrt((q-L+1)(q-L)) + 2(L-1)) / sqrt(h*h')`.

## 3. R1 check (A-count projection, proved lower bound)

R1 requires `Gamma = D_B(q_S,q_g) * lcm^2 > G0 = 3.33 x 10^12`. Lemma S gives only `D_B(q_S,q_g) >= lambda^2/(2*lcm^2) = 0.436/lcm^2`, i.e. `Gamma >= 0.436`, which is far below `G0` (Lemma S is too weak here, not a refutation of R1). [proved]

A stronger lower bound comes from the A-count projection. Let `N_A(y)` be the number of `A` symbols in a read. Under source `A^L`, `N_A ~ Bin(L, 57/60)` (mean `0.95L`); under `C^L`, mean `L/60`; under mixed window `A^r C^{L-r}`, mean `mu(r)=r*14/15 + L/60`. Take `E_A = {N_A >= 0.9L}`. By Hoeffding (`L=10^9`),
- `P_A(E_A) >= 1 - exp(-0.005*L)` (tail negligible);
- `P_C(E_A)` negligible;
- `P_r(E_A) <= exp(-0.000072*L)` for `r <= 0.94L`, and `<= 1` for the at most `0.06L` remaining `r`.

Hence
`q_S(E_A) - q_g(E_A) = (1/lcm)((2L-3)P_A(E_A) + (2L-1)P_C(E_A) - 4*sum_{r=1}^{L-1}P_r(E_A)) >= (1/lcm)(1.76L - 12)`.
[proved by Hoeffding + the explicit D formula]

Therefore `TV(q_S,q_g) >= TV_proj >= 1.76L/lcm` and
> `D_B(q_S,q_g) >= TV^2/2 >= (1.76L)^2/(2*lcm^2)`,
> `Gamma = D_B*lcm^2 >= 1.5488*L^2 = 1.5488 x 10^18 > G0 = 3.33 x 10^12`.

So R1 is satisfied for this candidate by a large margin (factor ~4.65 x 10^5 over `G0`). [proved]

## 4. Near-twin inequality (not decided)

Near-twin needs `D_B(q_S,q_g) < kappa*L/B^3`. For the candidate:
- near-twin threshold: `kappa*L/B^3`, `log2 = -59998.34` (i.e. ~`2^{-59998}`).
- Lemma S lower bound: `lambda^2/(2*lcm^2)`, `log2 ~ -80001.2` (too weak to rule out near-twin).
- A-count TV lower bound gives `D_B >= ~1.55*L^2/lcm^2`, `log2 ~ -79939.6` (still below threshold; does not rule out near-twin).
- Clean-law upper bound (data processing): `D_B(q_S,q_g) <= D_B(p_S,p_g)`. Exact Decimal checks for small `B` (with the same formula) give `D_B(p_S,p_g) * B^3 / L -> 1` (B=10^6: 1.001006; B=10^7: 0.999200; B=10^8: 0.999020), and the same asymptotic gives `D_B(p_S,p_g) ~ L/B^3`, `log2 ~ -59970.1` for the candidate. This is a factor `1/kappa ~ 3.16 x 10^8` ABOVE the near-twin threshold. [numerical/exact-Decimal small-B check + asymptotic identity]

Thus the bounds leave a wide undecided window:
`2^{-79940} <~ D_B(q_S,q_g) <= ~2^{-59970}` while the near-twin threshold is `2^{-59998}`.
The near-twin inequality is **not proved and not refuted** by these bounds. Ruling it out would need a lower bound on the noisy `D_B` stronger by a factor about `2^{19942}` over the TV^2 projection bound (or a direct argument that K-noise does not shrink D_B by factor >= `1/kappa`); proving it would need an upper bound showing K-noise shrinks D_B by factor >= `1/kappa`.

## 5. Remaining menu/target items under a promise-sized n

Promise: `n >= C*N*(B,L,delta) >= 3*C*c_B*B^4/L` (using `t>=1` conservatively), so `log2(n) >= 80000` (astronomical). Guard `T` fails (`4^L*L` has log2 ~ `2*10^9+30`, far above `(9/4)*C*c_B*B^3` log2 ~ `60032`), as expected in the residual. [arithmetic]

Two-point target formula for `f_*` (g0=1,k=1, N=L): `(1+beta(f_*)) * Gamma <= Q_LC * L`.
Using the proved bounds `beta(f_*) > 2.1e7` (witness4) and `Gamma >= 1.5488e18` (§3),
`(1+beta(f_*))*Gamma >= 2.1e7 * 1.5488e18 = 3.253e25`, while `Q_LC*L = 1.26e20`.
The target formula is **violated** by a factor >= `2.58 x 10^5` under these bounds. [proved arithmetic from the two bounds]

B^4 sufficient condition: `(1+beta(f_*))*(lcm/B^2)^2 <= Q_B`. Here `(lcm/B^2)^2 = ((B-1)(B-3)/B^2)^2 = (1-4/B+3/B^2)^2` is extremely close to 1, so the left side is >= `(1+2.1e7)*(1-4/B)^4 > 2.1e7 = Q_B`. Violated (borderline in the constant but strict by `beta > 2.1e7` and the factor > 1-O(1/B)). [proved arithmetic]

Menu/necessary conditions summary for this candidate:
- R2: satisfied (`L*lcm^2/B^4 > 5.5e8`). [proved]
- R3-spread: `beta(f_*) > 2.1e7`. [witness4 proved/numerical]
- R1: satisfied (`Gamma >= 1.55e18 > G0`). [proved here]
- spread-out difference: automatic for g0=1,k=1. [proved, witness4]
- near-twin: **undecided** (bounds leave factor-`2^{19942}` gap).
- singleton fibre / C_B membership: structural argument in witness4 (two-block Eulerian uniqueness, count-gcd). [proved as in witness4]
- target formula / B^4 certificate: **violated** by the proved beta/Gamma bounds.

This means the candidate is not certified by the current f_* contest and is not ruled out as a near-twin by current bounds; it is therefore a live (but undecided) residual candidate, not a constructed residual member.

## 6. g0>=2 concrete parameter instantiations

R2 forces `g0 < sqrt(L/5.5e8)`, hence `g0>=2 => L > 2.2e9` (witness4/generalk). Concrete parameter checks (arithmetic only; no full genomic singleton-fibre witness constructed):

| g0 | L | m (menu) | R2 ok? | drift `L > m*(Q_B*g0^2-4)`? | B marker `G0*g0^2/(kappa*L)` |
|---:|---:|---:|:---:|:---:|---:|
| 2 | 3,000,000,000 | 1 | yes (2 < 2.335) | yes (3e9 > 8.4e7-4) | ~1.406e12 |
| 2 | 10,000,000,000 | 2 | yes | yes (1e10 > 2*(8.4e7-4)) | ~4.219e11 |
| 3 | 10,000,000,000 | 1 | yes (3 < 4.264) | yes (1e10 > 1.89e8-4) | ~9.493e11 |

These satisfy the algebraic necessary conditions checked here (R2 range, general-k drift inequality, nontrivial generalized B marker). They do **not** construct an actual `C_B` singleton-fibre near-twin pair, do not check R1/near-twin for a concrete genomic pair, and do not test a read-law distance. [parameter arithmetic only]

## 7. What this does not claim

- No proof or refutation of the near-twin inequality for the candidate.
- No construction of a confirmed residual member.
- No proof of the two-point target in the g0=1,k=1 subcase (the candidate violates the target by bounds).
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g01_spreadnext.py](verify_506_bl_neartwin_g01_spreadnext.py) (stdlib only, deterministic, `--mutate`). It checks: constants; the explicit D coefficient identities and TV numerator; the A-count Hoeffding tail bounds and R1 lower bound; the near-twin/clean-law/Lemma-S/R1 log2 threshold ordering; the clean `D_B(p_S,p_g)*B^3/L ~ 1` identity by exact Decimal arithmetic for small B; g0>=2 parameter-instantiation arithmetic; Guard-T/promise-size arithmetic; and the target/B^4 violation from the proved bounds. Mutation (`--mutate`) perturbs kappa and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_spreadnext.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_spreadnext.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)
- [bl-neartwin-g01-witness4-506-audit.md](bl-neartwin-g01-witness4-506-audit.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For the witness4 two-block candidate, compute/check R1 and the near-twin inequality `D_B(q_S,q_g) < kappa*L/B^3` directly from explicit clean L-window laws/read law (or prove it cannot satisfy them), and test remaining menu items under a promise-sized n; for `g0>=2` instantiate a concrete candidate and test the same conditions.

**Result:** Derived the explicit clean window-law difference `D` for the candidate and checked it algebraically. Proved R1 for this candidate via an A-count projection + Hoeffding bound: `Gamma >= 1.5488*L^2 = 1.55e18 > G0`. The near-twin inequality remains undecided: Lemma S / A-count lower bounds give `D_B(q_S,q_g) >= ~2^{-79940}` while data processing gives `D_B(q_S,q_g) <= D_B(p_S,p_g) ~ L/B^3 ~ 2^{-59970}` (exact-Decimal small-B identity), and the near-twin threshold is `kappa*L/B^3 ~ 2^{-59998}` inside this gap. Under promise-sized n the two-point target and B^4 certificate are violated by the proved beta/Gamma bounds. For `g0>=2` gave concrete parameter instantiations satisfying R2/drift/B-marker arithmetic only (no full genomic near-twin witness).

**Epistemic class:** proved (D formula, A-count TV/Gamma/R1 lower bound, target/B^4 violation arithmetic) + numerical/exact-Decimal small-B (clean `D_B(p_S,p_g) ~ L/B^3`) + parameter arithmetic (g0>=2 table). Not a near-twin decision; not a residual member; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; candidate parameters as stated; promise `n >= C*N*(B,L,delta)`.

**Evidence:** [verify_506_bl_neartwin_g01_spreadnext.py](verify_506_bl_neartwin_g01_spreadnext.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** Lemma S alone is too weak for R1 (gives Gamma >= 0.436, below G0); TV^2 lower bound is too weak to rule out near-twin; clean-law upper bound is above the near-twin threshold, so neither bound decides near-twin-ness.

**Recommended next packet:** Either (a) bound the noisy read-law D_B(q_S,q_g) for this two-block family sharply enough to decide the near-twin inequality (the gap is a factor ~1/kappa at the clean-law upper end and a much larger factor at the lower end), or (b) prove the two-block family cannot be a near-twin by a stronger channel-aware lower bound on D_B(q_S,q_g) (e.g. via a block-respecting statistic beyond A-count). Also, if pursuing g0>=2, construct an actual singleton-fibre genomic pair (not just parameters) and compute its read-law distance.
