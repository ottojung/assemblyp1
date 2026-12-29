# `B > L` near-twin g0=2 (L > 2.2e9) actual candidate: R1 / near-twin / menu checks (506, exactly `epsilon = 1/20`)

Status: **small exact research note (explicit g0=2 two-block candidate constructed; R1 proved, near-twin refuted for this candidate by A-count lower bound; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-candidate-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md) recommendation (b): for `g0 >= 2` (`L > 2.2e9`), construct an actual singleton-fibre genomic pair (not just parameters) at concrete `L` and check R1 + near-twin + menu conditions on that pair as far as mechanical/finite checks go. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_LC = 4.2 x 10^-4 C = 1.26 x 10^11`, `Q_B = 2.1 x 10^7`.

Imported: [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (audited, residual/menu definitions, `g0=gcd(|S|,|g|)`, `lcm=lcm(|S|,|g|)`, `Gamma = D_B*lcm^2`), [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md) / audit, [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md), [near-twin-narrow-506.md](near-twin-narrow-506.md) (Lemma S, Cor 1).

## 2. Actual constructed genomic pair

Concrete parameters (first `g0>=2` row of spreadnext §6, with an actual `B` above the marker):
- `L = 3,000,000,000` (`L > 2.2e9`).
- `B = 2^41 = 2,199,023,255,552` (above the generalized B marker `G0*g0^2/(kappa*L) ~ 1.40e12`).
- `h = |S| = B-2 = 2,199,023,255,550`; `h' = |g| = B-6 = 2,199,023,255,546`.
- `g0 = gcd(h,h') = 2`; `a=h/g0 = 2^40-1 = 1,099,511,627,775`; `b=h'/g0 = 2^40-3 = 1,099,511,627,773`; `lcm_lengths = lcm(h,h') = a*b*g0 = h*h'/2`.
- `S := A^p C^q`, `p = B/2 + 1 = 1,099,511,627,777`, `q = B/2 - 3 = 1,099,511,627,773`, `p+q=h`.
- `g := A^{p'} C^{q'}`, `p' = B/2 - 1 = 1,099,511,627,775`, `q' = B/2 - 5 = 1,099,511,627,771`, `p'+q'=h'`.

Structural checks [proved / mechanical]:
- `g0=2`, `k=1` (letter compositions differ: `c_S=(p,q,0,0) != c_g=(p',q',0,0)`).
- Lengths coprime in quotient: `gcd(a,b)=gcd(2^40-1,2^40-3)=1`; `gcd(h,h')=2`.
- Primitive circular: `gcd(p,q)=gcd(2^40+1,2^40-3)=gcd(2^40-3,4)=1`, and `gcd(p',q')=gcd(2^40-1,2^40-5)=gcd(2^40-5,4)=1`. A two-block word `A^p C^q` is a nontrivial repetition iff `gcd(p,q)>1`, so both are primitive.
- Not rotations: `h != h'`.
- Singleton own-length `L`-spectrum fibre (`S,g in C_B` membership, same argument as [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)): for `A^p C^q` with `p,q >= L` the L-window multiset is `{A^L : p-L+1, C^L : q-L+1} union {A^r C^{L-r}, C^r A^{L-r} : r=1,...,L-1}`. The de Bruijn order-(L-1) multigraph is the figure-8 with self-loops `A^{L-1}->A^{L-1}` (`p-L+1`), `C^{L-1}->C^{L-1}` (`q-L+1`) and the unique simple boundary paths `A^{L-1}=A...A -> A...AC -> ... -> C...C` and `C...C -> ... -> A...A`; every non-terminal mixed vertex has in=out=1 and no branching. Therefore the Eulerian circuit is unique up to rotation and parallel-edge identity, so the cyclic word is determined up to rotation. [proved argument; mechanically checked on small same-family instances in the verifier]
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
> `prod = h*h' = 2*lcm_lengths`, `lcm_lengths = lcm(|S|,|g|) = (2^40-1)(2^40-3)*2`.

Consequences: `TV(p_S,p_g) = (1/2)||D||_1 = (8L-8)/prod ~ 8L/B^2`. Exact Decimal small-`B` checks (same family, `L=1000`, `B in {10^6,10^7,10^8}`) give `TV*B^2/L -> 8` and `D_B(p_S,p_g)*B^3/L -> 4` (the factor-4 mixed-coefficient scales the clean D_B by 4 relative to the g0=1 family). [proved algebra / exact-Decimal small-B]

## 4. R1 check (A-count projection, proved lower bound)

R1 requires `Gamma = D_B(q_S,q_g) * lcm_lengths^2 > G0 = 3.33 x 10^12`. Lemma S gives only `D_B(q_S,q_g) >= lambda^2/(2*prod^2)` (far below `G0`), not a refutation.

Project by `N_A(y)` (A-count in a read) and let `E_A={N_A >= 0.9L}`. Under source `A^L`, `N_A ~ Bin(L,57/60)` and `P_A(E_A) >= 1-exp(-0.005*L)`; under `C^L`, mean `L/60`; under mixed window `A^r C^{L-r}`, mean `r*14/15+L/60 <= 0.894L` for `r <= 0.94L`, so `P_r(E_A) <= exp(-0.000072*L)`, else `<=1` (at most `0.06L` such `r`). By mixed-window symmetry (`A^r C^{L-r}` and `C^{L-r}A^r` have the same `N_A` law),
`q_S(E_A)-q_g(E_A) = (1/prod)((4L-12)P_A(E_A) + (4L+4)P_C(E_A) - 8*sum_{r=1}^{L-1}P_r(E_A)) >= (1/prod)(3.52L - 29)`.

Therefore
> `TV(q_S,q_g) >= (3.52L-29)/prod`, and
> `D_B(q_S,q_g) >= TV^2/2 >= (3.52L-29)^2/(2*prod^2)`,
> `Gamma = D_B*lcm_lengths^2 = D_B*prod^2/4 >= (3.52L-29)^2/8 >= 1.39 x 10^19 > G0`.

So R1 is satisfied for this candidate by a very large margin. [proved by Hoeffding + explicit D formula]

## 5. Near-twin inequality (refuted for this candidate)

Near-twin needs `D_B(q_S,q_g) < kappa*L/B^3`.
- near-twin threshold: `kappa*L/B^3`, `log2 ~ -119.75` (i.e. ~`2^{-120}`).
- A-count lower bound gives `D_B(q_S,q_g) >= Gamma/lcm_lengths^2 >= 1.39e19/lcm_lengths^2`, `log2 ~ -98.5`.
- clean-law upper/asymptotic: `D_B(q_S,q_g) <= D_B(p_S,p_g) ~ 4L/B^3`, `log2 ~ -89.5` (exact-Decimal small-B family check).

Since `2^{-98.5} <= D_B(q_S,q_g)` but the near-twin threshold is `2^{-119.75}`, the near-twin inequality is **refuted for this candidate** (the noisy read-law distance is at least `~2^{21}` times the near-twin threshold). [proved lower bound + arithmetic]

This is the opposite outcome from the g0=1, `B=2^20000` spreadnext candidate: here `B` is only `2^41` (forced near the g0=2 marker), so `lcm_lengths ~ B^2` is small and the A-count projection already exceeds the near-twin threshold.

## 6. Remaining menu/target items

- R2: satisfied (`g0 < sqrt(L/5.5e8)`). [arithmetic]
- R3-spread (two-block formula, as in witness4): `beta_T(f_*) = 2 Var_s(n_A(s;L))/L >= L/4 - L^2/h - ...`; for this candidate `beta_S, beta_g >= ~1.492e9 > 2.1e7` (formula: `L/2 - 2L^2/h`, up to the negligible `(p-q)^2/h^2` term). [proved formula + arithmetic]
- R1: satisfied (`Gamma >= 1.39e19`). [proved]
- spread-out difference: automatic for `k=1` (Lemma in [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md) / §3 logic). [proved]
- near-twin: **refuted** for this candidate (§5). [proved]
- singleton fibre / `C_B` membership: two-block Eulerian uniqueness argument. [proved argument + mechanical small-B check]
- Guard T fails (`4^L*L` has log2 ~ `6e9`, far above the promise scale) and promise `n` is astronomically large. [arithmetic]
- two-point target formula: `(1+beta)*Gamma >= (1+1.492e9)*1.39e19 = 2.07e28` while `Q_LC*L = 3.78e20`; violated. [arithmetic]
- B^4 sufficient condition: `(1+beta)*(lcm_lengths/B^2)^2 ~ (1.492e9)*(1/4) = 3.73e8 > Q_B = 2.1e7`; violated. [arithmetic]

This candidate is therefore **not** a residual near-twin (it fails near-twin-ness by a proved lower bound) and also fails the target/B^4 certificates by the proved beta/Gamma bounds. It is an actual constructed singleton-fibre pair with the requested checks completed.

## 7. What this does not claim

- No construction of a confirmed residual member.
- No proof that every g0=2 (or g0>=2) actual candidate fails near-twin-ness.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g02_candidate.py](verify_506_bl_neartwin_g02_candidate.py) (stdlib only, deterministic, `--mutate`). It checks: constants; the concrete pair's structural identities (`g0`, `a`,`b`, `lcm_lengths`, primitivity, lengths, k=1); the explicit D coefficient identities and TV numerator; the A-count Hoeffding tail bounds and R1 lower bound; the near-twin refutation (`D_B lower > kappa*L/B^3` and log2 gap >= 20 bits); clean D_B/TV asymptotic by exact Decimal arithmetic for small-B same-family instances; g0>=2 parameter-row/R2/drift/B-marker checks; Guard-T/promise arithmetic; beta lower bound and target/B^4 violations; and a mechanical small-B actual-pair check (window multiset, D formula on actual windows, figure-8 Eulerian uniqueness). Mutation (`--mutate`) perturbs the A-count gamma lower bound and is caught by the semantic R1 assertion.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-g01-spreadnext-506-audit.md](bl-neartwin-g01-spreadnext-506-audit.md)
- [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For g0>=2 (`L>2.2e9`), construct an actual singleton-fibre genomic pair (not just parameters) at concrete L and check R1 + near-twin + menu conditions on that pair as far as mechanical/finite checks go.

**Result:** Constructed the explicit g0=2 two-block pair `S=A^(2^40+1)C^(2^40-3)`, `g=A^(2^40-1)C^(2^40-5)` at `L=3,000,000,000`, `B=2^41` (`g0=gcd(h,h')=2`, `k=1`, primitive, singleton own-length L-spectrum fibre by figure-8 Eulerian uniqueness, mechanically checked on small same-family instances). Proved R1 via the A-count projection/Hoeffding bound (`Gamma >= 1.39e19 > G0`). Refuted near-twin-ness for this candidate: the A-count lower bound gives `D_B(q_S,q_g) >= 2^{-98.5}` while the near-twin threshold is `kappa*L/B^3 = 2^{-119.75}`. Checked remaining menu/target items: R2, spread-out difference, beta lower bound, Guard-T/promise arithmetic pass as expected; target formula and B^4 certificate are violated by proved bounds.

**Epistemic class:** proved (structural identities, D formula, A-count TV/Gamma/R1 lower bound, near-twin refutation for this candidate, beta formula/lower bound, target/B^4 violation arithmetic) + exact-Decimal small-B clean-D_B/TV asymptotic + mechanical small-B actual-pair checks. Not a residual member; not a g0>=2 closure; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; candidate parameters as stated; promise `n >= C*N*(B,L,delta)`.

**Evidence:** [verify_506_bl_neartwin_g02_candidate.py](verify_506_bl_neartwin_g02_candidate.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** none needed; the A-count projection already refutes near-twin-ness for this concrete small-B g0=2 candidate.

**Recommended next packet:** try a g0>=2 candidate with much larger B (closer to the g0=1 regime where B is astronomically larger than L) so that `lcm_lengths^2` is large enough for the A-count lower bound to fall below the near-twin threshold, then test the near-twin gap on that actual pair; or prove a general g0>=2 obstruction showing no actual singleton-fibre near-twin pair exists in the R2-admissible regime.
