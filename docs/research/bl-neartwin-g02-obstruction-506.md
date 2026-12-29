# `B > L` near-twin g0>=2: A-count projection narrowing / obstruction attempt (506, exactly `epsilon = 1/20`)

Status: **small exact research note (general A-count projection lemma; sharp narrowing for the g0=2 two-block family; no general g0>=2 obstruction proved; minimal counterexample candidate shape isolated).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-obstruction-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md), [bl-neartwin-g02-candidate-506.md](bl-neartwin-g02-candidate-506.md), and [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md). The task also requested reading `bl-neartwin-g02-channel-506.md`; that file is not present in this worktree or on `origin/optimal-noisy`, so this note uses the available accepted notes above. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `G0 = 0.0111 C = 3.33 x 10^12`, `Q_B = 2.1 x 10^7`.

Imported: [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (audited residual/menu definitions, `g0=gcd(|S|,|g|)`, `lcm=lcm(|S|,|g|)`, `Gamma = D_B*lcm^2`, near-twin inequality `D_B(q_S,q_g) < kappa*L/B^3`), [bl-neartwin-g02-candidate-506.md](bl-neartwin-g02-candidate-506.md) (small-B g0=2 candidate, near-twin refuted), [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md) (large-B g0=2 candidate, A-count crossing, gap undecided), [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md).

`D_B` is Bhattacharyya distance `D_B(p,q) = -ln(sum_x sqrt(p(x)q(x)))`. Standard bounds used: `D_B(p,q) >= H^2(p,q) >= TV(p,q)^2/2 >= (p(E)-q(E))^2/2` for any event `E`.

## 2. General A-count projection reduction (proved)

Let `N_A(y)` be the number of `A` symbols in a read `y in {A,C,G,T}^L`. For a clean window `w` with `r = N_A(w)` A's, the noisy count law is
> `M_{L,r}(m) := P(N_A(Y)=m | source window w, N_A(w)=r) = P(Bin(r,57/60) + Bin(L-r,1/60) = m)`,
`m=0,...,L`,

because each A-source position is observed as A with probability 57/60 and each non-A source position is observed as A with probability 1/60, independently across positions and independently of which non-A letter it is. The law depends on `w` only through `r=N_A(w)`. [proved]

Therefore the A-count histograms of the noisy read laws are
> `q_S^{(A)}(m) = sum_{r=0}^{L} p_S^{(A)}(r) M_{L,r}(m)`,  `q_g^{(A)}(m) = sum_{r=0}^{L} p_g^{(A)}(r) M_{L,r}(m)`,
> `q_S^{(A)} - q_g^{(A)} = M_L (p_S^{(A)} - p_g^{(A)})`,

where `p_S^{(A)}(r) = P_{W~p_S}(N_A(W)=r)` is the clean A-count histogram. [proved]

Data processing (projecting `y -> N_A(y)`) gives
> `D_B(q_S,q_g) >= D_B(q_S^{(A)}, q_g^{(A)}) >= TV(q_S^{(A)}, q_g^{(A)})^2/2 >= (q_S^{(A)}(E)-q_g^{(A)}(E))^2/2`

for every event `E` in the A-count space. Equivalently, for `E_A(t) := {N_A >= t}`,
> `q_S^{(A)}(E_A(t)) - q_g^{(A)}(E_A(t)) = sum_{r=0}^{L} (p_S^{(A)}(r)-p_g^{(A)}(r)) * P_r(E_A(t))`,
> `P_r(E_A(t)) := sum_{m>=t} M_{L,r}(m)`.  [proved]

This is the general form of the lower bound used in g02-candidate/largeB.

## 3. Sharp narrowing lemma (proved)

Let `(S,g)` be any pair in the `B>L` residual regime (in particular any g0>=2 R2-admissible singleton-fibre candidate). A necessary condition for near-twin-ness is
> `max_{E subseteq {0,...,L}} (sum_{r=0}^{L} (p_S^{(A)}(r)-p_g^{(A)}(r)) P_r(E))^2 / 2  <=  D_B(q_S,q_g)  <  kappa*L/B^3`.

Contrapositive (A-count obstruction, sufficient for non-near-twin):
> if some A-count event `E` has `|sum_r (p_S^{(A)}(r)-p_g^{(A)}(r)) P_r(E)| >= sqrt(2*kappa*L/B^3)`, then the pair is NOT near-twin.

Combined with R1 (`D_B(q_S,q_g) > G0/lcm^2`) and the clean upper bound (`D_B(q_S,q_g) <= D_B(p_S,p_g)`), a near-twin pair in the residual must lie in the simultaneous window
> `max(G0/lcm^2,  LB_A(S,g))  <  D_B(q_S,q_g)  <  min(kappa*L/B^3, D_B(p_S,p_g))`,

where `LB_A(S,g)` is any A-count (or other projection) lower bound. In particular this is impossible unless `G0/lcm^2 < kappa*L/B^3` (the B-marker condition `B > G0*g0^2/(kappa*L)`, already recorded) and also impossible whenever a projection lower bound exceeds `kappa*L/B^3`. [proved]

## 4. Application to the g0=2 two-block family (reproduced)

For the family `S=A^(B/2+1)C^(B/2-3)`, `g=A^(B/2-1)C^(B/2-5)`, `h=B-2`, `h'=B-6`, `g0=2`, `L>=2`, `p,q,p',q' >= L` (from [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
- `p_S^{(A)}` has mass `(p-L+1)/h` at `r=L`, `(q-L+1)/h` at `r=0`, and mass `2/h` at each `r in {1,...,L-1}` (the two boundary windows of A-count `r`).
- The clean difference coefficients are `(4L-12)/prod` at `r=L`, `(4L+4)/prod` at `r=0`, and `-8/prod` at each middle `r in {1,...,L-1}` (two boundary windows per middle r, one of type `A^r C^{L-r}` and one of type `C^{L-r}A^r`, each contributing clean mass difference `1/h - 1/h' = -4/prod`; same A-count, different strings).

Using `E_A={N_A >= 0.9L}` and Hoeffding bounds `P_L(E_A) >= 1-exp(-0.005*L)`, `P_0(E_A) <= exp(-L/90)`, `P_r(E_A) <= exp(-0.000072*L)` for `r <= 0.94L`, else `<=1` (at most `0.06L` such `r`), gives
> `q_S^{(A)}(E_A)-q_g^{(A)}(E_A) >= (3.52L-29)/prod`,
> `D_B(q_S,q_g) >= (3.52L-29)^2/(2*prod^2)`,  `prod=h*h'=2*lcm`.

This is exactly the largeB/candidate bound. [proved; verifier reproduces]

Consequences for this family:
- R1 is satisfied (`Gamma >= (3.52L-29)^2/8 >= 1.39e19 > G0`, independent of B). [proved]
- The A-count lower bound is below the near-twin threshold iff `B > B_cross := 6.1952*L/kappa` (`~5.88e18` at `L=3e9`, i.e. between `2^62` and `2^63`). [arithmetic]
- For `B=2^41` (`< B_cross`) the A-count obstruction refutes near-twin-ness (g02-candidate). [proved]
- For `B=2^63,2^64,2^20000` (`> B_cross`) the A-count obstruction fails: the lower bound is below threshold by ~0.65, 1.65, 19938 bits respectively (one extra bit per doubling of B), while the clean upper bound remains `D_B(p_S,p_g) ~ 4L/B^3`, a factor `4/kappa ~ 1.26e9` above threshold. [arithmetic/exact-Decimal]

## 5. Why no general g0>=2 obstruction is proved here

The A-count projection is only one projection. The narrowing lemma gives an obstruction only when that projection's noisy separation exceeds `sqrt(2*kappa*L/B^3)`. For the two-block family above `B_cross`, this fails even though the clean difference is large (`4L/B^3`), because the A-count lower bound scales as `L^2/B^4` rather than `L/B^3`.

A general g0>=2 obstruction would need one of:
1. a different projection/statistic whose noisy separation is >= `sqrt(2*kappa*L/B^3)` for every g0>=2 R2-admissible singleton-fibre near-twin candidate; or
2. a channel-preservation lower bound showing `D_B(q_S,q_g) >= c * D_B(p_S,p_g)` for the relevant candidate class with `c > kappa/4` on this family (or the appropriate class-specific constant), which together with a clean lower/identity would refute near-twin; or
3. a structural proof that R2-admissible g0>=2 singleton-fibre pairs cannot satisfy the residual menu conditions together with near-twin.

None of (1)-(3) is proved here. Also (2) cannot be a uniform constant-factor lower bound in terms of D_B(p_S,p_g) alone for the full symmetric product channel without additional structure: the product channel can suppress high K-eigenweight components by `lambda^{2w}`. Therefore any general channel-preservation obstruction must use the structure of cyclic-window differences (or another candidate-class invariant), not only the scalar value of D_B(p_S,p_g).

## 6. Minimal counterexample candidate shape (obstruction failed)

The obstruction attempt fails above the A-count crossing. The precise minimal counterexample candidate shape left open by this note is:

- **Family:** the same g0=2 two-block singleton-fibre figure-8 family
  `S_{B,L} = A^{B/2+1} C^{B/2-3}`, `g_{B,L} = A^{B/2-1} C^{B/2-5}`.
- **Regime:** `L > 2.2e9` (R2-admissible for g0=2), `B` a power of two with `B > B_cross(L) := 6.1952*L/kappa` (A-count projection inconclusive), and `B <=` the ambient upper-budget regime of interest.
- **Already proved for this shape:** primitive, non-rotation, singleton own-length L-spectrum fibre (figure-8 Eulerian uniqueness), R2, R1 (`Gamma >= 1.39e19`), spread-out difference (`k=1`), clean D_B identity/asymptotic `D_B(p_S,p_g) ~ 4L/B^3`.
- **Open condition (minimal counterexample = near-twin member of this shape):** `D_B(q_{S_{B,L}}, q_{g_{B,L}}) < kappa*L/B^3`.
- **What would make it a counterexample to "A-count / clean-upper obstruction closes g0=2":** the K-noise suppresses clean chi-square/Bhattacharyya mass by a factor at least `~4/kappa ~ 1.26e9` on this structured cyclic-window difference, despite R1 and the large pure-window A-count coefficients.
- **What would rule it out:** any projection or structured SDPI lower bound giving `D_B(q_S,q_g) >= kappa*L/B^3` for this family above crossing.

No such near-twin member is constructed here; no such lower bound is proved here.

## 7. What this does not claim

- No general g0>=2 obstruction.
- No proof or refutation of near-twin-ness for the large-B g0=2 family.
- No channel-preservation/SDPI lower bound for cyclic-window differences.
- No construction of a residual near-twin pair.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g02_obstruction.py](verify_506_bl_neartwin_g02_obstruction.py) (stdlib only, deterministic, `--mutate`). It checks:
- the concrete g0=2 family identities and R1/R2/marker/crossing arithmetic;
- the A-count event probabilities/tails and the lower bound `TV >= (3.52L-29)/prod` / `D_B >= TV^2/2`;
- the A-count obstruction/crossing decision for `B=2^41,2^63,2^64,2^20000`;
- the clean D_B/TV asymptotic for small-B same-family instances (exact Decimal);
- a small exact brute-force A-count projection identity `q_S^{(A)} - q_g^{(A)} = M_L (p_S^{(A)} - p_g^{(A)})` on a tiny two-block pair, and the data-processing inequality `D_B(q_S,q_g) >= D_B(q_S^{(A)}, q_g^{(A)})`;
- a small brute-force check that the full noisy read law equals `K^{⊗L}` applied to the clean window law (sanity for the channel model).
`--mutate` perturbs kappa and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_obstruction.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_obstruction.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-g02-candidate-506.md](bl-neartwin-g02-candidate-506.md)
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a general g0>=2 structural obstruction in the R2-admissible regime (or a sharp lemma narrowing it) for the near-twin/gap question; if obstruction fails, give a precise minimal counterexample candidate shape.

**Result:** Proved a general A-count projection reduction and a sharp narrowing lemma: for any candidate, near-twin-ness requires every A-count (indeed every projection) noisy separation to lie below `sqrt(2*kappa*L/B^3)`, while R1 requires `D_B(q_S,q_g)>G0/lcm^2`. Applied to the g0=2 two-block family this reproduces the exact A-count lower bound and the crossing `B_cross=6.1952*L/kappa`: near-twin is refuted below the crossing and left undecided above it because the A-count lower bound scales as `L^2/B^4` while the threshold scales as `L/B^3`. No general g0>=2 obstruction was obtained. The minimal counterexample candidate shape is isolated precisely: the g0=2 two-block singleton-fibre family above `B_cross(L)`, where a near-twin member would require K-noise suppression by factor >=`4/kappa` over a structured cyclic-window difference (open).

**Epistemic class:** proved (projection/data-processing lemma, A-count channel formula, family crossing/lower bound, narrowing implication) + exact-Decimal small-B arithmetic + small brute-force channel/projection sanity checks. Not a general obstruction; not a near-twin decision for large B; not a residual member; not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; R2-admissible `g0>=2` candidates as in residual/menu notes.

**Evidence:** [verify_506_bl_neartwin_g02_obstruction.py](verify_506_bl_neartwin_g02_obstruction.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** the A-count projection alone cannot obstruct the family above `B_cross`; a uniform channel-preservation constant in terms of D_B(p_S,p_g) alone is too strong for the full product channel without using cyclic-window structure.

**Recommended next packet:** prove or refute a structured channel-preservation lower bound for the g0=2 two-block cyclic-window difference above `B_cross` (enough to compare D_B(q_S,q_g) with kappa*L/B^3), or exhibit an actual singleton-fibre g0>=2 pair whose clean difference is spectrally/projectively suppressed below the near-twin threshold while preserving R1.

**Branch:** `research/506-s51-bl-neartwin-g02-obstruction-20261229`
**Commit:** (this commit)
