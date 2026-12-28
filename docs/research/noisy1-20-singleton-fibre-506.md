# #506 milestone 2: finite verifier for epsilon=1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre

Status: **small exact research note (finite verifier); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `research/506-s51-singletonfibrepair-20261228`, based on `origin/optimal-noisy`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

This repairs the 2026-12-28 audit `docs/research/noisy1-20-singleton-fibre-506-audit.md` (local audit commit `7a2e6fd4`, target `abde627e`) which found the original per-read/expectation formula wrong under the stated uniform-start model (wrong per-base mismatch probability, wrong sign/magnitude, rotation mixture ignored, vacuous verifier).

## 1. Setting (imported)

- `epsilon = 1/20` symmetric substitution noise channel.
- Primitive circular DNA genomes of unknown length `h >= L >= 2`, singleton own-length `L`-spectrum fibre, branching permitted.
- `n` iid uniform-start oriented reads of common length `L`.
- The estimator receives neither genome length `h` nor read count `B`.
- Two channels only: `epsilon = 0` and `epsilon = 1/20`.

## 2. Channel and uniform-start mixture (R-SF-1, R-SF-2)

For a fixed start/orientation `j in {0,...,L-1}` and genome `X` of length `L`, let `X_j := rot^j(X)`. The symmetric substitution channel gives

```
P_{1/20}(r | X, j) = \prod_{i=0}^{L-1} q(r_i, X_{j,i}),
q(a,a) = 19/20,   q(a,b) = (1/20)/3 = 1/60  (b != a).
```

The uniform-start mixture (the stated #506 model) is

```
P(r | X) = (1/L) * \sum_{j=0}^{L-1} P_{1/20}(r | X, j).
```

R-SF-1: the per-base mismatch probability is `1/60`, not `1/20`. R-SF-2: the uniform-start mixture is explicit; no single fixed alignment is assumed for a read drawn from the mixture.

## 3. Fixed-alignment exact identity (R-SF-3)

Fix `j` and let `S_j=rot^j(S)`, `T_j=rot^j(T)`, `d_j = d_H(S_j,T_j)`. For a read `r`, define

```
a_j(r) = |{ i : r_i == S_{j,i} and r_i != T_{j,i} }|,
b_j(r) = |{ i : r_i == T_{j,i} and r_i != S_{j,i} }|.
```

Since `S_{j,i} == T_{j,i}` forces the S and T factors equal, only differing positions contribute, and on a differing position `r_i` cannot equal both `S_{j,i}` and `T_{j,i}`. The five per-position cases give the exact ratio

```
P_{1/20}(r | S, j) / P_{1/20}(r | T, j) = ((19/20)/(1/60))^(a_j(r)) * ((1/60)/(19/20))^(b_j(r))
                                        = 57^(a_j(r) - b_j(r)),
```

equivalently

```
log(P_{1/20}(r | S, j) / P_{1/20}(r | T, j)) = (a_j(r) - b_j(r)) * log(57).
```

Taking expectation under `r ~ P_{1/20}(. | S, j)`, positions are independent and only the `d_j` differing positions contribute: on each, `E[1_{r_i==S_{j,i}} - 1_{r_i==T_{j,i}}] = 19/20 - 1/60 = 56/60 = 14/15`. Therefore

```
E_{r~P_{1/20}(.|S,j)}[ log(P_{1/20}(r|S,j) / P_{1/20}(r|T,j)) ]
  = d_j * (19/20 - 1/60) * log(57)
  = d_j * (56/60) * log(57)
  = d_j * D_{1/20},   D_{1/20} = 3.77351451664558... > 0.
```

This fixed-alignment identity is exact and has the correct positive sign/magnitude.

## 4. Uniform-start mixture consequence (R-SF-4)

For the actual uniform-start model, the relevant read law is the mixture `P(r|X) = (1/L) sum_j P_{1/20}(r|X,j)`. The per-read log-likelihood ratio

```
Lambda(r; S,T) = log(P(r|S) / P(r|T))
```

is computed from the actual mixture likelihoods (not from a single fixed alignment and not from a Hamming-distance-only closed form). The finite exhaustive check computes

```
D_KL(P_S || P_T) = E_{r~P(.|S)}[log(P(r|S)/P(r|T))] = \sum_{r in {A,C,G,T}^L} P(r|S) log(P(r|S)/P(r|T))
```

by direct summation over all `4^L` reads, using the actual mixture `P(r|X)`. This is the appropriate likelihood-ratio quantity for the uniform-start model: it is non-negative by Gibbs' inequality and is strictly positive when `P(.|S) != P(.|T)`.

Finite result (verifier, L=2..5): for every tested canonical non-rotation-equivalent primitive pair `(S,T)`, `sum_r P(r|S)=sum_r P(r|T)=1` exactly (Fraction arithmetic for L<=4; float with 1e-12 tolerance for L=5), the fixed-alignment ratio/expectation identity holds for every start `j` and every read, and `D_KL(P_S||P_T) > 1e-9`. The audit counterexample is reproduced with correct sign/magnitude (`L=2, S=AC, T=AG, r=AC`: `P(r|S)=65/144`, `P(r|T)=29/3600`, `log(P(r|S)/P(r|T))=4.0259672648...`; fixed-alignment expected KL for `d_H=1` is `D_{1/20}=3.7735145166...`; the old wrong formula gives `-3.047...`).

## 5. Finite verifier (R-SF-5)

`python3 -I docs/research/verify_1-20-singleton-fibre.py` prints `OK: 3962 checks passed`.

The verifier computes actual likelihoods (not vacuous counters):
- exact model constants: `19/20 + 3*(1/60)=1`, `D_{1/20}=(56/60)log(57)`;
- audit counterexample reproduced from actual mixture likelihoods;
- rotation invariance of the mixture `P(r|rot^k(X))==P(r|X)`;
- for `L=2,3,4` (exact Fraction arithmetic): for every canonical primitive representative `S`, `sum_r P(r|S)==1`; for every canonical non-rotation-equivalent primitive pair and every start `j`, the fixed-alignment per-read ratio identity `P(r|S,j)/P(r|T,j)==57^(a_j(r)-b_j(r))` and the fixed-alignment expectation identity `E_{r~P(.|S,j)}[log ratio] == d_j * D_{1/20}` hold by direct summation over all `4^L` reads; the uniform-start mixture KL is computed by direct summation and is strictly positive;
- for `L=5` (compiled C helper, same identities, exhaustive): 204 representatives, 20706 pairs, 106014720 fixed-alignment read checks, 20706 mixture KL checks, all passing.

Run: `python3 -I docs/research/verify_1-20-singleton-fibre.py`.

## 6. Epistemic class

Finite exhaustive verifier / small exact algebraic identity. Not Lean-checked. No `sorry`/`admit`/`axiom`. No milestone 2 closure claim. No general lower bound claim. The uniform-start mixture KL positivity is checked exhaustively for `L<=5` only; it is not promoted to a general theorem here.

## 7. Assumptions

- `epsilon = 1/20` exactly; symmetric substitution (each position independently wrong with prob 1/20, uniform over the other 3 bases).
- `L >= 2`, primitive circular genomes, singleton own-length spectrum fibre.
- Reads are iid, uniform-start, oriented, common length `L`.
- Estimator receives neither `h` (genome length) nor `B` (read count).

## 8. Evidence

- [verify_1-20-singleton-fibre.py](verify_1-20-singleton-fibre.py) (`OK: 3962 checks passed`).
- `scripts/check-research-docs.py` passes.
- Local audit: `docs/research/noisy1-20-singleton-fibre-506-audit.md` (commit `7a2e6fd4`, FAIL against `abde627e`).

## 9. Repairs (from audit)

- **R-SF-1:** Corrected per-base probabilities to `P(match)=19/20`, `P(specific wrong base)=(1/20)/3=1/60`.
- **R-SF-2:** Made the uniform-start mixture `P(r|X)=(1/L)sum_j P(r|X,j)` explicit; removed the undefined single-rotation `b_i` formula.
- **R-SF-3:** Replaced the wrong sign/magnitude expectation with the exact fixed-alignment identity `log ratio = (a_j-b_j)log(57)`, `E[log ratio | S,j] = d_j * (56/60) * log(57) = d_j * D_{1/20} > 0`.
- **R-SF-4:** Added the uniform-start mixture KL `D_KL(P_S||P_T)` computed by direct summation over actual mixture likelihoods; no Hamming-only closed form claimed for the mixture ratio.
- **R-SF-5:** Replaced vacuous verifier with checks that compute actual likelihoods and assert the identities (exact Fraction for L<=4, compiled C exhaustive check for L=5); audit counterexample included.

## 10. Failed approaches / non-claims

- The original note's formula `E[ell(r)] = d_H(S,T)*log(19/20) + (L-d_H(S,T))*log(1/20)` is wrong (negative, wrong magnitude, wrong model). Not repaired by sign-flip; the model was wrong.
- No claim that the mixture log-ratio has a simple Hamming-distance closed form.
- No claim that L<=5 exhaustive positivity implies a general theorem for all L or all singleton fibres.
- No milestone 2 closure claim.

## 11. Recommended next packet

Use the correct fixed-alignment per-position KL `D_{1/20}` and the uniform-start mixture likelihoods to derive/verify a finite-sample decision bound for the epsilon=1/20 singleton own-length L-spectrum fibre case (under the #506 scope), with explicit dependence on `n,B,L,delta` and no estimator access to `h` or `B`.

## 12. Branch / commit

`research/506-s51-singletonfibrepair-20261228` at commit (see git log).

## Ledger

**Question:** Repair the singleton-fibre finite note/verifier for #506 milestone 2 (epsilon=1/20 only) so the per-read likelihood ratio and its expectation are mathematically correct under the stated uniform-start model.

**Result:** Replaced the wrong formula with the exact fixed-alignment identity `P(r|S,j)/P(r|T,j)=57^(a_j(r)-b_j(r))`, `E_{r~P(.|S,j)}[log ratio]=d_H(S_j,T_j)*D_{1/20}`, `D_{1/20}=(56/60)log(57)>0`, and made the uniform-start mixture `P(r|X)=(1/L)sum_j P(r|X,j)` explicit. The verifier computes actual fixed-alignment and mixture likelihoods, reproduces the audit counterexample, and exhaustively checks L=2..5 (L<=4 exact Fraction, L=5 compiled C helper): `OK: 3962 checks passed`.

**Epistemic class:** finite exhaustive verifier / small exact algebraic identity; not Lean-checked; no milestone 2 closure claim.

**Assumptions:** epsilon=1/20 symmetric substitution only; primitive circular singleton own-length L-spectrum fibre truths of unknown length `h>=L>=2`; n iid uniform-start oriented reads of common length L; estimator receives neither h nor B; B>=L, 0<delta<=1/8 as scope context.

**Evidence:** `python3 -I docs/research/verify_1-20-singleton-fibre.py` => `OK: 3962 checks passed`; `python3 scripts/check-research-docs.py` passes; audit `noisy1-20-singleton-fibre-506-audit.md` (7a2e6fd4) issues R-SF-1..R-SF-5 addressed.

**Failed approaches:** Original formula used wrong per-base mismatch probability (1/20 instead of 1/60), ignored uniform-start mixture, and gave wrong negative expectation; original verifier was vacuous.

**Recommended next packet:** Derive/verify a finite-sample decision bound for epsilon=1/20 singleton own-length L-spectrum fibres using the corrected mixture likelihood ratio / fixed-alignment D_{1/20}, with explicit n,B,L,delta dependence and no access to h or B.

**Branch / commit:** `research/506-s51-singletonfibrepair-20261228` (based on `origin/optimal-noisy`).
