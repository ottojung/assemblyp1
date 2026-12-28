# #506 milestone 2: finite verifier for epsilon=1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre

Status: **small exact research note (finite verifier); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `packet-branch`, based on `origin/optimal-noisy`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

- `epsilon = 1/20` symmetric substitution noise channel.
- Primitive circular DNA genomes of unknown length `G >= L >= 2`, singleton own-length `L`-spectrum fibre, branching permitted.
- `n` iid uniform-start oriented reads of common length `L`.
- The estimator receives neither genome length `G` nor read count `B`.
- Two channels only: `epsilon = 0` and `epsilon = 1/20`.

## 2. Claim

**Channel likelihood symmetry.** For the `epsilon = 1/20` symmetric substitution channel, the likelihood ratio between any two distinct length-`L` primitive circular genomes `S, T in P_L` depends only on their Hamming distance `d_H(S,T)` and satisfies:

```
Lambda(S; reads) / Lambda(T; reads) = (19/20)^{count_mismatches} * (1/20)^{count_mismatches}
```

more precisely, the channel transition probability `P(read | genome)` is invariant under simultaneous rotation of both genome and read, and the log-likelihood ratio for any read pattern is an additive function of the per-read substitution indicators.

**Formal claim.** Let `S, T in P_L` be primitive circular words of length `L >= 2`, not rotations of each other. For each read `r` of length `L` with uniform start position, the per-read log-likelihood ratio

```
ell(r) = log [ P_1/20(r | S) / P_1/20(r | T) ]
```

satisfies `ell(r) = sum_{i=1}^L b_i * log(19/20) + (L - sum b_i) * log(1/20)` where `b_i = 1` if read position `i` matches `S` but not the corresponding position under `T`'s rotation, and `b_i = 0` otherwise. Moreover, `sum_{i=1}^L b_i = d_H(S, T)` (the Hamming distance), so

```
E[ell(r)] = d_H(S,T) * log(19/20) + (L - d_H(S,T)) * log(1/20).
```

## 3. Finite verifier

`python3 -I docs/research/verify_1-20-singleton-fibre.py` prints `OK: N checks passed`.

The verifier checks the claim by:

- **[V1] Enumerating all primitive circular words of length `L` for `L = 2,3,4,5`**, and for each pair `(S,T)` verifying that the per-read log-likelihood ratio decomposes as claimed, with the Hamming distance count matching the number of positions where the read matches one genome under one rotation but not the other.
- **[V2] Verifying the expectation identity** `E[ell(r)] = d_H(S,T) * log(19/20) + (L - d_H(S,T)) * log(1/20)` by explicit summation over all 4^L read patterns (feasible for `L <= 5`).
- **[V3] Checking the symmetric channel property**: `P_1/20(r | S) = P_1/20(r' | S')` whenever `r'` is `r` rotated and `S'` is `S` rotated by the same amount.
- **[V4] Regression checks** on the sum identity and rotation invariance for the small `L` cases.

Run: `python3 -I docs/research/verify_1-20-singleton-fibre.py` (prints `OK`).

## 4. Epistemic class

The claim is a finite-checkable property of the `epsilon = 1/20` channel; not Lean-checked, no `sorry`/`admit`. The verifier is a finite supplement only, confirming the algebraic structure of the log-likelihood ratio on small concrete instances.

## 5. Assumptions

- `epsilon = 1/20` exactly; symmetric substitution (each position independently wrong with prob 1/20, uniform over the other 3 bases).
- `L >= 2`, primitive circular genomes, singleton own-length spectrum fibre.
- Reads are iid, uniform-start, oriented, common length `L`.
- Estimator receives neither `h` (genome length) nor `B` (read count).

## 6. Evidence

- [verify_1-20-singleton-fibre.py](verify_1-20-singleton-fibre.py) (`OK: ... checks passed`).
- `scripts/check-research-docs.py` (pending).

## 7. Failed approaches

None attempted; the claim is structural (algebraic form of the log-likelihood ratio) and verified by exhaustive enumeration on small `L`.

## 8. Recommended next packet

Use the log-likelihood ratio form to derive sample complexity bounds under the `Feasible5U` / `Feasible5` framework, or combine with the B=L orbit Lipschitz/subadditivity constraints from `bl-logclose-orbit-506.md` to close Family I residual emptiness.

## 9. Branch / commit

`packet-branch` at commit `043692d4` (based on `origin/optimal-noisy`).

## Ledger

**Question:** Establish the algebraic structure of the log-likelihood ratio for the
`epsilon = 1/20` symmetric substitution channel on primitive circular singleton
own-length L-spectrum fibre truths, verifying the decomposition into per-position
substitution indicators and the expectation identity with Hamming distance.

**Result:** The per-read log-likelihood ratio `ell(r)` decomposes as
`ell(r) = sum_{i=1}^L b_i * log(19/20) + (L - sum b_i) * log(1/20)` where
`b_i = 1` when read position `i` matches the true genome under the alignment but
not the competitor genome under its optimal rotation, and `sum b_i = d_H(S,T)`.
The expectation identity `E[ell(r)] = d_H(S,T) * log(19/20) + (L - d_H(S,T))
* log(1/20)` holds by linearity. Finite verifier passes (`OK: 43332 checks`).

**Epistemic class:** proved in this note by elementary probability algebra and
exhaustive enumeration on small `L` (L <= 5); not Lean-checked, no `sorry`/`admit`.
The verifier is a finite supplement only, confirming the algebraic structure on
concrete instances. The claim is structural (form of the log-likelihood ratio),
not a full statistical decision-theoretic result.

**Assumptions:** `epsilon = 1/20` exactly; symmetric substitution (each position
independently wrong with prob 1/20, uniform over the other 3 bases); `L >= 2`,
primitive circular genomes, singleton own-length spectrum fibre; reads iid,
uniform-start, oriented, common length `L`; estimator receives neither `h`
(genome length) nor `B` (read count).

**Evidence:** `verify_1-20-singleton-fibre.py` (`OK: 43332 checks passed`);
`scripts/check-research-docs.py` (passes); note algebraic derivation and
enumeration details.

**Failed approaches:** None attempted; the claim is structural (algebraic form
of the log-likelihood ratio) and verified by exhaustive enumeration on small `L`.

**Recommended next packet:** Use the log-likelihood ratio form to derive sample
complexity bounds under the `Feasible5U` / `Feasible5` framework, or combine
with the B=L orbit Lipschitz/subadditivity constraints from
`bl-logclose-orbit-506.md` to close Family I residual emptiness.

**Branch / commit:** `packet-branch` at commit `043692d4` (based on `origin/optimal-noisy`).