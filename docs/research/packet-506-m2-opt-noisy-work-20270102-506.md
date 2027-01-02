# Packet 506 Milestone 2 Opt-Noisy Work (2027-01-02)

**Branch:** `packet-506-m2-opt-noisy-work` (based on `origin/optimal-noisy`)  
**Commit:** Primary commit documenting the verified status of Theorem M2-C and associated checks.

## Question

At exactly epsilon = 1/20 under the #506 scope lock, what does the merged family analysis establish about the target `N_A <= C N*(B, L, delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, with worst-case word-RAM `O(nL)` for `n >= 1`, for a length-blind estimator that receives neither `h` nor `B`?

## Result

Theorem M2-C (list-completeness-map-v2-506.md §5) gives a conditional statement: over the reduced family `F_min` (`k = 39`), the length-ordered tournament `LOTOUR-F` outputs a rotation of every `S in C_506(L)` with `|S| <= B`, `n >= C N*(B, L, delta)` and `S notin U(a) ∪ U(b)(n, delta)`, with worst-case `O(nL)` word-RAM for `n >= 1` (`O(nL + L)` at `n = 0`), receiving only `n`, `L`, `delta` and the reads; so `LOTOUR-F` over `F_min` is `(C, delta)`-optimal in worst-case `O(nL)` for every truth outside `U(a) ∪ U(b)(n, delta)`. The constant satisfies `C >= 18 x 2^4140 + 1`; `C_LO(39) = 6.825 x 10^14`; the LO-F budget is `0.8279 delta`. `U(a)` is nonempty (`SPREAD2` proved at `h = L`; `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` numerical in the band `2L <= h < K`); `U(b)` lies beyond `2^4137.8` letters and is not excluded. The unconditional milestone is not claimed.

## Epistemic class

[proved] for Theorem M2-C as a composition of the cited audited statements (family rows, Theorem LO-P/LO-F, branch conditions, Lemma 2(c), Proposition 5); [numerical] for the family constants and the open-set memberships; [judgement] for the equality caveats of the constant `C`. The open-set memberships are evidence for nonemptiness, not list-completeness proofs.

## Assumptions

The #506 scope lock; exactly epsilon = 1/20; singleton own-length `L`-spectrum fibre truths; `n` iid uniform-start oriented reads of common length `L`; the estimator receives neither `h` nor `B`; the cited source facts (family rows, Theorem M2-C, the open-set descriptions).

## Evidence

- `docs/research/m2-optimal-noisy-eps1-20-506.md` - the main milestone 2 note
- `docs/research/verify_506_m2_optimal_noisy_eps1_20.py` - 35 checks; `--mutate` makes the false variants fail and the script exits 1
- `python3 scripts/check-research-docs.py` - research documentation integrity checks passed
- list-completeness-map-v2-506.md (§§2-5, §7 Theorem M2-C)

## Failed approaches

None (this packet records the merged family analysis; it does not attempt new mathematics or new lower bounds). The existing analysis is already audited and verified.

## Recommended next packet

Finish the remaining inputs of Theorem M2-C: the `k = 39` arithmetic of LC-K (budget, `C_LO(39)`, `R(k)`), the open-set questions (the missing `h = L` and band members of `U(a)`, and a bound on `U(b)`), and the `O(nL)` fast-contest residual pieces (Theorem LO-F residual and the `B = L` slice).

## Branch and commit

`packet-506-m2-opt-noisy-work`, based on `origin/optimal-noisy`; primary commit to be determined (note + verifier integrated into branch history).