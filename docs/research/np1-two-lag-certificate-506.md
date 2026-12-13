# A two-lag verifier for the one-defect full-read branch (#506)

Exactly 5% symmetric substitutions, milestone 2. This analytical note builds
on the audited folding completeness and longer-truth guard on
[`optimal-noisy` at `4f24b359`](https://github.com/ottojung/assemblyp1/tree/4f24b3595b2b99282d6cba038f77fa3bca79bfbe).
It gives a branch-level certificate. The remaining full-read decoder classes
and the complete 5% selector are open.

## Setting and imported results

A truth is a primitive circular word with a singleton own-length spectrum
fibre. The estimator has reads of common length `L` and an integer confidence
exponent `u >= 3`. It receives neither the true length nor the evaluation
ceiling `B`. Write `N*(B,L,delta)` for the unrestricted minimax sample
requirement. On the full-read slice `|S| = L`, a read is a uniform rotation of
`S` followed by independent substitutions.

For `L >= 2000`, `NP1-home` consists of full-length truths that differ at
exactly one position from a periodic word whose minimal period `p` divides
`L` and is at most `H_max = sqrt(L / ln L)`.
[The audited folding result](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/x10-np1-506.md)
gives a single-output branch that succeeds on this class with probability
at least `1-2^-v` at `n >= 3150 L(v + ln L)`, in worst-case `O(nL)` work. It accepts a
certificate only if the candidate is one defect from a template of admissible
period `p | L` with `p <= H_max`. In the amplified branch, key votes by
canonical rotation and retain an original word and certificate from the
winning class. This keeps the period and defect location attached to the
word they certify, addressing the
[amplification audit's certificate gap](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/near-periodic-open-pieces-audit-506.md).

The [benchmark and confidence-shift bounds](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/composition3-promise-506.md)
give `N*(B,L,2^-u) >= 10^-8 L(u + ln L)` and
`N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)`. The
[audited strong guard `Psi_U`](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/full-read-bl-guard-strong-506.md#0-result)
accepts a correct length-`L` candidate at exponent `v` with failure at most
`2^-v` when `n >= 2^29 L(v + ln L)`. For `|S| > L` it accepts any
length-`L` candidate with probability at most `2^-v` at
`n >= 2^200 N*(B,L,2^-v)`. The latter is simultaneous over all candidates.

## Characterization by two lags

For a circular word `W` of length `L`, let `D_s(W)` count positions
`i` for which `W_i != W_{i+s}`, with indices modulo `L`.

**Lemma.** Suppose `p | L` and `M = L/p >= 4`. Then
`D_p(W) = D_{2p}(W) = 2` if and only if `W` differs at exactly one
position from a word periodic with period `p`.

Partition the positions into the `p` cyclic residue classes traversed by
steps of size `p`. Each nonconstant class has at least two transitions.
When `D_p(W) = 2`, exactly one class is nonconstant and it has two
constant runs of different letters. If both runs have length at least two,
precisely four positions in that class disagree with their successors two
steps away. If one run has length one, precisely two positions disagree.
Thus `D_{2p}(W) = 2` picks out a singleton run. Replacing its only letter
with the other run's letter makes every residue class constant. Conversely,
a single defect contributes two mismatches at each of the lags `p` and
`2p`, since both are nonzero modulo `L`.

A resulting periodic background has minimal period dividing `p`. For
`L >= 2000` and `p <= H_max`, we have `p <= L/4`, so the lemma applies.
In particular, passing the exact lag test at an admissible period implies
membership in `NP1-home` on the full-read slice.

## Exact counts from noisy reads

Put `lambda = 14/15`. At nonzero cyclic lag `s`, if the two underlying
letters agree, their independently corrupted readings disagree with
probability `29/300`. For two different clean letters, that probability
increases by `lambda^2 = 196/225`. Therefore, on `|S| = L`,

```text
E[D_s(Y) | read start] = 29L/300 + lambda^2 D_s(S).
```

The conditional mean is independent of the read start. Given all starts,
the `nL` noisy letters are independent. Changing one noisy letter changes
`F_s = sum_j D_s(Y_j)` by at most two. The bounded-differences inequality
therefore gives

```text
Pr[ |F_s/n - 29L/300 - lambda^2 D_s(S)| >= lambda^2/2 ]
    <= 2 exp(-n lambda^4 / (8L)).
```

The bound holds conditionally on every tuple of starts, hence also
unconditionally. At `n >= 32 L(v + ln L)`, `lambda^4 > 3/4` and a union
bound over the `L-1` nonzero lags give failure at most
`2L exp(-3(v + ln L)) <= 2^-v` for `v >= 3).
On that event both tested counts can be recognized exactly after the
folding branch selects its period, even if it uses the same reads.

For each of the two selected lags accept only if
`abs(900 F_s - n(87L + 1568)) < 392n`. This is the open half-unit
interval around the clean count two after debiasing. The test streams the
two cyclic comparisons per position and uses fixed-size multiples of
integers of size `O(nL)`. It costs `O(nL)` time and a constant number of
words beyond the reads and candidate. The union bound is a proof device.
The algorithm evaluates only two lags.

## Branch guarantee

At exponent `v`, call the amplified folding branch at `v+1`. If it has
no structurally valid certificate, abstain. Otherwise retain its candidate
and its period `p` only when the two tests at `p,2p` accept. The verifier
checks the original structural certificate and recomputes the two tests.

For `n >= 6400 L(v + ln L)`, both the folded branch and the two-lag
accuracy bound are paid at exponent `v+1`.

- On `NP1-home`, a correct structurally certified output on the good
  folding event passes both tests on the good lag event, by the lemma
  applied to the returned word. Losing either event costs at most
  `2^-(v+1)`. The branch is complete with failure at most `2^-v`.
- On a full-read truth outside `NP1-home`, simultaneous lag accuracy
  makes acceptance impossible for every admissible period. A wrong
  output therefore has probability at most `2^-(v+1)`.
- On a truth in `NP1-home`, a wrong output requires the original
  single-output folding branch to fail to return a correct word and
  certificate. Its completeness bounds this probability by
  `2^-(v+1)`. Additional verifier checks can only discard that output.

For the full promise, run this branch and the strong length guard at
`v = u+1`. Both the branch and its verifier pass the candidate's canonical
rotation to the guard, while retaining the original word and its structural
certificate. Linear-time canonical rotation suffices. On a correct output,
the guard sees the fixed canonical rotation of the truth, so its
fixed-candidate completeness bound applies. The completeness requirement `n >= 2^29 L(u+1+ln L)` pays for both parts. The two failure
probabilities sum to at most `2^-u`, and
`(4/3) * 2^29 * 10^8 <= 2^56` gives a completeness factor at most
`2^56` against `N*`. For soundness,
`n >= 2^203 N*(B,L,2^-u)` pays for both the slice guarantee
(`6400 * 10^8 * 5 < 2^203`) and the strong guard
(`5 * 2^200 < 2^203`). On full-read truths use the slice guarantee.
On longer truths use simultaneous rejection by the strong guard. Both
implementations are input-linear, including on undersampled inputs.

This gives a promise-certified branch on `NP1-home`, including the
previously open `NP1-home \ VC` part of `X10'`. The two remaining
full-read decoder parts are listed in the
[coverage table](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/x10-np1-506.md).
The argument uses the audited branch and guard as imports and has
independent analytical review.

## Extension of the partial selector

Take the [five-branch roster and coverage set in Theorem 6.1](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/x9-word-soundness-506.md#62-unconditional-composition).
Append the guarded NP branch at `L >= 2000`, behind the existing
full-read gate `n >= 10^5 L(t_i + b)`, where
`t_i = ceil(log2(1/delta))` and `b = ceil(log2 L)`. Keep the existing
confidence parsing and sample-size guards. Use the NP tag (tag 6) with its
original payload, followed by the two lag tests and the canonical guard.
Reject out-of-range certificate headers before reading their contents,
including a candidate length other than `L`, more than `L` spectrum
entries, or a spectrum key of a different length. For the common sparse
spectrum check, emit the `L` length-`L` rotations and radix-sort their
indices in `L` stable four-bucket passes before tallying counts. This takes
`O(L^2)` work, as does sorting and comparing the certificate keys by the
same method. The full-read gate ensures `L <= n`.

The same gate can also schedule guarded ACAG (tag 7, `L >= 1600`),
anchor (tag 11, `400 <= L <= 4^9`) and forced Euler (tag 12,
`L >= 400`).
Their audited slice bounds and guard composition are recorded in the
[full-read decoder coverage note](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/x10-decoder-506.md)
(Theorem F12 and Section 6.1) and the [strong guard note](https://github.com/ottojung/assemblyp1/blob/4f24b3595b2b99282d6cba038f77fa3bca79bfbe/docs/research/full-read-bl-guard-strong-506.md#8-what-x10-becomes-and-which-status-lines-change).
Run each slice branch and its canonical-candidate guard at `u+1`.
The slice completeness factors are at most `3 * 10^12` and the slice
soundness factors at most `3 * 10^13`. A factor-five shift pays the
slice thresholds and the guard's longer-truth threshold. For guard
completeness use the direct bound `(4/3) * 2^29 * 10^8 <= 2^56`.
Together these give `c_q <= 2^56` and `C_0 <= 2^208` for each conjunction.
These three calls cover `VC(L)`, since `H_V` is included in `H_R1`
for `L >= 400`.

On the original coverage set together with `VC(L)` and `NP1-home`,
the enlarged selector has the same sample factor `2^4149` and runtime.
Retain `u = t_i + 4`. There are at most nine calls. Their soundness
failures plus one home-branch completeness failure sum to at most
`10 * 2^-u <= delta`. At `n >= 2^4148 N*(B,L,delta)`, the benchmark lower
bound and `t_i + b <= 4(log2(1/delta) + ln L)` pay the gate. The same
confidence-shift factor at most `125` as for the earlier roster pays
the new branch constants at exponent `u`, since
`125 * 2^208 < 2^4148`. All original branch costs and gates are unchanged.

This extension specifies the extra calls and their certificates. Implementing
the complete selector and formalizing it in Lean remain future work.

## Finite checks

Run `python3 docs/research/verify_506_np1_two_lag.py`. The checker compares
the lag predicate against an independent minimum Hamming-edit calculation
on short words, checks the noisy two-letter arithmetic, and exercises the
integer acceptance threshold. The finite checks support the lemmas above.
