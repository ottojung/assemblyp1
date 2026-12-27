# #506 M2 proof hygiene: sepgen (separated-alignment) per-comparison constant table

Status: small hygiene note (no math changes). 2026-12-26, written against
`origin/optimal-noisy` on branch `research/506-s51-proofhygiene4-20261226`.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton
own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.
No mathematical claim is changed by this note.

## Purpose

[separated-alignment-506.md](separated-alignment-506.md) (the "sepgen"
separated-generator note, §1 full-length, §2 near-full) states
per-comparison and per-group/probability bounds in prose. This note makes
those constants/bounds explicit as a row-by-row table and adds a finite
arithmetic verifier. It does not change any bound, proof, or scope.

## §1 Full-length (`B = L`) constant table

Source: [separated-alignment-506.md](separated-alignment-506.md) §1.

| Row | Name | Formula / value | Used as |
| --- | --- | --- | --- |
| F1 | substitution channel | `K_a(y) = 19/20` if `y=a`, else `1/60`; `K_a = (1/60)1 + lambda e_a`, `lambda = 14/15` | row decomposition |
| F2 | same-clean mismatch | `p0 = 1 - ((19/20)^2 + 3*(1/60)^2) = 29/300` | correct-shift mean |
| F3 | distinct-clean mismatch | `p0 + lambda^2`, `lambda^2 = 196/225` | wrong-shift mean gap |
| F4 | per-position mean gap | wrong shift mean >= `p0*L + lambda^2*D(S)`; correct `p0*L`; midpoint gap `t = lambda^2*D(S)/2` | Hoeffding input |
| F5 | per-comparison Hoeffding (one wrong shift) | `exp(-2*t^2/L) = exp(-lambda^4*D(S)^2/(2L))` | per wrong shift |
| F6 | per-comparison bound (union over `L` shifts) | wrong minimizer prob. <= `L * exp(-lambda^4*D(S)^2/(2L))` (`g' != g` rotation class; union bound) | per anchor/other-read comparison |
| F7 | exponent margin | `32*lambda^4 = 1229312/50625 >= 24` (integer: `32*14^4 = 1229312 >= 1215000 = 24*15^4`); `e >= 2` => `exp(-24*b) <= 2^(-24*b)` | converts exponent to power-of-two |
| F8 | per-comparison under (1) | `(1): D(S)^2 >= 64*L*b` => `lambda^4*D(S)^2/(2L) >= 32*lambda^4*b >= 24*b`; hence per-comparison <= `L*2^(-24*b)`, `b=ceil(log2 L)` | named per-comparison bound |
| F9 | per-group alignment | `(m-1)` comparisons, `m=32*b <= 32*L`, `2^b >= L`: `<= 32*b*L*2^(-24*b) <= 32*L^(-22)` | group alignment failure |
| F10 | per-position consensus | `exp(-2*m*(1/2-1/20)^2)=exp(-(81/200)*m) <= 2^(-12*b)` since `(81/200)*32 = 12.96 >= 12` | one position, oracle-aligned group |
| F11 | consensus union | `<= L*2^(-12*b) <= L^(-11)` | whole word |
| F12 | per-group total | `<= 32*L^(-22) + L^(-11) <= 1/(16*L^2)` (equivalently `32*L^(-20) + L^(-9) <= 1/16`, max at `L=2`) | one group |
| F13 | amplification | disjoint groups, `g=ceil(t/b)`: `2^g*p^(g/2) <= (1/(2L))^g <= 2^(-b*g) <= 2^(-t)` using `p<=1/(16*L^2)`, `2L>=2^b`, `b*g>=t` | final error `<= delta=2^-t` |

## §2 Near-full (`5h < 6L`, `k=h-L`) constant table

Source: [separated-alignment-506.md](separated-alignment-506.md) §2.

| Row | Name | Formula / value | Used as |
| --- | --- | --- | --- |
| N1 | overlap | common observed positions `V >= h-2k > 2h/3` (from `5h<6L`) | comparison well-defined |
| N2 | wrong-placement mean gap | correct mean `p0`; wrong mean >= `p0 + lambda^2*(D-2k)/h` (uses `V<=h` in denominator; true overlap gap is `(D-2k)` disagreements) | Hoeffding input |
| N3 | per-comparison Hoeffding | midpoint fraction gap `lambda^2*(D-2k)/(2h)` on `V` indicators: `<= exp(-2*V*[lambda^2*(D-2k)/(2h)]^2) <= exp(-lambda^4*(D-2k)^2/(3h))` (uses `V>=2h/3`) | per wrong placement/read |
| N4 | per-comparison/read bound under (A) | `(A): (D-2k)^2 >= 96*h*b_h` => exponent >= `32*lambda^4*b_h >= 24*b_h`; hence <= `2^(-24*b_h)` per wrong placement, union over `h` placements: <= `h*2^(-24*b_h)` | per anchor/other-read comparison (all placements) |
| N5 | per-group alignment | `m=96*b_h` reads: `<= m*h*2^(-24*b_h) <= 96*h^(-22)` | group alignment failure |
| N6 | per-position coverage/consensus | coverage rate `(L/h)*(19/20) >= (5/6)*(19/20)=19/24`; `exp(-2*m*(19/24-1/2)^2)=exp(-(49/288)*m) <= 2^(-16*b_h)` since `(49/288)*96=49/3 >= 16` | one position |
| N7 | consensus union | `<= h*2^(-16*b_h) <= h^(-15)` | whole word |
| N8 | per-group total | `<= 96*h^(-22) + h^(-15) <= 1/(16*h^2)` (equiv. `96*h^(-20) + h^(-13) <= 1/16`, max at `h=2`) | one group |
| N9 | amplification / work guard | `g_h=ceil(t/b_h)` groups, same amplification as F13 with `h`; guard `sum_{h in H}(m+1)*g_h*h^2 <= 388*L^3*(t+2b) <= nL` under `(B): n >= 400*L^2*(t+2b)` | final error/work |

## Evidence / verifier

Finite arithmetic verifier:
`python3 -I docs/research/verify_506_proof_hygiene_sepgen_constants.py`
(prints `OK`). Mutation: `python3 -I docs/research/verify_506_proof_hygiene_sepgen_constants.py --mutate`
(prints `MUTATION FAIL...`, exit 1).

The verifier checks the channel identities, Hoeffding algebra, exponent
margins, per-comparison/per-group/consensus/amplification inequalities for
`L,h` in `2..256` (and selected `t` values), near-full overlap/guard
arithmetic, and rejects a wrong margin / absurdly tight bound under
`--mutate`. It is arithmetic only (no probabilistic simulation, no closure
claim).

## Non-claims

- No closure claim for milestone 2.
- No new theorem, no new lower bound, no selector claim.
- No change to [separated-alignment-506.md](separated-alignment-506.md) or
  its existing verifiers.
- The table is a transcription/check of constants already stated in
  [separated-alignment-506.md](separated-alignment-506.md); it does not
  strengthen the separated-subclass scope.

## Ledger

**Question.** HANDOVER priority 5 proof hygiene: make sepgen's
per-comparison bound/constants fully explicit and checkable in a
note/verifier (no new theorem/closure claim).

**Result.** Added an explicit row-by-row constant table for
[separated-alignment-506.md](separated-alignment-506.md) §1/§2
(per-comparison Hoeffding bound, exponent margin, per-group alignment,
consensus, amplification, and near-full analogues) and a finite arithmetic
verifier.

**Epistemic class.** [proved]: arithmetic identities/inequalities in the
table rows, as checked by the verifier. The underlying probabilistic
statements remain those of [separated-alignment-506.md](separated-alignment-506.md)
(audited, CLEAN/PASS as recorded there). No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
separated-alignment note's stated hypotheses `(1)`, `(A)`, `(B)` and its
model as cited.

**Evidence.** `verify_506_proof_hygiene_sepgen_constants.py` (`OK`,
`--mutate` fails); `python3 scripts/check-research-docs.py` passes.

**Failed approaches.** None attempted; this is a hygiene-only packet.

**Recommended next packet.** Either (a) add the same row-table treatment for
another sepgen-adjacent constant cluster if one remains implicit, or (b)
return to a substantive #506 M2 frontier (e.g. BAL/TWO meter closure
attempts or the spread-case obstruction) per HANDOVER priorities.

**Branch and commit.** `research/506-s51-proofhygiene4-20261226`, based on
`origin/optimal-noisy`.
