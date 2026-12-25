# BAL pair-meter concrete obstruction witness: the run-rich family (run-rich `S_{L,m}`) (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against
`origin/optimal-noisy` at `6d81f576`. It uses
[runrich-witness-506.md](runrich-witness-506.md) (the run-rich family
`S_{L,m}`, audited-as-cited below) and
[bal-meter-506.md](bal-meter-506.md) (Lemma PM, Proposition BAL-PM,
Proposition BAL-OB; audited, PASS with repair R-BALM-1). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged
note is edited, no `XREP-RM` branch is added, and milestone 2 is not claimed.
Every claim is labelled [proved], [numerical] or [judgement]. Links are
relative to `docs/research/`.

## Plain-words summary

The BAL pair meter (Lemma PM of [bal-meter-506.md](bal-meter-506.md)) repairs
the dominant-run witness `BAL` by counting a pair (`AA`) that never occurs in
the run word `AC`. On a run-rich genome with four long homopolymer runs, the
same idea is much weaker: the only pairs that are absent from every run word
are the eight boundary cross-letter pairs, and each of them occurs exactly
once. Lemma PM's route A therefore applies in principle, but its rounding
margin requires estimating a frequency of `1/h` to precision `1/(3h^2)`,
i.e. a rare-pair problem with `f_q = 1`. The explicit Bernstein read count
is about `7.04 x 10^14` for the reference instance, far above the
`c_B h^4/L` budget. So the BAL pair meter does not close this family at the
current budget. This is a budget obstruction, not a dimensional one: a
weighted pair meter has a nonzero winding-free signal on the same family
(§4). No closure claim.

## 0. Conventions

As in [runrich-witness-506.md](runrich-witness-506.md) §0 and
[bal-meter-506.md](bal-meter-506.md) §0 [imported, audited]. `S` is a
primitive circular word of length `h` over `{A,C,G,T}`. The channel is
`K(a|a)=19/20`, `K(b|a)=1/60` for `b != a`; the inverse channel is
`M(w,y)` (`59/56` on a match, `-1/56` otherwise), with `rho = 3307/3136`
and `R = 59/56`. `G_S` is the order-`lambda` de Bruijn multigraph,
`lambda = L - 1`. A run class `P_j` has period `p_j`; for a pair `q`,
`n_{j,q} := #{phi in Z_{p_j} : P_j^inf[phi,phi+2) = q}`. `f_q := c_S(q)`
is the cyclic count of `q` in `S`.

## 1. The family and its parameters

Fix integers `L >= 400` and `m >= L`, and define

```
S_{L,m} := A^m G C^m T G^m A T^m C
```

as a circular word, of length `h = 4m + 4`. This is the run-rich family of
[runrich-witness-506.md](runrich-witness-506.md) §1. It is primitive
[proved there, §1], and `h >= 2L` on the stated range. The four maximal
homopolymer runs have letters `A,C,G,T`, each of length `m`; the four
separators are single letters. Hence the run classes are exactly

```
P_A = A,  P_C = C,  P_G = G,  P_T = T,
```

each of period `p_j = 1`, so `J = 4` and `P = sum_j p_j = 4`.

Reference instance (used for all arithmetic below):

| instance | `L` | `m` | `h` | `k_S` | `Omega` |
|---|---:|---:|---:|---:|---:|
| reference | 1000 | 1500 | 6004 | 38 | 38.500 |

as in [runrich-witness-506.md](runrich-witness-506.md) §5. The run-rich
clauses (R1), (R2), (R3M), (R5), (R6+) hold and (R4) fails for this
instance [proved there, Theorem 1].

## 2. Pair counts of the family

Because every run is a homopolymer, a run word `P_a = a` contains only the
pair `aa`. Therefore:

- For each letter `a in {A,C,G,T}`, the same-letter pair `aa` occurs
  `m - 1` times inside its run (and nowhere else), so `f_{aa} = m - 1`.
  In particular `n_{a,aa} = 1` and `n_{b,aa} = 0` for `b != a`.
- The only cross-letter pairs are the eight boundary adjacencies

```
AG, GC, CT, TG, GA, AT, TC, CA,
```

and each occurs exactly once, so `f_q = 1` for each of them. Every other
ordered pair has count 0.
- The total is `4(m-1) + 8 = 4m + 4 = h`, as required.

For the reference instance `m = 1500`, `h = 6004`:

```
f_{AA}=f_{CC}=f_{GG}=f_{TT}=1499,    f_q = 1 for each of the 8 cross pairs.
```

Consequently every cross-letter pair `q` is **absent from every run word**:
`n_{j,q} = 0` for all four classes `j`. Lemma PM(5) (route A for pairs)
therefore applies to each of them: `f_q = 1` is a positive integer determined
by the non-cycle arrows alone, and `cnt_q(s,m) <= f_q`.

## 3. The BAL pair meter on this family

Lemma PM(5) gives the rounding margin

```
|h^ - h| < 1/2   if   |z^ - f_q/h| <= f_q/(3h^2).
```

For a cross pair `q` we have `f_q = 1`, so the required precision is

```
1/(3h^2) = 1/(3 * 6004^2) = 1/108144012.
```

The per-read statistic `Z_q` has variance at most `3 rho^2/m + f_q^2/(h m)`
(Lemma PM(2),(5)), with `m = L - 1 = 999` for these `p = 1` classes. The
Bernstein read count from Lemma PM(5) (same form as Proposition
BAL-PM(3) of [bal-meter-506.md](bal-meter-506.md)) is therefore
```
Bpair(q) = ceil( (54 rho^2 h^4/(m f_q^2)
                  + 18 h^3/m
                  + 2(R^2+1) h^2/f_q) * ln(8192) )
         = 703,880,005,246,031
```

for the reference instance. This is the same formula and the same failure
probability `2^-12` as in [bal-meter-506.md](bal-meter-506.md); the verifier
checks the arithmetic.

The current budget is of order `c_B h^4/L` with `c_B >= 1/52500`; the
explicit value `7.04 x 10^14` is more than `1000` times that scale. Thus
route A for pairs certifies `h` in principle but not at the `c_B h^4/L`
budget. The pair meter therefore does not close this family at the current
budget. The same obstruction holds for the other instances in the table of
[runrich-witness-506.md](runrich-witness-506.md) §5, with even larger
counts for larger `h`.

## 4. A weighted pair meter is not dimensionally obstructed here

This is not a dimensional obstruction. Consider a linear combination of pair
indicators with weights `v_0` and `v_q` (`q` a pair), whose winding
coefficients vanish:

```
W_a(v) := v_0 * 1 + v_{aa} * 1 = 0     for each class a in {A,C,G,T},
```

because `n_{a,aa}=1` and `n_{a,q}=0` for `q != aa`. These four constraints
have rank 4; the cross-pair weights are free. The vector

```
v_0 = 1,   v_{aa} = -1 for all a,   v_q = 0 for all cross pairs q
```

satisfies them, and its winding-free signal is

```
D_v = v_0 * h + sum_a (-1) * f_{aa}
    = h - 4(m-1)
    = 8
```

for `S_{L,m}` (for example `6004 - 4*1499 = 8`). It is nonzero. So, unlike
the single-letter case in
[runrich-witness-506.md](runrich-witness-506.md) Theorem 1(5), a weighted pair
meter is not forced to have zero signal on this family. Whether such a
statistic can be certified from `G_S` and meet the budget is not addressed
here; this note records only that the single-pair route A does not.

## 5. What this does not show

- It does not show that no `O(nL)` proposer lists `S_{L,m}`; it is a
  statement about the BAL pair meter and its single-pair route A.
- It does not integrate a pair meter into `XREP-RM`, does not add a branch,
  and does not change `c_RM`, the family size, or the open sets of
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md).
- It does not settle the weighted multi-pair meter, its variance, or its
  certification from `G_S`.
- It does not claim milestone 2.

## 6. Verifier

[verify_506_bal_pair_witness.py](verify_506_bal_pair_witness.py) (standard
library, `python3 -I`) checks the finite and arithmetic claims in blocks
`[A]`–`[D]`: the run-rich construction and its pair counts; the absence of
cross pairs from every run word; the weighted pair-meter null space and its
nonzero signal; the Bernstein read-count arithmetic and budget comparison;
and the relative links of this note. It prints `OK: ...` and exits 0 on
success. `--mutate` replaces one claim in every block by a false variant,
prints `MUTATION: 4/4 blocks caught` and exits 1.

## Ledger

**Question.** HANDOVER priority 4 (small exact note for #506 M2): give one
explicit witness showing where the BAL pair meter fails on a run-rich family,
with explicit parameters, complementing
[bal-meter-506.md](bal-meter-506.md). No closure claim.

**Result.** On `S_{L,m} = A^m G C^m T G^m A T^m C` (`L=1000`, `m=1500`,
`h=6004`), the only pairs absent from all four homopolymer run words are
the eight boundary cross-letter pairs, each occurring once. Lemma PM route A
therefore applies but requires `Bpair = 703,880,005,246,031` reads, far
above the `c_B h^4/L` budget. A weighted pair meter is not dimensionally
obstructed on the same family (its null space has a vector with signal 8).
No `XREP-RM` branch is added and no milestone is claimed.

**Epistemic class.** [proved]: the pair-count identities, the absence of
cross pairs from the run words, the weighted null-space dimension and signal
identity, and the budget comparison as arithmetic. [numerical]: the
run-rich witness parameters and the Bernstein read-count arithmetic.
[judgement]: the budget interpretation and the remark on weighted meters.
No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of [runrich-witness-506.md](runrich-witness-506.md) and
[bal-meter-506.md](bal-meter-506.md); `L >= 400`, `m >= L`.

**Evidence.** [verify_506_bal_pair_witness.py](verify_506_bal_pair_witness.py)
(`OK`, `--mutate` fails every block); the note's internal calculations.

**Failed approaches.** No repair of the run-rich family was attempted; the
note records the budget obstruction of the single-pair route A and the
remaining (unaddressed) weighted-meter question.

**Recommended next packet.** A budget-feasible multi-pair or combined-pair
statistic for run-rich families, with explicit certifiability from `G_S` and
a comparison to `c_B h^4/L`; or a proof that the rare-pair route cannot meet
the budget.

**Branch and commit.** `research/506-s51-balpairwitness-20261225`, based on
`origin/optimal-noisy`.