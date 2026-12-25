# BAL pair-meter concrete obstruction witness (run-rich family), follow-up: combined cross-pair rarity and the noise floor (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against
`origin/optimal-noisy`. It uses
[runrich-witness-506.md](runrich-witness-506.md) (the run-rich family
`S_{L,m}`, audited-as-cited) and
[bal-meter-506.md](bal-meter-506.md) (Lemma PM, Proposition BAL-PM,
Proposition BAL-OB; audited, PASS with repair R-BALM-1), and
[bal-pair-witness-506.md](bal-pair-witness-506.md) (the first witness:
single-pair route A budget obstruction on the same family). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged
note is edited, no `XREP-RM` branch is added, no closure claim is made, and
milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or
[judgement]. Links are relative to `docs/research/`.

## Plain-words summary

The first witness (`bal-pair-witness-506.md`) showed that on the run-rich
family `S_{L,m} = A^m G C^m T G^m A T^m C`, the only pairs absent from every
run word are the eight boundary cross-letter pairs, and that each of them
occurs exactly once. Lemma PM's route A therefore applies to each, but as a
*rare-pair* problem: `f_q = 1`, requiring about `7.04 x 10^14` reads.

This follow-up makes the obstruction sharper and more complete:

1. **Every** applicable route-A meter on this family is rare. There is no
   absent pair with `f_q > 1`: the absent set is exactly the eight
   singletons `{AG, GC, CT, TG, GA, AT, TC, CA}`. Hence route A offers
   eight independent rare-pair meters, none of which meets the
   `c_B h^4/L` budget.
2. **Combining** the eight into one "is this a boundary pair?" indicator
   does not help enough: even under the optimistic assumption that the
   combined event can be treated as a single rare event with `f = 8`, the
   noise floor `3 rho^2/m` in Lemma PM(2) is independent of `f`, so the
   Bernstein count is still about `1.10 x 10^13`, four hundred thousand
   times the budget scale.
3. **Route D** is inapplicable: `J = 4 != 1`, so there is no single run
   class whose winding can be solved by a one-class meter.
4. **The weighted 1-mer meter** is dimensionally obstructed on this family
   (runrich-witness-506.md, Theorem 1(5)): its null space is one-dimensional
   and every vector in it has signal `D_v = 0`.

So the pair meter does not close this family at the current budget, and the
obstruction is not an artefact of looking at one pair at a time. No closure
claim.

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
[runrich-witness-506.md](runrich-witness-506.md) §1: primitive, `h >= 2L`,
with four homopolymer run classes `A, C, G, T`, each of period `p_j = 1`,
so `J = 4` and `P = sum_j p_j = 4`.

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

## 3. Obstruction 1: every applicable route-A meter is rare

The absent set is exactly the eight singletons above; there is no absent
pair with `f_q > 1`. Hence every route-A meter on this family is a
rare-pair problem. With `m_meter = L - 1 = 999` (Lemma PM's meter length
for these `p = 1` classes) and `f_q = 1`, the Bernstein read count from
Lemma PM(5) (same form as Proposition BAL-PM(3) of
[bal-meter-506.md](bal-meter-506.md)) is

```
Bpair_1(q) = ceil( (54 rho^2 h^4/(m_meter * 1^2)
                   + 18 h^3/m_meter
                   + 2(R^2+1) h^2/1) * ln(8192) )
           = 703,880,005,246,031
```

for each of the eight cross pairs. The current budget is of order
`c_B h^4/L` with `c_B >= 1/52500`; the explicit value is about
`7.04 x 10^14`, more than `10^7` times that scale (ratio
`2.84 x 10^7`). Thus route A for pairs certifies `h` in principle but not
at the `c_B h^4/L` budget, for every one of the eight absent pairs.

## 4. Obstruction 2: combining the eight does not beat the noise floor

One might try to combine the eight cross pairs into a single indicator
"the observed pair is a boundary (cross) pair", which would have
`f = 8` occurrences and therefore a less extreme rarity. Even under the
optimistic assumption that such a combined event can be treated as one rare
event with `f = 8` (it is not a single contiguous pair, so Lemma PM does
not directly apply; this is a best case), the Bernstein count is

```
Bpair_8 = ceil( (54 rho^2 h^4/(m_meter * 8^2)
               + 18 h^3/m_meter
               + 2(R^2+1) h^2/8) * ln(8192) )
        = 11,032,865,638,935
```

for the reference instance. This is still about `1.10 x 10^13`, i.e.
`4.46 x 10^5` times the budget scale `c_B h^4/L ≈ 2.48 x 10^7`.

The reason is the noise floor. In Lemma PM(2) the variance bound is

```
Var(Z_q | S) <= 3 rho^2/m_meter + V_q,   V_q <= f_q^2/(h m_meter).
```

The spatial term `V_q` shrinks as `1/f_q^2` when events are combined, but
the noise term `3 rho^2/m_meter` is independent of `f_q`: the inverse-channel
noise does not know that the true pair is rare. Combining eight rare events
therefore leaves the per-read variance at the noise floor, and the read
count stays at `~10^13`. Combining does not close the family at the budget.

## 5. Obstruction 3: route D and the weighted 1-mer meter

- **Route D** (Lemma PM(6)) requires `J = 1`. Here `J = 4`, so it is
  inapplicable: there is no single run class whose winding can be solved by a
  one-class meter.
- **The weighted 1-mer meter** of [runrich-witness-506.md](runrich-witness-506.md)
  Theorem 1(5) is dimensionally obstructed on this family: the winding-
  coefficient constraints force `v = t(1,-1,-1,-1,-1)` and the only such
  statistic has signal `D_v = t(h - sum_b f_b) = 0`.

Thus neither the pair meter (routes A or D) nor the weighted 1-mer meter
closes this family; the only remaining hope is a weighted 2-mer meter, whose
certifiability from `G_S` and budget are not addressed here (see §6).

## 6. What this does not show

- It does not show that no `O(nL)` proposer lists `S_{L,m}`; it is a
  statement about the BAL pair meter (routes A and D) and the weighted 1-mer
  meter.
- It does not integrate a pair meter into `XREP-RM`, does not add a branch,
  and does not change `c_RM`, the family size, or the open sets of
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md).
- It does not settle the weighted multi-pair (2-mer) meter, its variance, or
  its certification from `G_S`.
- It does not claim milestone 2.

## 7. Verifier

[verify_506_bal_pair_witness2.py](verify_506_bal_pair_witness2.py) (standard
library, `python3 -I`) checks the finite and arithmetic claims in blocks
`[A]`–`[E]`, prints `OK: ...` and exits 0 on success. `--mutate` replaces
one claim in every block by a false variant, prints `MUTATION: 5/5 blocks
caught` and exits 1.

- **[A]** `S_{L,m}` construction, `h = 4m + 4`, primitivity, parameter
  range, the eight cross-pair counts, the four same-letter counts, the total,
  absence of cross pairs from every run word, positivity.
- **[B]** Weighted 1-mer null space: `v = t(1,-1,-1,-1,-1)` satisfies all
  four constraints and has signal `D_v = 0`; cross-pair weights are free.
- **[C]** Rare-pair budget: `Bpair_1 = 703,880,005,246,031`,
  precision `1/(3h^2)`, and `Bpair_1` far above `c_B h^4/L`.
- **[D]** Combined-pair budget: `Bpair_8 = 11,032,865,638,935` and far
  above the budget scale.
- **[E]** Relative links of this note resolve in `docs/research/`.

## Ledger

**Question.** HANDOVER priority 4 (small exact note for #506 M2): give one
explicit follow-up witness showing where the BAL pair meter fails on the
run-rich family, with explicit parameters, complementing
[bal-pair-witness-506.md](bal-pair-witness-506.md). No closure claim.

**Result.** On `S_{L,m} = A^m G C^m T G^m A T^m C` (`L=1000`, `m=1500`,
`h=6004`), the only pairs absent from all four homopolymer run words are
the eight boundary cross-letter pairs, each occurring once. Lemma PM route A
therefore applies but requires `Bpair_1 = 703,880,005,246,031` reads per
pair (far above the `c_B h^4/L` budget). Combining the eight into one
boundary-pair indicator would still require `Bpair_8 = 11,032,865,638,935`
reads, because the inverse-channel noise floor `3 rho^2/m` is independent of
`f`. Route D is inapplicable (`J = 4`), and the weighted 1-mer meter is
dimensionally obstructed. No `XREP-RM` branch is added and no milestone is
claimed.

**Epistemic class.** [proved]: the pair-count identities, the absence of
cross pairs from the run words, the weighted 1-mer null-space dimension and
signal identity, the budget comparisons as arithmetic. [numerical]: the
run-rich witness parameters and the Bernstein read-count arithmetic.
[judgement]: the budget interpretation and the remark on weighted 2-mer
meters. No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of [runrich-witness-506.md](runrich-witness-506.md) and
[bal-meter-506.md](bal-meter-506.md); `L >= 400`, `m >= L`.

**Evidence.** [verify_506_bal_pair_witness2.py](verify_506_bal_pair_witness2.py)
(`OK`, `--mutate` fails every block); the note's internal calculations.

**Failed approaches.** No repair of the run-rich family was attempted; the
note records the budget obstruction of route A (per pair and combined) and
the remaining (unaddressed) weighted 2-mer meter question.

**Recommended next packet.** A budget-feasible multi-pair or combined-pair
statistic for run-rich families, with explicit certifiability from `G_S` and
a comparison to `c_B h^4/L`; or a proof that the rare-pair route cannot meet
the budget.

**Branch and commit.** `research/506-s51-balpairwitness2-20261225`, based on
`origin/optimal-noisy`.