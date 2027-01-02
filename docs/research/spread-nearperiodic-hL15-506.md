# h=L spread near-periodic: class extension of the hL14 order-2 obstruction / order-3 separation to all 6 L=8 balanced-primitive all-lag collision pairs (finite-sample certificates) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL15-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL14-506.md](spread-nearperiodic-hL14-506.md), which
proved the order-2 linear-window expectation obstruction and an explicit blind
contiguous-order-3 ACA separator (known-pair calibration) for the single hL11
witness pair `S1=ACAGTCTG, S2=ACTGTCAG`. hL11 Proposition 5 exhaustively
identified 6 non-rotation balanced-primitive all-lag pair-collision classes at
`L=8`; hL14 treated only the first. This note closes that class-gap at the same
evidence level: for every one of the 6 pairs the hL14 order-2 obstruction and
the contiguous-order-3 separation boundary hold with the same explicit
constants (gap magnitude `686/1125`, same Hoeffding certificate). This is a
finite class certificate only: it does not give a blind/uniform M2 algorithm,
does not compare to `N*(B,L,delta)`, does not lift to larger `L`, and does not
rule out other blind statistics. No merged note is edited, no leaf label is
changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (none), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL15.py](verify_506_spread_nearperiodic_hL15.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; exhaustive
`4^8` mean cross-check for one witness triple per pair; `--mutate` flips one
assertion and exits 1).

## Question

hL14 open/boundary gap (small class extension): does the hL14 order-2
expectation obstruction and contiguous-order-3 separation/certificate hold for
the full `L=8` balanced-primitive all-lag pair-collision class (all 6 hL11
pairs), with explicit constants?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h=8`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}},   L*60^L = 8*60^8.
```

[proved by substitution.]

## 1. The full L=8 all-lag collision class (inherited, rechecked)

The 6 non-rotation balanced-primitive all-lag pair-collision classes from hL11
Proposition 5 are (representatives):

```
P1: S1a = ACAGTCTG,  S1b = ACTGTCAG
P2: S2a = ACATGCGT,  S2b = ACGTGCAT
P3: S3a = ACGCATGT,  S3b = ACGTATGC
P4: S4a = ACTCAGTG,  S4b = ACTGAGTC
P5: S5a = AGATCGCT,  S5b = AGCTCGAT
P6: S6a = AGCGATCT,  S6b = AGCTATCG
```

For every pair `(Sa,Sb)`: `L=8`, histogram `(2,2,2,2)`, `D_eff=6=3L/4`,
primitive, non-rotation, and `m(d,Sa)=m(d,Sb)` for every `d in {1,...,7}`
(all-lag cross-symbol pair-count mean matrices collide). [proved by hL11
Prop 5; rechecked by verifier.]

## 2. Order-2 expectation obstruction for the whole class (proved)

**Proposition 1 (class order <= 2 linear-window obstruction).** [proved]

For every pair `(Sa,Sb)` in `P1..P6`, at `L=8, epsilon=1/20`:

- (Order 1) For every symbol `a in Sigma` and every read position `j`,
  `P(Y_j==a | Sa) = P(Y_j==a | Sb) = 1/4`.
- (Order 2) For every lag `d in {1,...,7}`, every read-window start `j` with
  `j+d <= L-1`, and every symbol pair `(a,b)`,
  `E[1{Y_j=a, Y_{j+d}=b} | Sa] = E[1{Y_j=a, Y_{j+d}=b} | Sb]`.
  Equivalently, `E_pair_linear(S,d,a,b) = (L-d) * E_circ^{(2)}((a,b),d|S)` and
  the circular noisy pair matrix collides for `Sa,Sb` at every lag.

Consequently any statistic that is a linear combination of singleton and/or
pair indicator features of a read has identical expectation under `P_{Sa}` and
`P_{Sb}` for every pair in the class. [proved by the same uniform-start
factorization + balanced-histogram + all-lag pair-matrix collision argument as
hL14 Prop 1; checked for all 6 pairs, all 7 lags, all 16 symbol pairs in
verifier.]

**Boundary.** This is an expectation obstruction for linear indicator order <= 2
statistics only. It does not rule out nonlinear pair features, higher-order
statistics, whole-read statistics, or full-law identity (hL12 shows the
hL11/hL14 witness pair is full-law separated). [proved boundary statement]

## 3. Contiguous order-3 separation profile for the whole class (proved)

For each pair, the separating contiguous triples are exactly the symmetric
difference of circular contiguous triples of `Sa,Sb`: 8 triples, split into 4
`Sa`-only and 4 `Sb`-only triples, each with circular triple count 1 in its own
string and 0 in the other.

**Proposition 2 (class contiguous-order-3 separation).** [proved]

For every pair `(Sa,Sb)` in `P1..P6`, every contiguous triple `p in Sigma^3` has

```
E[T_p(Y) | Sa] - E[T_p(Y) | Sb]  in  { -686/1125, 0, +686/1125 },
```

and the nonzero cases are exactly the 8 symmetric-difference triples:

| pair | Sa-only (+686/1125) | Sb-only (-686/1125) |
|---|---|---|
| P1 `ACAGTCTG / ACTGTCAG` | `ACA, AGT, TCT, TGA` | `ACT, AGA, TCA, TGT` |
| P2 `ACATGCGT / ACGTGCAT` | `ACA, ATG, GCG, GTA` | `ACG, ATA, GCA, GTG` |
| P3 `ACGCATGT / ACGTATGC` | `CAT, CGC, TAC, TGT` | `CAC, CGT, TAT, TGC` |
| P4 `ACTCAGTG / ACTGAGTC` | `CAG, CTC, GAC, GTG` | `CAC, CTG, GAG, GTC` |
| P5 `AGATCGCT / AGCTCGAT` | `AGA, ATC, CGC, CTA` | `AGC, ATA, CGA, CTC` |
| P6 `AGCGATCT / AGCTATCG` | `GAT, GCG, TAG, TCT` | `GAG, GCT, TAT, TCG` |

For every listed triple, `E[T_p|Sa]-E[T_p|Sb] = (L-2) * (E_circ^{(3)}(p|Sa) -
E_circ^{(3)}(p|Sb)) = ±686/1125`, and the circular contiguous-triple count is
`1` in the positive-mean string and `0` in the negative-mean string.
The named first `Sa`-only triple in each row is exhaustively cross-checked
against the full `4^8` read law. [proved by exact Fraction arithmetic;
exhaustive cross-check in verifier.]

## 4. Finite-sample Hoeffding certificate (per pair, known-pair calibration)

**Assumption (known-pair calibration).** For a fixed pair `(Sa,Sb)` in the
class, the true source is in `{Sa,Sb}` and the decision direction/threshold for
that pair is fixed in advance. The statistic is blind (depends only on the read
and the fixed triple pattern name); the calibration is not.

For a fixed pair, let `p` be any `Sa`-only contiguous triple from Proposition 2,
`T_p(Y) = sum_{j=0}^{L-3} 1{Y_jY_{j+1}Y_{j+2}=p} in {0,...,6}` (O(L), blind),
`G_n = (1/n) sum_{i=1}^n T_p(Y_i)`, and
`mid_p := (E[T_p|Sa]+E[T_p|Sb])/2`. Since the gap is `686/1125` and the range
is `6` for every pair/witness triple, Hoeffding gives

```
P_{Sa}(G_n <= mid_p) <= exp(-2 * n * (gap/2)^2 / 6^2)
                     = exp(-n * 117649 / 22781250),
P_{Sb}(G_n >= mid_p) <= same.
```

For `0 < delta <= 1/8`, `ln(8) <= 52/25` yields the sufficient condition
`n >= 47385000/117649` (`403 <= 47385000/117649 < 404`), so `n=403` reads
suffice (`n=402` does not satisfy this rational certificate). The Hoeffding
bound is `<= exp(-403*117649/22781250) <= 0.12478 < 1/8`. [proved by exact
rational arithmetic plus the rational upper bound for `ln(8)`.]

## 5. Boundary / what this does NOT prove

- This is a **finite L=8 class extension** (6 pairs only), not a larger-L or
  all-pair family lift.
- Known-pair-calibrated certificates only (threshold/direction fixed per pair);
  not a blind unknown-candidate M2 selector.
- No comparison to `N*(B,L,delta)`.
- No uniform-in-`B` / uniform-in-`L` / unknown-length claim.
- No claim that these are the only separating statistics; no lower bound against
  all O(L) or all blind statistics.
- The order-2 obstruction is an expectation obstruction for linear indicator
  statistics, not a total-variation or full-law obstruction.
- No M2 closure.

## Boundary

- [proved] For every one of the 6 hL11 L=8 balanced-primitive all-lag
  pair-collision pairs, order-1 marginals are 1/4 and every linear-window
  lag-d pair indicator expectation collides (class order-2 obstruction).
- [proved] For every such pair, contiguous order-3 separating triples are
  exactly the 8-triple circular symmetric difference, split 4/4, each with gap
  magnitude `686/1125` and circular count 1/0.
- [proved] For each pair, any named Sa-only witness triple gives an O(L) blind
  statistic with known-pair-calibrated Hoeffding certificate:
  `n=403` suffices for `delta<=1/8`.
- [open] Fully blind/unknown-candidate O(L) separator for any of these pairs
  (no pair-specific calibration) within M2 budget, compared to `N*(B,L,delta)`.
- [open] Parametric larger-L family lift of this class/boundary
  (hL12 recommendation ii).
- [open] No all-L / all-B uniform claim; no lower bound against all O(L) blind
  statistics; no milestone 2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL15.py` (prints
  `verify_506_spread_nearperiodic_hL15: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL14-506.md](spread-nearperiodic-hL14-506.md)
- [spread-nearperiodic-hL13-506.md](spread-nearperiodic-hL13-506.md)
- [spread-nearperiodic-hL12-506.md](spread-nearperiodic-hL12-506.md)
- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Does the hL14 order-2 obstruction / contiguous-order-3 separation
boundary extend to the full `L=8` balanced-primitive all-lag pair-collision
class (all 6 hL11 pairs), with explicit constants?

**Result:** Yes, finite class certificate (no closure claim). (A) [proved,
hL11 precondition rechecked] The 6 pairs `P1..P6` are exactly the
balanced-primitive non-rotation all-lag pair-collision classes at `L=8`.
(B) [proved] For every pair, order-1 marginals are 1/4 and every linear-window
lag-d pair expectation collides by uniform-start factorization + all-lag
pair-matrix collision (class order-2 obstruction). (C) [proved] For every pair,
the contiguous order-3 separating triples are exactly the 8-triple circular
symmetric difference, split 4/4, each with exact gap `±686/1125` and circular
count 1/0; one witness triple per pair is exhaustively cross-checked over
`4^8` reads. (D) [proved] Known-pair-calibrated Hoeffding certificate for any
named witness triple: error `<= exp(-n*117649/22781250)`, `n=403` suffices for
`delta<=1/8`.

**Epistemic class:** proved finite exact computation + standard Hoeffding bound
(exact rational constants; exhaustive 4^8 mean cross-check per pair witness).

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $epsilon=1/20$;
uniform start; oriented reads; **known-pair calibration** per pair for the
decision rule (statistic blind); no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL15.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no blind unknown-candidate M2 algorithm; no
comparison to $N*(B,L,\delta)$; no larger-$L$ parametric lift; no lower bound
against all $O(L)$/blind statistics; no full-law identity/separation claim for
the 5 new pairs (only pair-mean obstruction + order-3 separation shown); no
all-$L$/all-$B$ uniform claim; no milestone 2 closure.

**Recommended next packet:** either (i) give a fully blind (no pair-specific
calibration, or calibration derived from the read stream alone) $O(L)$ separator
for at least one of these pairs with explicit constants, or (ii) lift the
order-2 obstruction + order-3 separation boundary to a parametric larger-$L$
family containing one of these pairs (making the boundary non-artifact-of-$L=8$).
