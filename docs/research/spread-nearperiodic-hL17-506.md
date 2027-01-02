# h=L spread near-periodic: known 12-candidate-class exact-match identification (unknown pair) for the L=8 all-lag collision class (finite-sample certificate) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL17-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL16-506.md](spread-nearperiodic-hL16-506.md). hL16 gave a
known-candidate-pair signed exact-match Hoeffding certificate for each of the 6
L=8 balanced-primitive all-lag collision pairs separately (the decision rule
knew which pair `{Sa,Sb}` was active). This note closes that explicit
known-pair gap one step: it relaxes "known pair" to "known 12-candidate class"
(the union of all 6 pairs) while keeping candidate identities known. The
argmax exact-match selector over the 12-candidate class is O(L) per read and
has an explicit Hoeffding-union certificate with the same per-competitor gap
`gamma` (the pair-mate is the unique hardest competitor for every source). This
is a finite class certificate only: it does not give a blind/uniform M2
algorithm, does not remove candidate identity, does not compare to
`N*(B,L,delta)`, does not lift to larger `L`, and does not rule out other
statistics. No merged note is edited, no leaf label is changed, and milestone 2
is not claimed.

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
[verify_506_spread_nearperiodic_hL17.py](verify_506_spread_nearperiodic_hL17.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; direct 12x12
W-matrix computation; `--mutate` flips one assertion and exits 1).

## Question

hL16 left open the known-pair restriction: the signed exact-match certificate
was stated per pair `{Sa,Sb}`. If the true source is only known to lie in the
12-string union of all 6 L=8 balanced-primitive all-lag collision pairs
(candidate identities known, pair identity unknown), does the same O(L)
exact-match statistic give an explicit finite-sample identification
certificate?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h=8`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}},   L*60^L = 8*60^8 = 1343692800000000.
```

[proved by substitution.]

## 1. The 12-candidate union class (inherited, rechecked)

The 6 pairs from hL11 Proposition 5 are:

```
P1: ACAGTCTG, ACTGTCAG
P2: ACATGCGT, ACGTGCAT
P3: ACGCATGT, ACGTATGC
P4: ACTCAGTG, ACTGAGTC
P5: AGATCGCT, AGCTCGAT
P6: AGCGATCT, AGCTATCG
```

Let `C` be this 12-string union. For every pair: `L=8`, histogram `(2,2,2,2)`,
`D_eff=6=3L/4`, primitive, non-rotation, and all-lag cross-symbol pair-count
matrices collide. The 12 strings are distinct. [proved by hL11 Prop 5;
rechecked by verifier.]

## 2. Exact 12x12 read-law matrix on the candidate class (proved)

For `S,c in C`, define `P_S(c)=W_S(c)/(L*60^L)` (the exact probability that a
noisy read equals candidate string `c` under source `S`).

**Proposition 1 (exact candidate-class matrix).** [proved, direct exact
computation of the 12x12 matrix by the `W` formula]

- `P_S(S) = 13928645959313 / 167961600000000` for every `S in C` (all 12
  self-probabilities equal).
- The matrix is symmetric: `P_S(c) = P_c(S)` for all `S,c in C`.
- The off-diagonal values are exactly the four rationals
  ```
  8575431313/167961600000000,  5278001/167961600000000,
  88103/11197440000000,        48329/167961600000000
  ```
  (approximately `5.1056e-5`, `3.1424e-8`, `7.8681e-9`, `2.8774e-10`).
- For every pair, the pair-mate off-diagonal is the maximum off-diagonal value
  `8575431313/167961600000000`.
- For every source `S in C`, the minimum gap `P_S(S) - P_S(c)` over
  `c in C \ {S}` is
  ```
  gamma = 108750551 / 1312200000 ~ 0.082876505868,
  ```
  attained at the pair mate of `S` and nowhere else. In particular every
  cross-pair competitor is strictly easier than the pair mate.

[proved by exact integer/Fraction arithmetic over all 12x12 source-candidate
pairs.]

## 3. Known-class exact-match identification certificate (proved)

**Assumption (known-candidate-class subclass).** The true source lies in the
12-string class `C` and all 12 candidate strings are given. The pair identity
is not given. This is weaker than hL16's known-pair assumption but stronger
than the M2 target (the M2 estimator does not receive `h`, `B`, or candidate
identity).

Let `Y_1,...,Y_n` be iid reads and define the empirical exact-match score

```
H_n(S) := (1/n) * sum_{i=1}^n [Y_i == S],   S in C.
```

**Computability.** Evaluating `H_n(S)` for all `S in C` compares each length-`L`
read to 12 candidate strings: at most `12*L = 96` character comparisons per
read, `O(L)` per read (`|C|` is a constant here), `O(1)` auxiliary memory, and
`O(nL)` total for `n` reads, word-RAM. [proved by definition.]

**Decision rule:** declare `argmax_{S in C} H_n(S)` (break ties arbitrarily).

**Hoeffding-union certificate.** [proved] Fix true source `S_a in C`. For any
competitor `S_b != S_a`, `g_{a,b}(Y) = [Y==S_a] - [Y==S_b] in [-1,1]` has mean
`E[g_{a,b} | S_a] = P_{S_a}(S_a) - P_{S_a}(S_b) >= gamma`. Therefore

```
P_{S_a}(H_n(S_b) >= H_n(S_a)) <= exp(-n * (P_{S_a}(S_a)-P_{S_a}(S_b))^2 / 2)
                               <= exp(-n * gamma^2 / 2).
```

By a union bound over the 11 competitors,

```
P_{S_a}(argmax_{S in C} H_n(S) != S_a) <= 11 * exp(-n * gamma^2 / 2).
```

For `0 < delta <= 1/8`, `11/delta <= 88`; using the rational bound
`ln(88) < 112/25` (valid since `exp(112/25) > 88`), it suffices that

```
n >= 2 * (112/25) / gamma^2 = 2203992115200000000 / 1689526048971943
  = 1304 + 850129891144488/1689526048971943,
```

so `n = 1305` reads suffice for `delta <= 1/8`. The Hoeffding-union bound at
`n=1305` is `<= 11*exp(-1305*gamma^2/2) < 0.124456 < 1/8`; `n=1304` does not
satisfy this rational sufficient condition. [proved by exact rational
arithmetic plus the rational upper bound for `ln(88)`.]

## 4. Boundary / what this does NOT prove

- This is a **known-candidate-class** certificate (all 12 candidate strings
  given). It removes hL16's known-pair restriction but not candidate identity.
  The M2 estimator does not receive candidate identity.
- No comparison to `N*(B,L,delta)` is made (and `N*` is not computed here).
- No uniform-in-`B` / uniform-in-`L` / unknown-length claim.
- No parametric family lift.
- No blind O(L) separator without candidate knowledge.
- No lower bound against all O(L) statistics.
- The identical self-probability and pair-mate dominance are observed exact
  facts in this finite class; no general symmetry theorem is claimed.
- The Hoeffding-union bound is not tight (a sharper max-over-competitors
  argument would give the same leading term here because the pair-mate
  dominates).
- No M2 closure.

## Boundary

- [proved] For the 12-string L=8 balanced-primitive all-lag collision union
  class, the exact candidate-class read-law matrix is symmetric, has one common
  self value, four off-diagonal values, and pair-mate gap `gamma` equal to the
  hL16 constant for every source; the pair mate is the unique hardest
  competitor.
- [proved] The known-candidate-class argmax exact-match selector is
  O(L)-computable per read (12 candidates) and has Hoeffding-union error
  `<= 11*exp(-n*gamma^2/2)`; `n=1305` reads suffice for `delta<=1/8`.
- [open] Fully blind/unknown-candidate O(L) separator for this class (no
  candidate identity / no pair-specific calibration), compared to
  `N*(B,L,delta)`.
- [open] Parametric larger-L family lift of this class/boundary.
- [open] No all-L / all-B uniform claim; no lower bound against all O(L) blind
  statistics; no milestone 2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL17.py` (prints
  `verify_506_spread_nearperiodic_hL17: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL16-506.md](spread-nearperiodic-hL16-506.md)
- [spread-nearperiodic-hL15-506.md](spread-nearperiodic-hL15-506.md)
- [spread-nearperiodic-hL13-506.md](spread-nearperiodic-hL13-506.md)
- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can the hL16 known-pair exact-match certificate be extended to
the known 12-candidate union class (candidate identities known, pair identity
unknown) with an explicit O(L) finite-sample certificate?

**Result:** Yes, finite class certificate (no closure claim). (A) [proved,
hL11 precondition rechecked] The 12-candidate union `C` is the 6-pair L=8
balanced-primitive all-lag collision class. (B) [proved] The exact 12x12
candidate-class read-law matrix `P_S(c)` is symmetric, has common self value
`13928645959313/167961600000000`, four off-diagonal values, and unique
hardest-competitor gap `gamma=108750551/1312200000` at the pair mate for every
source. (C) [proved] The known-candidate-class argmax exact-match selector
(scores 12 candidates, O(L) per read, O(nL) total) has Hoeffding-union error
`<= 11*exp(-n*gamma^2/2)`; `n=1305` reads suffice for `delta<=1/8`
(rational sufficient condition; bound `<0.124456`).

**Epistemic class:** proved finite exact computation + standard Hoeffding bound
(exact rational constants; direct 12x12 W-matrix computation).

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $\epsilon=1/20$;
uniform start; oriented reads; **known-candidate-class subclass** (all 12
strings given, pair identity unknown); no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL17.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no blind/unknown-candidate M2 algorithm; no
removal of candidate identity; no comparison to $N*(B,L,\delta)$; no
parametric large-$L$ family lift; no lower bound against all $O(L)$ statistics;
no general symmetry theorem explaining identical self/gap structure; no
all-$L$/all-$B$ uniform claim; no milestone 2 closure.

**Recommended next packet:** either (i) give a fully blind (no candidate
identity / no pair-specific calibration, or calibration derived from the read
stream alone) $O(L)$ separator for at least one of these pairs with explicit
constants compared to $N*(B,L,\delta)$ where feasible, or (ii) lift the
order-2 obstruction + separation boundary to a parametric larger-$L$ family
containing one of these pairs (making the boundary non-artifact-of-$L=8$).
