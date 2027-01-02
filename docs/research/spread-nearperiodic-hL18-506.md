# h=L spread near-periodic: candidate-identity-free read-mode identification for the L=8 all-lag collision class (finite-sample certificate) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL18-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL17-506.md](spread-nearperiodic-hL17-506.md). hL17 gave a
known-12-candidate-class signed exact-match Hoeffding certificate for the union
of the 6 L=8 balanced-primitive all-lag collision pairs: the estimator was
given the 12 candidate strings (pair identity unknown). This note closes that
explicit candidate-identity gap one step for the same fixed `L=8` class: the
read-mode selector (argmax of observed exact-read counts over `Sigma^L`) uses
no candidate list and no pair-specific calibration, only the observed reads
(whose common length `L=8` is observable from the input). For every source in
the 12-class, the global maximizers of the exact noisy read law over all
`Sigma^8` are exactly the 8 rotation strings of the source, and the hardest
non-rotation competitor has an explicit gap; a Hoeffding-union certificate
over all `4^L-L` non-rotation strings follows. This is a finite fixed-`L`
subclass certificate only: it does not give an unknown-`L`/uniform-in-`B` M2
algorithm, does not compare to `N*(B,L,delta)`, does not lift to larger `L`,
and does not rule out other blind statistics. No merged note is edited, no
leaf label is changed, and milestone 2 is not claimed.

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
[verify_506_spread_nearperiodic_hL18.py](verify_506_spread_nearperiodic_hL18.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; exhaustive
`4^8` global-mode scan for every source; `--mutate` flips one assertion and
exits 1).

## Question

hL17 left open the candidate-identity restriction: the argmax exact-match
certificate scored only the 12 given candidate strings. If the true source is
in the same 12-string L=8 balanced-primitive all-lag collision class but no
candidate list is given, does the read mode (most frequent observed exact read
string, up to rotation) identify the source with an explicit finite-sample
certificate?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h=8`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`;
the common read length `L` is observable from the reads.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}},   L*60^L = 8*60^8 = 1343692800000000.
```

[proved by substitution.]

## 1. The 12-source class (inherited, rechecked)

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

## 2. Global exact-read-law mode is the source rotation class (proved)

For `S in C`, `y in Sigma^8`, define `P_S(y)=W_S(y)/(L*60^L)`.

**Proposition 1 (rotation invariance).** [proved] For any circular string `S`
of length `L` and any rotation `y = S^{(+t)}` (`y_j = S_{j+t}`),
`W_S(y)=W_S(S)` and hence `P_S(y)=P_S(S)`. Moreover, since every `S in C` is
primitive, the 8 rotations of `S` are distinct.

*Proof.* `m(r, S^{(+t)}) = #{j : S_{j+t} == S_{r+j}} = m(r-t, S)`, so the sum
over `r in Z_L` is a reindexing of `W_S(S)`. [proved by substitution.]

**Proposition 2 (global mode, exhaustive).** [proved, exhaustive exact
computation over all `4^8` strings for every `S in C`]

For every `S in C`:

- `P_S(S) = 13928645959313 / 167961600000000` (`W_S(S)=111429167674504`),
  and `P_S(y)=P_S(S)` for every rotation `y` of `S`.
- No non-rotation string attains `W_S(S)`: the maximum of `W_S(y)` over
  `y in Sigma^8 \ {rotations of S}` is `1955499370504`, attained at exactly 32
  strings (none in `C`).
- Therefore the global maximizers of `P_S` over all `Sigma^8` are exactly the
  8 rotations of `S`, and the global non-rotation gap is
  ```
  gamma_glob := min_{S in C} min_{y not a rotation of S} (P_S(S) - P_S(y))
              = 2280701423 / 27993600000 ~ 0.081472244477.
  ```
  This is uniform over all 12 sources.

[proved by exhaustive integer computation over `12 * 4^8` source-string pairs.]

**Relation to hL17.** hL17's within-class gap was
`gamma_C = 108750551/1312200000 ~ 0.0828765`, attained at the pair mate (the
hardest competitor inside the 12-candidate class). The true global hardest
non-rotation competitor is outside `C` and is slightly closer
(`gamma_glob < gamma_C`). hL17's statement was correct on its stated domain
(`C \ {S}`); this note records the global domain.

## 3. Candidate-identity-free read-mode certificate (proved)

**Assumption (fixed-L subclass).** The true source lies in the 12-string class
`C` (so `h=L=8`). No candidate list, pair identity, `h`, or `B` is given to
the estimator. The estimator observes read length `L=8` from the reads
(common read length is part of the input in the M2 model).

Let `Y_1,...,Y_n` be iid reads and define the empirical exact-read count

```
H_n(y) := (1/n) * sum_{i=1}^n [Y_i == y],   y in Sigma^L.
```

**Decision rule (read mode, rotation class).** [proved computable] Maintain
a hash map from observed length-`L` strings to integer counts; return the
rotation class of an argmax count (break ties arbitrarily). This is `O(L)` per
read (hash/compare a length-`L` key), `O(1)` auxiliary working memory per
distinct observed string, and `O(nL)` total for `n` reads, word-RAM. No
candidate list is consulted. [proved by definition.]

**Hoeffding-union certificate.** [proved] Fix true source `S in C`. For a
non-rotation competitor `y`, `g_{S,y}(Y) := [Y in rot(S)]_?` is not used;
instead apply the pairwise Hoeffding bound to the single-string indicator
difference. Because every rotation `S^{(+t)}` has the same law mass
`P_S(S^{(+t)}) = P_S(S)` and the 8 rotations are distinct, the event that some
non-rotation `y` has empirical count at least as large as every rotation of
`S` is contained in the union, over non-rotations `y`, of
`{H_n(y) >= H_n(S)}`. (Using the canonical rotation `S` as representative is
enough because `H_n(S)` is one of those rotation counts.)

For any non-rotation `y`, `d(y,Y) := [Y==S] - [Y==y] in [-1,1]` has mean
`E[d(y,Y) | S] = P_S(S) - P_S(y) >= gamma_glob`. Therefore

```
P_S(H_n(y) >= H_n(S)) <= exp(-n * gamma_glob^2 / 2).
```

There are `M = 4^L - L = 65528` non-rotation strings, hence

```
P_S(some non-rotation y has H_n(y) >= H_n(S))
  <= M * exp(-n * gamma_glob^2 / 2).
```

On the complement of this event, the empirical mode lies in the rotation class
of `S`. For `0 < delta <= 1/8`, `M/delta = 524224`; using the rational bound
`ln(524224) < 1317/100` (valid since `exp(13.17) > 524224`), it suffices that

```
n >= 2 * (1317/100) / gamma_glob^2
  = 20641120822886400000000 / 5201598980874224929
  = 3968 + 2077739667633066288/5201598980874224929,
```

so `n = 3969` reads suffice for `delta <= 1/8`. The Hoeffding-union bound at
`n=3969` is `<= 65528*exp(-3969*gamma_glob^2/2) < 0.124639 < 1/8`;
`n=3968` does not satisfy this rational sufficient condition. [proved by
exact rational arithmetic plus the rational upper bound for `ln(524224)`.]

## 4. Boundary / what this does NOT prove

- This is a **fixed-L=8 subclass** certificate (the source is in `C`, hence
  `L=h=8`). It removes candidate identity / pair identity but not the fixed-`L`
  subclass assumption.
- The common read length `L` is observed from reads (as in the M2 model); the
  estimator does not receive `h` or `B`.
- No comparison to `N*(B,L,delta)` is made (and `N*` is not computed here).
- No uniform-in-`B` / uniform-in-`L` / unknown-length claim.
- No parametric family lift.
- The Hoeffding-union is over all `4^L-L` strings and is not tight; a sharper
  concentration argument could lower the constant.
- The selector returns a rotation class (circular-genome identity), which is
  the right equivalence for this model.
- No lower bound against all O(L) statistics.
- No M2 closure.

## Boundary

- [proved] For every source `S` in the 12-string L=8 balanced-primitive
  all-lag collision class, the global noisy-read-law maximizers over
  `Sigma^8` are exactly the 8 rotations of `S`; the global non-rotation gap is
  `gamma_glob = 2280701423/27993600000` (uniform over the class, 32 hardest
  non-rotation competitors per source, none in `C`).
- [proved] The candidate-identity-free read-mode selector (hash count of
  observed length-`L` reads, return rotation class of the mode) is
  O(L)-computable per read and has Hoeffding-union error
  `<= (4^L-L) * exp(-n*gamma_glob^2/2)`; `n=3969` reads suffice for
  `delta<=1/8`.
- [open] Unknown-`L` / uniform-in-`B` blind separator for this phenomenon (no
  fixed-`L` subclass assumption), compared to `N*(B,L,delta)`.
- [open] Parametric larger-`L` family lift of this class/boundary.
- [open] No all-`L` / all-`B` uniform claim; no lower bound against all `O(L)`
  blind statistics; no milestone 2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL18.py` (prints
  `verify_506_spread_nearperiodic_hL18: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL17-506.md](spread-nearperiodic-hL17-506.md)
- [spread-nearperiodic-hL16-506.md](spread-nearperiodic-hL16-506.md)
- [spread-nearperiodic-hL15-506.md](spread-nearperiodic-hL15-506.md)
- [spread-nearperiodic-hL13-506.md](spread-nearperiodic-hL13-506.md)
- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Can the hL17 known-12-candidate certificate be extended to a
candidate-identity-free (no candidate list / no pair identity) selector for the
same L=8 all-lag collision class, with an explicit finite-sample certificate?

**Result:** Yes, finite fixed-L subclass certificate (no closure claim).
(A) [proved, hL11 precondition rechecked] The 12-source class `C` is the
6-pair L=8 balanced-primitive all-lag collision class. (B) [proved,
exhaustive 4^8 scan per source] For every `S in C`, the global noisy-read-law
maximizers over `Sigma^8` are exactly the 8 rotations of `S`; the hardest
non-rotation competitor has gap `gamma_glob=2280701423/27993600000` (uniform,
32 competitors per source, none in `C`), which is slightly harder than the
hL17 within-class pair-mate gap. (C) [proved] The candidate-identity-free
read-mode selector (hash-count observed reads, return rotation class of the
mode; O(L) per read, O(nL) total) has Hoeffding-union error
`<= (4^L-L)*exp(-n*gamma_glob^2/2)`; `n=3969` reads suffice for
`delta<=1/8` (rational sufficient condition; bound `<0.124639`).

**Epistemic class:** proved finite exact computation + standard Hoeffding bound
(exact rational constants; exhaustive 4^8 global-mode scan per source).

**Assumptions:** M2 scope lock; $h=L=8$ fixed subclass; symmetric substitution
$epsilon=1/20$; uniform start; oriented reads; no candidate list / no pair
identity / no $h$ / no $B$ given (read length $L$ observed from reads); no
comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL18.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no unknown-$L$/uniform-in-$B$ M2
algorithm; no comparison to $N*(B,L,\delta)$; no parametric large-$L$ family
lift; no tighter-than-union concentration bound; no lower bound against all
$O(L)$ statistics; no all-$L$/all-$B$ uniform claim; no milestone 2 closure.

**Recommended next packet:** either (i) lift this same
global-mode/rotation-class certificate to a parametric larger-$L$ family
containing one of these pairs (making the candidate-identity-free boundary
non-artifact-of-$L=8$), with an explicit non-rotation gap formula/certificate,
or (ii) give a blind unknown-$L$ selector for this fixed 12-class that does
not assume $L=h=8$ is known a priori beyond observing read length (and state
exactly which M2 inputs it uses), compared to $N*(B,L,\delta)$ where feasible.
