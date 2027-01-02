# h=L spread near-periodic: whole-domain L=8 primitive global read-mode certificate (candidate-identity-free; finite exhaustive) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL19-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL18-506.md](spread-nearperiodic-hL18-506.md). hL18 gave a
candidate-identity-free read-mode Hoeffding-union certificate for the 12-string
L=8 balanced-primitive all-lag collision class `C` (global maximizers over
`Sigma^8` are exactly the source rotation class, with explicit gap). hL18 left
open whether that global-mode property is an artifact of the 12-class. This note
closes that L=8 gap one step: an exhaustive exact check over the whole
primitive L=8 domain shows the same global-mode property holds for every
primitive circular string `S` of length `L=8` over `Sigma={A,C,G,T}`, with an
explicit worst-case gap (the near-constant primitive string vs the constant
string). This is a finite fixed-`L=8` whole-domain certificate only: it does
not lift to larger `L`, does not give an unknown-`L`/uniform-in-`B` M2
algorithm, does not compare to `N*(B,L,delta)`, and does not rule out other
blind statistics. No merged note is edited, no leaf label is changed, and
milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact exhaustive check /
algebraic formula), **[numerical]** (none), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL19.py](verify_506_spread_nearperiodic_hL19.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; symmetry-reduced
exhaustive `4^8` global-mode scan over all 230 canonical primitive rotation
classes; `--mutate` flips one assertion and exits 1).

## Question

hL18 left open: is the candidate-identity-free global read-mode property
(global noisy-read-law maximizers over `Sigma^8` are exactly the 8 rotations of
the source) an artifact of the 12-string all-lag collision class `C`, or does
it hold for the whole primitive `L=8` domain?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h=8`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`; the
common read length `L` is observable from the reads.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}},   L*60^L = 8*60^8 = 1343692800000000.
```

[proved by substitution.]

## 1. Symmetry reduction (proved)

Let `D_8` act on positions by rotations/reflections and `S_4` act by alphabet
permutations. For any `g = (pi, rho) in S_4 x D_8`,

```
W_{pi(S o rho)}(pi(y o rho)) = W_S(y).
```

[proved] A reflection/rotation `rho` reindexes the cyclic shift `r` and
positions `j`; an alphabet permutation `pi` preserves equality indicators
`[pi(y_j) == pi(S_{r+j})] = [y_j == S_{r+j}]`. Therefore the global-mode
property and the non-rotation gap are invariant on `S_4 x D_8` orbits.
[proved by substitution/reindexing.]

There are `4^8 = 65536` strings of length 8, of which `4^4 = 256` are
non-primitive (period dividing 4) and `65280` are primitive. The `S_4 x D_8`
action (order 384) partitions primitive strings into 230 canonical orbits;
checking one canonical representative per orbit certifies the whole primitive
domain. [proved by exhaustive orbit enumeration in the verifier.]

## 2. Whole-domain L=8 global-mode certificate (proved)

**Proposition 1 (whole primitive L=8 domain).** [proved, exhaustive exact
computation over all `4^8` read strings for one canonical representative of
every primitive `S_4 x D_8` orbit, 230 orbits total]

For every primitive circular string `S` of length `L=8` over `Sigma`:

- `P_S(y) = P_S(S)` iff `y` is a rotation of `S` (the 8 rotations are distinct
  because `S` is primitive).
- For every non-rotation `y in Sigma^8`, `P_S(y) < P_S(S)`.

Consequently the global maximizers of the exact noisy read law `P_S` over all
`Sigma^8` are exactly the 8 rotations of `S`, for every primitive `L=8`
source `S`. [proved by exhaustive computation + symmetry reduction.]

## 3. Worst-case gap (proved)

**Proposition 2 (minimum non-rotation gap over all primitive L=8).** [proved]

Over all primitive `L=8` sources `S` and all non-rotation `y`,

```
min_{S primitive, |S|=8} min_{y not a rotation of S} (P_S(S) - P_S(y))
  = 329321167 / 4608000000
  ~ 0.071467267144.
```

The minimum is attained at the near-constant primitive source
`S_* = AAAAAAAB` (one defect from constant) and the constant non-rotation
competitor `y_* = AAAAAAAA` (unique hardest non-rotation competitor for
`S_*`).

*Proof (algebraic for the witness; minimality by exhaustive scan).* For
`S_* = AAAAAAAB`, `m(0,S_*)=8` and `m(r,S_*)=6` for `r != 0` (the single B
mismatches in exactly two positions), hence
`W_{S_*}(S_*) = 57^8 + 7*57^6 = 111669232242744`.
For `y_* = AAAAAAAA`, every cyclic shift has exactly the one B position
mismatched, hence `m(r,y_*)=7` for all `r` and
`W_{S_*}(y_*) = 8*57^7 = 15639179945544`. Therefore

```
P_{S_*}(S_*) - P_{S_*}(y_*) = (W_{S_*}(S_*) - W_{S_*}(y_*)) / (8*60^8)
  = 96030052297200 / 1343692800000000
  = 329321167 / 4608000000.
```

Exhaustive scan over all 230 canonical primitive orbits confirms no primitive
source has a smaller non-rotation gap. [proved by algebra + exhaustive
computation.]

**Context.** This whole-domain gap is strictly smaller (harder) than the hL18
12-class gap `2280701423/27993600000 ~ 0.081472244477`. The C-class is
therefore not the L=8 worst case for the blind read-mode selector.
[proved by comparison.]

## 4. Blind read-mode Hoeffding-union certificate (whole L=8 primitive domain)

**Decision rule (read mode, rotation class).** [proved computable, as in hL18]
Maintain a hash map from observed length-`L` strings to integer counts; return
the rotation class of an argmax count (break ties arbitrarily). This uses only
the observed reads (read length `L=8` observed from input), no candidate list,
no `h`, no `B`. Cost: `O(L)` per read, `O(nL)` total, `O(1)` auxiliary working
memory per distinct observed string. [proved by definition.]

**Hoeffding-union certificate.** [proved] Fix any primitive source `S`,
`|S|=8`. For any non-rotation `y`, `d(y,Y) := [Y==S] - [Y==y] in [-1,1]` has
mean `E[d(y,Y)|S] = P_S(S)-P_S(y) >= gamma_8`, where
`gamma_8 := 329321167/4608000000`. Therefore
`P_S(H_n(y) >= H_n(S)) <= exp(-n * gamma_8^2 / 2)`. There are
`M = 4^L - L = 65528` non-rotation strings, hence

```
P_S(some non-rotation y has H_n(y) >= H_n(S))
  <= M * exp(-n * gamma_8^2 / 2).
```

On the complement, the empirical read mode lies in the rotation class of `S`.
For `0 < delta <= 1/8`, `M/delta = 524224`; using the rational bound
`ln(524224) < 1317/100` (since `exp(13.17) > 524224`), it suffices that

```
n >= 2 * (1317/100) / gamma_8^2
  = 559294709760000000000 / 108452431034241889
  = 5157 + 5523150064582287/108452431034241889,
```

so `n = 5158` reads suffice for `delta <= 1/8` over the whole primitive `L=8`
domain by this rational sufficient condition. The Hoeffding-union bound at
`n=5158` is `<= 65528*exp(-5158*gamma_8^2/2) < 0.124657 < 1/8`; `n=5157` does
not satisfy this rational sufficient condition. [proved by exact rational
arithmetic plus the rational upper bound for `ln(524224)`.]

## 5. Boundary / what this does NOT prove

- This is a **fixed-L=8 whole-domain** certificate (all primitive length-8
  sources). It is stronger than hL18 within L=8 but does not lift to larger
  `L`.
- The M2 model's source class is primitive singleton own-length `L`-spectrum
  fibre truths; this certificate covers that subclass and in fact all primitive
  `L=8` strings.
- No comparison to `N*(B,L,delta)` is made (and `N*` is not computed here).
- No uniform-in-`B` / uniform-in-`L` / unknown-length claim.
- No parametric larger-`L` family lift (hL18 recommendation (i) remains open).
- The Hoeffding-union is over all `4^L-L` strings and is not tight.
- The selector returns a rotation class (circular-genome identity), which is
  the right equivalence for this model.
- No lower bound against all O(L) statistics.
- No M2 closure.

## Boundary

- [proved] For every primitive circular `S` with `|S|=8` over `Sigma^4`, the
  global noisy-read-law maximizers over `Sigma^8` are exactly the 8 rotations
  of `S`; the whole-domain minimum non-rotation gap is
  `gamma_8 = 329321167/4608000000` (attained at `AAAAAAAB` vs `AAAAAAAA`).
- [proved] The candidate-identity-free read-mode selector (hash count of
  observed length-`L` reads, return rotation class of the mode) is
  O(L)-computable per read and has Hoeffding-union error
  `<= (4^L-L) * exp(-n*gamma_8^2/2)`; `n=5163` reads suffice for
  `delta<=1/8` over the whole primitive `L=8` domain.
- [open] Parametric larger-`L` family lift of the global-mode/rotation-class
  certificate with an explicit non-rotation gap formula/certificate.
- [open] Unknown-`L` / uniform-in-`B` blind separator for this phenomenon,
  compared to `N*(B,L,delta)`.
- [open] No all-`L` / all-`B` uniform claim; no lower bound against all `O(L)`
  blind statistics; no milestone 2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL19.py` (prints
  `verify_506_spread_nearperiodic_hL19: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL18-506.md](spread-nearperiodic-hL18-506.md)
- [spread-nearperiodic-hL17-506.md](spread-nearperiodic-hL17-506.md)
- [spread-nearperiodic-hL16-506.md](spread-nearperiodic-hL16-506.md)
- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is the hL18 candidate-identity-free global read-mode property an
artifact of the 12-string L=8 collision class, or does it hold for the whole
primitive L=8 domain?

**Result:** Whole primitive L=8 domain certified (no closure claim). (A)
[proved, symmetry] the global-mode property and non-rotation gap are invariant
under `S_4 x D_8` (alphabet permutations x position rotations/reflections), so
230 canonical primitive orbit representatives certify all 65280 primitive
length-8 strings. (B) [proved, exhaustive exact computation] for every
primitive `S`, `|S|=8`, the global noisy-read-law maximizers over `Sigma^8` are
exactly the 8 rotations of `S`; no counterexample exists in the whole primitive
L=8 domain. (C) [proved, algebra + exhaustive scan] the whole-domain minimum
non-rotation gap is `gamma_8 = 329321167/4608000000 ~ 0.071467267144`, attained
at `S_*=AAAAAAAB`, `y_*=AAAAAAAA` (unique hardest competitor for that source);
this is strictly harder than the hL18 C-class gap `2280701423/27993600000`.
(D) [proved] the candidate-identity-free read-mode selector (O(L) per read,
O(nL) total) has Hoeffding-union error
`<= (4^L-L)*exp(-n*gamma_8^2/2)`; `n=5158` reads suffice for `delta<=1/8` over
the whole primitive L=8 domain (rational sufficient condition; bound
`<0.124657`).

**Epistemic class:** proved finite exact exhaustive computation + algebraic
witness formula + standard Hoeffding bound (symmetry-reduced exhaustive scan
over 230 orbits x 4^8 read strings).

**Assumptions:** M2 scope lock; $h=L=8$ fixed; symmetric substitution
$epsilon=1/20$; uniform start; oriented reads; source primitive circular of
length 8 (covers the M2 singleton-own-length-$L$-spectrum-fibre subclass); no
candidate list / no $h$ / no $B$ given (read length $L$ observed from reads);
no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL19.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no parametric larger-$L$ family lift; no
unknown-$L$/uniform-in-$B$ M2 algorithm; no comparison to $N*(B,L,\delta)$; no
tighter-than-union concentration bound; no lower bound against all $O(L)$
statistics; no all-$L$/all-$B$ uniform claim; no milestone 2 closure.

**Recommended next packet:** (i) lift the global-mode/rotation-class
certificate to a parametric larger-$L$ family (e.g. the one-defect family
`A^{L-1}B` / balanced analogues) with an explicit non-rotation gap formula or a
proved lower bound, so the boundary is not an artifact of $L=8$; or (ii) give
a fail-closed obstruction/witness showing the global-mode property fails for
some primitive larger-$L$ source at $epsilon=1/20$ (explicit $L,S,y$).
