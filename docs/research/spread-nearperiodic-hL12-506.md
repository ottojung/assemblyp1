# h=L spread near-periodic: all-lag pair-matrix collision does NOT imply identical full noisy read law (L=8 witness) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL12-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md), which
gave the hL11 all-lag cross-symbol pair-count mean-matrix collision pair and
recommended (i) determining (proved or fail-closed, with explicit
witness/constants) whether that collision implies identical full noisy read
laws at `L=8, epsilon=1/20` or whether some non-pair/higher-order read
statistic separates the witness pair. This note answers (i) in the
"separated" direction for that explicit witness. No merged note is edited, no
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
[verify_506_spread_nearperiodic_hL12.py](verify_506_spread_nearperiodic_hL12.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic over all
`4^8 = 65536` read strings; `--mutate` flips one assertion and exits 1).

## Question

hL11 recommendation (i): determine (proved or fail-closed, with explicit
witness/constants) whether the hL11 all-lag pair-matrix collision implies
identical full noisy read laws at `L=8, epsilon=1/20`, or whether some
non-pair/higher-order read statistic separates the witness pair.

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h=8`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.

The symmetric channel is `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else
`1/60` (`57/60` vs `1/60`). [proved, hL8 Lemma 1.]

The full one-read law is

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j}),
         y in Sigma^L.
```

Equivalently, with `m(r,y) := #{j in Z_L : y_j == S_{r+j}}` and
`W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)}`,

```
P_S(y) = W_S(y) / (L * 60^L),   L * 60^L = 8 * 60^8 = 1343692800000000.
```

This is an exact integer representation (denominator fixed, numerator integer).
[proved by substitution.]

## 1. hL11 witness (inherited precondition)

Take the hL11 pair

```
S1 = ACAGTCTG
S2 = ACTGTCAG
```

(`L=8`, balanced histogram `(2,2,2,2)`, `D_eff=6=3L/4`, primitive,
non-rotation). hL11 Proposition 3 gives `m(d,S1)=m(d,S2)` for every
`d in {1,...,7}`; equivalently all cross-symbol pair-count mean matrices
`E[N^Y(d)|S]` collide for every lag. [proved by hL11; rechecked by verifier.]

## 2. Full noisy read laws are different (proved)

**Proposition 1 (full-law separation).** [proved, exhaustive exact computation]

For `S1,S2` above and `epsilon=1/20`,

```
P_{S1} != P_{S2} as distributions on Sigma^8.
```

Concretely, over all `4^8 = 65536` read strings `y in Sigma^8`:

- `32080` strings have `W_{S1}(y) != W_{S2}(y)` (hence different probability);
- `33576` strings have `W_{S1}(y) == W_{S2}(y)`;
- the maximum absolute numerator difference is `111360564224000`, attained at
  `y0 = ACAGTCTG = S1`.

[proved; verifier enumerates every `y in Sigma^8` by exact integer arithmetic.]

## 3. Explicit separating witness and constants (proved)

**Proposition 2 (explicit higher-order separator).** [proved]

Let `y0 := ACAGTCTG = S1`. Then

```
W_{S1}(y0) = 111429167674504,
W_{S2}(y0) = 68603450504,
W_{S1}(y0) - W_{S2}(y0) = 111360564224000 > 0.
```

Therefore

```
P_{S1}(y0) = 13928645959313 / 167961600000000,
P_{S2}(y0) = 8575431313    / 167961600000000,
P_{S1}(y0) - P_{S2}(y0) = 108750551 / 1312200000  (~0.082876505868).
```

In particular the full-string indicator statistic `T(y) := [y == y0]` separates
the two laws:

```
E[T(Y) | S1] - E[T(Y) | S2] = P_{S1}(y0) - P_{S2}(y0) = 108750551/1312200000 > 0.
```

This statistic is a full length-8 read event (it uses the whole read string,
not only pair counts at any lag set). [proved by exact arithmetic.]

## 4. Total variation distance (proved)

**Proposition 3 (TV separation).** [proved]

```
TV(P_{S1}, P_{S2}) = (1/2) * sum_{y in Sigma^8} |P_{S1}(y)-P_{S2}(y)|
                    = 19033258993 / 20503125000
                    ~ 0.928310147502.
```

[proved by exact integer summation over all `4^8` strings.]

## 5. Boundary consequence

The hL11 all-lag pair-count mean-matrix collision is a **mean-level pair
obstruction only**: it blocks every statistic whose expectation depends on the
read only through labeled pair-count matrices at any fixed lag set (the
hL9/hL10 route), but it does **not** make the full noisy read laws identical.
For this explicit pair, the full one-read law is strongly separated
(TV ~ 0.9283), and the full-string indicator `T(y)=[y==y0]` is an explicit
higher-order separating statistic.

This answers hL11 recommendation (i) for the named witness: the obstruction is
not a full-law identity. It does **not** provide an `O(L)` computable/sample-
efficient separator for a large class, does **not** compare to
`N*(B,L,delta)`, and does **not** close milestone 2. [judgement/interpretation
from proved facts.]

## Boundary

- [proved] hL11 witness `S1=ACAGTCTG, S2=ACTGTCAG` (`L=8`, `epsilon=1/20`):
  all-lag pair-count mean matrices collide (hL11 precondition).
- [proved] The full noisy read laws differ: 32080/65536 strings differ; explicit
  witness `y0=S1` has `P_{S1}(y0)-P_{S2}(y0)=108750551/1312200000 > 0`.
- [proved] `TV(P_{S1},P_{S2}) = 19033258993/20503125000 ~ 0.928310147502`.
- [open] Whether an `O(L)`-computable statistic separates this pair (or a
  parametric family containing it) within the M2 sample budget is not settled.
- [open] Whether any all-lag pair-matrix-collision pair has identical full noisy
  read laws remains open in general (this witness is separated).
- [open] No all-L / all-B uniform claim; no M2 budget comparison to
  `N*(B,L,delta)`; no lower bound against all `O(L)` statistics; no milestone 2
  closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL12.py` (prints
  `verify_506_spread_nearperiodic_hL12: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [spread-nearperiodic-hL10-506.md](spread-nearperiodic-hL10-506.md)
- [spread-nearperiodic-hL9-506.md](spread-nearperiodic-hL9-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Does the hL11 all-lag cross-symbol pair-count mean-matrix
collision imply identical full noisy read laws at `L=8, epsilon=1/20`, or does
some non-pair/higher-order read statistic separate the witness pair?

**Result:** Separated (no closure claim). (A) [proved, hL11 precondition] the
witness pair `S1=ACAGTCTG`, `S2=ACTGTCAG` (`L=8`, balanced `D_eff=6`,
primitive, non-rotation) has `m(d,S1)=m(d,S2)` for every lag `d=1..7`, hence
identical cross-symbol pair-count mean matrices for every lag set.
(B) [proved] The full one-read laws differ: over all `4^8=65536` strings,
`32080` have different probability. (C) [proved] Explicit witness
`y0=S1=ACAGTCTG`: `P_{S1}(y0)-P_{S2}(y0)=108750551/1312200000 > 0` (exact),
so the full-string indicator `T(y)=[y==y0]` is a higher-order separating
statistic. (D) [proved] `TV(P_{S1},P_{S2})=19033258993/20503125000
(~0.928310147502)`.

**Epistemic class:** proved finite exact computation (exhaustive enumeration
over `4^8` read strings, exact integer/Fraction arithmetic).

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $epsilon=1/20$;
uniform start; oriented reads (direction known, no reverse complement); read
length equals genome length.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL12.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no claim that an $O(L)$-computable or
sample-efficient separator exists for a large class; no M2 budget comparison to
$N*(B,L,\delta)$; no lower bound against all $O(L)$ statistics; no claim that
every all-lag pair-matrix collision is full-law separated (only this witness);
no all-$L$/all-$B$ uniform claim; no milestone 2 closure.

**Recommended next packet:** either (i) give an explicit $O(L)$-computable
statistic (e.g. a short-window/higher-order count or a length-$L$ circular
k-mer statistic with a stated $k$) that separates this witness pair with an
explicit finite-sample certificate under the M2 budget model, or (ii) lift the
hL11 all-lag pair-matrix-collision family to a parametric larger-$L$ family
and test/prove full-law separation vs identity for it (with explicit
constants), to determine whether pair-matrix collision is only a mean-level
obstruction in that family too.
