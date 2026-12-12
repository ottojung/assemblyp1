# Extend shared tag 5 to tier B at L = 410 (#506)

This note imports the independently audited tier-B extension into the
[long-read selector](long-read-branches-shared-verify-506.md#5-restated-composition).
It gives a larger unconditional home class at exactly 5% symmetric
substitution noise. The full #506 algorithm remains open.

## Producer and verifier

Keep the existing `R2-D` slot and certificate `(5, g, c, payload)`.
The sparse spectrum `c` and payload layout are those in
[shared verification §2.1](shared-verify-composition-506.md#21-certificate-format).
The branch producer and `check_5` both derive the tier from the input `L`
using this table. A certificate supplies neither a tier nor a threshold.

| Tier | Read length | Leader distance | Cap coefficient `a` | Fresh-read multiplier `b` | Pairwise distance test |
|---|---|---|---|---|---|
| A | `400 <= L < 410` | `ceil(L/4)` | `30000` | `6000` | `25d >= 8L-25` |
| B | `410 <= L < 4000` | `ceil(23L/100)` | `10^8` | `400000` | `100d >= 29L-100` |
| C | `4000 <= L` | `ceil(23L/100)` | `10^8` | `400000` | `50d >= 13L-50` |

For the middle-band slot, keep the selector's independent `U >= L` gate
and the branch's abstention below `L = 400`. Keep the shared envelope,
sparse-spectrum recomputation and all common payload checks. The tag's
header computes `Bcap = max(L, max{j : a j^4 u <= nL})` and checks
`ceil(6L/5) <= J <= min(Bcap, Kguard)` before the pairwise distance scan.
The existing fresh-read guard uses the selected row, `m' L >= b Bcap^3`.
The simulated-read check, integer purity test and block-majority rule
follow the existing branch interface. For `410 <= L < 1000`, changing
tiers selects **all** tier-B parameters in both producer and verifier.

## Transfer to the selector

[Theorem 3.4 of the low-distance final note](r2-low-distance-final-506.md#32-tier-b-from-l410)
supplies the decoder and candidate-versus-truth gap with this table.
The [independent audit](r2-low-distance-final-audit-506.md) §3 checks the
sharper tier-B duplicate tail `m q2 <= 2^-9` and the gap at `L = 410`.
The duplicate bound is part of the completeness proof. The candidate-only
gap supplies soundness at every benchmark truth of length at most `B`,
including outside the middle band, when the branch is run.

The definition-V transfer in
[shared verification §3.2](shared-verify-composition-506.md#32-acceptance)
applies to the same tag. For completeness, the emitted correct word
carries its sparse spectrum and passes the matching tier check and common
envelope. For soundness, any incorrect word from this producer that passes
the shared verifier has passed that same tier check, an event bounded by
the branch's soundness theorem.

The worst-case work proof also transfers. Whenever the pairwise distance
scan is reached, `Bcap >= J >= ceil(6L/5) > L`, so
`Bcap^4 <= nL/(a u) <= n^2` under the `n >= L` guard. Therefore
`J^2 L <= nL`. All other payload scans use the prior header bounds, such
as `m' J <= n_b`, and keep their prior costs. Tier selection and the
fixed integer multipliers fit the same bounded-word arithmetic.

Keep `C_0 = 10^13` and `c_q = 1.4 * 10^13` for tag 5 and use
`N_q = ceil(a B^4 (u+1)/L)` with the selected row. The selector's
`u = ti+4`, dispatch constants `G = 10^9` and `G_= = 10^5`, call order and
count all carry over. In the retuned range the new coefficient `10^8` is
already used by the other rows. At `t >= 3`, `u+1 <= t+6 <= 3t`, so even
allowing a factor of two for the ceiling, this fits the common
`G B^4 t/L` envelope in the home class. The long-read selector's Lemma 5.1
therefore still gives both the `N_q` and the `C_0 N*` budgets at
`n >= 2^4148 N*(B,L,delta)`. The union bound and the total input-linear
work use the same number of calls, so the final sample factor is still
`2^4149`.

## Coverage and a strict witness

Let `H_gamma3'` be the subset of `R2` that passes the row's pairwise
distance test for `d = dmin(S)`. The union in the long-read selector's
Theorem 5.2 gains exactly the following parameter band inside `R2`.

```
410 <= L < 1000,  (29/100)L - 1 <= dmin(S) < (8/25)L - 1
```

The thresholds agree outside this interval of lengths. Inside it, the
new threshold is lower, and the other scheduled home classes do not
cover that band. In particular `W_band` requires `dmin(S) >= (2/5)L-1`.

This band contains a truth of the benchmark. The
[finite verifier](verify_506_r2_tier_b_shared_retune.py) constructs a
synthetic circular word of length `h = 492` at `L = 410`. Its first 246
symbols are deterministic hash residues in `{0,1,2,3}`. The second half
copies the first with 74 evenly distributed symbols incremented modulo 4.
Exact circular-window distances give `dmin(S) = 123` at offset 246,
whereas the old and new integer minima are 131 and 118 respectively.
The verifier also checks `6L <= 5h`, `h < K`, and that all 492 circular
`(L-1)`-windows are distinct. A nontrivial period would repeat a window.
The length-`L` spectrum therefore defines a single directed cycle on
these distinct overlapping vertices, which forces a unique spelling
up to rotation. Thus this example lies in `R2`, is primitive and has
singleton own-length fibre.

## Remaining obligations

Replace only the `X8'` residual in the
[conditional completion](long-read-branches-shared-verify-506.md#53-exact-conditional-completion-and-remaining-opens)
by the following subset of `R2`.

```
{400 <= L < 410,  dmin < (8/25)L - 1}
union {410 <= L < 4000, dmin < (29/100)L - 1}
union {4000 <= L, dmin < (13/50)L - 1}
```

The low-distance `F_L` and `(C1)` cases, `LOW-D`, `LOW-D-C1` and
`LOW-ML'-ALG` remain open in their original unresolved scopes.
The `X7'`, `X9'` and `X10'` residuals still require their own
completeness and soundness proofs. The transfer above imports the audited
statistical arguments. The companion script checks the finite dispatch
boundary and arithmetic, and establishes the concrete witness.
