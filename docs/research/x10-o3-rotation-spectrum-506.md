# O3 at 5% noise — rotation classification by lag and spectrum

Analytical proof, pending independent audit. This resolves the binary
rotational subcase of the `c = 2`, `G >= L` normal form in
[#506](https://github.com/ottojung/assemblyp1/issues/506). The general
non-rotation case and O3 remain open.

## 1. Setting and result

Use the [two-arc normal form](x10-o3-c2-506.md). Let `m >= L`,
`5m < 6L`, `h = m-L`, `1 <= d <= h` and `G = m-d >= L`.
Write `p` for a binary periodic word of least positive period `q | d`,
and `p[:b]` for its length-`b` prefix. Put
`w = p[:m]`, `P = p[:G]`, and `v = w[G:m]).
Compare the circular words `S = w v z = p[:m+d] z` and `T = w w`.
The gap `z` is an anagram of `P`. As in
[the lag-fibre note](x10-o3-lagfib-506.md), write
`D_s = n11(S,s) - n11(T,s)` and call `z` lag-valid when
`D_s = 0` for every `1 <= s < L`.
We use left rotations, so `rot_k(P) = P[k:] P[:k]`.

**Theorem.** For every `z = rot_k(P)` in this setting, lag-validity
is equivalent to equality of the length-`L` spectra of `S` and `T`.
The valid rotation offsets are exactly these.

- If `q | m`, they are the offsets `k` divisible by `q`. In this case
  the gap word is `P`.
- If `q ∤ m`, write `rho = m mod q`, set
  `Delta_i = p[i+rho] - p[i]`, and define
  `a = min {i >= 0 : Delta_i != 0}` and
  `b = min {i >= 1 : Delta_{-i} != 0}`.
  Exactly one of `k, G-k` must be divisible by `q`. If `c` is that
  divisible member, validity is equivalent to `c <= G-L+a+b`.

In the second case `a+b <= q`, since `a` is the first index of
nonzero `Delta` in `[0,q)` and `q-b` is the last. Consequently
`c <= h-d+q <= h`, and `G > 5h`, so any valid `c` is
`min(k,G-k)`. This proves the balanced interval of valid offsets
previously observed in the [finite scans](x10-o3-lagfib-506.md#32-exact-scan-computed-finite-range).

In particular, no lag-valid rotational gap gives an admissible primitive
singleton-fibre truth in this normal form. The equal spectrum of `T` would
force `T` to be a rotation of `S`, but `T` has period `m < 2m`.

## 2. A mismatch identity for arbitrary gaps

Let `M_X(s)` count positions of a circular word `X` at which the
letters at distance `s` differ. Equal numbers of ones in `S,T` give
`M_S(s)-M_T(s) = -2D_s`. Write `[x != y]` for a mismatch.
For any integer `j` with `q | j` and `0 <= 2j <= G`, put
`s = G-j` and `r_i = G-j+i`. Then

```text
M_S(s) - M_T(s)
  = 2 sum_{j <= t < G-j} [p[t] != z[t]]
    + sum_{0 <= i < j} (
        [p[i] != z[i]] + [z[i] != z[r_i]]
        + [z[r_i] != p[r_i]] - [p[i] != p[r_i]]).
```

Each summand on the second line is nonnegative by the triangle inequality.
In particular, equality forces the entire interior gap `z[j:G-j]`
to agree with `P[j:G-j]`. This identity for mismatch counts holds for
any alphabet and any gap, including a gap whose letter counts differ from
those of `P`.

**Proof.** Set `U = m+d`, `N = 2m` and `t_0 = m-s = d+j`.
The word `S` starts with a prefix of `p` of length `U`. The four
intervals of starting positions for the lag give the following counts.
Write `A = sum_{x=0}^{q-1} [p[x] != p[x+rho]]`.

| Starting position in `S` | Mismatch count |
| --- | --- |
| `0 <= x < U-s = d+t_0` | `(d+t_0) A / q` |
| `x = U-s+t`, `0 <= t < G-j` | `sum [p[t] != z[t]]` |
| `x = U+i`, `0 <= i < j` | `sum [z[i] != z[G-j+i]]` |
| `x = U+t`, `j <= t < G` | `sum [z[t] != p[t]]` |

For the second row, `U-s = 2d+j` is a multiple of `q`. For the last
row the target wraps to `t-j`, which has phase `t`. The first row uses
`s mod q = rho`. In each copy of `w` in `T`, the noncrossing interval is
`[0,t_0)` and the crossing interval is `[t_0,m)`. The first interval has
`t_0 A/q` mismatches and the second has zero, since its target phase
is `x+s-m = x-t_0`. Thus `M_T(s)=2t_0 A/q`. Subtracting leaves
`-j A/q` in addition to the three gap sums. Since
`p[r_i]=p[i+rho]` and `q | j`, this is precisely the final sum of
direct endpoint mismatch costs in the identity.

Choose `j = q(floor((G-L)/q)+1)`, the smallest multiple of `q`
strictly above `G-L`. Then `j <= G-L+q <= h`, so `s=G-j` is a
valid lag and `G-2j > 3h >= 3q`. If `q | m`, every direct endpoint
cost in the identity is zero. Equality implies each of the three legs
has zero cost, and the interior is fixed, so `z=P`. This applies to
arbitrary gaps. For rotations, `z=P` holds exactly when `q | k`,
because `P` has circular period `q` in this case.

Now let `q ∤ m`. For a rotation, `z[t]=p[t+k]` before the cut at
`G-k`, and `z[t]=p[t+k-G]` after it. At least one of these pieces
meets `[j,G-j)` in `q` consecutive positions. If neither shift is
divisible by `q`, the least-period hypothesis guarantees a mismatch on
that full period. The identity gives `D_s < 0`. This proves
`ROT-CLS-(1)` also when `q ∤ m`. For `h < 2d`, choosing `j=d`
also works and yields the corrected sign and strictness at the lag
`s=G-d` from [the preceding packet](x10-o3-rotcls3-506.md).
The signed edge weights found there are consistent with this proof,
which applies the triangle inequality on letters.

## 3. The two matching phases and their first visible interaction

Suppose `q ∤ m` and exactly one member `c` of `{k,G-k}` is
divisible by `q`. Then, up to rotation, `S` is the concatenation of
two prefixes of `p` of lengths `2m-ell` and `ell = G-c`. When
`q | k`, move the final length-`k` prefix of `S` to the front.
It joins `p[:m+d]` without a phase change, and the second prefix is
`p[k:G] = p[:G-k]`. When `q | (G-k)`, the initial piece of the
rotated gap, `p[k:G]`, continues the phase of `p[:m+d]` because
`k mod q = m mod q`. The last piece is `p[:k]`. In both cases the
two run lengths are congruent to `m` modulo `q`.

Here is an exact window identity for this two-prefix form. It also
explains why counting proposed junction words separately can fail when
those words coincide. Use coordinates in which the short run is
`[0,ell)`, and define four sequences on the integer line.

| Sequence | `x < 0` | `0 <= x < ell` | `x >= ell` |
| --- | --- | --- | --- |
| `F11` | `p[x+rho]` | `p[x]` | `p[x-ell]` |
| `F10` | `p[x+rho]` | `p[x]` | `p[x]` |
| `F01` | `p[x]` | `p[x]` | `p[x-ell]` |
| `F00` | `p[x]` | `p[x]` | `p[x]` |

For a function `f` of length-`W` words, let `f(Fab,x)` evaluate
it on that sequence's window starting at `x`. For `1 <= W <= m`,
the difference of the sums of `f` over circular starts in `S`
and `T` is

```text
sum_{ell-W+1 <= x < 0}
    (f(F11,x) - f(F10,x) - f(F01,x) + f(F00,x)).
```

**Proof.** For a run of length `n`, first tally on the unbroken
periodic prefix the starts `[0,n-W+1)`, interpreting a prefix sum at
a negative endpoint as minus the sum from that endpoint to zero.
Add the `W-1` virtual starts immediately before the next junction,
counted as if they saw only that junction. This tally depends on the
two lengths only through the sum of the unbroken prefix counts.
The two junction tallies are identical to those of `T`, since
`n mod q = rho). The signed periodic prefix counts also sum to
the same counts as in `T`: each endpoint `n-W+1` is congruent
to `m-W+1` modulo `q` and the two endpoints have sum
`2(m-W+1)`. Extending a signed periodic prefix sum by `q`
always adds the same complete period, even across zero.

The tally is exact for `T` and would be exact for `S` if every
window crossed at most one junction. The long run has length at least
`m`, so a window can cross two junctions only in the order shown in
the table. Those starts are exactly `ell-W+1 <= x < 0`.
For each, the tally evaluated the corresponding real start with
`F10` instead of `F11`; it also added the fictitious negative start
of the short run with `F01` and subtracted it with `F00`.
The displayed correction removes these terms and adds the real window.

When `W <= ell+a+b`, no such window reaches both a position
`x <= -b` with the first phase difference and a position
`x >= ell+a` with the second. The distance between such positions
is at least `ell+a+b`, whereas a length-`W` window spans `W-1`.
The correction cancels separately at every start, for every `f`.
Taking the indicator of each length-`W` word proves spectrum equality.

At `W = ell+a+b+1 <= L`, there is exactly one window that sees both
differences, starting at `-b` and ending at `ell+a`. For the
indicator that both endpoints are ones, its correction is
`-Delta_{-b} Delta_a != 0`; all other windows cancel. This yields
`D_{ell+a+b} != 0`. Therefore at the requested `L`, either
`L <= ell+a+b` and the spectra coincide, or that first separating lag
lies below `L`. This proves the theorem.

## 4. Scope and verification

The proof removes both rotational obstacles identified in
[the lag-fibre note](x10-o3-lagfib-506.md) and gives the first separating
lag even if a proposed fixed lag such as `L-1` happens to vanish.
It does not classify arbitrary anagrams in the `q ∤ m` case.
The mismatch identity does fix their middle interval and imposes a
shortest-path constraint on each pair of boundary letters. These are
necessary conditions for attacking the non-rotation spectrum step.
No new estimator, Lean theorem, or #506 milestone is claimed.

Run [the exact finite check](verify_506_x10_o3_rotation_spectrum.py) with
`python3 docs/research/verify_506_x10_o3_rotation_spectrum.py`.
It compares the identities with direct circular counts and does not serve
as the proof of the unbounded statements.
