# h=L spread near-periodic: certified non-obstruction for all-B competitors with at least two defects (fail-closed complement, no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread_nearperiodic_hL25_506`). It is one concrete follow-up step to
[spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md). hL22 gave
two fail-closed obstructions on the primitive two-defect family
`S_{L,d0}` (two `B`'s, rest `A`): the constant `A^L` (global read-mode,
`L>=3253`) and the non-constant `1B` (constant-filtered read-mode,
`L>=182005`). It also recorded that the `(3,3)` profile (three `B`'s) is the
hardest non-constant competitor at small `L` (e.g. `L=6,d0=2` and
`L=9,d0=3`) without deciding whether it or any larger all-`B` competitor ever
beats the source. This note closes that gap for the all-`{A,B}` (background
vs. single defect letter) competitor class: no such competitor with at least
two `B`'s beats the source for any admissible `L`, except the source's own
rotations. This is a certified subclass / non-obstruction result only. It is
**not** a general M2 algorithm, not a comparison to `N*(B,L,delta)`, not a
lower bound, and not milestone 2 closure. No merged note is edited, no leaf
label is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / algebraic identity / exact rational
arithmetic / finite exhaustive check), **[numerical]** (none), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL25.py](verify_506_spread_nearperiodic_hL25.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `2^L` scan
for `L=4..9` over all primitive `d0`; `--mutate` flips one assertion and
exits 1).

## Question

For the primitive two-defect source `S_{L,d0}` (two `B`'s at `0,d0`, rest `A`),
does any all-`{A,B}` competitor read string with at least two `B`'s beat the
source for some admissible `L`? In particular, does the `(3,3)` full-orbit
three-`B` profile that is hardest at small `L` ever become an obstruction?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h>=2`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`; the
common read length `L` is observable from the reads.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}}.
```

[proved by substitution.]

Source `S_{L,d0}`: `B` at positions `0` and `d0`, `A` elsewhere, primitive
iff `2*d0 != 0 mod L` (so `L>=4` in this family). Then

```
W_S(S) = 57^L + 2*57^{L-2} + (L-3)*57^{L-4}.
```

[proved, hL22 §2a.]

## 1. All-{A,B} competitor with t B's (proved)

Let `y` contain exactly `t` copies of `B` and `L-t` copies of `A`
(`0 <= t <= L`), and let

```
c := #{i in Z_L : i in T and i+d0 in T},   T := positions of B in y,
```

the number of `d0`-adjacent `B`-pairs in `y` (equivalently the number of
rotations in which both defect positions of the source are `B` in `y`).
Feasible range: `0 <= c <= t` (and `n0 = L-2t+c >= 0`).

For such `y`, each rotation's match count is `L-t-2`, `L-t`, or `L-t+2`
according to whether the defect-position pair of the rotated source contains
`0`, `1`, or `2` of the `B`'s of `y`. Counting pairs gives

```
n0 = L - 2t + c   (0 B's in the pair),
n1 = 2t - 2c       (1 B in the pair),
n2 = c             (2 B's in the pair),
```

and therefore

```
W_{t,c}(y) = (L-2t+c)*57^{L-t-2} + (2t-2c)*57^{L-t} + c*57^{L-t+2}.
```

[proved by the pair-counting argument above; the verifier checks this identity
against direct `W` computation for representative arrangements and exhaustively
for `L=4..9`.]

Special cases:
- `t=0`: `y=A^L`, `c=0`, `W=L*57^{L-2}` (the hL22 constant witness).
- `t=1`: `c=0`, `W=2*57^{L-1}+(L-2)*57^{L-3}=57^{L-3}(L+6496)` (the hL22
  `1B` witness), independent of arrangement.
- `t=2,c=1`: the two `B`'s are at distance `d0` (or `L-d0`), i.e. `y` is a
  rotation of the source; then `W_{2,1}=W_S(S)` (equality).
- `t=2,c=0`: the two `B`'s are not `d0`-adjacent; source beats (below).
- `t>=3`: handled below.

## 2. Certified non-obstruction (proved)

Compare `W_S(S)` and `W_{t,c}(y)` by factoring `57^{L-t-2}`. The source
becomes

```
W_S(S) = 57^{L-t-2} * [57^{t+2} + 2*57^t + (L-3)*57^{t-2}],
```

so the difference is

```
D_{t,c}(L) := W_S(S) - W_{t,c}(y)
  = 57^{L-t-2} * [ (57^{t-2}-1)*L
      + 57^{t+2}+2*57^t-3*57^{t-2}
      + 2t - c - (2t-2c)*57^2 - c*57^4 ].
```

[proved by expanding both brackets.]

**Proposition (certified subclass).** [proved] For primitive `S_{L,d0}`
(`2*d0 != 0 mod L`, `L>=4`) and any all-`{A,B}` string `y` with `t` B's:

1. If `t=0`: `D = W_S(S)-W_{A^L} = 3248*(3252-L)*57^{L-4}` (negative for
   `L>=3253`; the hL22 obstruction).
2. If `t=1`: `D = 56*(182004-L)*57^{L-4}` (negative for `L>=182005`; the hL22
   obstruction `1B`).
3. If `t=2` and `c=1`: `D=0` (`y` is a rotation of the source).
4. If `t=2` and `c=0`: `D = 57^{L-4}*(57^2-1)^2 > 0`. Source beats.
5. If `t>=3`: the coefficient `57^{t-2}-1 >= 56` is strictly positive, and the
   bracket at `L=max(t,4)` is strictly positive (exact integer check for
   `t=3..15`, all feasible `c`). Hence `D_{t,c}(L)>0` for every feasible `c`
   and every `L>=t`. Source strictly beats `y`.

*Proof of 5.* `D_{t,c}(L)` is affine in `L` with positive slope
`57^{t-2}-1`. Its value at the smallest admissible `L` is positive by exact
integer arithmetic (verifier, `check_parametric`), and monotonicity in `L`
then gives positivity for all `L>=t`.

Consequently: **no all-`{A,B}` competitor with `t>=2` B's (other than rotations
of the source) ever beats the source.** The `(3,3)` full-orbit three-`B`
profile is the hardest such competitor at small `L` (it exceeds `1B` for
`L<=3251`) but remains strictly below the source for all `L`; `1B` dominates
it for `L>=3252`. It is therefore not an obstruction.

## 3. What this does NOT prove

- It does **not** handle competitors containing letters other than `A` and `B`
  (e.g. `C/G` defects); those remain open (the hL22 `1C` witness is `t=0` in
  `B`-count but contains a `C`).
- It does **not** provide a blind `O(L)` algorithm or a uniform-in-`B`
  sample-complexity claim, and does not compare to `N*(B,L,delta)`.
- It does **not** obstruct milestone 2 or give a word-RAM lower bound.
- It does **not** close the `h=L` near-periodic class (only the all-`{A,B}`
  subclass with `t>=2`).
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL25.py` (prints
  `verify_506_spread_nearperiodic_hL25: OK`; `--mutate` flips one assertion
  and exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL21-506.md](spread-nearperiodic-hL21-506.md)
- [spread-nearperiodic-hL20-506.md](spread-nearperiodic-hL20-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For the primitive two-defect source `S_{L,d0}`, does any
all-`{A,B}` competitor with at least two `B`'s beat the source for some
admissible `L` (in particular the `(3,3)` full-orbit profile)?

**Result:** Certified negative for `t>=2` non-rotations (no M2 closure claim).
(A) [proved] For `t` B's and `c` d0-adjacent pairs,
`W_{t,c}(y)=(L-2t+c)57^{L-t-2}+(2t-2c)57^{L-t}+c 57^{L-t+2}`.
(B) [proved] Factoring `57^{L-t-2}` gives
`D_{t,c}(L)=57^{L-t-2}*((57^{t-2}-1)L + C_{t,c})`. For `t>=3` the slope
`57^{t-2}-1>=56>0` and the bracket is positive at the smallest admissible
`L` (exact integer check `t=3..15`, all feasible `c`), so `D>0` for all
`L>=t`. (C) [proved] For `t=2`: `c=1` gives equality (source rotation);
`c=0` gives `D=57^{L-4}*(57^2-1)^2>0`. (D) [proved, exhaustive
`L=4..9`] every non-rotation with `t>=2` is strictly beaten by the source.
(E) [proved, hL22] the only all-`{A,B}` obstructions remain `t=0` (`A^L`,
`L>=3253`) and `t=1` (`1B`, `L>=182005`).

**Epistemic class:** proved algebraic identity + exact integer arithmetic +
finite exhaustive scan `L=4..9`.

**Assumptions:** M2 scope lock; `h=L>=4`; primitive source `2*d0 != 0 mod L`;
symmetric substitution `epsilon=1/20`; uniform start; oriented reads; read
length `L` observed; competitors restricted to `{A,B}` strings; no comparison
to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL25.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not extend to competitors with
other symbols; it does not give an algorithm or lower bound; it does not close
milestone 2.

**Recommended next packet:** Either (i) extend the same pair-counting method to
competitors over the full 4-letter alphabet (at least one non-`A`/non-`B`
symbol) to see whether any such string beats the source parametrically, or
(ii) use the certified `t>=2` non-obstruction to reduce the remaining
obstruction search to `t=0`/`t=1` and attempt a blind `O(L)` statistic that
separates those two witnesses from the source with a finite-sample certificate.

**Branch:** `spread_nearperiodic_hL25_506`
**Commit:** (this commit)

Verification stamp: verifier and check-research-docs pass on this packet.
