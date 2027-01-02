# h=L spread near-periodic: certified non-obstruction for competitors with at least two B's over the full 4-letter alphabet (fail-closed complement, no closure) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`spread_nearperiodic_hL26_506`). It is one concrete follow-up step to
[spread-nearperiodic-hL25-506.md](spread-nearperiodic-hL25-506.md). hL25
certified that no all-`{A,B}` competitor with at least two `B`'s beats the
primitive two-defect source `S_{L,d0}`, but explicitly left open competitors
containing letters other than `A` and `B` (e.g. `C`/`G` defects). This note
closes that gap for the `t>=2` (B-count) subclass: no competitor over the
full 4-letter alphabet with at least two `B`'s beats the source for any
admissible `L`, except rotations of the source. It is a certified subclass /
non-obstruction result only. It is **not** a general M2 algorithm, not a
comparison to `N*(B,L,delta)`, not a lower bound, and not milestone 2
closure. No merged note is edited, no leaf label is changed, and milestone 2
is not claimed.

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
[verify_506_spread_nearperiodic_hL26.py](verify_506_spread_nearperiodic_hL26.py)
(stdlib only; `python3 -I`; exact integer arithmetic; exhaustive `4^L` scan
for `L=4..8` over all primitive `d0` and all `4^L` read strings, retaining
those with at least two `B`'s; `--mutate` flips one assertion and exits 1).

## Question

For the primitive two-defect source `S_{L,d0}` (two `B`'s at `0,d0`, rest
`A`), does any read string over the full alphabet `{A,B,C,G}` (encoded as
`{0,1,2,3}`) that contains at least two `B`'s beat the source for some
admissible `L` (in particular when `C`/`G` defects are also present)? This is
the mixed-alphabet gap left open by hL25.

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}` encoded as `{0,1,2,3}` with `A=0`, `B=1`,
`C/G=2/3`; `|Sigma|=q=4`; circular strings of length `L=h>=4`. A read is
`Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric substitution
`epsilon=1/20`. The estimator receives neither `h` nor `B`; the common read
length `L` is observable from the reads.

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
W_S(S) = 57^L + 2*57^(L-2) + (L-3)*57^(L-4).
```

[proved, hL22 §2a.]

## 1. Partition by mixed defect count (proved)

For a read string `y`, let
- `t := #{j : y_j == B}` (B-count),
- `u := #{j : y_j in {C,G}}` (other non-A count),
- `k := t + u` (total non-A count).

We consider the subclass `t >= 2`. Two sub-cases.

### 1a. `u = 0` (all-{A,B} competitors)

This is exactly the hL25 setting. Write `y` with `t` B's and `L-t` A's, and
let `c := #{i : i in T and i+d0 in T}` be the number of `d0`-adjacent
B-pairs (rotations in which both defect positions of the source are `B`).
Feasible `0 <= c <= t`. Then (hL25 §1)

```
W_{t,c}(y) = (L-2t+c)*57^(L-t-2) + (2t-2c)*57^(L-t) + c*57^(L-t+2),
```

and

```
D_{t,c}(L) := W_S(S) - W_{t,c}(y)
  = 57^(L-t-2) * [ (57^(t-2)-1)*L
      + 57^(t+2)+2*57^t-3*57^(t-2)
      + 2t - c - (2t-2c)*57^2 - c*57^4 ].
```

[proved, hL25 §1-§2.]

Certified non-obstruction (hL25 Proposition):
- `t=2, c=1`: `D=0`; `y` is a rotation of the source (not a competitor).
- `t=2, c=0`: `D = 57^(L-4)*(57^2-1)^2 > 0`. Source beats.
- `t>=3`: slope `57^(t-2)-1 >= 56 > 0` and the bracket is positive at the
  smallest admissible `L` (exact integer check `t=3..15`, all feasible `c`);
  monotonicity in `L` then gives `D>0` for all `L>=t`. Source beats.

### 1b. `u >= 1` (mixed competitors, at least one `C`/`G`)

Then `k = t + u >= 3`. hL24 §2 gives a universal upper bound independent of
arrangement and of the letter mix: for any `y` with `k>=3` non-A positions
(and `k <= L-2`),

```
W_S(y) <= 57^(L-5) * (3*57^4 + (L-3)),
```

because concentrating the total `T <= 4k` into as many `4`s as possible is
maximised at `k=3`, and the resulting expression is decreasing in `k`. The
gap to the source is

```
W_S(S) - 57^(L-5)*(3*57^4 + L - 3)
  = 57^(L-5) * [ 54*57^4 + 2*57^3 + 56*(L-3) ] > 0
```

for every `L >= 5`. [proved, hL24 §2.]

For `k >= L-1` (at most one `A`), hL24 §5 gives the weaker but sufficient
bounds `W_S(y) <= L*57^3` (`k=L-1`) or `W_S(y) <= L*57^2` (`k=L`), both
strictly below `W_S(S) >= 57^L` for all `L >= 4`. [proved, hL24 §5.]

For `L = 4`, the universal bound requires `L >= 5`; the `L=4` case is
covered by the exhaustive scan (§3).

## 2. Certified non-obstruction (proved)

**Proposition (certified subclass, full alphabet).** [proved] For primitive
`S_{L,d0}` (`2*d0 != 0 mod L`, `L>=4`) and any read string `y` over
`{A,B,C,G}` with `t >= 2` B's:

- If `y` is a rotation of `S_{L,d0}` (which forces `t=2`, `u=0`, and the two
  `B`'s `d0`-adjacent, `c=1`), then `W_S(y)=W_S(S)` (equality, expected).
- Otherwise `W_S(y) < W_S(S)` strictly.

*Proof.* If `u=0`, apply hL25 (§1a): `t=2,c=0` gives `D>0`; `t>=3` gives
`D_{t,c}>0` for all feasible `c`. If `u>=1`, then `k>=3`; apply hL24 §2
for `L>=5` (`k<=L-2`) or hL24 §5 for `k>=L-1`; `L=4` by exhaustive scan.
In all cases the non-rotation competitor is strictly below the source. []

Consequently: **no competitor with at least two `B`'s (other than rotations of
the source) ever beats the source, over the full 4-letter alphabet.** The
hL25 all-`{A,B}` result is thereby extended to mixed `C`/`G` defects without
new obstruction. The `(3,3)` full-orbit three-`B` profile and any profile with
`t>=2` plus `C`/`G` defects are all strictly below the source.

## 3. Exhaustive small-L confirmation (proved, finite)

For `L = 4..8` and every primitive `d0` (`2*d0 != L`), exhaustive enumeration
over all `4^L` read strings confirms that every non-rotation string with
`t >= 2` B's has strictly smaller exact read law than the source. This covers
in particular the `L=4` cases excluded from the universal bound and all mixed
arrangements at small `L`. [proved by exhaustive computation; verifier
`check_exhaustive_small`.]

## 4. What this does NOT prove

- It does **not** handle competitors with fewer than two `B`'s (`t=0` or
  `t=1`). Those remain governed by hL22/hL24:
  - `t=0`: constant `A^L` obstructs for `L>=3253`; `1C`/`1G` constants are
    far below; mixed constants `C^L/G^L` have `W=L`.
  - `t=1`: `1B` obstructs for `L>=182005`; `1C`/`1G` obstruct for
    `L>=188503` but are dominated by `1B`.
- It does **not** provide a blind `O(L)` algorithm or a uniform-in-`B` sample
  complexity claim, and does not compare to `N*(B,L,delta)`.
- It does **not** obstruct milestone 2 or give a word-RAM lower bound.
- It does **not** close the `h=L` near-periodic class (only the `t>=2`
  subclass).
- No other noise rate.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL26.py` (prints
  `verify_506_spread_nearperiodic_hL26: OK`; `--mutate` flips one assertion
  and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL25-506.md](spread-nearperiodic-hL25-506.md)
- [spread-nearperiodic-hL24-506.md](spread-nearperiodic-hL24-506.md)
- [spread-nearperiodic-hL23-506.md](spread-nearperiodic-hL23-506.md)
- [spread-nearperiodic-hL22-506.md](spread-nearperiodic-hL22-506.md)
- [spread-nearperiodic-hL21-506.md](spread-nearperiodic-hL21-506.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For the primitive two-defect source `S_{L,d0}`, does any competitor
over the full 4-letter alphabet with at least two `B`'s beat the source for
some admissible `L` (the mixed-alphabet gap left open by hL25)?

**Result:** Certified negative for `t>=2` non-rotations (no M2 closure claim).
(A) [proved, hL25] For `u=0`: `t=2,c=0` gives
`D=57^(L-4)*(57^2-1)^2>0`; `t=2,c=1` is a source rotation (equality);
`t>=3` gives `D_{t,c}(L)>0` for all feasible `c` and `L>=t`. (B) [proved,
hL24] For `u>=1`: `k=t+u>=3`, and the universal upper bound
`57^(L-5)*(3*57^4+L-3)` is strictly below `W_S(S)` for `L>=5`
(gap `57^(L-5)*[54*57^4+2*57^3+56*(L-3)]>0`); `k>=L-1` cases are below
`57^L` for `L>=4`; `L=4` by exhaustive scan. (C) [proved, finite
exhaustive] `L=4..8`, all primitive `d0`: every non-rotation with `t>=2`
is strictly beaten by the source. (D) [proved, hL22] The only remaining
obstructions are `t=0` (`A^L`, `L>=3253`; `1C`/`1G`, `L>=188503`) and
`t=1` (`1B`, `L>=182005`; `1C`/`1G`, `L>=188503`, dominated by `1B`).

**Epistemic class:** proved algebraic identity + exact integer arithmetic +
finite exhaustive scan `L=4..8` over all primitive `d0` and all `4^L` read
strings.

**Assumptions:** M2 scope lock; `h=L>=4`; primitive source `2*d0 != 0 mod L`;
symmetric substitution `epsilon=1/20`; uniform start; oriented reads; read
length `L` observed; competitors over the full 4-letter alphabet with
`t>=2` B's; no comparison to `N*(B,L,delta)`.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL26.py`
(OK, `--mutate` exits 1); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / limitations:** This does not handle `t=0`/`t=1`
competitors (those have explicit obstructions or are below the source per
hL22/hL24); it does not give an algorithm or lower bound; it does not close
milestone 2.

**Recommended next packet:** Either (i) attempt a blind `O(L)` statistic that
separates the primitive two-defect family from both `A^L` and `1B` for
`L>=182005` (the remaining obstruction side), with a finite-sample
certificate, or (ii) extend the same parametric method to a new
near-constant family (e.g. three-defect) to see whether a constant-filtered
certified subclass survives.

**Branch:** `spread_nearperiodic_hL26_506`
**Commit:** (this commit)

Verification stamp: verifier and check-research-docs pass on this packet.